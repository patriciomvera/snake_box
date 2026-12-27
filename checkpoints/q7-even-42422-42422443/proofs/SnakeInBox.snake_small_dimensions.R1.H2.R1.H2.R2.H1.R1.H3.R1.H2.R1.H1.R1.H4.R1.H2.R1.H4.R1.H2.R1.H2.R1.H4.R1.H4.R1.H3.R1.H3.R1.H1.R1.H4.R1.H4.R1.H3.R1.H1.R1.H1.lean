import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s34297 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162463) (lf 140750106050582) (lf 90117)) (node (lf 15503532199) (lf 1135033558256893957) (lf 15503532199) (lf 15503532199)) (node (lf 13893214411) (lf 1035926877858742324) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 1022424878290599968) (lf 15906480301) (lf 15906480301))) (node (node (lf 1138699) (lf 102258473926661) (lf 846777896021721124) (lf 1138699)) (node (lf 1433647) (lf 1144016568389681180) (lf 1433647) (lf 1433647)) (node (lf 14832836805) (lf 9298122895628379537484) (lf 14832836805) (lf 14832836805)) (node (lf 17114783975) (lf 120958896332892) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812111379) (lf 98964972798004) (lf 114361558089784) (lf 1812111379)) (node (lf 103916265447573) (lf 9371783753541599313964) (lf 103916265447573) (lf 103916265447573)) (node (lf 1654938) (lf 9371981935014948159574) (lf 1654938) (lf 1654938)) (node (lf 141304224751841) (lf 936838891842076684) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 51129237069837) (lf 1117005966212005966) (lf 51129237069837) (lf 51129237069837)) (node (lf 17248493745) (lf 927837188266770478) (lf 17248493745) (lf 17248493745)) (node (lf 131407277777095) (lf 1022405085873045518) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260711) (lf 140747018321934) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3408231) (lf 990895282450038810) (lf 1335431)) (node (lf 11342766245) (lf 1144050653720461432) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939107644646129676) (lf 9298077849736501100602) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718415) (lf 1022425978070679588) (lf 17114718415) (lf 17114718415))) (node (node (lf 42333143965709) (lf 136347495137287) (lf 1153049058962374692) (lf 42333143965709)) (node (lf 792729753094504590) (lf 1135020364117164060) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 48934106587207) (lf 1117004865827897420) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641238745) (lf 140752723673156) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12147957909) (lf 918836587491065914) (lf 13960183902) (lf 12147957909)) (node (lf 135252279607446) (lf 8486466138791496826924) (lf 135252279607446) (lf 135252279607446)) (node (lf 16980353229) (lf 1135030259722092640) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 1044938477039058956) (lf 3260681) (lf 3260681))) (node (node (lf 10738679950) (lf 117655261069317) (lf 10738679950) (lf 10738679950)) (node (lf 97926681079912863791333380) (lf 9371954891426951331886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 1022399588717477908) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473717) (lf 846761402273316884) (lf 3473717) (lf 3473717)))) (node (node (node (lf 122887) (lf 3482023) (lf 846777895753285664) (lf 122887)) (node (lf 11611234467) (lf 810743593928343580) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898083468) (lf 1008908577824047162) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111830139851395718072385586) (lf 1022418282294476848) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 43433863536651) (lf 1035922479140667397) (lf 936849889374437424) (lf 43433863536651)) (node (lf 97318524526737) (lf 7517011996) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108004270018969750) (lf 9150593980134220103758) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1711436586065756268) (lf 1022438076188426328) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410071) (lf 102263641997370) (lf 140751448604740) (lf 3825410071)) (node (lf 16711622825) (lf 1116987273641852972) (lf 16711622825) (lf 16711622825)) (node (lf 1585320401323098144) (lf 1135033558256975974) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3195157) (lf 6124985643284297842702) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 123152819290117) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 9150422829054728552500) (lf 127007486189767) (lf 127007486189767)) (node (lf 136355079848104) (lf 1044959918052671508) (lf 136355079848104) (lf 136355079848104)) (node (lf 3178821) (lf 1153018271562596372) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79791760605869320014184452) (lf 3416479) (lf 1153030366995988512) (lf 79791760605869320014184452)) (node (lf 103915728511147) (lf 1008905279020367900) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781587041621250719886) (lf 1144016568390123578) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2040053) (lf 124807187726392) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 95666438012974) (lf 1044949474571255856) (lf 2214731789)) (node (lf 1466515) (lf 7895990184446622285868) (lf 1466515) (lf 1466515)) (node (lf 16711885015) (lf 9372062995410194464846) (lf 16711885015) (lf 16711885015)) (node (lf 14093884496544902529118) (lf 846758103201513484) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14563942553) (lf 1117004865827602439) (lf 140752254009436) (lf 14563942553)) (node (lf 16980091067) (lf 8264979110216524578862) (lf 16980091067) (lf 16980091067)) (node (lf 811075) (lf 1022413881831981068) (lf 811075) (lf 811075)) (node (lf 3440925) (lf 936839991487938574) (lf 3440925) (lf 3440925))) (node (node (lf 95119098552483) (lf 126452897726564) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047159881) (lf 8265105214304626065460) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 1022418280818081818) (lf 1859755) (lf 1859755)) (node (lf 3539277) (lf 1044949472692207636) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 990906277297881110) (lf 155659)) (node (lf 8486285992611741450374) (lf 1144040758115811430) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 1116991671688364084) (lf 13893198019) (lf 13893198019)) (node (lf 8523751535) (lf 1022435873407041568) (lf 8523751535) (lf 8523751535))) (node (node (lf 9597722763) (lf 113258757996572) (lf 103365099372580) (lf 9597722763)) (node (lf 34637904994343) (lf 112156897542172) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564237461) (lf 9150593979034708475980) (lf 14564237461) (lf 14564237461)) (node (lf 2023655) (lf 127558584074344) (lf 2023655) (lf 2023655))) (node (node (lf 12013707411) (lf 98963563118597) (lf 107764756545598) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 9150503889449974857772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725987057693) (lf 9298276023513268551766) (lf 68725987057693) (lf 68725987057693)) (node (lf 1157564759124410592) (lf 747674508118507532) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 51129237020685) (lf 1144027563506122757) (lf 51129237020685) (lf 51129237020685)) (node (lf 140750106329264) (lf 8265105211006091182126) (lf 140750106329264) (lf 140750106329264)) (node (lf 9076870068535266394310) (lf 1022418280012775438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391789) (lf 1153030365788028942) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3309929) (lf 1153042461221421082) (lf 1597603)) (node (lf 11879653541) (lf 1144052852877934716) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849485) (lf 8486430117691059191866) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657386792662171752) (lf 1022435873675477028) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 81000834017446539126980612) (lf 138546786828295) (lf 1153018272770555942) (lf 81000834017446539126980612)) (node (lf 1071953480082833550) (lf 1035945568885194780) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 48934106488855) (lf 9372062994310682837068) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956054201) (lf 124807858077766) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10256777027746147745798) (lf 963872583764852794) (lf 140752253845596) (lf 10256777027746147745798)) (node (lf 1405189058262892568) (lf 9371909854331165917228) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 69825364418639) (lf 9372081019704308629600) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195149) (lf 936857583540027404) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777241) (lf 1117010364392734806) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758931139) (lf 9150620984139798331438) (lf 13758931139) (lf 13758931139)) (node (lf 66527500738601) (lf 1022408384810631188) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227961) (lf 846764700808249364) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1171591) (lf 3391859) (lf 114361827065888) (lf 1171591)) (node (lf 12550791339) (lf 963865983540641820) (lf 12550791339) (lf 12550791339)) (node (lf 12322920488879339946054) (lf 9298167921729048674362) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2023651) (lf 1022425978875985968) (lf 2023651) (lf 2023651))) (node (node (lf 9961593105863934074886) (lf 1135001673023848492) (lf 882808892869345328) (lf 9961593105863934074886)) (node (lf 11879686289) (lf 126451354222620) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 113257214672974) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224719069) (lf 1044959922884509788) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5972893717) (lf 1144016568389681157) (lf 1044949476047650886) (lf 5972893717)) (node (lf 11585104751532957909034) (lf 9372080991117006307372) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 141302345474257) (lf 9372081023002843512934) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326229) (lf 8559955861018387841038) (lf 3326229) (lf 3326229))) (node (node (lf 11476983971) (lf 1117015860944044037) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 918833286741590068) (lf 127008023109831) (lf 127008023109831)) (node (lf 909387) (lf 1022413882503069718) (lf 909387) (lf 909387)) (node (lf 3293509) (lf 103364025630740) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646727) (lf 3539325) (lf 1044949473497514016) (lf 1646727)) (node (lf 97318390243469) (lf 1116991671687872540) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 7896134317226884448332) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007221) (lf 124808529903672) (lf 2007221) (lf 2007221))) (node (node (lf 10805715087) (lf 1135002772535476270) (lf 1044931877553291312) (lf 10805715087)) (node (lf 31339638464533) (lf 9297942734051098345516) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272265) (lf 1008923971792142422) (lf 15101272265) (lf 15101272265)) (node (lf 115457101795695841518534718) (lf 846759202713157644) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1270046982567772170) (lf 1135019265344110668) (lf 1153042465382170712) (lf 1270046982567772170)) (node (lf 16980091053) (lf 9150422825756193669166) (lf 16980091053) (lf 16980091053)) (node (lf 1859747) (lf 124803965501452) (lf 1859747) (lf 1859747)) (node (lf 3178785) (lf 936845489046159374) (lf 3178785) (lf 3178785))) (node (node (lf 774711505958748292) (lf 136347495727111) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638012103) (lf 9298122882434240004148) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 124808529657882) (lf 7584194661) (lf 7584194661)) (node (lf 3457359) (lf 140747421237268) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 140747555454998) (lf 548883)) (node (lf 3825541159) (lf 138546787516421) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 9372062981116543303732) (lf 1663115) (lf 1663115)) (node (lf 7449927759) (lf 140752723378208) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403045515) (lf 117656804573212) (lf 140750106165284) (lf 10403045515)) (node (lf 34637770711055) (lf 1135019264605519900) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443285653) (lf 112157703045196) (lf 16443285653) (lf 16443285653)) (node (lf 13872496543863466164312) (lf 13959454782) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220629) (lf 1116991671687872519) (lf 114362364166212) (lf 1220629)) (node (lf 16577405095) (lf 927836087949836332) (lf 16577405095) (lf 16577405095)) (node (lf 15101305037) (lf 123152819322976) (lf 15101305037) (lf 15101305037)) (node (lf 3260675) (lf 1153018271025725452) (lf 3260675) (lf 3260675))) (node (node (lf 10478164982626875768844) (lf 1008923973201428566) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1153024871049330848) (lf 9150548926545760272430) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 1908841) (lf 1022425976594284558) (lf 1908841) (lf 1908841)) (node (lf 3522861) (lf 1153042460416114702) (lf 3522861) (lf 3522861)))) (node (node (node (lf 172037) (lf 3441003) (lf 936838893184253984) (lf 172037)) (node (lf 15637815465) (lf 963864884028997660) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301325) (lf 9371873833230728282170) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657386792527921200) (lf 103365233893414) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 112711552835723) (lf 810742494416699397) (lf 140750106181670) (lf 112711552835723)) (node (lf 62125695672361) (lf 1144031961552699420) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215052822) (lf 8486466157483194499150) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302812229816) (lf 124809066971224) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429659287) (lf 1008908580172857402) (lf 127557308317758) (lf 14429659287)) (node (lf 1515701) (lf 9371954890327439704108) (lf 1515701) (lf 1515701)) (node (lf 53332690051161) (lf 1144040757645852772) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326221) (lf 990906276626792460) (lf 3326221) (lf 3326221))) (node (node (lf 1297089471455658008) (lf 1135024762902249558) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 47834058006599) (lf 1135002771931398190) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751456828358694338600) (lf 124807187431444) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359035) (lf 7231862348601457147924) (lf 3359035) (lf 3359035)))) (node (node (node (lf 139271) (lf 3408249) (lf 140750106132512) (lf 139271)) (node (lf 6862972516324592599178) (lf 95665028186140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858300559) (lf 1135009369001066554) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 1022435874480783408) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 963865986695086126) (lf 140749300023344) (lf 11745222795)) (node (lf 3959840803) (lf 136347495825436) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769417) (lf 1035941171509903438) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104127525053) (lf 5903597691702104670220) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268893333) (lf 927853682350473292) (lf 990900775981645894) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 810743597149618222) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709622460577) (lf 9372081032898448162936) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277079) (lf 6125039686479826386958) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 1135030259721961477) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 9371864822732938641460) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 124808529625110) (lf 1958125) (lf 1958125)) (node (lf 3260743) (lf 1044938477575929876) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646725) (lf 3441023) (lf 1153042461624074272) (lf 1646725)) (node (lf 130304007577741) (lf 927843783054671900) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322191048) (lf 9150512914241415659596) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147479) (lf 140752723574840) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 918833285130780677) (lf 114361827262520) (lf 11879456909)) (node (lf 11363716797751741530132) (lf 9297969755648862617644) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 136904298930377) (lf 1035945568885309526) (lf 136904298930377) (lf 136904298930377)) (node (lf 17181958390) (lf 1153006176397639692) (lf 17181958390) (lf 17181958390))) (node (node (lf 1269899) (lf 113256409186309) (lf 140752253075548) (lf 1269899)) (node (lf 174830805049402) (lf 7896125293534955274286) (lf 174830805049402) (lf 174830805049402)) (node (lf 107598382910851810972958756) (lf 124808529543180) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178789) (lf 936849887092736014) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 139646903238756) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 1008905280094470196) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 140752723329050) (lf 8389501029) (lf 8389501029)) (node (lf 3178841) (lf 936836693489877014) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1153009475872096282) (lf 1335429)) (node (lf 7046766629) (lf 139646433361927) (lf 7046766629) (lf 7046766629)) (node (lf 12249124504285601153092) (lf 8265060181606887161914) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449731119) (lf 103365099675684) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 6711115781) (lf 140751448342564) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 113256409186332) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134154915709076) (lf 1035940071998275660) (lf 134154915709076) (lf 134154915709076)) (node (lf 141303956299993) (lf 1022435875822960708) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10182728842672787832836) (lf 1144013269854748677) (lf 1044943977818423366) (lf 10182728842672787832836)) (node (lf 101167016493206) (lf 9298086849239174463532) (lf 101167016493206) (lf 101167016493206)) (node (lf 16980353229) (lf 9150621011627589025888) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 103363488759820) (lf 3383707) (lf 3383707))) (node (node (lf 10403111055) (lf 117656804687958) (lf 10403111055) (lf 10403111055)) (node (lf 1017924579749298371) (lf 8486511175887282241582) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 57731273498665) (lf 1022438071222370318) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260721) (lf 6789077440436839301140) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1220741) (lf 3375473) (lf 936845490254118944) (lf 1220741)) (node (lf 3959808043) (lf 94565516541980) (lf 3959808043) (lf 3959808043)) (node (lf 8117504253868195217548) (lf 963872582355566650) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958515) (lf 1022435873809694758) (lf 958515) (lf 958515))) (node (node (lf 918828891447050372) (lf 963864887183458348) (lf 1153040263003439142) (lf 918828891447050372)) (node (lf 11216124826914795094032) (lf 1117015860944044060) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116066455) (lf 9371909873022863589454) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 15235416158) (lf 1024123) (lf 1024123))) (node (node (lf 1761431) (lf 1035930175722176519) (lf 936857587298123844) (lf 1761431)) (node (lf 2039993) (lf 1135001672419672108) (lf 2039993) (lf 2039993)) (node (lf 1585320401457348696) (lf 1135043453861691492) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260687) (lf 1153040261258608652) (lf 3260687) (lf 3260687))) (node (node (lf 1319065) (lf 123154228609120) (lf 1319065) (lf 1319065)) (node (lf 98531217785703672605851654) (lf 9372080992216517935150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093864) (lf 124808529608724) (lf 136355080093864) (lf 136355080093864)) (node (lf 3522875) (lf 6789194534027151147028) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335889) (lf 3187075) (lf 1153029267484344352) (lf 335889)) (node (lf 11068532859376786292772) (lf 837768490630152220) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 113813078204559) (lf 9298194943326812946490) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566565) (lf 140749300326448) (lf 8389566565) (lf 8389566565))) (node (node (lf 1187857) (lf 1008901983103090734) (lf 1153030368069730352) (lf 1187857)) (node (lf 12148170915) (lf 1144050653250650140) (lf 12148170915) (lf 12148170915)) (node (lf 103972048137830297584074776) (lf 1117005965339525198) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153060608667254972) (lf 936826797213990924) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 10805780629) (lf 1035940071326973957) (lf 118761215213656) (lf 10805780629)) (node (lf 103366643761306) (lf 9371756733043346669614) (lf 103366643761306) (lf 103366643761306)) (node (lf 1153045214430625952) (lf 1022401787203895308) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3195163) (lf 1153009475066789902) (lf 3195163) (lf 3195163))) (node (node (lf 88255274378863047984037892) (lf 1144037459110920199) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 927840486801653812) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 1044959918186889238) (lf 1958115) (lf 1958115)) (node (lf 3391821) (lf 1153029266679037972) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1384601) (lf 94560953008133) (lf 846773497975144484) (lf 1384601)) (node (lf 8707655931444491223180) (lf 1035930175722176540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322158224) (lf 963882477154910284) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114800375) (lf 108864268427334) (lf 17114800375) (lf 17114800375))) (node (node (lf 14027202705) (lf 1008905279020367877) (lf 114361557827640) (lf 14027202705)) (node (lf 103915996995749) (lf 837764095402262572) (lf 103915996995749) (lf 103915996995749)) (node (lf 1802442) (lf 1144031961552814166) (lf 1802442) (lf 1802442)) (node (lf 141304359002337) (lf 936836692818788364) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 18143888236557) (lf 1035941170838618119) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685025441) (lf 9298077843139431333934) (lf 12685025441) (lf 12685025441)) (node (lf 108203214782563847118798918) (lf 1044959917515800588) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326245) (lf 1044938477173276686) (lf 3326245) (lf 3326245))) (node (node (lf 10847144907794660253702) (lf 126452897808486) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1663051) (lf 1035926877187637300) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 1022418281220735008) (lf 8389500973) (lf 8389500973)) (node (lf 3293529) (lf 936849887629606934) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 90119) (lf 3277151) (lf 1153029266813255702) (lf 90119)) (node (lf 11745419427) (lf 1135033558861054054) (lf 11745419427) (lf 11745419427)) (node (lf 13758980291) (lf 9150620987438333214772) (lf 13758980291) (lf 13758980291)) (node (lf 138554371571884) (lf 1022425977802244128) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 1006739467) (lf 113254932381701) (lf 936849888569131044) (lf 1006739467)) (node (lf 26941189349415) (lf 927853678659469340) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443482329) (lf 9371909871923351961676) (lf 16443482329) (lf 16443482329)) (node (lf 17114783959) (lf 124809335242844) (lf 17114783959) (lf 17114783959))) (node (node (lf 1812127763) (lf 98962757812231) (lf 140751448506424) (lf 1812127763)) (node (lf 101716973625493) (lf 7896125292435443646508) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810525) (lf 1117010363386036310) (lf 1810525) (lf 1810525)) (node (lf 17249050873) (lf 7969732107153134878732) (lf 17249050873) (lf 17249050873))) (node (node (lf 18143888187405) (lf 1135020364117164037) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248493729) (lf 9150512897748741242926) (lf 17248493729) (lf 17248493729)) (node (lf 128108608413863) (lf 1022407284896333838) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309863) (lf 936856484162600974) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3424615) (lf 140750106083354) (lf 1204363)) (node (lf 11879653543) (lf 1144050653250650119) (lf 11879653543) (lf 11879653543)) (node (lf 12249124504285601103884) (lf 9371864826031473524794) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17114718383) (lf 114360215953444) (lf 17114718383) (lf 17114718383))) (node (node (lf 42334217805837) (lf 136348502523932) (lf 6789194543922755797030) (lf 42334217805837)) (node (lf 1071953480082866342) (lf 1144027563506122780) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 48934106587159) (lf 1135019264605814860) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905641107641) (lf 124808530018374) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 810731505810817156) (lf 927843783054671877) (lf 127557309005928) (lf 810731505810817156)) (node (lf 135251876954262) (lf 963864885774172204) (lf 135251876954262) (lf 135251876954262)) (node (lf 53332690001999) (lf 1144037459111051360) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293449) (lf 140750105968652) (lf 3293449) (lf 3293449))) (node (node (lf 10738647182) (lf 117656670568534) (lf 10738647182) (lf 10738647182)) (node (lf 11953940559313576148996) (lf 1035923578652753966) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642341) (lf 1022401787740766228) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522869) (lf 1153006176934510612) (lf 3522869) (lf 3522869)))) (node (node (node (lf 188423) (lf 3506545) (lf 936849888300695584) (lf 188423)) (node (lf 12550774955) (lf 837765192095219740) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 8486511182484352008250) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 103365904982064) (lf 2023669) (lf 2023669))) (node (node (lf 9961448974183116652550) (lf 94566926385196) (lf 8560118009296671146032) (lf 9961448974183116652550)) (node (lf 11879702697) (lf 136347495727132) (lf 11879702697) (lf 11879702697)) (node (lf 135254360244374) (lf 9298167932724164952142) (lf 135254360244374) (lf 135254360244374)) (node (lf 1711436586065756252) (lf 124809066037336) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 5972893719) (lf 1116994970222804997) (lf 1153040265016705092) (lf 5972893719)) (node (lf 16711622809) (lf 1144008871808729132) (lf 16711622809) (lf 16711622809)) (node (lf 123709890961617) (lf 1144040757645934694) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227925) (lf 846758103335731214) (lf 3227925) (lf 3227925))) (node (node (lf 11208532131) (lf 123154228707424) (lf 11208532131) (lf 11208532131)) (node (lf 118211393151171) (lf 9297996781644673400884) (lf 118211393151171) (lf 118211393151171)) (node (lf 909421) (lf 140752723279892) (lf 909421) (lf 909421)) (node (lf 3195205) (lf 846777894947979284) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187975) (lf 3441021) (lf 972891879459455008) (lf 1187975)) (node (lf 97318390292621) (lf 98962757812252) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074416656526) (lf 9298276008120105762874) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16712114357) (lf 124806918291512) (lf 16712114357) (lf 16712114357))) (node (node (lf 3288473613) (lf 1116988373152940037) (lf 140751448440880) (lf 3288473613)) (node (lf 12550824099) (lf 8264925065921484406828) (lf 12550824099) (lf 12550824099)) (node (lf 14564384921) (lf 9372081009808703979598) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529086) (lf 7231790286609372577804) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14564139161) (lf 1135019264605519877) (lf 127557308317790) (lf 14564139161)) (node (lf 139100906021037) (lf 837765194913890350) (lf 139100906021037) (lf 139100906021037)) (node (lf 811043) (lf 1022418279878557708) (lf 811043) (lf 811043)) (node (lf 3473693) (lf 747675609777618958) (lf 3473693) (lf 3473693))) (node (node (lf 99517413499043) (lf 8926396516) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 8486466143189543338036) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 103364428587034) (lf 1663147) (lf 1663147)) (node (lf 3359055) (lf 140751448211476) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 286731) (lf 3408225) (lf 1044949472826425366) (lf 286731)) (node (lf 1384489) (lf 1144040757645852679) (lf 1384489) (lf 1384489)) (node (lf 1695947) (lf 1135006070466281524) (lf 1695947) (lf 1695947)) (node (lf 7584211023) (lf 1022438072430329888) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 117653515763717) (lf 114361827098660) (lf 10403029131)) (node (lf 26941189316623) (lf 1035940071326973980) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443449493) (lf 9298167931624653324364) (lf 16443449493) (lf 16443449493)) (node (lf 2023639) (lf 17181409379) (lf 2023639) (lf 2023639))) (node (node (lf 10403111059) (lf 98964972896308) (lf 13960183870) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 9298077842039919706156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725718491165) (lf 9372062999808240975958) (lf 68725718491165) (lf 68725718491165)) (node (lf 3162371) (lf 6789194529629104635916) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875818004) (lf 1144027563976278094) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 140750106329248) (lf 963865984480493614) (lf 140750106329248) (lf 140750106329248)) (node (lf 9076870068535266394278) (lf 103363623280654) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440941) (lf 1044949472289554446) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 140747823890458) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 783720896249823260) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301381) (lf 927843785336537146) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510992432) (lf 1044959919126413348) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81000834017453136196747268) (lf 139646432673797) (lf 936849888703348774) (lf 81000834017453136196747268)) (node (lf 1071952929991475342) (lf 117655261069340) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 52232641470535) (lf 9372081008709192351820) (lf 52232641470535) (lf 52232641470535)) (node (lf 136904835801273) (lf 1044959921408114758) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1252047977019793414) (lf 963872583899070522) (lf 17181409374) (lf 1252047977019793414)) (node (lf 11511308765289616048152) (lf 1008900881242652716) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1576312652513853518) (lf 126451354222692) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3244301) (lf 8560181039900245147660) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777233) (lf 1135024762163740677) (lf 53328528777233) (lf 53328528777233)) (node (lf 13758963909) (lf 9298194936729743179822) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642313) (lf 1022413882368851988) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277113) (lf 936836693355659284) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1237127) (lf 3424627) (lf 990895282852692000) (lf 1237127)) (node (lf 11745452171) (lf 1008901980485435420) (lf 11745452171) (lf 11745452171)) (node (lf 12322920480632667160590) (lf 9371954898024021098554) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023603) (lf 114361021259824) (lf 2023603) (lf 2023603))) (node (node (lf 9961593105863866925062) (lf 1144008872278605868) (lf 114361827196976) (lf 9961593105863866925062)) (node (lf 797232803100295312) (lf 1117019159478976540) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287348761) (lf 1117005965339426894) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224719037) (lf 140752723869788) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3825475609) (lf 1144016568860000314) (lf 140751448621126) (lf 3825475609)) (node (lf 11585104751532957909018) (lf 6862999539014284247086) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890896033) (lf 1135043453861691504) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162391) (lf 1153002877996924942) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 1117015861816655968) (lf 12013854883) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 918833287546896436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 103364160151574) (lf 909355) (lf 909355)) (node (lf 3342661) (lf 114361826967572) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1187973) (lf 3359103) (lf 140751448309792) (lf 1187973)) (node (lf 130304007577765) (lf 1135006070465789980) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858316945) (lf 8265069198701746569292) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023543) (lf 1022435875017654328) (lf 2023543) (lf 2023543))) (node (node (lf 11879456911) (lf 1144009971790233646) (lf 140749300285488) (lf 11879456911)) (node (lf 64324987297813) (lf 7896017206044386557996) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711950553) (lf 9150593984532266614870) (lf 16711950553) (lf 16711950553)) (node (lf 141304358953199) (lf 1153003977374351372) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12550627475) (lf 1144026464464650316) (lf 1044953867785846872) (lf 12550627475)) (node (lf 139100905971885) (lf 9297996778346138517550) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731139018789) (lf 1022424876948422668) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211553) (lf 792711606051405838) (lf 3211553) (lf 3211553))) (node (node (lf 810740302977712260) (lf 138546787418117) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027399365) (lf 9371909858729212428340) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 1022438072027676698) (lf 8389533805) (lf 8389533805)) (node (lf 3490127) (lf 1153049057888632852) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 1153049058022850582) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 138547391594608) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 9372080995515052818484) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 1022408385884373028) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 123151744991237) (lf 114360215650340) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 1144026463994478620) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134155184308420) (lf 1117004865827799116) (lf 134155184308420) (lf 134155184308420)) (node (lf 13872496543863466164280) (lf 127558583386174) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 29139004465171) (lf 1135006070465789957) (lf 140750643232836) (lf 29139004465171)) (node (lf 16577405079) (lf 8486430109994477797420) (lf 16577405079) (lf 16577405079)) (node (lf 16980386013) (lf 1117015860944076896) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 846777894411108364) (lf 3416479) (lf 3416479))) (node (node (lf 10805797015) (lf 1008923973335646294) (lf 10805797015) (lf 10805797015)) (node (lf 4765294659) (lf 9298122879135705120814) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 114358739558414) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457327) (lf 140747018584078) (lf 3457327) (lf 3457327)))) (node (node (node (lf 303109) (lf 3457387) (lf 6789149504627947126816) (lf 303109)) (node (lf 15637881001) (lf 1008900880973791260) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323533) (lf 8265105217603160948794) (lf 130306155323533) (lf 130306155323533)) (node (lf 974965) (lf 1022424878693253158) (lf 974965) (lf 974965))) (node (node (lf 774698310208405636) (lf 837764092583575557) (lf 91265773846566) (lf 774698310208405636)) (node (lf 62125695672337) (lf 123152013983772) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038389123694614) (lf 963883577471844430) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9187586568371679461560) (lf 120960238510172) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14429659287) (lf 102261292744709) (lf 17181573182) (lf 14429659287)) (node (lf 16711622837) (lf 1035922479141126188) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051105) (lf 136347495825508) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162383) (lf 114358605299724) (lf 3162383) (lf 3162383))) (node (node (lf 1297089471455658000) (lf 1144031961552699397) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 56630151028807) (lf 1144009971320356910) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915977) (lf 124804502372372) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391803) (lf 1153011674492731412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204807) (lf 3424633) (lf 7305793446681575456800) (lf 204807)) (node (lf 1417261) (lf 1116988373152940060) (lf 1417261) (lf 1417261)) (node (lf 131405666967751) (lf 1144016568390025274) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389599349) (lf 1022438073504071728) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892706443) (lf 963865983540641799) (lf 936856486444302384) (lf 13892706443)) (node (lf 3959840787) (lf 138546787516444) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769369) (lf 9150621001731984375886) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153060609204256988) (lf 6124958620587021942796) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10805780631) (lf 963882479369502796) (lf 140750776680518) (lf 10805780631)) (node (lf 103916399648923) (lf 810743597954924590) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345441441) (lf 1022395190134030348) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293463) (lf 6493974567954688507918) (lf 3293463) (lf 3293463))) (node (node (lf 55528894308389) (lf 1135030260326170720) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 7896134304032744914996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941731) (lf 1022435872735952918) (lf 1941731) (lf 1941731)) (node (lf 3293511) (lf 140750106034196) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1253521) (lf 3473791) (lf 140748226543648) (lf 1253521)) (node (lf 103915460010125) (lf 963872580610506780) (lf 103915460010125) (lf 103915460010125)) (node (lf 8265082710607389065360) (lf 9298086866831360507980) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800679) (lf 12617277502) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 927840488210939956) (lf 990895284463304760) (lf 14026940557)) (node (lf 11363716796102272647188) (lf 9371756731943835041836) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136904298930329) (lf 117655261184086) (lf 136904298930329) (lf 136904298930329)) (node (lf 17181958382) (lf 6051252709085342334988) (lf 17181958382) (lf 17181958382))) (node (node (lf 1532059) (lf 113258623959118) (lf 140753058463838) (lf 1532059)) (node (lf 12685090993) (lf 8265060175009817395246) (lf 12685090993) (lf 12685090993)) (node (lf 107598678076771388835266596) (lf 1022435872064864268) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 8560117990604973473806) (lf 3195173) (lf 3195173))) (node (node (lf 10846892702916925472774) (lf 139647037456484) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638077641) (lf 9150593965840568942644) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 1022407286104293408) (lf 7315693645) (lf 7315693645)) (node (lf 3211609) (lf 1153009475603660822) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 8117360110635189665818) (lf 1597573)) (node (lf 3825606697) (lf 139647037456496) (lf 3825606697) (lf 3825606697)) (node (lf 12249052438445024641036) (lf 8486421110491804434490) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 17114718439) (lf 124807187562532) (lf 17114718439) (lf 17114718439))) (node (node (lf 7453250302387237781643) (lf 126450682527749) (lf 1153040262869221412) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 1035941170838618140) (lf 97318524510351) (lf 97318524510351)) (node (lf 134155184144532) (lf 9150621000632472748108) (lf 134155184144532) (lf 134155184144532)) (node (lf 136905775456473) (lf 1022438074846249028) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10182836929063844724740) (lf 1144013270325116980) (lf 140750777450566) (lf 10182836929063844724740)) (node (lf 135252279705766) (lf 9371873825534146887724) (lf 135252279705766) (lf 135252279705766)) (node (lf 15101305037) (lf 9298194964217533874272) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 114361826902028) (lf 3178761) (lf 3178761))) (node (node (lf 87971266216078) (lf 1035945570965700694) (lf 87971266216078) (lf 87971266216078)) (node (lf 1613893) (lf 1008901981559586862) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 124804099981326) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309873) (lf 846759203250028564) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1351813) (lf 3408241) (lf 8117360113933724549152) (lf 1351813)) (node (lf 3959775267) (lf 1116987273641295900) (lf 3959775267) (lf 3959775267)) (node (lf 8707800064226900869260) (lf 9150548933142830039098) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 1022438072832983078) (lf 974947) (lf 974947))) (node (node (lf 918828891648401540) (lf 94564711235589) (lf 140748629196838) (lf 918828891648401540)) (node (lf 11216124826914660876304) (lf 1135030259721961500) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135254427492550) (lf 1008919572940324942) (lf 135254427492550) (lf 135254427492550)) (node (lf 1040507) (lf 127558584238184) (lf 1040507) (lf 1040507))) (node (node (lf 1253401) (lf 1035930177937129530) (lf 1153030369411907652) (lf 1253401)) (node (lf 16711622825) (lf 1144008871808630828) (lf 16711622825) (lf 16711622825)) (node (lf 12986944728738600517664) (lf 1144050653250650212) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293455) (lf 1153042460281896972) (lf 3293455) (lf 3293455))) (node (node (lf 1319057) (lf 123154362826848) (lf 1319057) (lf 1319057)) (node (lf 98531217821732469624815622) (lf 7896044232040197341236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541313192) (lf 1022435872601735188) (lf 128108541313192) (lf 128108541313192)) (node (lf 3162431) (lf 846773496901402644) (lf 3162431) (lf 3162431)))) (node (node (node (lf 598033) (lf 3219847) (lf 936857584882204704) (lf 598033)) (node (lf 11068532859376786292748) (lf 918833285130780700) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 131405532684431) (lf 9371981919621785370682) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566517) (lf 140752723509296) (lf 8389566517) (lf 8389566517))) (node (node (lf 1140973581) (lf 95666437914670) (lf 972891880533196848) (lf 1140973581)) (node (lf 12148170899) (lf 1144052852273938460) (lf 12148170899) (lf 12148170899)) (node (lf 12691900407449987383320) (lf 1135020364117442638) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1139544861982818492) (lf 1152999579327774732) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12416393365) (lf 112159112429644) (lf 140751985573976) (lf 12416393365)) (node (lf 102816283967642) (lf 7527109347266800336942) (lf 102816283967642) (lf 102816283967642)) (node (lf 1153045214162190496) (lf 1022405085738827788) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3244315) (lf 936838891976294414) (lf 3244315) (lf 3244315))) (node (node (lf 88255274414891845003001860) (lf 1144037459715145824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 9150512901047276126260) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 140752723296278) (lf 1958091) (lf 1958091)) (node (lf 3440973) (lf 8560181044298291658772) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1646745) (lf 95666437472284) (lf 936845490522554404) (lf 1646745)) (node (lf 8707709976289488486540) (lf 102262098051100) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229187940496) (lf 8486466156383682871372) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130791) (lf 13960183907) (lf 16712130791) (lf 16712130791))) (node (node (lf 7674638256168252850316) (lf 1008905281503756340) (lf 1153029269094957112) (lf 7674638256168252850316)) (node (lf 103915996995733) (lf 8486340038001930223660) (lf 103915996995733) (lf 103915996995733)) (node (lf 1802394) (lf 1035945569556414550) (lf 1802394) (lf 1802394)) (node (lf 17249067261) (lf 1153009474932572172) (lf 17249067261) (lf 17249067261))) (node (node (lf 51129505521691) (lf 113258624057422) (lf 51129505521691) (lf 51129505521691)) (node (lf 17248526513) (lf 7896134300734210031662) (lf 17248526513) (lf 17248526513)) (node (lf 108203214782563847118798886) (lf 140752723214348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162407) (lf 140750105985038) (lf 3162407) (lf 3162407))) (node (node (lf 10847144907794593103878) (lf 1117019159478976517) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302231115) (lf 98963563511860) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 103364831240224) (lf 7315497005) (lf 7315497005)) (node (lf 3342681) (lf 1153022669743390742) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 936857584211116054) (lf 155655)) (node (lf 15503515811) (lf 1135033558995271782) (lf 15503515811) (lf 15503515811)) (node (lf 1679563) (lf 9298194940028278063156) (lf 1679563) (lf 1679563)) (node (lf 1957999) (lf 114359947517984) (lf 1957999) (lf 1957999))) (node (node (lf 1812045835) (lf 113258623778844) (lf 8560118002699601379364) (lf 1812045835)) (node (lf 34637904994347) (lf 963882476215304220) (lf 34637904994347) (lf 34637904994347)) (node (lf 14832836757) (lf 1008918473428697164) (lf 14832836757) (lf 14832836757)) (node (lf 2089207) (lf 12617277534) (lf 2089207) (lf 2089207))) (node (node (lf 10134659219) (lf 1035926877187244037) (lf 1153040264211398712) (lf 10134659219)) (node (lf 103915996881045) (lf 918828888695078956) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725987057741) (lf 1135024762163953750) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249050849) (lf 8117306059743079727116) (lf 17249050849) (lf 17249050849))) (node (node (lf 51129505521685) (lf 1135020364721520718) (lf 51129505521685) (lf 51129505521685)) (node (lf 17248428193) (lf 9298086850338686091310) (lf 17248428193) (lf 17248428193)) (node (lf 131407143297191) (lf 1022408384407977998) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326247) (lf 1153029266276384782) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3457383) (lf 990906277566316570) (lf 1335435)) (node (lf 12416524455) (lf 1144052852273938437) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082829) (lf 7896134307331279798330) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040714415) (lf 124808529739812) (lf 16040714415) (lf 16040714415))) (node (node (lf 80999653353768227677749252) (lf 138546786828293) (lf 792724800190939174) (lf 80999653353768227677749252)) (node (lf 8781442908838841073806) (lf 1008923970718318620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775721031) (lf 1144026463994773580) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956185305) (lf 1022435875957178438) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1237015) (lf 927843786745823290) (lf 17181573308) (lf 1237015)) (node (lf 1515577) (lf 9150548925446248644652) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 9298276029010826690656) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 114358605037580) (lf 3326217) (lf 3326217))) (node (node (lf 10335993998) (lf 117655261069319) (lf 10335993998) (lf 10335993998)) (node (lf 11953940561512599404548) (lf 1144009971320258606) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129454227529) (lf 1022405086275698708) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178809) (lf 6493974571253223391252) (lf 3178809) (lf 3178809)))) (node (node (node (lf 319495) (lf 3539313) (lf 8560118000500578123808) (lf 319495)) (node (lf 11611234443) (lf 918829986595848220) (lf 11611234443) (lf 11611234443)) (node (lf 52232104534087) (lf 1008908578629353530) (lf 52232104534087) (lf 52232104534087)) (node (lf 2007267) (lf 124807187660848) (lf 2007267) (lf 2007267))) (node (node (lf 9961593089371192508422) (lf 1116987273641295877) (lf 1153022671488221232) (lf 9961593089371192508422)) (node (lf 11879702673) (lf 138546787418140) (lf 11879702673) (lf 11879702673)) (node (lf 1777753) (lf 9371954909019137376334) (lf 1777753) (lf 1777753)) (node (lf 1711436586065690716) (lf 1044959922616074328) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 2214797333) (lf 1135009369000722437) (lf 140750642462788) (lf 2214797333)) (node (lf 1531963) (lf 9298276000423524368428) (lf 1531963) (lf 1531963)) (node (lf 141302345474265) (lf 9298276032309361573990) (lf 141302345474265) (lf 141302345474265)) (node (lf 3277077) (lf 666610814337318926) (lf 3277077) (lf 3277077))) (node (node (lf 11476967587) (lf 123152819290119) (lf 11476967587) (lf 11476967587)) (node (lf 127007486173379) (lf 7896125296833490157620) (lf 127007486173379) (lf 127007486173379)) (node (lf 893003) (lf 1022405086409916438) (lf 893003) (lf 893003)) (node (lf 3227973) (lf 936849887495389204) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253511) (lf 3473789) (lf 990906277968969760) (lf 1253511)) (node (lf 103915460059277) (lf 1035926877187244060) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416623758) (lf 9372062984415078187066) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2072821) (lf 1022424879901212728) (lf 2072821) (lf 2072821))) (node (node (lf 3288604689) (lf 1116988374025961518) (lf 1153040263674527792) (lf 3288604689)) (node (lf 12550824083) (lf 783720899873718316) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930391) (lf 1008923970986836054) (lf 136904298930391) (lf 136904298930391)) (node (lf 14093884496544902398014) (lf 936830095748923404) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 1135019265209892940) (lf 17181573214) (lf 1269787)) (node (lf 12685058221) (lf 8486340039101441851438) (lf 12685058221) (lf 12685058221)) (node (lf 1892579) (lf 103363489062924) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 8560036925811680657422) (lf 3490077) (lf 3490077))) (node (node (lf 99517413531813) (lf 136347495727109) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 963869283820683316) (lf 14027399367) (lf 14027399367)) (node (lf 1071986468854513834) (lf 1022424877887946778) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3408207) (lf 1153040261795479572) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 548875) (lf 3473761) (lf 140751448227862) (lf 548875)) (node (lf 2751782949) (lf 136348368306288) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 1144013269855240244) (lf 13893197963) (lf 13893197963)) (node (lf 7584210991) (lf 124805307940896) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 117656670355484) (lf 990895283121127460) (lf 11476770955)) (node (lf 34637904994319) (lf 112157702848540) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832672917) (lf 9371954907919625748556) (lf 14832672917) (lf 14832672917)) (node (lf 2039929) (lf 17181728956) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 1116991671687872517) (lf 127555966140478) (lf 12013756563)) (node (lf 12416606359) (lf 7896134299634698403884) (lf 12416606359) (lf 12416606359)) (node (lf 1567305453124812828) (lf 9372081014206750490710) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 3195139) (lf 846773496364531724) (lf 3195139) (lf 3195139))) (node (node (lf 10478164982626875817996) (lf 1144027563506122759) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 140750106263712) (lf 8486466139891008454702) (lf 140750106263712) (lf 140750106263712)) (node (lf 9076843046387410583718) (lf 124807187382286) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457325) (lf 140751448162318) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3359083) (lf 1153049058291286042) (lf 1089541)) (node (lf 15637749925) (lf 918828887084204060) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323589) (lf 9150512904345811009594) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657386792662171696) (lf 140752723410980) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 81000834017453136398098436) (lf 139646903238684) (lf 8560118003799113007142) (lf 81000834017453136398098436)) (node (lf 1450033) (lf 1117010363385823260) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 8265105228598277226574) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812360920) (lf 140752723689542) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1252047976952643590) (lf 1008908577555300357) (lf 140753059151976) (lf 1252047976952643590)) (node (lf 1405189058262794264) (lf 1008900882047959084) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1576329145255452750) (lf 1117019159478976612) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3260685) (lf 1153030365653811212) (lf 3260685) (lf 3260685))) (node (node (lf 1297054836503805968) (lf 1135024762768031830) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 918844288368394372) (lf 9371981913024715604014) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642281) (lf 1022418280415428628) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309881) (lf 1153009475469443092) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1368199) (lf 3252619) (lf 103364831199264) (lf 1368199)) (node (lf 12550758563) (lf 95664222879772) (lf 12550758563) (lf 12550758563)) (node (lf 12322920488879339945998) (lf 1035930175722520634) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1859763) (lf 124808529838128) (lf 1859763) (lf 1859763))) (node (node (lf 11745239183) (lf 918829990421299246) (lf 140750106263600) (lf 11745239183)) (node (lf 1466419) (lf 1135033558256893980) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 1135020364117344334) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304224653533) (lf 127558583386206) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5972959257) (lf 1144016568389681159) (lf 972886377472131142) (lf 5972959257)) (node (lf 11585104751532957843482) (lf 7896017207143898185774) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345474209) (lf 1144050653250650224) (lf 141302345474209) (lf 141302345474209)) (node (lf 3211543) (lf 846759202847375374) (lf 3211543) (lf 3211543))) (node (node (lf 12013887651) (lf 1117015860944044039) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 9150503893848021368884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 1022424877619511318) (lf 614443) (lf 614443)) (node (lf 3162439) (lf 990895282047385620) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253509) (lf 3383707) (lf 972865486751203360) (lf 1253509)) (node (lf 103915728511117) (lf 1144013269854748700) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573321) (lf 927853680135880780) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523817079) (lf 1022438074040942648) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940559) (lf 1144009971924451374) (lf 1153049059767681072) (lf 14026940559)) (node (lf 11363446580124630417428) (lf 810742497637990444) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16711885001) (lf 9298167937122211463254) (lf 16711885001) (lf 16711885001)) (node (lf 140754603131118) (lf 6051225687487578062860) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 1269907) (lf 963883578881130574) (lf 140751984640088) (lf 1269907)) (node (lf 1135011022429913260) (lf 9371783754641110941742) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280644) (lf 1022425976460066828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244321) (lf 8560081961807954444302) (lf 3244321) (lf 3244321))) (node (node (lf 810742502000967812) (lf 138547391594596) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564270277) (lf 1008905279289163828) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 124804905287706) (lf 7584194637) (lf 7584194637)) (node (lf 3424599) (lf 6789122477532624715798) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 6493974574551758274586) (lf 1138821)) (node (lf 3288670245) (lf 139646433361925) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 7600977394952135344186) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735119) (lf 1022413883442593828) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 123151744991239) (lf 936856485638996004) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 963883575726948380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 120960776175764) (lf 1135019264605716556) (lf 120960776175764) (lf 120960776175764)) (node (lf 13872496543863466033208) (lf 1022425980218163268) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 29139004497941) (lf 1135006071070359604) (lf 114362498383942) (lf 29139004497941)) (node (lf 12013854871) (lf 927836088755142700) (lf 12013854871) (lf 12013854871)) (node (lf 1810637) (lf 1144037459110953056) (lf 1810637) (lf 1810637)) (node (lf 3482023) (lf 936849886958518284) (lf 3482023) (lf 3482023))) (node (node (lf 10805797007) (lf 117654455762949) (lf 10805797007) (lf 10805797007)) (node (lf 13356277955) (lf 9371909855430677545006) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 124808529559566) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178801) (lf 1153049057485979662) (lf 3178801) (lf 3178801)))) (node (node (node (lf 565253) (lf 3506539) (lf 6789194540624220913696) (lf 565253)) (node (lf 3154485291) (lf 94564711235612) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 963872581550260282) (lf 121509793800333) (lf 121509793800333)) (node (lf 958563) (lf 1022425978204897318) (lf 958563) (lf 958563))) (node (node (lf 918813498284261508) (lf 918828887084204037) (lf 140748628934694) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 1035951066443415580) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 9150548944137946316878) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302006923448) (lf 124809335406684) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1237139) (lf 1035930175722176517) (lf 17180639294) (lf 1237139)) (node (lf 1515689) (lf 94565517000748) (lf 1515689) (lf 1515689)) (node (lf 53332690018337) (lf 138546787516516) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211535) (lf 1044949472155336716) (lf 3211535) (lf 3211535))) (node (node (lf 1297089471455625232) (lf 1144031962022789206) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687948871) (lf 9298276001523035996206) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915945) (lf 1022424877485293588) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473723) (lf 747678906165018644) (lf 3473723) (lf 3473723)))) (node (node (node (lf 204805) (lf 3449251) (lf 936856485370560544) (lf 204805)) (node (lf 26941055131661) (lf 1135002771930857500) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858267791) (lf 1035930176393625658) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121131109) (lf 124806381682736) (lf 8121131109) (lf 8121131109))) (node (node (lf 13892968591) (lf 963865986829303854) (lf 1153029268558086192) (lf 13892968591)) (node (lf 1482931) (lf 139646433361948) (lf 1482931) (lf 1482931)) (node (lf 12691792317210438467608) (lf 9298194954321929224270) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153060609204256956) (lf 6493893502061884063756) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12416393367) (lf 1008918475643289676) (lf 1153049061244076102) (lf 12416393367)) (node (lf 103366643826858) (lf 9150395804158429397038) (lf 103366643826858) (lf 103366643826858)) (node (lf 1013430876934635680) (lf 1022398488668962828) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326231) (lf 6789122473134578204686) (lf 3326231) (lf 3326231))) (node (node (lf 55528894341157) (lf 1135030260460388448) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 8265069185507607035956) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 1022438071759241238) (lf 1941707) (lf 1941707)) (node (lf 3342663) (lf 114359141908500) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384593) (lf 3506559) (lf 1153049058693939232) (lf 1384593)) (node (lf 6936768500368374268044) (lf 1008908577555300380) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 941365585509941392) (lf 9371873843126332932172) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800663) (lf 107764756799556) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879587985) (lf 963869282075574277) (lf 103366441812024) (lf 11879587985)) (node (lf 11363716797751741415444) (lf 7527109346167288709164) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9150593986187843141784) (lf 1117010363385938006) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114775790) (lf 6493974566855176880140) (lf 17114775790) (lf 17114775790))) (node (node (lf 12550627467) (lf 1035941170838618117) (lf 12550627467) (lf 12550627467)) (node (lf 12685090977) (lf 8486421103894734667822) (lf 12685090977) (lf 12685090977)) (node (lf 1892455) (lf 1022438071088152588) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 1153022669206519822) (lf 3260709) (lf 3260709))) (node (node (lf 88859811084653856798556166) (lf 126451354222597) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143177) (lf 9298167918430513791028) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 1022408385615937568) (lf 7315693613) (lf 7315693613)) (node (lf 3227993) (lf 1153011674626949142) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138823) (lf 3539301) (lf 1153018271965249562) (lf 1138823)) (node (lf 7046832169) (lf 1135043453861691397) (lf 7046832169) (lf 7046832169)) (node (lf 12249124496039062568972) (lf 918836586081779770) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911055) (lf 124805576114212) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 7516422149) (lf 1153042461892509732) (lf 1155085)) (node (lf 97318524477583) (lf 113257214492700) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 9298194953222417596492) (lf 1761367) (lf 1761367)) (node (lf 136905775325369) (lf 124807723860036) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182836931263069331460) (lf 1144013270459334708) (lf 118761215983704) (lf 10182836931263069331460)) (node (lf 135252279705750) (lf 8265105209906579554348) (lf 135252279705750) (lf 135252279705750)) (node (lf 16980386013) (lf 9371981940512506298464) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 990895281510514700) (lf 3211529) (lf 3211529))) (node (node (lf 87971266216078) (lf 1035945568885194759) (lf 87971266216078) (lf 87971266216078)) (node (lf 55530505150531) (lf 9150593962542034059310) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243913) (lf 1044959917650018318) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375413) (lf 1153003977911222292) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1613957) (lf 3441009) (lf 8560081971703559094304) (lf 1613957)) (node (lf 3959775243) (lf 1135001672419213340) (lf 3959775243) (lf 3959775243)) (node (lf 8707854109071898132620) (lf 9298122885732774887482) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 1044959919260631078) (lf 974899) (lf 974899))) (node (node (lf 1171471) (lf 94566926286892) (lf 1153049059096592422) (lf 1171471)) (node (lf 97318524526761) (lf 1144037459110920220) (lf 97318524526761) (lf 97318524526761)) (node (lf 118761685827734) (lf 8486511193479468286030) (lf 118761685827734) (lf 118761685827734)) (node (lf 1007675) (lf 17181573219) (lf 1007675) (lf 1007675))) (node (node (lf 1677910037) (lf 102262098051077) (lf 114362363396164) (lf 1677910037)) (node (lf 12416622761) (lf 1035922479812231212) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457348640) (lf 1144052852273938532) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326223) (lf 140746884366348) (lf 3326223) (lf 3326223))) (node (node (lf 1843361) (lf 1035951066443415557) (lf 1843361) (lf 1843361)) (node (lf 98531217821735768226848774) (lf 8264979113515059462196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117020816129196200) (lf 1022438071625023508) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3350935) (lf 936845489448812564) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335897) (lf 3375485) (lf 891800693458386976) (lf 335897)) (node (lf 11068532857727317475340) (lf 927840484519739420) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1071971074416656582) (lf 1116994970223247418) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7852564533) (lf 140749300523056) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214731791) (lf 1035923578652311557) (lf 990906279042711600) (lf 2214731791)) (node (lf 1532083) (lf 6641611587432091074604) (lf 1532083) (lf 1532083)) (node (lf 15101272279) (lf 1144027563506401358) (lf 15101272279) (lf 15101272279)) (node (lf 2089087) (lf 5903624713299868942348) (lf 2089087) (lf 2089087))) (node (node (lf 14563877013) (lf 1117004865827602437) (lf 120960238469212) (lf 14563877013)) (node (lf 12685107381) (lf 7600896323561772761134) (lf 12685107381) (lf 12685107381)) (node (lf 827491) (lf 1022407284762116108) (lf 827491) (lf 827491)) (node (lf 3277083) (lf 8560027918612425900046) (lf 3277083) (lf 3277083))) (node (node (lf 88255274414894044026257412) (lf 126450683117573) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5973286981) (lf 9298086853637220974644) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 1022405086678351898) (lf 1958059) (lf 1958059)) (node (lf 3457357) (lf 1153030366190682132) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646761) (lf 95666571690012) (lf 8560081973902582349860) (lf 1646761)) (node (lf 8707709974640019669132) (lf 1116994970222805020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151171) (lf 963882477960216652) (lf 5839151171) (lf 5839151171)) (node (lf 16712130775) (lf 15235416252) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 1008905281637974068) (lf 891813887597920312) (lf 1204243)) (node (lf 99517816152213) (lf 9150422824656682041388) (lf 99517816152213) (lf 99517816152213)) (node (lf 14765605018) (lf 9150621006130030886998) (lf 14765605018) (lf 14765605018)) (node (lf 17249067257) (lf 6493992581253686394892) (lf 17249067257) (lf 17249067257))) (node (node (lf 15944730714125) (lf 113257214492679) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248526497) (lf 8265069182209072152622) (lf 17248526497) (lf 17248526497)) (node (lf 108202919607636519910162470) (lf 1022398488803180558) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3211559) (lf 78071634313230) (lf 3211559) (lf 3211559))) (node (node (lf 11342766243) (lf 1117019160351539302) (lf 11342766243) (lf 11342766243)) (node (lf 5302214723) (lf 1116991671688265780) (lf 5302214723) (lf 5302214723)) (node (lf 16980484301) (lf 124807187529760) (lf 16980484301) (lf 16980484301)) (node (lf 3277149) (lf 114361826983958) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 548871) (lf 3342687) (lf 1153030366324899862) (lf 548871)) (node (lf 15503581351) (lf 1144040757645852677) (lf 15503581351) (lf 15503581351)) (node (lf 13758980235) (lf 9371981916323250487348) (lf 13758980235) (lf 13758980235)) (node (lf 7584211047) (lf 124808529707040) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812062219) (lf 113254932381703) (lf 1153022670682914852) (lf 1812062219)) (node (lf 26941189349391) (lf 1008918473160097820) (lf 26941189349391) (lf 26941189349391)) (node (lf 16443449541) (lf 1008918474234003532) (lf 16443449541) (lf 16443449541)) (node (lf 16577781975) (lf 127555966140515) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 1035926879268028468) (lf 140749837156408) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 918828889500385324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332555702301) (lf 1144031961552912470) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249018081) (lf 1153011673955860492) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129505521677) (lf 1135020364855738446) (lf 51129505521677) (lf 51129505521677)) (node (lf 103366442483872) (lf 9371873826633658515502) (lf 103366442483872) (lf 103366442483872)) (node (lf 135805189808295) (lf 1022413881966198798) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375405) (lf 8560181040999756775438) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3211625) (lf 140751448260634) (lf 1597579)) (node (lf 15637749927) (lf 1144052852743716988) (lf 15637749927) (lf 15637749927)) (node (lf 112713566560397) (lf 8265069188806141919290) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712428351662) (lf 114360216150052) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 81000833945388945089052676) (lf 138547391594524) (lf 8560081975002093977638) (lf 81000833945388945089052676)) (node (lf 1071953480082866318) (lf 117654455762972) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 52232775720983) (lf 9298276018015710412876) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956185273) (lf 1022438074980466758) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1252013892092182534) (lf 963872580610506757) (lf 140751985410136) (lf 1252013892092182534)) (node (lf 1405154423310975000) (lf 9298122878036193493036) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 69825498701903) (lf 9372063005305799114848) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178765) (lf 1153029266142167052) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 1117010364258517078) (lf 1318945) (lf 1318945)) (node (lf 11953940561512800755716) (lf 1035923579323858990) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129454227497) (lf 1022407285298987028) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211577) (lf 6789122476433113088020) (lf 3211577) (lf 3211577)))) (node (node (node (lf 581639) (lf 3359091) (lf 1153022670414479392) (lf 581639)) (node (lf 11745452195) (lf 927837185984806940) (lf 11745452195) (lf 11745452195)) (node (lf 52232104501263) (lf 9150593969139103825978) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007219) (lf 1022424879364341808) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723237347941498886) (lf 1135001672419213317) (lf 103365904678960) (lf 81605370723237347941498886)) (node (lf 11879686313) (lf 139646433263644) (lf 11879686313) (lf 11879686313)) (node (lf 53332287348809) (lf 1035941170838798414) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347548) (lf 140752723837016) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825410069) (lf 1135009369605242938) (lf 1153049061109858372) (lf 3825410069)) (node (lf 34638576115755) (lf 9372062976718496792620) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709890961569) (lf 9372063008604333998182) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293461) (lf 936830095883141134) (lf 3293461) (lf 3293461))) (node (node (lf 12013838499) (lf 123154362925152) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 8265060178308352278580) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 1022407285433204758) (lf 892971) (lf 892971)) (node (lf 3260741) (lf 1153022669609173012) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384583) (lf 3506557) (lf 114359947477024) (lf 1384583)) (node (lf 103915728511141) (lf 98963563118620) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071970524325265550) (lf 9372080998813587701818) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980549813) (lf 1022425979412856888) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731956877) (lf 1135002771930857477) (lf 1153042462697816112) (lf 9731956877)) (node (lf 1482805) (lf 9150368781461153497132) (lf 1482805) (lf 1482805)) (node (lf 123709622509721) (lf 8486511197877514797142) (lf 123709622509721) (lf 123709622509721)) (node (lf 14093884496544365527102) (lf 1153002877862707212) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1270030489893355530) (lf 1135019264605519879) (lf 140753059315816) (lf 1270030489893355530)) (node (lf 16980091061) (lf 837765195719196718) (lf 16980091061) (lf 16980091061)) (node (lf 1859779) (lf 124807187365900) (lf 1859779) (lf 1859779)) (node (lf 3522845) (lf 1153012773601722382) (lf 3522845) (lf 3522845))) (node (node (lf 6641602578041397330052) (lf 136348368306276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270279) (lf 9150548929844295155764) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 1022425977399590938) (lf 1941613) (lf 1941613)) (node (lf 3440975) (lf 1153042460818767892) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 1153040261929697302) (lf 286739)) (node (lf 3288670247) (lf 136348502524016) (lf 3288670247) (lf 3288670247)) (node (lf 1663171) (lf 9298276004821570879540) (lf 1663171) (lf 1663171)) (node (lf 8523735143) (lf 1044959918857977888) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624254603) (lf 117653515763719) (lf 103365099634724) (lf 13624254603)) (node (lf 34637770743823) (lf 1117004865827602460) (lf 34637770743823) (lf 34637770743823)) (node (lf 16443482261) (lf 1035940071327170636) (lf 16443482261) (lf 16443482261)) (node (lf 66527500640313) (lf 124807723647038) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 801725406134829203) (lf 1116991672560844852) (lf 17181409342) (lf 801725406134829203)) (node (lf 12416508055) (lf 8265069181109560524844) (lf 12416508055) (lf 12416508055)) (node (lf 1843421) (lf 1035951066443448416) (lf 1843421) (lf 1843421)) (node (lf 3227907) (lf 936845488911941644) (lf 3227907) (lf 3227907))) (node (node (lf 10478164980977407000588) (lf 1144027564110495822) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140749837828256) (lf 963865985285799982) (lf 140749837828256) (lf 140749837828256)) (node (lf 9076870067985174806694) (lf 1022424877082640398) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506477) (lf 1153040261392826382) (lf 3506477) (lf 3506477)))) (node (node (node (lf 106501) (lf 3391851) (lf 6493992592248802672672) (lf 106501)) (node (lf 12416589993) (lf 927836086473162780) (lf 12416589993) (lf 12416589993)) (node (lf 114912724033677) (lf 9298086856935755857978) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792662138928) (lf 1022413883576811558) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 95117487743115) (lf 139646432673799) (lf 1153022670817132582) (lf 95117487743115)) (node (lf 62125695688749) (lf 1135024762163740700) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 963883576666538062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302812360888) (lf 118761215254616) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1253527) (lf 1008908580038639674) (lf 108857959956542) (lf 1253527)) (node (lf 11511308765289616048152) (lf 9150593961442522431532) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1843297) (lf 1135033558256894052) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 972891878117277708) (lf 3293453) (lf 3293453))) (node (node (lf 10625756950164750401552) (lf 1135024762163740679) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1630279) (lf 1116988373153480750) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 103364025933844) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326265) (lf 6493992585651732906004) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1630343) (lf 3375481) (lf 1044938478381236256) (lf 1630343)) (node (lf 12550758539) (lf 1035923578652311580) (lf 12550758539) (lf 12550758539)) (node (lf 12322920488879339913230) (lf 102262098395194) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 135256306630834) (lf 114361021456432) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 13892722831) (lf 927837189676056622) (lf 96763331985456) (lf 13892722831)) (node (lf 3959857203) (lf 1144040757645852700) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882073) (lf 1144027563506303054) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224522429) (lf 140753059471464) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5973155865) (lf 1144016568994218042) (lf 1153040265150922822) (lf 5973155865)) (node (lf 11585104749883086422042) (lf 8264952088618760306734) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 141302345441489) (lf 1144052852273938544) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227927) (lf 1153003977508569102) (lf 3227927) (lf 3227927))) (node (node (lf 8338730055520019054755) (lf 1117015861950873696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 9298077846437966217268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 1022425977131155478) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211591) (lf 103364025892884) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384581) (lf 3408255) (lf 1153040262600785952) (lf 1384581)) (node (lf 130304812916909) (lf 918836583665713180) (lf 130304812916909) (lf 130304812916909)) (node (lf 123709085573265) (lf 927853680941187148) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121147495) (lf 1044959920468590648) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 837768490630152197) (lf 103366441549880) (lf 10805715085)) (node (lf 11363716797751741530148) (lf 9150395803058917769260) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711884953) (lf 9371954913417183887446) (lf 16711884953) (lf 16711884953)) (node (lf 140754603131118) (lf 846761401736445964) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 12550627467) (lf 1008919575154917454) (lf 1153049062452035672) (lf 12550627467)) (node (lf 69823216705583) (lf 7600977388355065577518) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 114358605340684) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277089) (lf 1153018271159943182) (lf 3277089) (lf 3277089))) (node (node (lf 810742502202318980) (lf 139646433263621) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15638012101) (lf 8486511179185817124916) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 1044959918455324698) (lf 7584194605) (lf 7584194605)) (node (lf 3473751) (lf 846764700942467094) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 846764701210902554) (lf 1204357)) (node (lf 3825541157) (lf 139646903238768) (lf 3825541157) (lf 3825541157)) (node (lf 51132458639373) (lf 7896125300132025040954) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735087) (lf 1022418281489170468) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476885643) (lf 123154362794012) (lf 936857585150640164) (lf 11476885643)) (node (lf 91277957880799342247591950) (lf 1008919572671741980) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 134155184308372) (lf 1144026463994675276) (lf 134155184308372) (lf 134155184308372)) (node (lf 113643491687329514818043960) (lf 124808530001988) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 83417800140907063963435012) (lf 1135006071204577332) (lf 108864268386374) (lf 83417800140907063963435012)) (node (lf 16577257623) (lf 9150512896649229615148) (lf 16577257623) (lf 16577257623)) (node (lf 2072797) (lf 1035951067114553440) (lf 2072797) (lf 2072797)) (node (lf 3514795) (lf 1153022669072302092) (lf 3514795) (lf 3514795))) (node (node (lf 10805764239) (lf 117656670470230) (lf 10805764239) (lf 10805764239)) (node (lf 13624729795) (lf 1008901980754280494) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 1022435872199081998) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244337) (lf 5903633724897170210836) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155205) (lf 3285391) (lf 846773497706709024) (lf 1155205)) (node (lf 3959791659) (lf 1035922479140667420) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132676) (lf 8486466146488078221370) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958547) (lf 124808529756198) (lf 958547) (lf 958547))) (node (node (lf 7527046280383705464964) (lf 927836090164428844) (lf 114360350130214) (lf 7527046280383705464964)) (node (lf 11216124826914795126824) (lf 123152819290140) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 135804250415255) (lf 9298122896727891165262) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854496202495295672) (lf 13959454814) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14429642899) (lf 1035930177802911802) (lf 140753058463806) (lf 14429642899)) (node (lf 1515673) (lf 1116987273641754668) (lf 1515673) (lf 1515673)) (node (lf 53332555800609) (lf 139646433362020) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244303) (lf 140751448145932) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164750401552) (lf 1144031961552699399) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98530627489893313900199942) (lf 9372062977818008420398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093896) (lf 1022425976996937748) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506491) (lf 1153012774004375572) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204817) (lf 3473785) (lf 8560172043696106668064) (lf 204817)) (node (lf 26941055082509) (lf 1144009971319816220) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967695) (lf 9150620990736868098106) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121131061) (lf 1044959919931719728) (lf 8121131061) (lf 8121131061))) (node (node (lf 7600842263877932630150) (lf 1008901982968873006) (lf 891809489551409200) (lf 7600842263877932630150)) (node (lf 12550840499) (lf 1135043453861691420) (lf 12550840499) (lf 12550840499)) (node (lf 12691900403601495359512) (lf 9371981930616901648462) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153060609204125884) (lf 639588117061419020) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14563877015) (lf 112159112331340) (lf 990910679236706392) (lf 14563877015)) (node (lf 103366643826842) (lf 9297969756748374245422) (lf 103366643826842) (lf 103366643826842)) (node (lf 1153045214430691488) (lf 1022399588180606988) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3162395) (lf 936836692953006094) (lf 3162395) (lf 3162395))) (node (node (lf 88253503491431971867082756) (lf 1144037459580928096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 8486430114392524308532) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 124804636852246) (lf 1941675) (lf 1941675)) (node (lf 3375437) (lf 936856484565254164) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646737) (lf 3539327) (lf 6789194542823244169252) (lf 1646737)) (node (lf 8707709976289488486564) (lf 102261292744732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322190992) (lf 8265105227498765598796) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798679) (lf 124807724630084) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027071633) (lf 963869285229969460) (lf 140750106329144) (lf 14027071633)) (node (lf 101716973740181) (lf 7896044227642150830124) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832722075) (lf 1135024762163855446) (lf 14832722075) (lf 14832722075)) (node (lf 141304359002361) (lf 846764700271378444) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 18143888236565) (lf 1035941172919189582) (lf 18143888236565) (lf 18143888236565)) (node (lf 17248526521) (lf 9150503890549486485550) (lf 17248526521) (lf 17248526521)) (node (lf 57731273252903) (lf 124803965763596) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309861) (lf 114361826918414) (lf 3309861) (lf 3309861))) (node (node (lf 10847144904496058220550) (lf 126452763590758) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443769540) (lf 9371954894725486215220) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501005) (lf 1022413883174158368) (lf 8389501005) (lf 8389501005)) (node (lf 3277145) (lf 1153018271696814102) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1153022670011826202) (lf 1204359)) (node (lf 7046897705) (lf 1135043454465704056) (lf 7046897705) (lf 7046897705)) (node (lf 12249124504285601153036) (lf 9150503897146556252218) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911023) (lf 1022424878559035428) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143932939) (lf 136347495137285) (lf 140748494979108) (lf 42333143932939)) (node (lf 131403519221903) (lf 1117005965339246620) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232775721043) (lf 9371981929517390020684) (lf 52232775721043) (lf 52232775721043)) (node (lf 141303956283609) (lf 1044959921273897028) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12147925139) (lf 918836583665713157) (lf 120960239239260) (lf 12147925139)) (node (lf 1107986675349635222) (lf 963864884968865836) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 139103322218701) (lf 1117015860944175200) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227913) (lf 103363489021964) (lf 3227913) (lf 3227913))) (node (node (lf 10738679958) (lf 1035945571099918422) (lf 10738679958) (lf 10738679958)) (node (lf 11953832472922519257092) (lf 9298167915131978907694) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454243881) (lf 140752723230734) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424565) (lf 6493947549655459119124) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3457393) (lf 1153018272367902752) (lf 1105927)) (node (lf 11745468587) (lf 1144008871808172060) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 9371909862027747311674) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 140752723427366) (lf 811059) (lf 811059))) (node (node (lf 43433863553039) (lf 94567060504620) (lf 846777896827027504) (lf 43433863553039)) (node (lf 11879702701) (lf 126450683117596) (lf 11879702701) (lf 11879702701)) (node (lf 135254427492502) (lf 1008919573745631310) (lf 135254427492502) (lf 135254427492502)) (node (lf 2072701) (lf 17181728976) (lf 2072701) (lf 2072701))) (node (node (lf 2214797335) (lf 102263507779642) (lf 1044949475913433156) (lf 2214797335)) (node (lf 16711622837) (lf 9150620983040286703660) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401457315872) (lf 1117019159479058534) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178773) (lf 1153049057351761932) (lf 3178773) (lf 3178773))) (node (node (lf 15100813457) (lf 1035951066443415559) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821735768159698950) (lf 837768494254080052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020816129196200) (lf 124804502634516) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3547567) (lf 8117360107336654782484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598057) (lf 3391869) (lf 8560181050895361425440) (lf 598057)) (node (lf 97318390292645) (lf 963869282075574300) (lf 97318390292645) (lf 97318390292645)) (node (lf 936862535504150670) (lf 1135009369001164858) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16980582645) (lf 103366441852984) (lf 16980582645) (lf 16980582645))) (node (node (lf 3288473615) (lf 1035923580733145134) (lf 114361021218864) (lf 3288473615)) (node (lf 1466531) (lf 6862972516317008347180) (lf 1466531) (lf 1466531)) (node (lf 14564384969) (lf 9298276019115222040654) (lf 14564384969) (lf 14564384969)) (node (lf 69826975096895) (lf 6051198665889813790732) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12416458905) (lf 1117004866700378188) (lf 1044956073788506204) (lf 12416458905)) (node (lf 12685107373) (lf 7896044228741662457902) (lf 12685107373) (lf 12685107373)) (node (lf 843875) (lf 1022408384273760268) (lf 843875) (lf 843875)) (node (lf 3375389) (lf 1153011674090078222) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414894044227608580) (lf 126452763508836) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028805) (lf 9371873829932193398836) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 1022407285701640218) (lf 1859787) (lf 1859787)) (node (lf 3490125) (lf 990906277163663380) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7379454317793767374980) (lf 98959536390149) (lf 1153018272636338212) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 1135009369000722460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151123) (lf 9150548943038434689100) (lf 5839151123) (lf 5839151123)) (node (lf 2040055) (lf 118759873077336) (lf 2040055) (lf 2040055))) (node (node (lf 1543675923) (lf 98962757812229) (lf 972891881070067768) (lf 1543675923)) (node (lf 103916265447589) (lf 9297996777246626889772) (lf 103916265447589) (lf 103916265447589)) (node (lf 14765605018) (lf 9298194958719975735382) (lf 14765605018) (lf 14765605018)) (node (lf 17249067233) (lf 846766899294666764) (lf 17249067233) (lf 17249067233))) (node (node (lf 51129237069845) (lf 113258758275150) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416589985) (lf 8486430111093989425198) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563297027211302) (lf 1022399588314824718) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227943) (lf 1044913185855356942) (lf 3227943) (lf 3227943))) (node (node (lf 11745435815) (lf 1117019159478976519) (lf 11745435815) (lf 11745435815)) (node (lf 5302214667) (lf 1144013269855141940) (lf 5302214667) (lf 5302214667)) (node (lf 16980484269) (lf 124805307678752) (lf 16980484269) (lf 16980484269)) (node (lf 3342685) (lf 990895282181603350) (lf 3342685) (lf 3342685)))))))
set_option maxRecDepth 524288 in
private def p34297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47fe07f81288e5347fc39452c987ae4822963c04b009a0c8a962c65d109721544258640a58721343fa52c18ed21cce42c8732a57f21343b652bd86721ac23f7c677095e1fbc2bc52bb90b61ca295cc16101ea01fa95bc04b009a0c7a95ac3390d5d4ace07b807ea563010c3a68128937726e44dd807ea55f136c390c0610e421fda4f9c9f113e601fa956c0ed00fd4aae0b1807ea553138425f52a78d02186c37752178a2e485a3f6c8550fd94a962ea9174a54745042b590988fd720443f552a181f201fa94fc7bf0f714a7615f82a2904b2104412486b90d61ec4371c6bb0dc618f41a4529b93f2217294cc62b252f0ab415152958ba245da949c86110151f8e43687e2a443157c91052918ce6183c370528f8bbe13fa946c3b50af1471e28385fb238d4a2e1f7807ea5131da43abc8590ead4a1e3b792858e420182941c76d0f5321343d447ad900a1eb2940c4dd097d49fe34286eca4fb182437048339066173a93dc6650dad49e617182e524a7494c28052778bc613e293ac50f09f149ce20284f88e271c4c42f47198e322174360527184920d62937c0d508c5498e93187eca4db191c24b46e78d761b9a935c3c922f549a630a86e6a39310148ba480fa3921f8a38bc717101d487e16e921f22ed481e0309207065d49763328496a49f17e492e86e0a427493c90952678d16130a932c68b02720c8a931c85510e1498620684090055497e35d86730c1e1b8a2bfc55f0afd497691286c4a4b715942b48208905b1c6441685cea4b31b1c92bc5cf10ba21b441652558cca1b52929c411081e00aa928c2432335101e20384030055493e2f19226a49b05cc1ab524b8a1e13ea924c5930af5491e9118870a48b159c2b4802aa4870b741ad5241880a140291fc405244d48f633a85290dc11f7642087dca477147c2fe86d8a47317bc8e3c3fb238d48de315923590be218441d5233a2fe20e2918c609245f1aec371521184924842916c249054d48ae2059226a4531a2c09c831ca44f05cc2805225a41e21aa911c85510450a5611a82af052920be41785cea4430ed42bf47ef904a21043f7521f8bba0d5290ec5c70b9a18b4143844ca4371a2c09c84c28dc31aec37052198a3a485e33286d2a42b21ac43687d6a4270b74908c17306b5483e436885c8f2721043c9520d8cfe482e19c86b2a4130cb403092078f561c8641b8720a40b0e541e65203807608840e181ea816700dc13680b2a4031d048ffc85b0ed547f607081aca3f7042432751f985ae0d528fbc2d5063947d601c82d505c2048a8bdc68922f5411632584baa07b411481a821f2079411610d821d208947ce01c815b00fd16162b285850bc947c60e181e8a0bf19a418450578446088413b5055a0aa41a2829d05320be0f5c82b505387b60f7c829505587be41528f7c61d080217928f6c04d044a01fa8f5c107024547a610d8326a3cf041c0ad8122a3cb08fc30084050bc9478e02783e900fd478601b91dca3bf09cc8eb51dd820e0c0c09151dba3ae02d43008276a3b30fcc35385bea3af00dc059477390b61dca000c00d0006000403083b70e361f3642c87cca3ab19e431186ee86870d041a1807ea3a70fcc03f51c582e646ea8e1c50f234546e63ef85cf0e2e20d28dac62508cd46860b68171005534ae8c28501174f103c1e649f990da1ec22e4cac91a8627e44fb91a102da05c48e191c509f217242928cfb0d1604e425f84c3078600ac16f8569167b120c327471585be0cd40fe831a8b932b248d0817318aa470c8e284f90a06059435d89f913ee145c8da85151a82326469585f7237221744328ba70e321c5406a862510d61f7423191cf08ce474437083e500fe172420f82c501460a9c11f8b3ca3a307fc16182a8a39f06e409781a2a38b2b248d091c319a2185429391c509f21aec28185191a8234ac42e885f0e321c4c435880b0dc214e43358675098a46c467d51c599a214bc2388c991592141c293915d0a2e47128e6d1a70a7147264368808a38b149c30a8ac90d76350469591b510be1b84389886ea38714bc202840b09ee32646688507237b149c23bd15d08e311c403b8476a3431aec8d091c30e321f8c43591bd0a020fe42058cd10c2a1b842268675017a33ec09c81a4a343141c8d084051931470e35d885d1a5635048e291c3167a1f5c8e486bb10ba34ac6a0851709fd472e1fd841ea3930fe42028c990bf6471e051841ea38b1aec42e8d2b0cca35028e1c5ff231f0da48c74d2b8a121b142f88d2aa3830d848c451bf878600aa8dec527230a33428ddc24306be0d628cac5fb232946e635d836f0c2e08e43739197069946462ae865d0bea46428dbc3690da946d6335866d0cea34fc67d91b389c246c609c84bea35f1d3c4268736a35b1a2c32751ab867e0c228d4c2dd0c9d469e8bf8808a34b1c0c36b51a3881613e28d0c50309fd467e20284fea33b196c2fc86c0a3370b741aa51998d761b9437386330b861b028c6c34b0c7246328cbc86f0f6721843d95195814609728c9c2cf069146460ea8572a31f145c36d518d869a171c360518b87de16fa8c4c173230f0b741ab5185881614028c1c5cf10de20be430882ea303194c2fb86c0a2ff21b4435517d8cca1b6a8bdc5650c3e081c2c75179872e0f4a8bbc6850de945d628b84f88b73148c1fd83b5089116de2db807d0b71) (ReplayFast.packedGroup 6 0x8dc1a753658be21964363536383c609da967c405259d4d8623485110ab147e61ae91f8a6bf45d42ea9216a6bb4894370535b90162024389917f0d8e170c3705359a5c215b29abc591075e16229aac4c50d214d4e91286c0a6a3187c2c4534f838e079a9a6c39507954b66282931725b2219a995c51f26554d2e30d868107ce0fd42c453498c361a042c78589044e17029a3c39f0f9601829a2c7e90b714d0e42393418d224cfe3e8884ea67b198427686b0a6771c4c428528d87f64a3299cc2330b754cde32a85950d250d662ee83588f371e6c38e533582b6048a999d1fb02454cc638e879b05714cbe3868734a65b1d2c388532b8bfa1b4a993c67710e64c9c4385329858a0b0c03f5327904a1fb441884af0b22131435a5325880a145427c53238c461bca98bc50525d717dc36352db8bfa148436952d98e2e14e2967c51109f14a3635c823924b1493e10d9208a43b08a40f751ff846216ea8eec2c9058e01fa8edc71d0f360aea8c6c0e900fd4426264869086a308e41a84d2b846216fa22fc5db08bd21b61ca83ce8e171c2c3884861805e4b3a42dc6b925b1216630c921c90ab1ae492747ef8abe1fba429c03723b5213635c918c908f19dc9464841809e34aa2dcc6110b7120fe2af9316906f1a2c8d848358d7a4422419c04323fd20c62af92da903f0b7497542958c1a0a5240ac15b23b915f62af857c869b1af41a6456d8aba15b208bc031022d15e62af857883bb00cc0ee41d9806607620edc03303b5075e01981d6874b00d41d243a1806a0e821cfc035073d0e8e01a83a2815300bc05440ab805e02aa052c02f0149029e01780a6815b00bc0564129808604a2096c043025904ae021812a824f010c093411b8062046a061c0410185031e02080c6818b010406240cb8082032a064c041019107d602281f483ef01140fb41f3808a07ca0fdc04503f50476018811c874f00d41d341df8066077a0fcc04503f1046601881188773011c1dc43bb808e0eea1dbc047076d0efe02383be877b011c1de46e58d761b922bdc55f0af51e2643087888fb321843ec481190c22052320c86d0c811f46436881e802720dc00947c7906e1f1a3c0c8370f011dd641b87748e5b20dc3964799906e1e6239cc8370e711f1641b87d08e1f213438747bf909a1f123bfc84d0efd1d3e426874e8e8721343a147a38f7e1e8a3c8c7bf0f211d9e3df87668fbf20443ef476590221d92415c841106520a6420883e902f2154429479f90aa1e7a403c855102d1ef63de88068fff1ef43ff47cb8f7a1f2a402c7bd10551fee3de87fa8fab1ef43ea4801900a20a23cdc8050f351e0e40287828eef20143bb470d90b61c323e1c85b0f851d6642d87588e17216438547bb90b220023bdc8590f751c9642c877a8c83211c32045cf906a173a391c8310b9d018639280608e3b1c8c030471b8e3a0182388c71b00c1004e38880128e1f1c3c009470d8e1a004a924c6070abe4922934c6bb24d10d2635e834886a31af41a8434b8d7a0d2a1a7c6bd069d1b1e35c86c68d8b1ae436251818d724602374c6bb0dd115be2ae856e8ae315742b845738aba15ca5d3c04f174d4c1e2b39306816703c40595205809e481291ec615247947c611091f0a3cf00e48f351eb807247aa8f0c15b23c1476611991d88413013410443cf809e0f3a1e9c04f07a50f3602783cc8797013c1e543d1809e0f428bcc04f22f107a601d81e8817300dc05c40b5806e02d20e7c569039d0e662b38398824700e409140d78092035a2c7c5650b1d02de01b80b6817700dc05d458d8aca16322c5c5650b1516262b2858883cf00ec0f341ef807607ba0f5c03b03d507b601d81ec875b00f41d6519d8d724672981c03b2605496e026925aa3ab1bf48ea470b8e16004a990c0950bc94c7e87690e50d1e431298ec3cf0ace193a98dc64f021e4c662f085df0136491298bc60f0af54c5632286490d594c4e2fa81d504b14c4602784bca61f0fec226530d8ce619d467f50b59f020a2c85a530ba616149c2928cb6a617330c2948ceca61340740bc8f10a03f3f1c0bb901ea5bb19f433084e10d611ade33092dc8d6b1ad432186b6a60f0f9c1f68398a60b1984327530380ce00840f552f38cc213b435647b98f721efc97947198d721c62980c039007a140c24d52ff84724bda97ec67f25d54bde1b792f6a527150442fd29310bd4bee0c98500a5f306f41c752f78c2e21ae35c886aa5eb051c904510d807200f4886520f8cb217c4360c6b90d811e36420878ca32742447e982e921ed443627584948d871ae436151098472464a80bcfad1df605f480c486b8d82483c4354eef9dde44323f4c8410fd13bbe2b591088f631ec477b817d202d1ec60bb81831ddd1c6638c87b0a5e721dc92f481985de1e8640c88410f414bc60c188a6a5df205c42a878aa5bf198c01c803b05aa4b7a976c20d1c794b3e03092cf01594bae19c831aa5d30ce41c752e78bba09e2972c66110470ce433f86ae8fcf208c42a87e6a5c7138425d52e19082206296fc33906154b762758498a5b7183c2bc471f909a1c7c03052d98cb217c42ae830b03a215bc36092d7902e215443152d582aa01fa969c4b503454b463f8874b90b21d2a424c8611092190295fc1af257e1d3a3a0c85b0e814b3e95d871c8feb1fd442692cd8eda06da965c14b2411)) (q (ReplayFast.packedGroup 6 0x3dd40228f67263a0f9c1f4933d1f1e480c7ca8f8529aa3d7aa6ec3e90b79244633094d50d1e3e14488849129b70ba47a554d9820a048aa6bc35d230d532e33480451ece367ca6554d58d1e15ac4f454d38f8e1fdaa68c2e90ad6240aa67c40b08c512e625c864ea99b1db40da54cb862e5032a64c1c303cd4b6e33292da86ab0b8c1268354a98f056409154c58c0209f2a61c15d23d5523e32a948e90fb012c02481a490f721f443d927982e6489e93c9226a9831984a554511880a144427e53b58aca1a1c9da54bf8e721d72a5ec67f063952ee9a986e0908f157c42354b98d8e52de99d8690a89b1a04a2653438c16157c2cd9342a96b18848bb54b38fa22172a58c865295f20a431454ad8c421bd2966c71f259952ae33f91a8a9530fec22454a78b2218a2913d22702e6178c1ad54a58b461a428f7c56523dd524e3309492a9470d941835359a6b215ba368c6d114a94dfe16a933f8d160c72995c51722f92916290917c94871a4499f85788da3199438286d09457205c41e46d194a21b4428e86d68da34cac52285ed26fe294c8d292190baa17fc3688a2b149a168c1b08a43046e0d9c52082cf03aa15bc40989f9069e52860b284fea93f1f7c40d5477845a07ba9bfc7010a3a13ac90c85d30bce17fc5158a4d26fe29040ea8493149a46941cd8573092e207408887a305e60b34a3b549d87de0eb2a4dc3b5247a14a443987e9089152161cd84188ddf188437753878d0a50628d2d387290a2954526865d1482194428b83672349526630494978bda18a2a4ac23706914e962fe93a4a70f4e1c52954938e064b6aa42c65914994e1e32a8a4ca70b1a1418d53278c1219b42d19473245d2dde13b827d059202d25bac40f07592dbe90794850bd61b1436085030a1618dc329865b16a249cc5b98b77238613ac383833f16de4e149c38b7116ea48f41da8529264d521ea438872a92317ac3624811902220ea9f5d3eb10e1523e2d1856ca6b320444284857a6b2215a422c791108952369078a4ca917142436254898b2615b2a43c8290c5552162f586c5241e142452654838736140c24954818cfe0ccc8fb547fa2fe1b82a3ec65b0d8151ee28286c4a8f348cc37054778cfe193aa3ac2cd27a551ce9198628a8e3172468b546f88e211ec0768466a8db0a440f9546b85d2075aa34c68905be081418d5467876e1cf63ea873ca8cb187c151546381fe046a220c5d10bb610ea21cc4410baa10e2a30c11728bf0c9c3d68746a8730f5c1c9811928720e7aa2ec57703e9516e00180a6885b10b41d6545981c200bc02180ff0e361d04a2a5457830602b2a2ac1830231514e080817702311fd63fa84d4a8a31aac1fa85bca89f1f543aa44658222126222fc45f08c9513630d86f48e630e7c3e58730a89716fca24c07909e9511e07c847aa88b01cc27a5443886211eaa20c127001e07caa1fc6850de150f61f483d0a877190c24b539b8c024e6a807c4ad201d50e63e58748a86f058427a543580fa01d423c51058a6a441291bc5eb246d50ce1ed871ea8630b549f746db8d12187c103858a8643199c36d43198642192c18c542f829203fca16c4a9025150ae0e0805700b21e0c3d6877703ee0cac2ca81daa853121c327542788aa035aa12c04b0092068aa11c48509f150869a684dd08e5507e07f8118a83b03fca0dc119279a20caa0cc2d50c9d505e3279415838e07aaa09c2fd0245504611685c0a81f0c4c186864ea81b0c54327540b8d1612faa04c3950759200e39c8802a80f022c05a54058e4a1dc2a01c083018a029c39ad2bb0e69500608b93cd02514ffe170802aa7fb020c06353fb8206059c094874f0eb51b8e8bf89f90dc50c7e3268649063d4fe635e93f910561ed443986e2a7f318ec31f93f7a45e4fd68cb8348a37f12fc25d8137237d4fce11481eaa46f48dc36353cba4c24f2a9f8c22b03d14fbe33f831aa7db1d3c094528b807a4a2a9f5c8170d254fa631e8348a7cf040c09353e5810e03127d8c031006a00cc7d853e38d12163a9f0c1c103ed38e67528e390aee3b129efc67324be491c418486d87c621b29eec81710e14f6e13481e8a7b3469c29e53d78bf21b129ead2250d894f4e33f9304a7a34894361518da31a0a9a9e7c0ef01754f363a0874ca79718742f253c981ce02ea9e3c6170dd10bc63cf82f0a78b086494253c38ca61b0a9e0c72d0e894ef694293bca77f185c5cd53bd8fee135a9ddc67f27014ee61038322a76f17dc36242f583a20bd29bfc67f26fd4ed6334864ea36f17fc8db53b38c3a1a1c1e48588a763075432e856ea75f0cc49d6c2d520bd4e5e33f9396a6d30d7c9b453ab8cce1b529d4c3390cbe1ac29d3c66f10954e9633383670da94e8e16f8208a743171c1a7539f85aa0ccc183539d847e0a9a9cdc23f0bc94e661c1831ca3f317dc8fc53978cc24af29cac5f10bf22cd21a9c3530c9d4e162729384a7271a1c32753918cb64e229c7c6fd0cf319e4378538d811200aa9c5c6230de94e262fc86c6a70f19ec9c053858cfa4e029c1c65b0d8d4e06331937f867e1ac28fcc5f9160d092612491f8a6fb196c36146418c822172943d28703594dee3299316a357198c8d553798bc609ea9bbc07707594dd61d68494a6e70ea4249537180e611ea9b7c2d706110d661ac86f4a6db08dc9b5c2cf069d4da61218354a6cf) (ReplayFast.packedGroup 6 0x192425d962f87ca0f32a22c495092619a48f542a980ee5112150c2a90bba0a82b16c55f0c0e20b2488c23f057e244413d561b8cfe586ab15c8770dcd584eb098436ac5321949708572ac4f0b74b0d54898bd25222b12d27d234e14fab11c33123ed5886323831cac3f03bcb0ec08b23ad586e19c831cac3317aca3e56178ca652eab0ad30b1a51584e30091d7087158461c186b28eaf059c3ab873eaa9b03fcaa6560f8ce213243299342a76b04f4a0f47f7a76a048a26cd2850fee1362b06c6430931582e21780b6ac13094c0f656078656560c0935505aa0a16c2b02c2e1021d580e1e595a7079d5806041960083f30a440fc4109821248a2b00c0db014d57fe1ef9284abfb07040f955fb87ce01faafcd51f28e11a7634e86a323f557de02392ccabeb0f9422a83caabe710bc05a554f81e6553a0fcc57703f109fe174958684eb09d42eb827eabe3011c93d55ef825257b6a2783baa85f1a242de47c7872650bc3e383a2abd70584acd55e9a9a61352af3c17d2bb557961f483ceabc710d405a55e181de02d2aefc0ef23ad57762178472abb70214053557f828a55faaecc6832959575e09f92bf02515756119807eaba7050410f8127065a560e3d68752aa9b04f4ac1954caba3020cae7c0db018957360d692830659572e0b191ecab930f9c1e555c78ed606daabfc0ff2afd571604480e70169570e9929406ab8308b48f155bf8916503aadec3f10aa213d2addc047286556e600b801f00fd56de00a801d00fd1cc60088009082e1cc405355b5882e029aad9c043250d56c61f880f708e556be00480a6ab5b048c33091faab57011c1c99346ab530fcc2a4847aab4f18742c555a586024cd2a29c14528a5568e18091e6811b023404785e4800b00c40db876b0eda1d0438f80050231568614880c2a9930884a64559f8eda06b2ab2c28b018549ee018956487730e4c2bb83b88a3b147493d559d81ce475aacdc03701de01faaccc45108ae1792acbc3f10a9e11ea22dc3d707260edc1cf87c30f9d116632986c0853f116422d85e485370a6c14f85e4ab2b095c054559384220c9aac8c3ef0b81563e38e958d8f5a0c9aac5c78303ed562609f8103257e049aac3c217064d561627086610931506e09e80ff02fe506aac1d3cd0231533607294ccab03024c14d80d6aaff0614abec1af240204628e9c0f923a555ee14e8209004a035aabcc03507ba4a12abbc0870185515e0709456aaeb3b1429a8eccaae7024492254e7a9ce2acaa65d545299555be2f0956eaaab5554730557181ba3652ab7c27d27e609eaab6c33329c155ae322839b093155a614482b4aacf04f4aa6c0ff024d2ff6324864d032e0c8a5fdc59319352fe62b28bf917fa166c5fd52edaa9a3aea709ce1325da38aa0ebc00f03ad559694287450231558ea6c8dc0a31f17fc322918eaac300ec01b827caaa74a143479552aabf0384aaec08501494fce2b493f2aab7037c6ca55598a420eb2aabc64d0c920c6aa94d529180555566d882e91c35554e3d5832aaaa31524a21554f886202d2709c2190426384aaa6c3df1d2d5526aa4871aaa9703846b85523aa462ae2aa4c7410239551e6b381831b61551600e80630169550e18194e0aa830cc4a704e3d8112035a717ce2f1cae083c71e4e2f843a084c717553f9c0e54f675885351d7154ee3a88128aa7338040bb8de4aa6f381c0bb8de8aa6b20ac3da834eaa6753dc7675531830a3752993c5e9264d53de2b294f6aa5f064c18e552d8eca1edaa87c12925a34b4426a54f7a9ee543ca95c59b0b462afaa94c5931811549e06d9284a9b30544a6c55258e66030a394c729035d53862b494e0aa47159455a859515655486a8f8d0f0b46345aa8fc5950b3634423cec9f90f39377e6f08ddf05d2368aa8ec4550799546e2b58e00aa3304fc09447c78f8e1d42a8bc0470086373aa8ac0b52a27008c09155118c9212fa738cecf1d8e1a3c738550f8aca543656485951581542e0678462aa1315a4a83c22d03d55416400871caa074aec0525501885653fe1f583aca9fb089c18d52b78c92193495b54d180725342a7dc6490c9a0c72a7cce2b1b820ba473754f78aca53d65618ad10b262b2aa79c56514ce29942c98a62a9e30fac079842f08f50d2e3d9834aa9df159403480670b751ee61b787b9106953b67648e0f02f60614a6a8def1b8201948f554eba9d635d40c18dbca9d706140c38d54a9d3385c2b58e64a9cf2ad42c98ab6a9ab3b240bd94d4a88703cca2154cd8e3e53323cdc79b056953960b1807f045e08ac13c54e382e205b492254e1845607aaa6fc14504265162a6ecdf91be60ba46d24ec39d523b0c2548dd6a9b7088c10454d59bde3b240c281871b8235e4a68c1072997022c92254298aca01ec03c85baa743219442e882913f24e84314540d8c1219b491745878086161c7a747218e4213527c7c71d0f5a47a2488c5d10bae0a9a481c7c50fed161e0228f671b3e011c7c489030b0e50340238f89008a3d9c48185831f2a161ca658d9f0c8e0c3c9018f751ebe24447c7942909163e14a688f4a9207532c0228f67008e3e240258d9f062e0c541878f75120612d425c92dd1f1e480ca6e8f5f12223e52481cf75008a3d9c0238f8910da3e14a6a866124063d7ca6e8f95122215ac7c789030916536aa6ec22729b953560238f8910da))) (q (q (ReplayFast.packedGroup 6 0xbcaa96d52d031d5d1e167866d27ef0dbc30b823927ed5d1606a86252e8749bc2f182a6ae8347c418c573f859e2fdab9ec2d506620c6ab9dd1770bb613e2b9cc24b05555cde30c83fb105911160d3838e87fb03540d142d38bba09ea168c60f0abe0dbc412834705a60b4441583ff07fa1114386972b103e1df410981f2ae6b080c18d5733a7fe5cc62078500ae5f0afc13c5675ace259d427c572d8f660d3ab95c60f0afd4bde11b85f925ed59ae16796592cd651f2b94c70907115c9e167972584720d3ab91c5a31a1d3e3e10d8f8eacdb157c1fd966c8c830b3c320947cae4308fc15f9464ae3f17a4415557b844655eab8ec55f2cd95c6e11182caae3320fc36357178c8a5c568f88306a7ff0b7c9ff5713a24e44b434790f6aac3178c20784112ac200aab88c0b92cfa023c27f570f8d06193ab86d2432e17177c27c42f985f2193ab84d17f0f0d490e34586672831460e3079182849f02e4b3e824f24855c1e06a82a0ae0b10140b9851909fd5c0e30b922eae03068c0cf96eb8122035ab2dd65b106905d60ba96eaadff1a0c37856fd8b362e627f3d0711fce060c79d4c858bee3212928c1f12da10d8e1b192508b13186c2c456fba3721062b7cd4b517015bdea5a8bd8a5631c3409e92b0adeb1a0c9c556f390522032b78c13903455bbe202843caddb1a2418d53a78abe4e9a963c6c30f471e8c434416f8c920b74921816f258e5bae0b59244add3177c32744d987c21362b73c1730a215a9eb53834e85b70b6416d56e58c3a1622b71d6370c9d198e33f866306661aca397c7ad0e5d5b86323864b0d655b7e1fd882aadbb17dc30c928cadb7164436d56d9809a013c2c756d78bc609e23c0c1f30f021d42b4ec6072d395b5603e8208ad2b05ccb4a56d383860822b68c6070b3619bc2bd56cf8d0612eab66c0c52d974b040d756c98b3619bc349569585ba5a52b5ac55f2d6959de16f967689fb102c27e56c7881649ba9cfc663273d5b163378578ad87157c308882aad8305941a756bf8c1618a2b5ec62508161792b5dc20706352116422862cad7317a4b5bc5a30c5120464088628ad6b19dc42556b383e20c9418d4723900e1c8ab37c2d9048259bab58c03b006e09d2b57d44d0b6d5ab63119176ad5717b42f48c94ad5311a4200843cad4f18fc41556a5814617ec12d504b87f6108205bc0f1016d3c767e68f1d0306412ab51c5fb10555a860c4904aad3f182c316569d8b3618aab4dcd4b2d3334d42ca8d40ad2f168c6a2569586b617748bb503b905218b280dc08d01693efe2f485a3291e20443154fa581e202ea7cfcfbf1f3e06147d250158c1a18aa7d2cf9f02fe40527cfcf9f02f63e927dfd03b1f7e05dc80d5693809e0f1c01556918bb61402b47c5931a915a363e88838a8cb081ca3253b98d124ee2b45c5db054d5a262cd8d30ad0f09ecae282a0ad0b09ecae2939cad0705cc27d568194561a42b3fc0d5034149be312926eacfb022c05c536384824d8ab3dc2070d121b6c18d8591064a1a4ab3cc0cf08bd59de1238203039d494e2f886590add0b6e16d9252aceb10440155673840a073ab38c40f09f159be0f181ceacdb08e430995358d7a54d2a43c6090bd250342d19486a533187c36d82070b224a62b35d353275721742e593aaacd345ec36d966787d20f2ab32c0a31dfd598e11a82af233a598698996518f2221a29a9d353245d592ea3e929b106952561679494800b051400255b3827e56ca9e5c5652795460e35d9182abd30f74af4557d828a55f2ad5c3d72b55581e0a09606a8c3051ca3053438cee4d0a98ec04f2639534e1ec94d2ac8b0f84b25564181b65902aebc1032bad561e09f958683f3084c0fc47c787b21f1ab0bc66d2c2d55fe299957ea8b304fca2c549b8c2a526aa28c23328a1512e1fa944aa8430faca1055bd828e5912959c04b2565528e19894a2ab2b038caca43b987be0ee2a16c1432859532e01b94caaaf703acabd5455828a5152a01c0db28055176109945ca8d7085ca3553a98e064ea299bc66f266d56c61f49650885b0fcc216445387d2114aac8c1612b7955be1169590aabf1544ad8548f8bd2523aa92c5d32add50c60bc955ea7fb0ccca1848478c22211a9edc0db27f94e5611493daa3f317ac8fc483f8bd64e52419c673107d20c609e8832903f19cc41848158cfe207a3cac03910290ae606f82b92a4a1e52acec0892b39161e02085869c7b039c71e4a458bfa29129a6c3e3269948161f19204a3e300ec8f8565f8c4a035415551838abe460c92f563785b658da7e1c1831f8559760f8831aacb74a7c43486c2a75727e41a4436b86d64eaab2cc5c30b8e4fda955c22f2555534e0a1839309520e8ca6984d6acaf03cc05d44918922193a481c90309a9595602181430e3d594e109856b2b0307040ec532181d6035cac09320aca3160c1e6564f82020524b26c17f0231592e10f839f829e1c7a003c0350f7e1c7c003839eac9303c4b0e56478bba178c233564585d20472b21c0f30862501ab20c41728051ff639687fcac7f17442ee8276ac7b1e643b7563b8cfa130ab05c0ed01ad474e079960a813308c48e940978132025c2f2563981ee11ea229c58108a60f32af9c0f32be558de16c802aac6b03b423952b382a64acaaf4d5e9073d10661fd8418ac6748d431654a385aa528ab18c5670aca) (ReplayFast.packedGroup 6 0xfa41e6575b8d7a5d6a273d0d50ad641fa098c64309ce04c425f577d8a462a8a99dd33b08b10f2630e83c92efa066423357f3906e486c1f38840afe3165440f4a438b2a290abf7c25d01c60962ac6d58d0ea55fb6bf6854f0aa241cabf6d1650aa6419abf5c64309755fa69418326afcf180421b53dd8cda5d549ee94a4afbf1b6c5c957dd8cea2ab2be9c3f90a014fa637386e50b964fa2777ceef21115dc63ba87aaa49b0d7492657438c121b9ab6ec50b2db91bc637f86f0ad770a249245691ad2245dab59c863102e2194412866f0ca2191c321857b2d661a4ab2ec6ff254d50461f49410abab191c32196baaa0b011c02296aaa9670f0c2615473904a15e29f5c66f0bd6166ca5c535d8bd65b44a5986c6a54b0cc491452198cda4facbaa4d398c1618345c34c5bacba5b4262cc59b0b2634e262bc4eb0cc21ac262ad1cd2ea9313637f943e988719d43704c3788ba30a61f383ce983751cc93e46f987e657520fec6f903fa310c49ac705126929e620591b4926b4a9490c41fd83fa30a437c8477881645d20fec6f90a2e24d40fe8c370a46110c209852f14f2141c23b49398a4a24de33a927c926b24d48bf8c1b0df207f461b92db29261bec62b8c5b18aa19b4292927c926b306c37c81fd186e213c96d94930df6315c62d8c550cda1324a528c4c8df3316449b8c590df2310c9ae8c5b03fa30dc33a8525127224d4ba184c9098e132c62a927d10e621bc43a88290e261c5c9b2853d0c1217ac3168629043a0394a82574398b21be4621935d18b607f461b86750a4a14e49ad865918994d7662c938f18ae194c37c8c4303fa30dc2648937296a30a462a8b658a462cf62f5853910be1b1a49bc6f9126e310a37ccb3d0df21bfc62d4b3d8df250fc62d4afb825e0cdc18e46f98df24b3c60d46f9989a07f461b91c3185229e491e850b2ee1089633686e083fb07f4bf18c4283fb5f7c62d81fd0a4e2d9437c8c570cda1b8443987dd044a31648e48c1b14f2471c57d893b8bfe0da499546f9844a316427086f8926f142453c4225844a4c9460d4225844a5f7c62d422583fa2d94293822518ae19b49ae937a844b19f40fe852707f62d9427084bb2fba0ebcbe941fd985204e449b893b03fa486c93283c305c20b7cba141fd82721a2c49b893b167a08940fe922905c2130c1e197438056034c8d081a4967b24ec49b80f524b6082416f868b106e2cf48d140f582721a2c06a81a301ea5d0c0ff84bf2fcb058403f83e707e2117aba1d21b24ca597c1e1824b27fd03d606a862501ee03d4ba157df8d061bc437f97deafc7137441b57df98aa5d44bef57e187be038c0a6821d250d5f7e62193251836316434185ed0de22d94bee883b0c521bf462b85a318995f76282871326ca31325b2cc550c12183462d96f516c951063a7877f28815f6e04180c2afb309b4b2453378cbe1b4a7d2c3ed007a012407592aa90af4cdc2ca88569f3f05648f540b9817202ecb3e8fa5279e008c03981231f3d5db626492d8a5af4e440ea976d10c5494e92992d726c95f5e1cd811109355f5641487b4ae5703fc93d57178c9a5c5ab50c1832d411ba633a86e8ad5719ccb95416f8bc205bab39c5eb2d554ec616f9672a75317d49d846f98cfe4ea2376c6f90dd95f4e3f28448903317d49d881d510315f462ff917caf9f5c0407581a28ddb144c34086d309f2190c2ed86ec8d03175427c447387e211ca2c4c6810b115f360c19402af9708a41c857c98a325f1e2fe83208ccf199c1b386d6974f13e48d18ba6af8b01cc23957c3acfa02e4be0c4110a0146d606a91b486430d9c19056fb87f65beabdfc8292d7d5ef62f48a2b8b46529451596beaf77181c31457b98b462b1abdbc08727f55ed619e91f2a80303fca0057b384720d22bd8c5ed2d3d5ae630596b8aefb1a1cbbe57afa2ea17548be57ada5ae1b1abd5c0cf01f55ea62f6862caf4f182431457a58bda2c2abd1c6152d4547962b2861f23c9543e0a1950e824319a4249849707560482bd0c1c32a0d5b7e2fb96deaf3f07c4150579d875a126abcdc16524811476382851caf331af411b85ef10555e5ea4794a50736131424954a58caa5292bcac0e5250d5e4e1f6849a8243048403f5791847e5a12bc7c6550be615ba1b5c5ff06d55e3654e978b81aa0afc312939caf13132429c577f8a0e5dfc8e55787897e5e163439204af07166c42357818a2e13eabbfc1790a790d2e0b2834a856f083c15b577d8792130abbdc5270a711ba630a85290dd109ae343861f0b15097e12f826b0bc95a2e2f1968aaef3034415342d98d0e4e4c16c84baaebf01ccbaf57778b36207abbac235055e5a92bb9d65926a54e4e2b29392aee348949b2576f86924a6c36346d98bfe1b62bb6c79f05dd5dae2f586c6aed308bc8f9576780e60b2abb2c3c307312cb62fc8b2caec7182430a8cbe85e3012c024819a85b70bc443142d985b20b6c1e391a0aec316542fa9748aebf04c40dc9700a6af0da41c641b387f618a49ab8448836306c402b81b2aebb489491e575b84725cdabacc6bd046e5a8e1fd96a2aeaf166c2bc57558cda49f2b53c2370bde5a9aba9d19728194c4e2b285b71d9d4bbe9779312aea31a2c37d86f0adcb1a24b72574f81165782ba6c2cf05e55d2e1568325071d5d260ea93b10f431e84179479d859e08dc0ea834f0f3a)) (q (ReplayFast.packedGroup 6 0x20dc1d784c51486313a507c4e1106d1bceb4a86f10dfe1a0c3798c392d2a148c6268c448de71bcc2ed86210a0205cc6154a0d894a12a4808458f8306020cb66451d809e57ea191c32318ba283c5069278864714741918ad1165e32842838517165e163c6a683230a5e468c8de8cd8965f472428ec58f1a9a0c8c6a5852f0e124c945688509165e21748bf851d19b211c429391648a3b14742c78d4d141e28342059185079234fc92f836f01ea2eba28ec58f1a9a0c8c6818525068a14bc9928ca11682352c38485f70a0a2b44a45851d225621741b7917f175e4a4469f86892e42081cb9e836c9683163c6a6978122ea05942ea840b265633645a0919724793026384916c8b1f163c0b296908b1f0c8ca5a8cd91812340c291944d1a7e163c6928ad098135ab45d7823922ee176c27c8503270e3024167834f253e21a49be97511a95349e92084709a4b0c8c2979325194211c4283915d0a2e2cbc6a5458f864621943f485b90b1d2d061b4836716824db460446e590e21e7c439878d25c217d411b82cf0cba07549d4825905de5fbc179857307be087497a451d9a9a1b949128b2e85330d9c28e42938532172c1494323864609aa675c23706de330630b82d08dcf0d8428e43238a1e0c8a2c5c12503e20c62191d3252fc6468c6818ca106462b446608d4d19b214a49af8d4b0a1645c2191c4fb2ce233046a68a0f141a05cc8d0817118ba2b449ff832306de2ebc3828203048e597c2c58d4b24ca336469f83d31a0614a41da91510a16163e9928ca0864759c45068a0f02e246840b98c5d27fe05946608d4d0646163c5d782470b16080cb2f92651a7e0f4c66c8d03076a14a4897458b840a49942c5458f84720d322c5d6692ffe1b6a191ca0d141e538c6608d4d253e21dc92f8d3f0d1208142c5927724ca0c8c68186e7247a5c0c66c96bd175d162e10286890ba2175c2c7858b28224ec2660c6ff09f232262ed927e965f1b0c32c8d328dcf353433a81391a051b9637386e524be49a430b86751a7e33645d7926b1a0521162f6860d055e2114b524ab9aa5a0d3a135d325157233ac59785811a4a09ac3ef8c89014617ec332851708ee33041fd8471083a0e6c2498d2706ce5c3478d82a90175349e2c08d250a2e199455c8ceb165e3224051826b0fbe17ec23b8cc107f610741cd849b0926347e0ae91eb09f53466bf993930a021044b994d13a48e20ca675c58112763492623c3e5079d2fce167865b2edd2e7615682a0939f19dc910458182661604b568b9c8b032ae49098c470b024c94644850b0d8a217409986bd047252d48bb8cc10c360fec68c962d1a3d273633485df08225b8a4e5d6e90a01103620680d308cd27262ae971e90d715742f89257241d1c6638c834e8f6f201c431920e884703ccad4441b8846171420d46ef8aca16f22c0c5f11a2504ce68f8d270b0204cc59742d190d60b4431c93f4826704cc4378713300d04ce9098c47046e18242f582d106de04cc5ce42d1a45e18cc43541338bd60b44432885d25c227e40998d190d121b6c10385912e7a2fcc9d48d12826720949098c47046e18244e789cb0abe5e641fc8133198249bc8da8455075e0f948e796ab26525e7a168c5eb2c321b145f9850305aa4a94675923d23463302099d2910ce6484c62386bd139a2724168834f02ca04ca2c0cd270bd6484c623858117e6586432d886510ba4bfc412917f173a5c8468c978b198248f4675921b075e207c2c98d128b0317ac69386bf0e12484c6238d130cb24bfc5ce834786ca0cc415f838884d760249098c470b9e349c377836f173a0d1c43a87b7026609ac0b28369069e08dc597426ba426311c2e78d270dde0dbc5ce834710ea1edc0998165069e08dc59785ff265504ce4e789cb23a233ac41b921b0a020f9c420820704d616042f18132a3a3272c91e8cc10816189493780d5236a59fc8e881a507ca4aca377c5cf1a4e347c43a923124be19d468c8ceb0aca1bbc9218bf28ddf0d1c3db9213188e5254bd98b2f2e422e722e7c6fb287d0dae37d836b0b9d0d1e377863910ce0d1c3608d248b9f1a14334836706625c54b9e43478b9e60445979213188e0d1c37782cf17e619a4166878f06ce0cc418381d104ba2ae405191c9191160463779213188e0b3c5f986690c72347c40d98111a4e0dbca518b9d03a2344cb90856f0b263462c08d213188e0b3c5f986fb06d51bbe68f85e91a25173ec088d2710ce347c31c863f1a4a1bec4338d1f0c7218fc69298110b9e349a31fc5eb0d81173e68f9213188e4c8c5ce860d04721a141678bf30c7e1af41b58b2f0bde173c37793a519111bbe1fd86eeb02318f468f88752461603e0b28500b01b140c8d1580b8aba17cc1fd85ceb01334944339807a41e344a377c6ef1981599e2c7858b072e599ac02c1652e494a7611f929c85c708b40f4424d85c609341ad42dd85ba19a4198835d060d4936a6c831ca443184491042d785ae4932c01c40f07315dce28585f727054a76311929cacb3022c015413385464ca4099833706311b661b486d8a7575964bb993ab0d8160060cf809103455ffe344861d2db2081c06a96c727720a840978098affb19a401d80390615542e235950aaff70b5495253878cd245dc2ec9386aff31574bad88392d6d5fde33883b50c22290a884c67122115ade30596b6afeb) (q (ReplayFast.packedGroup 6 0x136c1858309092e0d9428d81e90f5f01f41d644db8652123435f84c525fe4cf42b285b7256e00f406684db037a383a26dc5eb0aca53545678ac70c0e4a943144329898a4bfc35f85650c8a0ca434685b7267a4b249894329a55a0cc417384c525fe1afc3228d3b241a3a7c737933d07ba053c194852f0f5e1fec26d4d3b9a7619649568331256e1934bfe84c525fe03342f586490bb217842b286450b6e53ec9dd885b020a124c92285030d8e2194970856f03a24e7c1bd831b044e5de492d53418c0e182c66b4d3ba55a0cc426292ff019a17ac2b28d31158e181c62d8d3b27761c1c68a850929621b1262dc6530c92193431f8865104a316a956c4c525fe1afc32292ad267a0ce499794faa67b1c24989532fa9b2126297fc0cd0c8a16449068e1aa55b159495687070b6e4bfa996c3771d114bfe26286452593124c2a48ebaa55b13143248645255a1ac498952ad86724c4a952c83b0e2620f440386450cb24d94a41856c85df0b3c17752659c5a396c12b8d7aa4af089c92d52378aca476e03b80750b7539862b285672fe9391632c92369c37159470d85a30b26351a70dc5652d1234ea133c56904ce286e11481e88f6f17642f092ad29f51dee13d81e88d2f07545a1457d87da125a1b8c00928a9033669b85651a8617842e985690f6e03348cd8c6106e215f43bd833506621a5c0f592568ef734dc50a8a190aca350c7308dfd1c8a3a2410f814b01ca16542cb92088afb15f42f080cd2336318469b85651a8619342b4864505860afc0f48b430d2e0c1c70d457d8bc203348cd8c611a6e15946a186490c9a15a42be8b430d2e536c18d4697864a0ce41988323181a19542ca82cf103115f61b880cd1a6e15946a186490c9a0b1c92d831b06720c8c2ca8e8886e31784066919b18c21edc324864d0aca16dc19c92a506360e1c1138297857e496a0e9c6b107ea47fa066c565019a16dc19c87b70c92193418d927f044e1a9438385bb1a460fcca9f40cd8f6e34dc50a8a19142e15946a1864d019a0c9419c833124ca0dcc19194e1181a19bc32a85951c56074c72b81d501ca2d0c9b4918f18c22b546a782cf29da17c428186c705b62194431811525c2205c8ed856d07ba1a5a066c297019a01f41f383f107da34dc50d8a170aca350c32485d90bbe1784326922929f60c6c683813524b6491406882a708c20afc66e91f1076a3884755856b1d290a5e3db8d37142a28642b28d430c92193432286b3064616547388e6f1c1e3b141bd814b1cae086c9148d07099a1324a664293821655ca066ca1b142e19242ec85e10c9a0a4caab925b063a055c03f9329019a0a9a149c20b098a1edc69b8a15143215946a186490c9a159c18e831b03e207fc110822317660e3c309918d06461c0c6a785f10cb2483c43292e10f2620942be8597052e0a4c73194e91c820eb41468d890332490214bcd370c9a19146f9856b1c02122418594dd18190a4e0a59209065a037407287a505260a5c3bd823906e115f67378e0f1cae15b42be814b01ca4b228c6c66f0caa16549a0857a8f6f34dc50d8a170aca350c324864d0c8a069c93287b706fa0de418e831b02a649fc35783230b2a4bfc8c681ff1766065c749518d8bb217848c6925aa5ff0de42ec85e100fa496c956c197054d49fe32485650c8a16dc11386b124d70fd42dd47b7834e499469b85e10c9a19148cd926b18c20c8c93f8591254a463c6a785f10cb24ab418381d10f6e15ba956c6490bc2174c2b2950904ee47fc1c2933ca54b164469b856916860b8c2fa939f181a1974aaa82cf02225d2293fc1a724ca49ac1918d371436192432686450d661abc1c2831b24fe2d0c8f897171c37386c0ea8c0ca4ff05842f085d304f6415c276959aa4d734dc2b28d430d1a16542db8e88a4cb34dc2b28d430bc2174c19c83310b6e0c8ca708c0d0b2a38ac70781d506ea0dfc92bc27716853a4e6ce8e93051a395a921c3f108f148861f986eea3a32b3c56c859b15a946f60708145030606b280cd1bd2032060477d51bd82f6061c7785151a2a23eb40c38ee6a2a306148a851b587e24ab28d6d291248e5aaa8a8c1891df544be2939290a0230f7c99642db85b61b1a6a6d3ff2359352e2dc87e7108d34fe2fb86530b3652c49754d339f1a111c8a54d258ca64faa681c3fb2935336679b902702fa3f8a112c615044932862f892910b265efc4394c5da4de311c8da4c4face2468427d4bafa6fa1e8c1794b75807657023fec189014e1ff42864ad18236003c0ed497f8096013c261494192fe25ec0154131a496143c93a84dd02611bce0518ca485b3484c16c43c3a65e031216cc6f318c224fc4a08ad118be0b6462285250a4e30e4615840b234646142818171079207f45ba8865104a486c1d783c32d564ffc0f8926496eb1b142fb8b41a64a307216cc50f05b12cbe262883685b31bcc63091c3185614a461c84fb09f2250449f84dd05b204c6597849302625112597c4dd09f64b3c5ba807b07c647acbf5849685b3137427d92cf09f219a416c849316ea48141f584bd03261552568c6f318c22cbc61c852915a12cbe59785132ce219944a0893f0a2613ec8d084f90bbe1a2c16f864e965f1bcc6308c450a4e2b4623b8c2a8de75a5437994b518551bceb4a944d271e1bcc622852318725d4462f83230ca607f4308866f2436) (ReplayFast.packedGroup 6 0x94c7198d6b01c60114aae872b0e3e56ec7448e952a3a4c6a6e6cdcd1c0207cca74c6490c9a54ba6e6c1f31cca051c08894e901ca038406e8e471ad6363c18480372fb2012414995551d3a3734a7e9400a9f31594105821f1d3e0fcc2dd54e983e639940a381ad03e639943b6876f0f320f3c70f94f905ce53a2a7cc1f31cca04441848e470436051c01885650ad2159ca8481ed240607ac74f82531c6601f4add82b51d2a0a2c1e684551b1d53a60f98e6502220f3c70f83091c8e086c3b687a9028e0c9a428c8510d210f3e3b687a904ff051c13f41f38aca3a5ca7c8e47282238040a281f329d21db41e78e9f23b23a82a74c0e503590f3ea7c8e47043a504470080e5028a53a4018874f0e3e3a241e7551b843a56ea0f9c1f31d2e060c0c28d6b2c863a6aa80d7d91ced07cea088e011bca07cc3a09452a9f30dcc73b541187063a820f9c74d29f207ca1e7cdcd0aca159c1ea8e970d4e488474f83db1d2a0f3c24e8830a44308cc35592208d4f0f54324864d0aca191474c83d92a2250420f9ce330efa1a9c74f82132a0207cc0e095411c3d54067478ea105120e0472346a79d42159435385b6a9fb12742b28567094e12b474c8c291d2953e618795671b9953b602282130e3553a602280431c660c3c6e654db870a3a82744c3d51d120f6c3d78e9486131934322826706124fcaa6ac7a5064d53362b285b6a92b09ccace5483811202caa14c0830aca159cae78e970886111cb178e94a8234c7474a53f5842207ca9f5c65d0cb62ce29ddc0dd01ca361a9d8c707104549fe324864524fe1aba9c9c5950b260c8a650c52719414db631592350c7d074e32485650c8a074c3575369807215a42b38091020e00aa99ec5eb0be234da99dc17b02ee0b6a996c1831ab94c067068dbf1aee51646eb52ff9a2a164c691524da49a3a8a91bd2371c054b2675d83e11d614a962b39500a49b3aec2bb8e36a46f37d42bb8e0e9c7f38fc7674ec58be21964b1493649d130f7c1f08e989c7f38fc2bb8eac9c5b3b3c750856b1c5939c60df8e0e8d2f34dc34b8c0c8f231e4412e4e63ab6e475a70ec18302f2368a50dc5691435386e95d94569bc31594119918a9b67356c6fb82571be534ee0f482ff04f5316e99d869298af089c1044bffa752201c431919c95e7085c10d8e1494171f341db485b9c3a398c1748db28577086c07282ba90af10bc1d647af8aca159c25a83ce865328242ca8a20852f146c1d641bfaa3637ca066c5650c8a03340df82970b22386c4118703054f5a3c69e429786520a9c14b82e70c92193418e831b24065364a7c42a7852e0ca4324864d06360b9c19494fb246e50a42b285b7256e191493f82270d4a4a2c99742978652192432685650c8a0a9c2db87af10ae08c48ff83f50d620dec18d82972e2d215e19485650b6e06fc324864d063649fc113925b0e061a9438385bb1a520fcc3db953e8f5f0ca42b285b7037e19243268c130e0649fc18d42a786524adc324864d1d121ebc1b38a6d054e0de4707831d10ae558a153c5690f5e463c744836703da38ac57980cd0bb2178472b82af04ae2d646bc959d054d1ebe74481bf019a17642f08c1306ca2d243d78e57055e2ee415182a723e2567471582571af11ebe0df8adb144e0ca495b864d0c8a0dec1bc82671046383c1858d5129aa121473845a5a7522cc22bdc2e928c1136e33b857a837f169426d83290c9a06fc352927f25f906fe2d284db037e19342b292fd044e16ec1f98eb08b4f1c1c62b45a589b60ca406685eb0c9219342b2864510461c1c3d7885b0b4a34c468a86070a121b14432882518b60c722d2cbff019a0ca426d87af10b619144118707241a1a340df85650b2616942d38a0714163474284936510ce1c5c2428e6d0a82052c0d5920897ff0ca4324864d063a033419484db0f5e216c32288230e0e17ac2b28bff1a62345430385090d8a21944128c5b8aca34c44f892b70bb2193491492fd026a33e40f892450cee273c2bf8ccf075e10325ffc0cd0652136c3d7885b0c8a208c383868d256e06fc2b285930b4a169c5038a0b1a3a2824284936510ce1c5c09a92450a8206a40d592091b5a05dc0c18de10116358a42dc565159e164c56347af8c8a483495b86490c9a1ebc5638bff10b629b4a7c920306352ffe45685690ace12148d0928e8f5f191490692b70c9219343d78e0f063a215c6e08039090a535242bc5690ace05dc0c18def1af2022c085803700551ebe322882306fa3a2226dc329256e06fc35f80cd0aca16dc70d933d1d8a136c76786450aa615147078ec92602535226dc0cd0aca0ca456c8c5b159d0ca60668565067216dc70d932d262506fe35f80cd0aca131497f83290736136c1928339066216dc99e8857007a159c3d78077037e0eb428d94ec8f5f177c3d78dc1091a479c27f47af8c8a04443d7851b092d215e2f5856515b22b3c563865310ad1ebe5ff8def280e35e40c187ae97ff05dc3d7ce8906ea383a26dc329098a19243268645256e34ec26d83290736131497f86bf019a15942b485670c8a16dc99e924d092e2ffc28d87af03d54936324864d24992ffe2f5864529f2125c5ff85030cb215b6bd6856c89b70ca426292a509b54ab61b281e8a54b4adc324864d0c8a34ee9069429246e53f494544db8652131497f86bf0c9a15a42b38645267a))))) (q (q (q (ReplayFast.packedGroup 6 0x15a46fc874504a6286c0f691f11bee0b9c6fa80e31bfa0c146d28ea1028e04743a094ec8e8b37e410f856526d2380c1ed80470ace0fac1d6841310ae356c74d84891b4a0c2475081471bee1cb60718860826f031c09b40ab891236942b383ad0826356c01e8a370e8a1cb43ba80ad0156038c0058df728d63e946fc4a379b4a01242f085d30aca4ed4ade8dc51bf21ebc0ab94e523da48dc51b4df1846647ca6cfc3052a1115b642b83eb1bfe0b8c6ad8df701c6159c1d68413091248846d28df91d42051c056872b0e860474173950929b90b8e2b4825305c636ca09bcebf03e604dc2b68645254a125c42b8d9f1d123b2c6bd81811be14ce62b48567267104de0f9856d026d4da622a9204a6730124044802b0e4f19340cb8195021d04de0f9872707de19242b28645026d4c6e2b2952917f13806700826a852f0f8c14b4e9b87d64a9432284970ace0eb474492408adb120424493250af904dea6693390d61031e06381f3026e15b23a7c515075915b62b28443240a3a6a230c13d28010ae604182b8854b35b42238d76826f07cc952970a818f15b40f980c7026e380c1528565240a02f41cfc5d90bbe118a152c5671c060f8c1d6841310ae500c6ad413783e6159c15283eb10ae0eb42098137280635b209bc56707d60eb42b2920510da104c42b80bd026e064ca01951109c216dca7b8d78854b02f40f9839f0bbe176405e846103e61d3c15281f307de22262b285ba854b02f42ec85e10462089c7248e35054a0a2c523474f817a17642ef8565073e11843a78eaa8e4f4c54a99439f8bb2177c2b29368818f15b405e81f30bb2177c2b283af0e4e0e7c06384611d761d3e54d8a990b262a72063c56707d60eb4209940310ae010405e8d7907b622246b080df043a031c0c988571aae1d3c6aa91ff827a5caa3a7c8571aae0ebc2ec85df091235cca8884a908ce2a52063c0df07d6215c01e8d59018e355c9f287370e861d3c8ff40c79ab2021c10e80df07b603dc02080bd00964acc0a9931901fa04146aa927b028e358c8f6822b1abe357414581c1018e517439dc7830e7546fe25693fa9113215c1d5c3851af50e7e1d783ef073e036c06f83ab10ae37fc6b0439f8ace0fbc1d68413075e0e7c39587372c020eac42b8dff1ac20324140828b24ae357a1d5c56707de0eb405e85d90bbe0eaa1cfc56707de0eb420983af008202f42ec85df28060e7c1d5c4611ae210d41d588892b3608c411391bf1c9a0a2c71b439f90ae0e7a8ffd3b502063554a1691fe873f1d0c1f785650b764ce4105822d1ac6357401995bd073e35548ffc4891ae546fe2b383ef075a17642ef85e108c235c421a88890756291c8df959a9bff15948ff439f87b20e7a393c5650ace381c1f592a510ae0eb46ad8413005e020c06d80a70e561c9c39980c7050237fc92b8df5051647fc6fb4dff8e86010470783db263638242448da5276a37146ff8df9028e087c38f4dff861e37d41488dfea6370f6c3bf80410c8a1314b2284971bf2550c6f982192caa37141878dff03f237d22bec5670c8a15f41d651bf844e0a921d5c03d0ace01ec03c806500e605841d583ac826f17842ef809b007a192432685650ad21914027886d263204dc8df848926354da623192048adb15b470f43ab824219141d5849702b256e409148578ace0fac42b456d8ada4da2761c36f019915b62ef84f9017a07cc2ec85df0aca4a9423192050ada3a6e74d8eb88adb07cc2408565240a192425d81931ba632bc658856d0b2632ca2b6c1f3090219242b29205097632bc95285030ace3aec1f79559196e19642f8856c9ba73b0c6e984a5094e373a6e9cea5095a374a9b4ce9d03e636947508e06a607159c045843526ee578a7c7c04b02163a7a750c56707d64a941d68e0b085e06246ad4e9d83e6177c24684f89d37111c75141f38bbe07cc27c47358e6a029274cd4bf02cd3a5e1f387ae83e707cc74b85491d413a56324804b009e1302747c049271939de0ae8e6587e213d2723c5170e1138062b295209b6b04149224d8f8c9219349cc41f38bbe07cc27c4d6b8f5e124a401c533030e04fc0d746a78c8a124a0f9ce9d03e636d474b88031c3e041c24296431d123a646b58d8f0a6a00bc02080db1c023a84a0894c7070a39940c982e71c8e053c3538f8e9c3f192432686451395200e74e8e971c3e3a6473b81f31b6a192432686451396590c6b58e891006363a744c04926d139de24e84a5188e3a52401ce9d0aca159c4019631195a0f4c2238e9490073a742219429100614aa623c5650ace311a58ecb1d014631da70fc1f3090a36d26e6c33129b107ce6e68e891ad607cc7009539030a3a6cb218e969bcb5fa40da41f39d1e3a246b58e1f1cee391c0f98e65028e1924326831d23d253a40cb87a51bca363c39980df051a55da744c1f31b9a05f46f2818329d238023dbc7b724b539de6e68e771ad6060c7444e77a9b63734a8095389c3f07cc732856905ce0ba470f8e7704e607b26e6cdcd1d2d3a7e2b48567006e5962744d4db1c0138ce111829d24b537366e68de5020207cc7328e3305ce53e4a304e339b9a379408081f31cca051c71981170e8e1eb4a7c83269c6737346f281f31cca53e40a381110062192432685650ad2159c32282e91c3e39dc01d830903d6542498181ed240609cc723807d1d3e) (ReplayFast.packedGroup 6 0x3b34abf8dd89b33011c05581450062174c0f98137090212242be85df086a10f407c829708260fb401e83db1a7647fc38d927b0e82002408e80a705ce355c9f9804b1aba4aacade8d629a77174c0f98137090212242be85df086a10f407c83ed007a087c10c82131a76358cae58d5e9a7707cc09b83ed090212242be8dff052e104c055960128ae094c50d8e131c66360a3bac1f3026e0fb424084890afa10d46ff8297082602ac6de8d751d92369c0a280e11d4e011c1ed87752c02029ca2b8d990012094c719927b1436384a3bac1f3026e12042448435015635d40708dbd028a1d3c14b87288e9f10d40f98137090212242be841301561d3c3ba8d7501c2369c7538da31a7637aa6d3c1f3026e120421a8d750ba612242be85df087a0a5c2098565240a4da422194031b31368e05581f3026e120421a87751aea03841f684890afa37fc764874f028a00c414b841307b6368c6cc96010e564aec3a195bb29da4ed410f8e3b1baa0c3c7364da383e604dc24083ed086a37fc3ba8ec91aea1d3c055803d009238cc1498e3b29be37523bac1f3026e0fb42e98481091215f42ef8435087a37fc05581a7007a1594299877500924da47198fa50612384c6d182931d9a3aa41ed93009b4707cc09b83ed0ba61204244857d0bbe10d421e8dff0eea38cc7d283091c2615949b480ab0a661d3c0a282971d9a37b46bb8ea901c20f6c74d4d7381c234eea2993c11be51dd605585330e9e14bc2e981f3026e1204244857d0bbe10d421e80f9052e104c1f685d91b3635dcb0084790e56119c3a187af276a375a3a7c1f3026e120424480ab1b7a14cc6df4747a80635f221ac0ab03e6215c21a813709023ad43a2c5331d7110d621a97d901e215a49ca81f310ae04dc24483ed015600f432687452ae236e47128de9009202247198fa528a6491471b8e690e8e043c174815700fe08c4a158eba8e8b07cc42b8137091236e414b80ab0e8a07cc21a97d910ae37a23a2c1012af910d60f988571cf90a5e0f981370902122405594eb052e5f646d881f3026e120405581851d050a5e0f98137090212246d180aa826f07ccb858567026e0fbc3a741378e8a082c09b81f32e164a942ec85e10ba615942b4829704321dd421a8d3b04123894a7081e9272a0bfcb424d3b8ad238bc9ca8e128eeb1d1414b821303e65c2c9528e3701563a743a28297043204dc105821d13fe34ec02c830f0ee934eeaa38267265a369a4ffc5e10ba615a470a8d3b29c11dd62b2856904120a0471987751b4e35746e38d832fb646bcab34775aada53da3a2c1f32e164a9475881f32e164a940558775015604dc0f9970b254a4b243a28dbb029a159c71480310e36018495d87410faa395c1d680771ae627fc6f48ea1280e35c2750cea328aa51640088dd107760c3c9264e5783e65c2c95280ab082610d46b8818306e30dc40534e2983e65c2c952848d1b7137ce0bc95da9b7715b418795169ae707cc9528df31d4527fe0bb89e88eeb0364ab8954b0112578a3a2c1f32e164a9405585650ace0f8c43683ad093a123421a851b1d42552c0a684d50ff635c46dc802f03062254030429783e65c2c9528eba826f07ccb8592a51d7607ccb8592a51cd207ccb8592a50eea0a5c055813725921d14b8581f3091a4a9405581a71b7235c421a93032b8a54dc6f4957113d3040493d474583e65c2c3ba82970c921914359856500821d1434789e9272627fa3a2cd730e8a365a3bacdbb043a087c10c8e410eea385a6ddce6f0436085c72b87751c550a5e75080ab01c207ccb8592a525920a5c6dd848d000a37026ddc0ab03e6060c2468dc0852f5c2c05581f3052e36ec0c1848d1b5936ee0f9970b254a0a5c75080ab01c200bc32486450d6604dc96491d92bee399a14bcea10156192432286b3026e07ccb8592a5259238a414b848d1b750a5e05580e1005e07cc2b3868f04d60a5c24692af008e36da714cea10156038401786490c8a1acc09b81f32e164a94964818323b238a434788a1259938a67148ea4a3b3159c1f183ad0a36548a750c0ab03e65c2c952953c9c53087c055818301c200bc2b480472b761c6c395874128aa0474ade800905ce38a4b0480a49d370404af84e6b8ba61594b5494e69c6b08cc9454df3894a3ae26d1cda31bd605dc6de4da382f606146d14db59d6a06146dc4db3809636d26c7c65d2e912fe6a6884fe946f58f415a486181ca03846b0456d808e011471a4137829a031e0a58e6a815704dc055856d018d1cb66ec83db1b9d15b60cb8d8e85c715945fc931b2726168c60040c7815604dc063837d1b190486081950e815704dc06381f30c8a360405581211c0e4a942b684968243381c2b380ab091a382c7448ddd091238241f783ad0826159442b936923b237fc6ad85bb1c0637e46fb82e30302082c02383d9029e1cb2055c0491c0e0fac07680ab02425da442b8d5b254a382c7448ddd03021224704856526d202ac71992371c1e19243228df90d661a3c56541218242381c0558e0f254a19343228da5092e3a847d294dd061653ca055c3eb01da215c95281211be619146d988611b4a125c75080aa90c34a942ef8e8909fd048670781211c0d1dd624683088e8b10d4ae24121809200f42b383eb254a03b41d687450456538403f816302411d162b293691c060f6c42b8d5b005e)) (q (ReplayFast.packedGroup 6 0x4e00980391b66077c070800501ba354c7198d5f2a960a5c6bc83cf1ada15dc00182671aba15ac32485d90bc219342b28d6906b607f406886f51d862e8a009c0e103be356400280dd1aa638cc6af954b052e35e41e78d6d0aee012400185651ace099c6ae856b0026277c09a92448027077c070800501ba354c7198d5f1aba0704001954b1aaa04040bb83cf1ada0e4c02880350102004c3ae816683bf00140ef9571290639f20efc569000a4e5406e80030c92191414b843d1b3a360c2b581df1b220ee42328d970e520134396830f0d6636242be868f19960ed409c8cf48e5b365c6c881a7000635fc3e38d7d29a2066a394c0dd087a11940ef8d910006001414b8d9d0ad24e546c1856b1b0a15dc3a7857d9b2e367432485650c8a1acc6c4868f1a59119606e843d03be36440018005052e36742b493951b0615ac01b80d90aca0fc423287291b0a15dc4f0857c88cb0fc400180dd087a077c6c88393000a0a5c6ce8569272a360c2b5803700b60364025815700fe088c6c2857708ca1f241d1446583820164ac543b98006037421e81df1b220e4c00282971b3a15a49ca8d830ad600dc02d80d908861cb4025846507e2055c03f83a304461f046c287cd0771119601b843d0ad200149ca80dd1b06077c396804b0886364400182971b3a016c06c839b0c8a1d1c3a28d85044601fc0a884651af91d1600183930ad61d141dc4747887a001406e846d0e8e1d3e1b98d8c8e8f037421e8d970006001414b8d9d0ad24e546c1856b0c9219143598d891c021a3c0d58ac28e5b110c06e8d910006001414b8d9d0ad619246bf872d07e211b46cb84c1095233940d58aa68e5b03746bf80030726001414b8d9d0ad6016c3968d9709520edc3a2c7cf0f860e8a396c0dd0006001402c80d90e5236141dc85770fa61e0c9f04729809a15f2055c05700b602aa0efc00501b2192462383e50e52077c25f85432885077e06c80dd000a10f400182971b3a15a49ca8d830ad6311c1f287290862366c24e805700b601641cd86450f5e365c29a849909aa054408281230ff2595c173877704a6077a394c04f00060e6c3228d6b006e192425f857da55653ea1e7c455079d10f621e86452c86000c1cd804929a2126a21ec089086b177caa784fe879f15942b3962e852f0fcc6ff40ab815604a20f9c533036106de1c983b6826f1e0409340ab8ea21f141db400581ca4eec4308e4d01120014aa78e52800b21849dd80490a06000c1cd85df0c8a2fe424d400383e602ac001800510c2215c14b4005815638a40a281f3026e120424481b7000a53ac0d643718416087410f821913fe3902002c1f310ae04dc2408eb503e6215c0028745015506de0558e2903e604dc24084890ed606dca75818510ae3ad20dbc1f3026e38a4055874128a61204244857d082600fc9da81b710ae37a47c78dd0836f00140f98137090202ac6ba85331aed00160558e29028a00c400181f3026e1204244857d0826001442b886129d60dc41e781b70ed61db401f8d612a3635b20dbc0ab03e604dc2448481000a215ca75800310c238a40a281b6879f0dc400281f3026e1204244857d0aca4814436846909c238021b8c0ab03e604dc2448481000a215ca75800310c238a40a283cf06e2571c05581f3026e122424094eb0006218471481450afa104c3a0803f023a358c17382e92a1235721b8c0ab03e604dc2448481000a215ca75800310c238a40a2857d08260dc21e7c0ab03e604dc2448481000a215ca75800310c238a40a2857d082648841b8cd792b8e00fe95d874106e100161e78ebb087a000c01f8005043e0874720403f83e615941ed84351d461db4027803f2409001639482971c520014055472983e604dc24084891b6a02aa21ec43d026e0f3c0f98481091202ac6da94f71d7510f609b86a91d7d0f3e09b81f3079e1aac6f043cf83e604dc1f685650b7608b47148e691c4a0f3c21ac297015638a40a281f3026e12042448db5036d0a5e00180ab01ca393201fc7430ba607cc09b8481091215f42ef843d015638a40a283ed007a17642b2886d0f5e12742318089248a03f408c9531015638a40a293ec800707cc09b8481091215f41f6803d0bbe174c21a843d01f237fc0018dc1052e36dc01f821f042636b4ae58da8852f10d40f981370912000c6aa85d3090215f42ef843d052e104c2b2920526d2110c3a3403f8156000c0f98137091200fc6d6814b086a3554070802f07da37fc6e0874f052e011c1ed92cc807f02ac21a81f3026e12240018d5501c200bc1f685d3090215f42ef843d1bfe370407c8297082600f47d292ab1afa012c01f804f2c0236846db872b027e50ca001c74f03e604dc1f685d3090212242be85df086a10f46ff80ab0c9a1594322800301c203746bc8d5326d238cc7d28d6d1abe0c241858d630aee35741748bef09d60b8a001c297000602ac0a2874f0e51000e3a781f3026e1204244857d086a0a5c2b28da31b32000c6b68e6b2409000e6d18d991a7602ac0a2877503e604dc1f685d3090212242be85df086a10f46ff8297082600f46b99601014e0204001800924f6369cabf872d00961ebc922810b1bcd1cb62b2872d26d235fa6d3c1f31b3615949b48ea89b471dd40f9813707da1204244857d086a37fc14b8413015600f46bc8d732c0237bc6ce80490526) (q (ReplayFast.packedGroup 6 0x5dac43288290bda104c035806f00e227c42e085a32d6e262c8e1847b0e12459a4f0c413142e28840358037007a01bc038850513ae470c4f885c108ea168c89f84171e6925b601c803d0935240e01c803d0cca240a35bc861007a00e4330849b0a2a145c51385030932131435b89d72b0a26d4036806b00de01c450b847b2d8e262c2918b3d0cb227ca446c55d25892186430888c9207145c24d488da3aa01b403896f509ea00e401e960d2715218637f932290af190c24d485384a60db23fccee11f5205e47d047d381aa591cb2f47358106036c39a97da8f5f1c1c2ab45bd8caa290a194c5bd06511e06307918c8b7b5b1c8e1857da64a11ea194c57d00fe006c1948139106e486c1e687810f5d0ca6194857d00fe006cb5696690b7a1f1e3e3896d0a4a25ba3e3c5270a5226422dec039007a1f1c4b689770a1e4c94307849b221a254444286690cca260447987750b7a26123e3c039007a14a430a899b0a1e4c9424d910d12a622343348665134e23dc4cb89ad0b7b1654b599772865315f403f8039006e006c01d803d2d5a262c3e39669079626d45048523076a275c93a924b0a1e1adc2ea85e302e6126c33486652e5e16f44f8836d065244623e3c57d00fe00e400d803d02721a2cac284c3079a1ebe2e086da8f031b6c10386ab06311dd64f9852912e51d3e97793a88e8f205c9aa84988e8b1a2c396c66928311ca62878727807200f426e84948dab0b5419897fc8d4f013402485e30bb60aaa2bec04d0092012c150831906fe068a2a9c0eb2e3510f6076843c88cb28dc0da446387c65022049c0d7004e009404980950b0a5b541e6443d87ca115423a4435805e0104a9343c980ea01e4a8991d68757122c32742e388160f248c241df8a52585a0dfc50f0aad02ae89e84472271004ea7d81bf0156004c001839b0bc2174c32281df05c6590c218837506fe461413b955f2a861262171c1df0156000c1cd85e10ba619141ba837f04ee550c24d41df8156057c0df801301b2000c1cd864523ae595c00e80230862126c249812307e25ed20dfc0ab002606fc0ef83ab006e4ce20cdc19b0005077e0df80ab002600dc32685690c8a4ce40ef9395070a0de4185955503be15940e985b705c63aea1dcc5d30c8a0e141bc86d4837f02ac00981bf0ba6177c001839b01b20ee401180b5086e475c08f84850a3610d421e83851d7d10f68c786490bb217842e9864504ee542435986f52e5110d61be8ebe8773056432685690c8a014409181df272a0de418341bf8156004c0df805107570dfc0efd55b1c9906feaa180ab002603642f0802306ea0dfc42940ab800a381c00981bf0156008c21a40ab8156004a0dfc013000a000c1cd85650ad2381c0df8e9f00a201340278d8101be37dc9ca82971ce248dc4f041bf800600140098e072c86041c0cdc39b0c8a126a055c19b00a300dc2b485671d1d004e02880ab037e038c06d8d870c921934322801304cd06fea7d805101b600140df8e3306fe36020dfd4fb07720a5c0559511188e001402b805b00b2000c0df837f1c1237d491b8e03072612a41dd95ef0fa6003cac541bfa9f600141bf8dc4815701441d580ab01b20fc423c8003037e014407180db1b0e0f3c72483931b92016c2218e55095a0edc22d87cf082e02843a08e53276a12146d541bf83be014407180db000a36046fb83cf000a0a5c71992371c1e380c0248dc507e20364001839b0c92159470684c3095a33c44cd81bf255608a4184815d236902ae02880e301b60014001839b0bbe174c2b280ab08c610f42a88c470a8637146c08df71c06382c70682971c6612b420b9237087e31ea21ec0050879118e21e86490aa236041e784c2887b381c2a98ebe8157192425f805101c6036c00280030736191405583b908ca15f4231843d1b8915f600185651c12365c728854b052e38cc6e98ec11c72105c63d446580060e6c2ef85d3087e152c2a48e1088c714bc07180db000a015c02d800308c636046fb8e03052e38cc1c984a9246e240c1dd446380060e6c322843d8a96124a1dcc0510757038c06d80051c0e36547268e3317f90a96001839b0d4d02ae297805101b6016c001839b0c8a311c6e88d951d623ae409083ab1bd101460028d5b00a235b40558d710aa20a921d5ce89093104862538120854b544462340ab80a235b40028d5b0c9215942b383b9097e02ac1f383cd054a354c06f83ab1ac10a9602780051ab615a42b3872701a60354015806f05490ee632485d90bbe19342b285670c8a311c1e9931d08c649bc03e82a5a4b62ff2055c56500a235b42b38649097e0f9c1e680051ab60364001839b0bb2177c2e98485087e02ac0ca847b08c502ae2b285670c9212fc1f383cd1ae211540d240519aae01446aa80ff1aee12b40018393075e00146ad86490c9a191405582a51aa606544e54267aad6000a028c0051ab601446a980df1ac2077e1bf94fa80a31924326864500273a244e5400580b6000c07080dd000a077caa58d53052e38cc6bc8d5f079e35b41c985770026355c0288d590206099c1dd944f2a31099e1e78d6d095a35da028c003079e35b41c98e891aaa35dc25695ed1061004e07081df000a552c14b8d7901ba354c7198d5f079e35b42bb805100920a4c00940518006159401d805113bd004e0ef80e10026359a028c56b1ab9) (ReplayFast.packedGroup 6 0x27b4099948711a30dbc466d1c5128d22f641c862c8f1304cc50985c1007200f43c488b9855e2324b58836506be245432fc9470cbe1ca450f86752b0a26b23c4c1331426170436e87c7143e1c2445c883b10721e248bf940d06de251c8e288a711925dd4b738964917322e40998a130b82185c6ab862a917304cc50985ed0bde259446496b10486197c4a347c782661c1c4e981331426170430b8039007a56144d6893910e620a44f685e90c591dd636a89148e8f07544f64729859e4fda32fc66d0b8204cc9fb82cf06ca24522e0c02d0266240c47445a78cbe1c0c8db4581adae10ea121c0370076090c1af94c48a374674b28977485bb0dbc2d3428586be09d2099c2dd005a00e401e851b02660a1442e917f0b0223344aa893912a656144af940d06de484c49045818a2a1602142c5810a06524416e413382661ca4142886526f625dc4f3428580d601c428d82dd082611ec01b86bf0dba1ca43848f37007a450420a803b21323af430485810a0617042f586bb005a20a441586290c5a15ac4f388db050a5032394c13305ba18242c085030b8224e42f5802d007200f4ac288d125be23dc32d976b10ca217441489f90c5a357c1578929238a22e22e0c5eb27a904ce2c085030a361b7401c803d0b8204ccac2872910de1c4c9b289b88e53146c4c88675005a235c16e927d24621f1c1b788bc8b83146c01688d70b02140c16e86532ed621748bf940d06de484c49745818a360b7435f86dd00da01ac03780710e52104c23d87750e1217048b389a70e8e16024d3c50522c11dd601c803d0ee91ca601c803d0e521dd6330849a8e531ca401c803d092a131416e895f0cda255cbde91a312a11d1e2d189ba8e5301ac038851b007a00dc4ff451b8a36198416e8039007a143c8e184950e4e13143ba885d0e5245fc3a347758ca218fa3a3c9a7247a2602394c85d22fe218c40b82dd0dba01b4035806f00e219b4baa94a50ee90b763a3890b0cb600b447082dd0e52270c98b885d13f2357c909893e946f19d46b04729946e1ca44d14a3785ba19d48e18cf112f51d1e334851b25be0c8c329866d0cd200b4470861705ba1b744e193170e8e21748bf86e118b6278c2928a3712f5282633a852529750b7636a82dd12b6242c46189e30be215745f945a78472330216ec6d505ba169c2fc802d11c20c8c30b92f705b2585a2d3c6530cb6243a16ec2dd0cb2282216ec02d007200f447082dd2b0a185c33f833910ba268c2d3917f0cea270c6b0c5250dc1357e1b7883497e700b447086170d7600dc01e91c50c0224fc11c836f106a2fcc3da850310560fe421f42dd805a238401d92f7233a24fc16e890a97ff49f4501d2252ed5266e20a882a932f04e418c49378cd20cfc35746b78c1218aa194c36124e100b601686b7007200f44819585126e26b433a832910e620a44cb8a130c1217a431485910b26280a4cbc93713d90ca6037806d00d601c419486b70dc218245094937805a198401e80392b0a4b7c4cb899b13c617ac49b849b0a061b1c504c65b1201266e4cb802d007a00e4ac285f1241e24de037806d00d601c419486b710ca2174414917f2522266c5048609126e22e411f929894135c84461499b93361ada4cbc02d007a00e4ac2806f00da01ac03883290d6e265c50492911337266c49b89f6941300b496f8a08932f00b496f806f00da01ac03883290d6e1b6c2c88997141321bc389919d241e24024cbc99717fe242c49b88f6932f278c49b899693bf010c8ff47758eea265a4bbc659262d22f6915892e805b00dc01d802d120622f41298d5f0cd225dc50489ed03aa35844ef836d1dfd277e05188a692ef277c28788bd005a17ec6af86511ac21b0442e917f13be1c9c8e186b70d7625dc30a83fb247a24a44cb823710d525de35b806d00d6006c0378071065259a494889769ac3357c32392109abf146c4ef4d5793da168c5094cf18a52146c32886150bee52ea45ec6b71aae19b44ef8d5f118622f42d191c30a1e33c445b8727247a22e26afc037007608fc15f82791abb175493a4d5793be143c4f38d571206287a6abc02d0be6277c35b86590e4e269c33a91c3130218544b6c529297500b6016932512bd00b64ef86b71aae00b44ab451b8a1e25b2016c6dd00da01ac01c8037005a006c01e806f00e2146c24a84390e4e153c23485c113c6265c1e587751e7a5fb48b98fe9228a454c0a280e10b5a56aa6abc9df264a1adc3368d57098a13746ae884f294a256a6aec9530d6e45fc91e91c312a1355e01c803d0a1e12526a9cc5b244a4dea678cd53120633c44644d538caa00e401e887110de205c389869126ca131428184949a775dec8d3822499e321cc43892e1102e195401c803d27521a442628499141319a4332891493bf1adc36e8a0913be240c035803b007a01bc03885c108f61c24951916699cb075478347478cda00e401e865326f61d1c43149df93be282435b86dd00d601bc03885c108f6459c481870893bf16444f389e30b361b6c4ef4c5b8a4e0892501c6db14052ff62938ba297f3145421c4ba38c2a52ea521c59b13bd28de2c885a30b2a268c9d99470941301c40358037007a14544ffc439234611e2430c65305d2316a35bc8610d6e4c944b546b792061ada4f0c06d00d601bc03885a313e51ade43086b71442289c3298a1713c2)))) (q (q (ReplayFast.packedGroup 6 0xb428d80d7007200dc42383b510423cac7ed8f870e26030405f87fd0d8d00f64f18019002a005c28d801b128200b4470861900d601c423c803c848701b428d802d00d601c437f847905060a14470861905d6278c01ec03d006e02ac4ad84390a06240c50986b9005a2384378925303aa230c1218601127e10ec11c83f910d50bae03682850dfa0c8c4f1944d0b810a1603580710a3601b437f84790dfa02ac01b803d050a2fe44af42858156105417585a3050a255a20ac9030bd217ac4f642eb850602ac3788903050a2594b5f883b0e265862142c06b00e2146c03686ff08f200dc01e8bf8850701ac038851b00da1bfc23c80ab006e00f44a88133888245da055c06d0a361bc4481802d01562614467897b0cb617dc30681330dfe1bf44b78981262e219441486290b4625ca099c9030a3602ac4c285f70de2196c01688cf00d601c4209847500da005406b801900de0a0c45b8133055a5ac41af8925110a0b3c11c850b2ede0a3414492a7050904ce055851b1206261437882eb10761c4c09942eb8156146c01688cf12f6183448189850bee18b2141c51b005a02ac467897b0c1a240c4c285f70de2196c35c806b00e2104c23a8037007a01bc1298235055e0b2c78790d31c96105c20a9258815701b4a2680aa826717dca3e40ab805a04cc470860b120623a42fb86f10cb601ac038851b082611d400a80d7006e006400d803d00de08241e688df01560bac14184471e6642dc20b8580850700b409988e10c16240c47485f70de2196c03580710a36104c23a801501ae0a0c7b085818d8e15dca5842eb920600b447485f70cb600dc01d8f29212e105c3638865105218a42b588da826704cc035802d00de160416580710a36104c23a801501ae00dc17582af0e4e095c3e38ed885d717ec11a806b005a01bc2c082cb0c320fec038851b082611d43788903007200ec7278fbd20f6392c175882f2d4620ec432862d0d82284a099c5811206230c09988c88f8f00dc787828d1e4916062c086f100d601c428d841308ea005401680d700721c9c3e38f8d1e8e0ba47bb83771ee11f1e2c08903142617dc37886b900d601c428d841308ea1f1c146828f114e5cdc42e947c915b140cb4148a79d7a392c1bd8e7a8f8f240c50985f700d601c428d841308ea1bc4b25893f06be442a393c90314261bc432d86b90c3201ac038851b082611d400a802d01ae00dc01d803d1c4642547ad8f01082e4bac43296df051e424a2c0c06b00e2146c2098475002a00b406b803b026616047118e271eb6424c2c4c5ed051a0a3cbd897371071160600a806b005a146c06b80390b023d1c7f18fcb06f63f541468fbc8b031bc41748581220643c401b8f1512060df445381832085160601b803b0b0209d41c091248b03240c01b837706ea229c79b818320d504ce2f686f10d72196c09986c0850700dc01e8f83082e3b62099c5ed0c320fec03580710a36104c23a806d002a00b406b801900de219442e87e9105218b431485910266112c6c983af2e6e1624141828584123d82099c5ed051a0a1c748973680db146c3788903026600b4036806b00de01c44758a27142e262c30686b90cb617ac39389d708f216044b583fb262e2194414862d050a252c11c89c913e516064818133144e17ac01688eb0c1a00dc01d803d0872140cbb58865105218b415682af119618042c047278266285c37887c710c6205c4818133144e196c2878133007200f48868727092a28844da84c513c219c434847c78266285c4818a272c321bc23c4c65b2ed5146e099802d296a23ac28d894b0472240c51386f1059e285c2f5947d10ba27e41a7877582ca461228dc133296a285c4818a270bd61bc432d802d11d61834142851b13ae1dd4465824312d658cc98b4775920604cc513802d11d6598c4f84285826600b447582ad055e0a14465451b920604cca5a8a27005a23ac378806d00d600dc01e806f00e2146c4b58469048610e44658503046a4e44b3089f28a3704cca5a8a170de2146c8e28133142e240c51385eb0d7200b4475860d0de201ac01b803d00de0b2c4658235233a390c8648f0d1336219228dc9030266289c01688eb06be232c28d88ac850b00dc01d82848de304cc48d94b50266246c00d807111e61bc447b944d079a486a378c13312361bc437f88fb1206245437e890f121617ac33884c914562402378c133123601ac00d80710eea1bc43c488f7295a4a9c23c88f30796241c1da914a8f1304ccb7f891a8de31bc43bac1330d0a246a378c1330de2246a32fc5e92ff118ae2e08a42815702ac7c145c18b4616544fb413392061b5409989150b8201ac016806f0c560b2c3ba8133142627b42f4865f0c2e47144a382390dc622f23bac13311a118ae32f862b007641fc83c803700763bf401c8faf02660df4978902e8cbf04cc50985c1007200f415682af11925ac41af865e8c5704cc50985c1007200f431582ad11711d1e0be901c8c5704cc3ba81330b821d1c464862b04722332315c13314261d1c46489ed0bd21e2401c803d0c561f1c41c86b70ad63f64174911306e643ea3e3c5c10c2e04cc8e287c7128d18ae0998a130e8e23244f685e90f12170430b803b007a5ac4273835f0c56251c41c87c786de1b8a3a3c1330e8d1e260998a130b8200b4035806f0f120ab416587c7143e) (ReplayFast.packedGroup 6 0x23e449686f711251e1e44c8787126517ce3d085f30ae6244a3c3c9eb11fe1bde32d97730f46147a2f3c0330062169e4b188f11376247a2b8c02f006600c438185a706ce0d84a498517266e17542f386f70f0e15c411b825d0f1e1d94a50818e8ae3247c49e89330ae2527c20dc02f006a106a3d0c033006a17c44d6479d87d611d23c8d65104b915c62f485708f1700bc01a83fb0bda1072380c847248e48f235ac7070cfe0ce435886470d6a06f49748afb0132156a27ec66709fa2792376c6ff2dfd13f633384fc8db31aac1c846678e0e13ac9cb451f806600c4ba644fd865213f44da8a1c89fb00bc01980350e0a1c044f284fd12ba147cbe3923b0db224341b088c52322250c2fa881d046e1e4227ec70113ca1c142f985130db2231438285130cce1bb4373813109f91c0638285130d024cda37bc033006222c445d88b30cba0b3c3d0857289fb00c43c3878b09fa1bdc48c8a150e0227ba3c5c031124e265447a870113411e1e018889d110221fc44c87018b260b3c48144fd8c1e1aec2af80330dee08dc8ca878b0f0e201c4fc882d07f613f42b98571121113f647f8971059e5b0427e4571806600d42c985708def23bc499893d0ae6164c40987d12386211c4914329939a280419489bd0a26206c4fd87011aba4cda194c89b139a280401883290a06141c4ac9241148a05941b497c706c2230448281fd0f3a2772194c6f7140e2734500832912b217f428c89d312ea27843af917f18b61ff44fd49e18652256444d802f0062275e9208165031d0ca637b8a07139a280419489fb13ae11dc4ba49d7805e00d462d921508350ca646e87630651274e4e684771401237601780350fba106a194c89b139a280401780330062063c0b285a711820ca48ca878f0fbe471c8c28974865327345008237046a07f419488dc8def2734500881b13f61bdc33c481b93ba27d44e68a01005e00d4a47881b100e1f7c41e96b912ea468c8e48503083625622b9c033006a19742b949cd93ba26d62f88659136a201c4e1c8630d8126ee32d82cf175d26e60178035209526d60198035135b19642b94015802a46d2149c015052505d600a8174934f00544e6451d802a14724d1c0151a99266e00a92269323005468c498b802a313a4c2c0152ffd260600a97e492f700549ff4973802a46824b7c0152ce925ae00a973282df00540b74965802a5a4a4afc01524f1256e00a92b292af0054b1b4099802a02624aac01529c5254e00a93ca92a30054994494b802a4c624a3c01523b9250600a92b8927f00549304407802a101a497c015248924a600a91ec924b00548f1402b802a00aa03fc01500fd0d0e00a83428e5f083c10d90aa865f1cbc19746e9939e491c37440f5802a03d2490c2a92b2d246e311861b0411245600a83f12541243e0a08126807f038401f480381c2200a485c6552fed241e32d92d6920717d46c7488987e622223a7c2370e9d24062ed966688031004a8548fb8ca64d7208bc13d022d06de1eb81b68aa70a742a948f7841a57f2479c6852c450dae16a836a91d7182469c48e98a1e5a0a472c0db2fb52386334936e91bf19a4a5143078cd20c1a46dc2c303fe0a8246bc6bd2d4d234611f9686919f195cbb048cd8d725b7a465c6bb2f45206632e88188f3b19743ce48c98cb6596a461c5d52ac122e601a95aa916f17b420c48a7802a0fd411892b8822f03fc08b48858cd2480a436c2692c9118ae09e80ff095a18aca9d43498e261ecc167947d0b8e0d22435c685236521868fa83aa9087138413e47fd8e064cda3f5c50b25d51f9e0a6814b0d291f1e027804b2c751f16026804900960c641c082a08e4f0b549e947218512083ca20430b8cd20c2a37cc7eb10851bc600a86f88dab3c5c79f868f1e7118ae39c87c5018a00341db45c1842a0a24afe45bf87260f5c1d14581805e036c388451babe6553c24a4415828614c4390433b86764fba1e6c6890d16190c43683d107ce124a177c67d25c50bae03b80750b7d0a16338860b076a166c2bc87e708910a0e18c93a3063909f6330849684b300c40178edc848b17a433884c91455090e33884c9294906ce30588290fd206ca065c3fb0c161122060c32d017f560c09540ab815634a42838ada815714142858abc80e308dc16781d50cba17d4432886310ba4b843c6879f13f2464412c97ef04ba0bbc179834f07be086c0be814713d101be7e981831e4501b6076942680d7180412280b104f100f600a864b12fe5d94015403b80664f1201cc143025100de7aa9033051640d2016c01501f2026495586ae80370a44a36800b0195006600a804b25a9005636a8014802f17442ee827c802b01b43788903005a00e401d8243002e4a9c0358037002a23a446f85eb003623943378feb10c2428200ac06b003201bc016824300da4a9c104803d002901ae121806d254e01bc03885ba807b44dc14890bc806f090c03692a7002e18ac00d89fd0b26279a00dc2430cf201b200ac01500d600b428d80d71efe0064037802d048601b49538209002a01ac28d80d70de200e401d8f651eba3d2414482e91eda3de41b98f72802f005c4f1806d04864a9c2e086790645005e4818a1313c617c400c8015002e146c00d8941005a2384121806d00de01c401e852f2cba0f342dd89f7006e5bfc4d140378de2196c055801500d6)) (q (ReplayFast.packedGroup 6 0x52623a7c2cf0e9e5d2c40c47b18f621fe2005c28b001526560bc81771dcd18ae223862a9307450479b841722c125d603a828292e3085c10d907e8e8f1d1c7884959875200aa4a2c65309922cf2465c5270c2a17dc11b88550d8a18ec465886489e706644a882a089e313c42794943b00600aa49ec399005524ce17b91e6925b19a42b2868928311bc60af80f70de1249e2cd8356924708dc168407190ca4b8403893a885f319a417c491f8bf233aa48cc4df0931005602480149227191c249490d828e0ba45684909885e57cc01394fe920b03cc1f595dc92070fcc23c47f5829a1fd247fc0ed0092058c37848f981f20fcc23a46418d721902478c40f082225ea477c0792ecd13ce279895125f1239e03d812305fd231e28b92170baa13fa460cb4b26ce2b7245fc0eb00fd22ee07480eb071d22ce02588b1809a0c6244ec87d034a067c074807e909b1644a4c483f809a089c03f474582720a0a236c46f08da01fa381cf1f1f9e060c82646e980ee01f416545a78cfa4aa2161c53522b507bea6481ef05860a8a239c54308e50c8619085a7167216d6381935e8b4f22c459d88b315f20c842da8b330b4e497c43787b30e260d244268aed02ca4ff48c297f303e22c443748b1e8b4f22c459d88b3146a1afc190874506da5fec58f86671656142459a883f0b4d1d1619088e706420ce435f867f15da4fac45d889d0c8e4bf418e91f10e8922764598af911622cec1b78ae50b6a2ccc3078673064222fc9d88b2b107e52ec5048527113a2c7a45dcaed064222c459d88b315f20ce41b78ae50b6a2ccc45f859128ee59dc3a2831903e220cc410871326fa140c4c547458d7e2bb49f58321067222c459d85b51666183ca6c813923262c7c383883f14122caa2dac6bf064222cc57c88b1167622fc3a2836f15ca0ce410386db27fa0c642d985b506da04bc4a8807f03760e1a3a2c8b315f20c844588b3b06721d14572883f05b91d1645986bf0642081c36d93fd063251dc576836d29b21b5e84490ef05d23f22190c6d716220c848e18b2a864328d44598af906422ce459b865311622cec33685090d8623bc431885d163e205c8bf852522121f6c948859111762b9236bca3506422ce459b865311622cec36b8b2b0a124f4462d46d7946a0c8459c8b370ca65f8c9928b1f160a142c4784321966e24d45958517146a22c459d88c115da19a419083670ba6231c3a28b1f0992149436b48c1926a2cac4588b3b0cda22cc57c86570e522b9459a88c108ee2c4462d8871102e44243488b2f163d23c64588b3b0d8621748e1917f247a2c42477c65311622cec33688bf2ff62bb416793f70d862b9442e80f522fe316c58848e7a7fa47c49cf48dd881e104401548c78a0e231a458d43f11621bfc59548b1a87e1bec59c86fd166e194c458971910ca20a441f8b3511ce2c7caec8b112d7e166c46e48e7a87e1bec59c86fd166e22c459a84c91a4a2376a268b32916350fc37d88b116711fbe9a1859b0c6e1fba1a6c23906de0d32463ca451609231620789a6918316442cd88bb8db62cca42fc53d10be1b1245ac64f09260e6c00148b3917e257a458c50914691b5e59a8c551656144c38286d6913b03d4588489b8b264ea21abc6712446205c9d3857909421a420b5c2e502d60d5a403c655100e205c2b7869303a20c9418348999f9e0ba48474845846a2112449d03b10e5223603d9370910308b4119830a90ff17b4bdd484787ba0e8a416ca0312712076167888c8497081c12542ffaf26125a0f3c2ff03cd206e12b94308af704042bd47218e42567a3fec02f01c64a122b8c5271a7510a63058570811b17542ed8429011a578209bc2d5060d002e10794410e6e030c004800b026d1f8606d96cb11c9092e30e93e3078a0354155824b048e25ec015813527711f6e1b793c68f470e2411483068f431bfc68b4791819e06ec0d1478f84425b4a3c3c36914891d8657d91cf01a625ea37bd80112f515ce1f9847a81a304e48bd82070c3e4ee41e3897b01a25ce22b8c5392de618a2210c1bb037201fa194c2af20290bb62018398831f13f40c78035000653020c7c3290ae20bb421083650ae6063c47786f72706219497087a112651bde2f88932831f0ca42b882ed08420d942b9818f10fe196c963851e831f0ca42b882ed08420d942b9979b031d17ce32d8bae831f00bc018818f0ec61d84970879f0f42147c47f4573805e00c4452894512260b3cbcd818f0be61d8c2e392e10ae627aa2f9c02f00622ae2210c571005e00cc0188421114a25144638237142217bc12e878f0eca275a210c421006a00cc76288ba8bcf17ac2d3d3d51271108601a8033084208dc7628932884317e401780330b4d0bb61948571005e00cc17683650842258c45a891f0bf2179a210c02f006600d42f985f71d8a1b1443287dd0f1a10842e6825d117517ce0178033006222944a288c7046e17ec12e878f0eca1f7c0c789b902ca46144c145e7846e169e3c886c485db0ca42b8803300620db417686fd0b4e1bdc2f385f70d8a237443245e7928a244c51286730e52106c47387d72f1645fc897898285db0ca42b885e70dee17cc452894512260b3c20d802f006600c43ed87d70fc21e7c3f1876705da063c192816525ba26ac8c285b9130517ce2fb86c510ca4b842f987868a3f196c28f46f793a2) (q (ReplayFast.packedGroup 6 0x13d4b56917707aa0fb42ec87310906503cb804b2f95da2b9437e8017070e5ab45974aed8dfa0e0c5768b1f83265a42576d437269635545994ae5802e1becb4a836c9377154c18c44378ba6177c21b49598ba6177c21f4407880e256449e491b82e225ea375c0751665188631186212e01109e0e1891a85f32bb458f90770432430a013c2f91241005e01385450dfa0aa400b86eb004e145421346eb8a2a501a213c0270a8a1bf400b82a9038f5f0405a40138026545c00192851172323c3d58e211cce373c1749586802f26ec0138485275e26ec0e3801722ed097e79081831fa1071e4dd9525004e151437e8427070236042418ae5038e1bac12f84f7033d109e4dd84269b0326ec1c284269aef1a94a254d5580fa51224ddc37b1375323e0018db71b5a052c45c4c59975e28542f592930d8926ee1b280270906151437e8c5909ea01f44dd4c59804e120c03c89bb8d0a1bd449089ba9677414c6fc8c591b49280e70e8d5502ee35624f8c3ab05f635da118c231117d009ea5a802690af3be40c490648b1f3b940c38fde804f1bf4013442785a645da1cbc14b240d02b6b3893252f39009e013815d015a1bfc27a807d26960e5c1c18b32872f067c47991ea85ff174c2f0827a84eb05748fd9413075502b69c394d8804f1bfc154924305fe27c4056934b269213d44f9934d079601e4334802700520e5c0f58d8104e902b64f886ff0552490c17f944b1af2215c0b1816102ae163c2138851143e35f450180ac8b1f163cae1819c90af1bfc4f882ff09ea0fb442b8c8f084e2cea398c851143e35f48348f351fc2457c8a4913f028a1cc420b9438991f1bfc27a83ed10ae2ce44f882a905fe2cecae18c8f0706417c0d286f5038e58fa647c2a92b86068259dc2d30de927c627d89f12696323a4f8c385055a1bfc154924305fe512c6bc89f10736570c4288d7d20922cec1358ab3156a181c7df49f190ae360c2c7809113e1360e0458d810bb61bd22c7c851143a35f48b190691e6a3f848a48f8b16760514223858e9b03584c05a4427833657145828e3d0dd6215c213939a9aff17549bc42d38ba20b4a647d3492ce20f2a428cd7f191d212632b884910a135fe78e8185030e3b82647cef72d423ea2521c5a30b36323a4fac9f5148535f6a9594f49af30f9c1e84d7782ba4cca17fc6ff05520bfcae184fa85ff0d9468f86ff06ca0ddc1bd8d7705fe13d403c81570d0a51349c582829aef190c37a85d10bba09e490181c7063135b616a830a9ad7255c18549bb8ba24b9a39fc9bb0e7d35a62ae855f1a61359e2f4865526b252926b1c60926810ea618e897b07522ce26b0d079217e0ba47dd42e585ca00aa6abc5d52dad2cceb568b329a9b00c40a292869a7738ac6e08def0af639ba69cc6a50c5d34660a2814b1f89071e0ab84f500fa480c0f581c727090a1e12a82870e6933c65008ceba402514a660d0f11f960ba48454c59828e49ea627c2e902392fe62f585ef2f492fce2f594b12c312ebe62c96971a5d2d465a882af0642168c5774b5196a2168c5aa4b3f8296573257cc031006a00bc771492183d6505457c454f8a9e248250fca1f167d290e5218f9702823e9a5a5c04700864012576cb1f15d9001e20b8006943f039450f4b3f967e287a056c5b7207a40e40568b3f81c63be259dd1630a66457a01fc03f0ed52ce6323849a966f00c401a8fd6966b04fc0a58ff896671a141414b2f8dd223bc27a4b2b8d0a52d4582c0e7011227c250bc1cb00550e9eaec8683289a0e9a4fac145142d0e9e90284c2815b416c7f88fab13ea41a2006c3df0ad60e9c0564007800e2c140064b1f843a085410d89b52109269e0f580290386580a395c08323fa269c3b582af2a05003601a871f0e56105cada800d268d2c46041802f0e3e160439582af01492c16395945a95db26d45764af98ad2193a4dad20313692bb610b821f20f916062c0873327b52b969f98229282d1efe026822300fd0e9e1d3872a85870b0c8b243a78f7e0e9a56ec0312a912b4610f89e8942b28541354ab989be01fa521c147028a04f47f648bf809222fa51ac04d00fd28ae87083df21a5289e0819606944b459c1ed914a9443036c7b44a1fa072038478746318c623d4c06d8ef4943b287477c80db1ead287607080dd1db124de33f8936942f052c09f8f98942b166cb914a13a1b614dc86e422f845208bc18549eb87d627aa318c0e101ba3b52317c3f509e9170e31885c30c5d28462f5865326d927ae07989ea940f187cb6c43e3809e0f8c03f4a039fc2457c8b1957f201528060a281ac93ff168c2c98b3e815b095c0564721827e1c824fec257064127ee06f80e31da127de146873493eb0f6c4ef49f3a69a126a4f8d38b01ad27be19f870893db3fac4ee901293d756dc8e949e987c2554a4f3c289051a3d024f2c0f308f5278e00793f4823b051ca2f811c93c308e438c49dd89ea12744ebc83113a74f349da49d187ce12d44e6c15709e926f6254899e93771d2cab3426986fe0c1c9ca8269004a577a3d1c33d0f4502de13480b6937301140208f50936b26d44dc821d041e42b24dcc9b52146084c86149b58422087c10d90a6935b42bc10790c4934f06b496080c2877b12a4a16944f0779075e10b95870f4a1e9c3a5877303ae049a4d0cbbb17d60dbc5a64819827a5634ab347f9a466) (ReplayFast.packedGroup 6 0x120c37584e107420fc42429443093a104c290800108f250d406c803b0d0e04e4054800f1dd6404c7fb900313f600340138ff4801f0fc4a21800e80770e8401f84e10dd6138c240849d02720fc4242944312ea02a2000c41307e21214a218503098a127422193b304b218c44f681ad18b2000425a803a84b3104c1f884852886115412c873d033225d64ba803b93f6003e007803a8e7b35cc4ca8d7c815302a47f941ad835a41d2375c4e1007e0e8436787092bb214546d443a1827200fc58884e10dd640341d0873d011a5d3c280473dab8a068a1d0c03f090a3f8c09e80ff093a20c43a6874102360b9c3a584e309be2774021803109023cdc6cd817d204e0654510873d07424502375c03f09c21b3c384837706fa5764b7a944d0dd52c4628a803e93bf5674b0e81a48e7b0dd44da43a19c3a1c42132c3750d5d09668358e1308860992094c183237a5e543b582b11c35000609480011e22436486a82591edd04a679f9155228e09647ca400195f2369c10e8129000205147738fd91e9609660db80830e7a0312000c5870e3e000438887370f9a03140db8f848253161c7ee8f2d02523e240a28b10835b3cfc7f597cd1f2904a67ee81831e59023e0478500815309640218efb1f5a41d481f9059027a20c410e80e3202100ee09f80431f823c4487690d5106203840c183df0ea2383c01d89df05ce41fc10992032151003e072813f0826510c0078f3f1fd6060c0d6400f81ca04fc021944308562be4209821d1c46389c7738fd907be1c7438d87110f064aec3e1874b025200240078011015256541d08253055e3ecc2c991f103ea3eda713c13f008620c40c187512bfe3c9a711c0e5027e510c209842b1c4606b47734e23843a039409f883113be1d2c1ef876923fa3c9a0d6c1ad1c431da43b5874b257656bc0944e1d87be459a70ad2d308bd1ee66948c4917ea1ee468d46219df2188481c4e0d92f60c72700c0dd035d16f633785bc930b261436d4de78c8e379a0c7c68d031d37d609f812a865317bc1944d758bd65afa69fc20d27c1314609e946294870834ac041e78456079a213c221084d0a4e024829288131024bb2441580861052016c3f1005923fe32d933a85b7196c16d445b8c0e34fa22bc74b106111460fe859318a107860bd81791ae900fe0f0803f2b4613ea01fc1e106ea00fa132d06108b6416201fc1e1148600fc1bb916104ca49ccae242659fc641ac0c28a1f19e2409c0cc8e00807f0ddc0cd84e111fe384c22880ed08ae11ec9d98413007e0994ace403f9b5635f479f90751fd600fc8de4a4383c20dd470649ed88864ecc6be8df51e7d07860f084fa92eb35f44f6472b87e203dc23c41e183c206544ba838e83c325d493981e12e9e0e3a0f0d1a324e611c44ba84e109f2177c0f08489091627c44c18687148616dc8b341e192ea13e42f185d524e6468c0b6872b1c2a09e427181bb2436013c28e81e112dd38569af96832ff60db2395c47121c618c46d5906b02721caa707cff708c23f024bace0f033202444ba84e109c6383c04880490d961c241b391eb033659c44d14e1381da490a4bac683295a4e2ca26897501ad383e1be8e0da5a6486a4dac9b505f138068b28fe32afe40326ffc0e5167d37d6a018f94967f086c59f4df385163c226c3c6610d5d1cae6c3872a9bdf41cc0c38f3c9bdb06549254de78c9a27c2411c319107e208a5fdcb31055e2e82408cfe32a9a40322b7c8110add290e5218bfa9bc348c491986b6986f159c2b285df0bb230da6ecd63d0369375e49694d89bab1824305852c9b9f17442eb82a29b9325ecb764dc7a0ce039486f4db9828a0462160cabb0bd636e215ec2c1057a01fa6e0c6750dc2498c258454fa23e153c82448ddac922142365c6cb0d3e1c2242bc8dd09fd163e2c788571f5536fe33a8728839701340e584068b1f163c0c181851e610b964ab836d049a0b9250bc04f2b4e0f1450b4dbda8f218b26ddc5e90bde0c826dccabd14962aec16e8a749b6f47d418e416b82d6535c0914db5a03241c479d817920512fee5fd8c9288eb0fc423a4db381ee15449214d2b87ea34aa699cd3322c936c67e9818520a10676a03819c9b5745447f34017802e50fa4ffc9ff064136061f88d809443038c510406f80de41426c6d017132b26546c68fa288eb03b423a49fb9dd6060c7ce463193f618c26d4c54308e1369e1ef83db2275369606e80e11db5368eaa68fc09b3b36741c54da183063c426ced7d9071d366e8358d999e6e060c7f142658c0209942f24d979cee122421c49fb81ca27ea6c9c17d1e45363e300827a9b1b060c7784d739e7e3fac83a8d732059361e09f814b1ff5002e06f800a9b0b122c4f84d8380d2019427a4d81911a13d26bbc94706d9139e27390ec88f70fc423d4c8fa512059a395cf370e563e32597c22d269d005ea5a801695db0a7418c4ae5878a25ea398c1232b5a008c8eb8958839340dc0e48fba8c43095c818400b8282002a0e4c1831e1904ce16f81c927dd005e37f8133002e1bf415493250175153e0c38f1a82674e1c09984851a3d04ce37f86fd0552490c2a7862102ae04cc27a46218e621bfc37e82a90c4245da12fc25f209d1cc637f86fd0552490c2a7943702670fb4099454f8dfe153a375c6eb2e01153e5768ae50dfa0aa42a7944d1aee35e459781630702)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34e443e88a700fe08b40dd85b510fa0e2428089cb0bbe10442078e771aae0b9204dd4b5271e50dc1f38d55002e513468b8ce9197e0ed404d81931665026e88a850106fa322204ac0951176257c04a88bb0376026c6aa8981032a461204dc09b06fa4b9204dd2e50b6a025445d8c3703760e1434c809b032a064c4c08195299e17448d18481264a5d3c30e85dd0a065b1c22f83af02ca069c396831905821cf482b81f1044232144fe86c510ca219c4128765031a2884b558c2783fa0dbc5cc409ba30a025604d8193032a0254613943707ce386c9af826b1a6632b46628cbf198619c4bb186530bd652ec88d84ad2001386e3848c6b8a2e5eba613c4ed0136064c0dd816111660c6470d807f133608046bc43b9ac2a0eb4724850b18ee14a4635409b81360ee4bc0870891e314a461382dd16f9175e2948c268773026c34f869910fa140447889ca813702541c481bb25ca50dc74e83b924aa291433285d10baa175c2ff93070dd24f3c36d809b032e55ec18c409b90fa0694155809b12f60c5c3274e9d92260eb427d8501090a177c73b8cd8812b0df404a819503264b9474dd43707ce34cc656900d22ca12b48a54e579a4633a42948cbe933705c40b6898b0902250a04ac87d1cae266c04a4e5786fa231a04ac37d06f206ec04a819725ca27446998cc5184e32fc66185eb05ba1404b458b7c812b21f40d284fb090a140404a840f0632581472b80d693fb27f48634e97927e24f2747d2ff1a393a0e46d807e942b09ac50a95f886b70d6c1b64e778baa176c202901a9ce3084410d90a89b4b369406d8f589cdf08ac18c4e6b8c8a193445a4e6780f601cc23c42c3858641aa72dc6450c921aca4feceef211227f478c472f842a086c39794c92105395e101802a9c5712541f593748267025c2f281330055386e16f94bc9b4f0fbc41f4da1863219fca5e883f0c8e1aca6bdd25d1c352dde144820f0f352bee1cc944283df5ebc6d381ee875b0eb455e41ef83de13ea489c7092255214633a93f683df07bc6bd8e2a875b2a942948a9683df13e42ed85e3264a2ddc6bd898b2ce207bc8f5807b075a124c489864315f507beb88885103de59da5bbc171131609046d081e309f24c942ea8b769b4305b4b3884f9264a38746d08709224936863308da11bb13956bb186e0990b17c46424e538662078c09b4e51830e4142727c3312e8204da715c6690e5a0cc409b84930cfe55bc13587092e2535ae1c38e2b071921464288d6a9c9719c46774e498156323271dc67f2c4d0b061608ab69c73196c16787189c6f2914be880ba9c674f74190435186de0d42715c3390e1138a632196209427284c81c4e278bd617bc51e4e23923e28c270ec405081611c270dc27d0e11385607994069c23081c18c4ad1829e2b42707d17d0e11370e26984cb1a15369e93b919a87330fac1f28398866f0cdc19a807e9af74c946bd84fb2ce213e42058dc329fe51126bdcd7b1b4d207635e881c8ae7476c2b94da98a0e32026b9cd731b5137ce5528a97156619d430a85f12975376633084929b4f41948ae853522ad35ee6d38d7a9b8701ecbe24da9a0e245a429a91709b43239c1d64d7b9b42419a6b9cd731af5369e298853320c5368629b91589af741cc29b916c9ae714c4299906e9ad72aec5438a75157a292c62cc5f705b92c467f48f3d030641ca30dd1770272186c599417da0563cf40be8fe8880f02c420342bb857603946ec4a21991a028c5984a0394060a241468ed2940737cc76b49e793ce3ed41458f4493ff000c20b8d7085e721c43cf887325c207548c897d705e527ee2fc82370e3127b600183df07ae3aaa4cac13903ff07fc18c4975866a0e3a4b5c5df12aa140245fd29f2c5522ee024804f08bd1bde102802a863b1bdc18e48198a124df23dcc5f70a0a217a15cc28d05711d1e8cb87da8e7b1ee45cf44e382ca1c62069cc5f06de2ec201dc03b1f8d0006069800106f64d7a204c1392f9d04a62f582dc81a7000439e84e309be0de41b981291c2a509406988bf128e08a48d18485090210244af8d6b06d91cf6000837b06e61cf445d804909be138c4a880d701220254280473d80020de4b784371a2c241ac2999164852717acb199490825300041f8944724e600041f88515288d00fe323831a80030004094803f0d9e19242ec86f504cb13843844129800204a48c7873d1d7e0fc401f94430aca15a42da836703da3b3c93289fe825300fc00086490e7a3afc1f884852886000c2b286450a0613143a381291d9e35ec1b883df052631641328e108527376ca2c8dc282533afc1f89443000600d42ec85df1d2e0a4ca37846708261cac72d8ecf1af638446e1858707be0514094474780023afc1f8803f2886159428184c509c212143a38a0318b24c4a3a3c5651afa4c4a39ec0010aca13842db43a185d241fa000c00107ea0e840b081bb107e0dd44cb46eba16a0a241468f668c6343147fb88191f8114863a38fc08743000401f84e107421b3cb578708874300041d09451071d0e8601f848307421a1c09c84c312fe05c41e389a288f7259426143a18272067a12cc41101ad06b6076847a81530e4c1eb83ba8077060c78b40279b423f02007c41112d500061d083f1000200369929638800300fc1d08001090211c4204847b00c6120c8c281711345000601f848109c6) (ReplayFast.packedGroup 6 0x30cc5c493252ce60b72056c66102ca15940b8932527a624b4166897b081e59c428180ad0d4218741e2946e815b0ff4056929f2e4a31146258c49177a033e3048bf2815b21a443b80cf1a5258542968c42801b00340568017156d003600685cf015900de37d91b6801b0034b4880ac801b00dc6c1895f015a005c01b82a904d6003499281c7289a33a46908d81190e512c68b8653190a142c363886510c6217441289f9047a0adc242854e856f547c12f423da89a345c2af8d21188a194c35c8671138227140b287a904a60d943cc8bf1059e212c1a7847d08fe172c11c823d04761c3c5cd951f0f2e0afc87482b709b51ea69c3836c8f33157c1b28bf1059e212c1a784ab0b9608e42bf8b9b03e24a723b0c55f2db91d1e32994b727851c563368e4a8e0724b40fe46cb859e2782162ce3706d25872056c0ad2f020b12056c2c502da145c3328c6b06ce530c47380ac858b00dc6c1895f058a29d41628ab7157617ac55e8609006e09acb0b82dd075a292c992840b1b0249ba1dcc30f05410b1601b8709055200340e382c5006e4c9415481c7001a0ee48d18485264a36043848d9a8d431a2430e864f15ca11721dcc0371b021c2400683b922c21a6e2428d9a82f3349c832902502f23cc2313cfd320a205dc81145d78cea19cc673459786de1d1c41a4581a61240fa15ec0d5057914b630493be87fb2e6c5cf83fd171111ae33a8615247a52ec43786392e590af631282bd273911967918e512251112e1a8895528e90d463ed919706a10ff65d08b7d2eba2dba01bd38f006d0b2644c90f4858b2c446f7848522e10ad63248580831f5c0c8cb834c81d736c489440cf990a4d949c18bec806f033c35286ab006e074c27780ea826730cc2eb8c4a81d7003406786a507ea00dca1289470d560e2c4af85b50e4e0db2067c037019e0fc49929446819f00dc00681330342033c8dd85531029033e067800d0266068406a8037067219fc0c7942501d619fc19c85b509da361c4a387bf06f6567497e91f50f620b02099c0cf186e003419c867f031e5304099418fa84a01e41fe4133819e30dc33f8339006e0034a1285b52d8e218409982c106724eb4205817102da5b1c61b867f055a16d427691a3260a251c28184812c920b7c49e825f142e3a3c39e82e50c120a4a099c67f06f6361a067c3390cfe361c067869f001a19fc35040d78122035a085c4ed128d033e33f8037001a50942da895f02da05c44aa80d7239e033c430838b1b3a24dc6bb836d07ce0fb413782bf12860b0401494690c4e04cc27b8daa81af03ac0cc8aed01ad033e01b800d284a25540b8895f0cfe16d48e78861021616d433f886106f60ab427681c7260a25444bd82c1019e59c2085c37b055a03c416282c905822374067c7030a06585472b88eb052500de00680370d4a1aac1c740378672112c15a818f08d603cc00680cf03421e4408580d900ea0e3c34c83870d9650942da868d12be468c0b88955260a27c428184810e4e25ec16f831503d63a5c7d889b5078a0a84172873d058259cc3628865105211943068037052511965d08b99172e164cbd340378c1a280c4f3862903063a3c4dc803705ba4bd4620859703f9063e15a800d0896033c3c880d92f5659e41d79745186e0684221838f0d320e1c36594250b6a1a344af93252346533c98289f12cfa140c24087270c0a187418a8253031e26d4172873d2ce61d8438a86c51a32219442e81b5104a45fc3b4876d0ede22ec3dd8799008a14ac296871f0cea28acab4922e889700341c78699070e1b2c350844b264a11c2225c165056a036403a8077001a0e3c34c83870d9650942da868d12be4c940b8895513e21c9c982836d059a25ec16f82532ce2266c2818481075e35e44d389b52e423ec423281a3017a112c6748d2317362144622444b91d61c54b3996150d8a219442e87e913f21a6c1a785cd0472112c5be469b986623c4625446583320c543b08d19036a1db43d4832d21823dc487c828d08c90ad6006838f056a4c94acb431da84a0c721fec15707fa1a6a38acdc72202419c0a5832d250606d215ac4ef001a5094276807f038e208c006838f0d320e1c36594250b0227c48d1848115f2140cb6384430d4205c40b68a1f0c9e4c944af820b0b6a1a3438a872713360db416083af142e094c39e8c850d8a219442e882522fe0b9415a819913ea0c640f888bb036a410c82a920913b254144df48bb8ed21db43dd87a9065a44046ea852b0a5a19d4b558c27245d0ad60d183150569208e006838f070e1b2c34c84ef0d4205c4a12858113e2071c4af84ed00fe082c2da868d0e2a1c9c4c5899b06da12046bc82532e42080406b82c1056b2be450f87611a3206d43b6876f0f521e6419682b51e16060c7dc42b5856a279c0c18a028ec33eac82189b920aa4bd2350d4250b02003a34dc1570ec20a0c1e296e485cb33a46919471188a2e6c5f886770e5100360068383287e0b9400682a9070656441ba935f038e1a6c8c284fb1226121466c83ac8d3756441548d831aaa06540c989811d35071e9929407038d1606326895513950b9619c800c801f19fc280800f260902560208580801b02541f8800c831b0a3414890a4813717646238466812b026c04a83f502c218bc0dd86a11a7206340c98822831b026c04a83f502c218bc0dd869b0d42)) (q (ReplayFast.packedGroup 6 0xb061a582d705810d2e056834b146629d455d8abd156e247c52585f9046e2a9433a8497075a3954235887302ca103a24bc2c105aa02b43348abb157a2a9433a8a792d8e26141f28ab5263a13cc33f826a88d72a9455e83ad08d62a5a207d241152e2af455b860915762a1c466855d15650d2e0568a7506962ada0c7c36f031d0d2e0568abb157a17ac16e8a4b015a2aec55e978b075a2acc32c8df285830b0492080ad157a2a9455d8a610582196c33a8a87230a17dc1d68ba3152d0b060b98165015a2aec530865b14ea0b3c16089fb14650b060568abb156e17ac0568abd154a2aec530865b0cea2adc16086092f160eb4a5d42e5a4721f74432949083df104420786a7005505be0b794c0815b484c05641b3a24e4004253912a826709f4ad68065037207ba05cc5ed036502b605c8c4b015a11dc0998517186619d433285b504d63114baa887310e24b8440b9797188102e605684e305ca24ec59884770a2e003433284970222124c9a6826b0b762fdc16780b91a3a233c68a40b99a46276c249839b0006125c8bd868917f6193c26d80b923ea11c451088ef1e1d0b96056893b0a2e00343328497092611dc9a684e304d616eca6c82e506de0d2c2eb8641118e28542db92db2cfa45548098f3f22de12a458e46418a2e1a043e2851726560ddc18c82031315175e5cd8b9917122df42d2c59b0e010d2ebb1800d09260e6c001934d22f61a2457188d917122df426d923d08e25c445b98873014635bcbac42e5815a145c0068665092e16eca6c849308ee4d34271826b0e2a0d2c2d282e5148a4b6c920937306ee1f140b681710056080c18c45bb8a2e0d9cbd745a5815a145c0068665092e124c23b934d09c609ac38a94d906960b949af847708e2199428b84930d024cac1bb81ff2316285489842e58a2e0034332849729b24d7c23b97630cca145c249839b04d61c5491782e510e64b84412948f0d0209ac9958377063207c4b688d0e869724ec332851709260e6c001849722f61a2432791fb23ea4cd40dc88ef06960e3a271c5b501590d2e33284770a2e5d8c6bd8e6b0c9e48bc8fa91fb059a0b7c43780650696215a26dd2410a2a4dcc48d864e857b19d490785f110ca218ca5d8825102e0af223ec689040e5cf222fc529076a46b21fec4e323090af62ca84db2fe108f62cd8a10815b02b413582bd1a52348c32985eb0d822194414823d1a3a166cbdd423d857a02b4691823d07fa24b4694826b0ca617ac3608865198a182c5fb882925c2117c68a43fd93b6092a11ec2bd1a52312c056826b0ca6348c2f587091742183411c892d047a05948c292411a4e33147248c8d1d7a4a3215ec0ad04d61c5438483fd08fa348462294710ca6183c2dd82dd29762e6c72b8a792d8e0af419885a48b7717c4688447d87fa02b4135871508fa30cc62481fd09e717ac32986090c7e52ec4328863104a205c279447d87fa02b4135847d19da346c2cd870119864c948c28c8b02ca17b42968b9f14f20ebc40f968d2f4d14b61b79753069911f630483fd015a09ac38a87090ca617ac16e94bb0d82219443188251052205c23e852d0b76339c2cd97a68b77194c2f586c110c6205c43288250c1252ec29484f3197a0cc453c96c70b4b0f9499294472c720e3a296cb99171213ce2cd881f09b71294348447d815a09ac1fe847d0c12339c5f0847f8b362fca23ec0ad04d60ff423e86530bd61b0443186090e2a52ec35d87090a5211fc15ed3252346102c8c28a792d8e3174027888d07ca58e457d91eb057a0db4037447f97aa32f4167892688fb17ac16e86092dfa136a1fec0ad04d611f46748d2108fe24b44e383fd04965d8cb908b2d2c2d11fe67489c71cae092c49683fc88fb02b4135847d18921a242f589310c121594b0b8133230a1cb415b847f177911f6056826b08fa24b44ea8715001a2fd432b8729173e1b6c8bd824b0b224d34b0a9219064a57549978e1088fb02b413585eb05ba1824496847d17122f8436d847f8b222fca23ec5eb0c12585c29482dd08fa2d3c47e824b17a911f634486530c7e218c40b85eb05ba182438a961708fa1874b6c824b172e529424f881c88fb17ac30496170a52194c31f886525c223c465d97210b464ea4587445f8db64a642c8823f0b4902b619c80ad116619fc16a8669056a4c12056c47f015a003423e8d2328e233a433f86610d661644380845f197d11f6006847d19da13cc68d8d290b221c04661845f81aa473c46d91db0b7624941f9845e88fb22cc33f800d08fa03346258bf71a3a0b3cb0c86070cc2003c35981650b224e8223ec52d0b2217ac23e863f0a9f219441497a68a5b0034279447f8cfe003423f86632e7a0b5492b93d288ff22cc056800d05ca1cf423f80cd18962e845fb82390cb608f40b2800e88ff0b94296847f09e71984906447f8b2211fa26dc5d70bd60b745c48b99169e2dbc2af865b0c822194a5d84ab28e511fe2eb85eb08fa18fc9a994bb10ca218c41288290d6e11fc6208b612d7607f223fc5d705ba2e245cb8b99169e207c255881c88fb196c32c8bec815b02b419c88b30aca003a1fecd23188a2e6c6df8bf0856f569cb728205078a25ca11ec5eb05ba5cfc38c40ad867219ec00686610d6616cc05688b31c22081c09784f2815b19ec00683390cc21acc2d98591116602b46748ced19de) (ReplayFast.packedGroup 6 0x185c9b58b66848309042da921304a230fc6868beb16520b3c11b865b0bf20ff2128c5b524260db4178852f04a203543128a792d8e013c1f283a90802473c74143a9ac72511c6b54251a64a0ce445985b5242603348c2816d02e2468c9e98503059a0b7c128860312a60f12120c5b504810e861d090c480d701e445983191b6e088403583a887a717a42b74241a38a090461f8beb2f162e5411c8d0d0cb60b3c68385eb07f909068e282f1230a4c9419c88b3048205c40b6978b019a468c9e98503059a0b7c1e2c1650af1090630e867b2db20f4c300817102da102c30e91ef0482262c4b983c5128610ac22e45798af231846a78c0d17664cf432d89e08af30594b39857918ce2ee46a482a719565c94bea887e8af30594362886510ba4b8441289f90d42196437b86770c0e164c2bc9489075e0e6c4a146f783fa5c945d646a198a65c945d243d38cf60f4c30e8171081603342978661260a0b7c4b983c528de1a8235bcf131f864102331c24b11aa18da320c6770ce2351a31cc6530cb62f9a31bc6892dca569c1e286f68b6f1f9438997728b675dcc9c88b028b4b4f5c9e193b7161115ae30588b717e615ac67c42f5813a060c17a827885e3003405685a5037a0bc44af45a582e602b22add4d923d601ccb80450b9b56530c6da425b8bde0abc11a825a89fb168c6b340ad801a24d405644af84720dbc9fc44979aa235242cd8d4e88eb2ebcb4d43d3878216ccb7243998ca61a42125c68904950d2e303859b2da215e40f883af0fa502b600691c301590af6440926a8577190433182cf17c90aae0f893fc8497281c12542a3844a48949e140ad801a313400680ad05560a8c6838d0d1a02358c15d86671a150aee2f582bc85470aac056800d057633fc61e8d050cce34242cd855f1a0a32dc9928c810bda5e9c41c975b05462e4a15dc2ab015a003433382bb187207f461d85eb0ca6166c2a787eb264a305a15dc2bb19f60c8c2af865319664c9463e96dd05462e3a15dc2bb0bd60b7499282a317220d2c5b842bb8bd60b741518b8c855702b415d82ab1a92338c6a786110ab635442cd9783244620f46a79325292e32aa155c00d015a0aec155866718c20c8c3298cdd1a86157c9928ca52dba0a8c5d942ab855630c40fe866718ca194cbc188210e264c943f58c228557199c1e983992496059493a83f908ea0a8e0de942524ea492c0b681ef0bb6178c06b820305560e0415144758bd61ae423a88650c7e18e4329971d176d11d641296c32f0608e45db43d38bd6358c6a386530d82219441486290b4634c21ccc5eb1ac6335c67082bd8ca6166ca5886c0857702b415d82bd07320c8c66d8d412d321c021ccc00d19b635041da852907310af615d80ad001a199c15e8c2f03fa169463142bd801a02b415d8d630cce0af424b83d28557143c93a93251316155c2ac85e30bb6080c23a82aa892f2ebc38043d39ac60af42948d452eaa21c440b88730cea0f4c33492e10a1e5e5c69743d38a525d5443988290cea30143948bab140a143c93a93251316178c2ed8c9d0406125a15eccdf19aa0af41e9975510e2205c257832506625b2432b8bdc87a7157c2cd86750d7612ac25283d317ba0cc4257c9872496143c93a932513160fe42f185db18e617b406b8b8506de08e48c140d784060a8c06b82aa87a70b3c42442bd8b36261c33a93df0af20dbc9118b85107a143c93a93251316178c2ed8c73040617b415182ad2d390aee2ad80ad05760af46158323247a194c43787130fd62d0215ec1fd057a1c042cd85b6857b07f433a84f318590aee33a84af0646194c15e86150a5248f4b0b887110de17e42fb88170e264f0c281967107a612cc1da9153222e0dec1be837721ae417487e87e7057512ce9928c98857b194c668860f057a3322257c00d0cea358c2f5850b0a5248f4b0b94bb10e621c443784fd0c6e196441287ed0e265244281967107a634b41da87012a0a12bc8a984b3222e167c2ce837b02860df486b92af01ca4172285c5eb05ba19d435b855f09e62e0c0de94250a1e49d4992898b07f2178c2ed8c7104060a8c28593b7057e2194bcc8b168d6f17ac16e8cd316fe194c31f886510ba27e40de94252496143c93a816513160fe42f185db0406235c15182bf16250e660de87070732454a2adc66700190e666bc83d322f20f441cc855a815b02b400646a7840e4ff2331c64127564fdc32d8b528c8317ac91882dd0baf21bc3898b6e8b6f0c8c616923d10de1c4c9928c1f0a165242271c5eb0a160fecbd89239083e02843cd44db981e165c5da4497a52e5ec2235cbd90e522e02207cbdf2e4e2e1a056c1bd0d1249d42879425120208144c5400d815a52d405685cf0582103c55280ad001a2adc55a8a97075a2aec2f5826b0ca65e0c41087130d81103ea2680ac85830b042e780ac8583484c160410f823e043a160c2c1270e02b21d6c6fd272d0b06056938f04d65ab4a26932505822fc45fa8bc717de0d2e285845a8583513499294b5287e45dcb4885db02ca13e428182c117362e7c5b9845b17310b0632b82c1188a34846438cbf0ec21e82160c2c11892306422d81fc85830b3cb9287b5253e2094434961919da330cbc18d1a815b0b048e082c10b7602b453a8a61059e0b0455e8aa50cea16d413586570cca24ec23b851714660eb472a82f31565))) (q (q (ReplayFast.packedGroup 6 0x526445b80cb261e5ec4bbd91c707be011c10e80df09961e6a089cc5f05e2149449c887310ea1c5c08981fd08a21c02089c66105e2044c9928c20822719ec41487dd0a0e17b4a4c977b01725ec48e591c70b2213142e885dd055a027457f86ad0d660ddc13d40a184820bc40b7800f013e336c292893910e621d441487170cc24c946398507056d027e284865b105a206433a852510ba45fc3708617252248f4615897d0b922e04b908b1500e23322007c2f1001e34340b78c3f1a0e090465c809f264a320a04fc60b17e6586443287dd0a120a4c10e85eb059e1ae44d989b707f610648e583df0142027c2b58cf90be627241ce8113022a08ec385400f8482003c67182f11a9e04cc153932519550a9e6a482a71a9504ce12082f102de003c6718523264a338c1788d4f0c16319c35e852f195611c428383fb0bda04cc1b68b491cf608dc8dc923882670bc463381332e422ee2099cce3059e08e469e85ed07f6182c35e855d1392602ca9a880d0fbe5dfa007c00f05e204cc29782b128e20ff49928ca485631984291865b0a12182c59e840117e504ce007865b05e214240b7867b05ea0db409982b114322d0c9c480711a6d0ac6330840e8267148c32d8509019a14bc6308949129a2c043059619167a0a4c43284c5098e132c15882af0fba20a409984e30a2a308a17ac67b04820bc400785230cb614240b780cd260a0b3417a91e5248214540b2933d0d8e219442e882913f2127c63097251765127e330852f167a5afc26285910d5a04cc1bb96e085eb19ec33082f10a46196c284852f08e20bd42078ca52e422ecc75b96dc881f148c32d860b167a136c5f942f58cf6196c2848c611846182c2f59619167a1ee41498bf310ca218c26282ad0b221f7405c879f0d66472c2e885dd064a0bd2007c00f02de0904618898d05e21a3466e96190af2335c6b1849f04a64c94b0c8865105217ac4c4898d0a1231d443f97a910be16742cf81ab0352103c140879a8af3090466e816f186258644c6849f04820bc466e816f1862586443387170a1217ac007868d10be14e40d581a9098e5c84207d61910ba27e443288290bd60b3c4c4898d11d6103c31684aba49e23fa007c241001e337224fcb1b00e2333a007c16f048230c41678989131a196c17885090d7217acb0c886510c6217443387dd104a20a44fc8717264a31d42bc8b1b001e335c6b186772d6a21fc316849f095616742cf85410afe06ac0d48b7711921e6a2bcc237014638e420f81652fa5003e618800f02ca5c84207400f931e0334007452d855e0a4a26dc591098a482a24bc5090545112e36d859122110ff62db85b8875313246924241a96a11dc12042518cda194c5ff424184a209041d4932508950ea65f58d0d0cb62ca42fc9213187e0b3c11b83fc848311dc1d482510482484c1b682f10a4a14bc48943a984a209041d4445d9e6e1b3c79843a9a64a11dc909836d24260bc429783a908b9102ea64831886a3028c8ad96571e710aee61d8d0918fe31645c84251a64a11dc9158497048246140b2816d02e25e2c128980d06a22f9c5f48bbb134219b415d435186a219b42058c39031e2e3a205c40b19022dc40948c1688171824205852d1726116c5f98b8d0b22198a205c609125630f422d840b17e50d461918c3b1a1204a45c8425185e214bc8c281650e1219d429291a30a0609441a884c9181236048b243519782063c5aa42518a4a19d4128835109b6132462a44db89b6318a24bc477238a0904bc5845d85e246140b2816d02e21174686863917d6341c61f8b950bd61b2a22ec45d18ce304c5148d4f19562ee416785ed0c1a5c943da88290c52164431b849688bb142422e891d182230345e88b5909924dec2f5860d1a4a21946038829294e18da22ec50926fa196c431885d102e27e422e82cf2e4a2edc4768bb30992442469285910c6e2eb222ec65b129e31846118c652212116c205c5910c6e07f2120d32504810ade20594988483090415b85b508970bc4297918502ca05ccb3e836d0752112c2bc860917f211745758be917762684491457996462e3c682891f187111765fc845d164e32044228b9288bb142432d85b310ca1e3422e82cf05ba1c6411b8ae088bb2bdc60b977516bd112e225857908ba302a2bcc93910e61e342bc8af1179e5dd45ab45798a12179a225c5250cea09441a889392e12112a1d4ca792d8e0f941d4444b86da112c3948f1f15d2028c5bc444b98422bfcbba8b6a856f16d412082f1230a05ccbc582b708962fa45f28bbb02522d32225d18502e6059433a852508ba2d5c5e189170895117628486750bce2efc0c78b52856f09048c281732f1611742bc8c3d190234145c989b10c120dbc39482390cd64c3437182b7107221322bcc24105e246140b9845d2f1614249be885d13f215e4300cb8f1abe30e22bcc50926fa21744fc886510525e2c0b8816d0af2357c5b894990b22198c5c68593171515e6284937d10ca20a40b8816d02e6305c49594990b2218dc0fe859318691176178918502ca05ccbc58251301a19d4292845d06a3317c5d882cf06a11176178918502ca05ccbc582510a4a19d449c887310ea20a438b85790e5211745bc4579a30a05cc610845da9321984205c539080316441e2c4c52419094629286750a12196c9be882d10ba45fc4fc86e10b96) (ReplayFast.packedGroup 6 0xbc400780712426206443188670e2e205c3f68865104a217432d8523271e513404f83230ce2132496c869509660c941da89cf0b1612c204fd44d10521424291852f0c1617ac6ba8b3d0c5a5e2442f84c7099608740d5809f03fa4c94b56847119362ea475b975a813f0ab441287e9076a273c04f844f008a07c439b80bd05161c7c15088e2813f20943f483b5139e112422783ff2ac901c6007824100e2484ca26938f185e336c66a8cdf0d7a0b3c303859b0cae0d5c41e932510fe31ca038c00f04820bc440c885d13f2484c0388c2b059e5ab4b7c98052d2101c61789325271e513440c8863102e142403884c9048634946634071903221944148c7119a621fc2c98cca801f0904178800f00e22f4c04f8be517d22eec5f5850911ea17aca4882dd10ca21744338b4d105245fc38b8d752db604ca04fd23f001e01c45e28be500e2003c5f4824105e22fac5e985f70c2a142447a809f238a2eeca45829305ba219442e8867055a2d34414917f0e2e08fca328132813f2fa41728aea80e34c94120800f00e22f7460982f1013e2f0c5ee8bcf07f6185460585ed095e045204fcbcf182648f443987dd238a471c5784071a64a09041788509001e01c404f852301f648f4437871301420a8c5e640fb8a462f4460886532ed9027e2848bdf17b619d4292865309924d6c29c407185e21424038809f247a21bc38993651792028628493b6813f2f442fb807107f60bc448e85230a1214bc60684710c1619843dc86c50526069c4328867055a1f743f488290e2e472c20c85b9295211346ba8539013a0e6c60383af017a164426280fb0cf60fdc1a186b280e30bc45ef85090bce2f62007c24105e2003c038809f196e4c946868d0918b621cc41287e90fba19b430a85271902471c9878b27017a471461e859717260afcb9082a119fe4944682409f8482003c0389213013e4c94178881910ba45fc28480a10a4e316c9488c3b18fe0aec67e88cb2e422c92050cc2505e2206442e89f91abe2dec2848865105232d46348cb32932116c2c886db1961027e178881910ca20a465c8d0b1a0e5ae467c407184820bc404f8071001e044c0509325247a21c440b8873104a1854292867502de195c264910903961a542c88c21064a165c5bc86db193a0ed44e7858b1b8105be292867518c6329c2cb8115064502861788cdf0142336a089c24105e2027c038800f022614bc384923f02de132445685708397141c2b8416f8a5e11c491e88730fd2185429286bb0646329c75e9133022a1624987411385e2337c264923f05e231cc28391c5049e05cc1268b19014633340f68ce51632028c66681ed03aa59947828f031dda0df42428ef302ee3b7a050c4c90a4a4f74666409f84820bc40388ce3001e35446a782451a7901c6007824105e2142432d80710cea1494416881910c6217440b917f247a4a443708617064633442258b8080e3196c12082f10a12003c29787091032218c43388170e2e484c04f80710a4602840898323176619c4264869525b214ec1928ca5034e0e3c28a82bf243a1a5c84e411384820bc400785090cb62064432882910c6219c38b9213013e14bc38480710142148c3cf851f0c1617ac6ba8b3d2f12217c14983e11b86288c0d381ab055a08743cd88530719028640c885d0a46218c3cf851f059e219c38b89f90a121864b9280a12f120c8a050c5231032219c38b88651052196c28485eb1aea2cf4bc4885f05260f846e18a23035612aa038c81910c6205c038409f98ca318461884c916c901c66708cdd0486333a007c16f001e027c0388c3d059e090465b8615135626bc178852f261634140508113261a33fc93e887310ea209441487170cc2072c28393251901072e29c853d098a06ac0d4920d0b2220cc40f96bf0b86083c1d985ef0f35044e30a82cf014234145c997df2e4216445938dbb19ee075432e856e81430dbc45f97b280e30904178800f1032218c3cf816f013e044c28f885d13f2357c8bf80a110ce1c5c432882900e204ce29392910c2a14242978cfb133a17ac6ba977b10be0a4c1f081a7035606a4156821d1ad6214c3cd407184820bc4007881910c61e7c0b7809f0226147c42e89f91abe0284432813303962694679972100e22c8a0e5c8292db635d2099c81910ba45fc30a85270dc218f4433871713f2219441485090d1a180446985eb1aea5dec42f829307c206ac0d4821d25961e6c4838b8a8227090417880a1067230e440c885d22fe185429386e10cd6219c38b8865105214246ba977b0b22131433086b281430bc440c885d13f221949708c251abe2dec0508cb305e220644328829264a32c463494990b2632ba050d7210db62c342c893a9195d027e12082f102de003c04f80a102664c9417881131946141c69a86150a4a19d4370887310e221d43f4881d0e2e52a4250853882670bc429286750226165c49c88730fd22094414811502664c9430a8c9d16f20ed4a4d89cf089e17140f880bd173a18b2099c2f1127221bc3d9887310521fa429286750226165c16786150aca19ec9828133248205940b68171069e171c2e696bf089216441d781cb0b1904ce33d887310521fa430a868d12c6259c5bc861f192a59cc37296bf0c5a2c2c2c882ad26a24e741d780bd089d045649c88750e2e21cc41487e90fba185429285070836)) (q (ReplayFast.packedGroup 6 0x131400084df09020c8c91488b30632486c16f842103e208844b2803d0416096ca38855f0cde0adc16c82c50f020ae468842c5981a2ecc6a78ca519ba195cb6e42b98a4e11aa15bd1351f260ae479e406b82721a2c91491b10d16130c59c806b0a390a7e43e8259037606e4007829f054f1a2c8d8899515710a7e007813904b206ec0bc4109801e042412c42839f8240fc0c290e684cb4c9425e824f08c6126212fc6eb21a242a41488f6e84b718c41d08fc084b3024c1c7406b80d6118a120c58318ad08ee45a84932f0a12f20e6c68f2ba505e68c2850104b206920b7c68b0505042608494c68267447409991208183010414693308127003c06084f90baa13ec153809302de3e7c1be88431c1d05be06084f90baa05bc8be800f018259c411d416f801e030427c84110bbe0a9cb3880930e121f1c41b869f1345030600780c1054e024c43e82b104ca1b244c840c18a2e03040c982a7001e024c12040c181821b2436682db02e205b40078381284a25ac09c868b063a486c18c81a302de0f1cabd416f8c9e130c12d81cd053d030616d82c5056e0a9c0078093093a1c241c0868d0cfa05bc15886a504be1adc10f81390d6e27d4060817885b7145c16282a701261c2415886a9070d0b16153800f01261b3c5078708856f0adc15dc0ef038d0ade00782b70cfa0aecae2924103324aa215dd6f1001d0ade15380931c8d0ac641b800e854f04c4007423b86ee08ea149c3e90981096ea59802a849f190c25f42418b4e1c220d5c0ed035508ee09c868b0639072e34784d882f305e47f741c98d0e11ea0d5c455022505e67cd81831dd105bea6c8485097d04ce29a904882270f9423c4093801e5bd409c94b522ee484c94a944d0bba176443586fb0226024c0cf96f130025c04be781650ab62cacb05807505d65cec41b861b074e0ddc220848304f6097c0e4970f08ea2d4416691f92dee2d4c6008bbf2cda2f2a049c113001e52d4b7a975f0df621ac37691770bba513494a921302721a0c0d381bb07060e141be861b24520c646db94350c8e0b3482b84bf074e130c4ef84c5093611040498503034a0594099826b17e22f1c5f7845b17e904ce2a0910b10161ecc7bb90cb051a2302089c00f0df621ac8bb85d90bba513494a94b502725bd4089819f2de26004b8097cf0ab62cacb05807505d65cec41b861b074e140c19283770882120c13d825f2e1e11d416691f905b6045682481831e35044ea5a96f52ebe1bb48bb81390d060e0c1be861b063236dca1a84271981028639f8c50813f14246d440718a4a4f6449c400f801e145c17880a10a5e027c12085b5127605bc63f8b252e2211c403840a1801e4d7c2978241001e05bc238851712765c44332809f18d605e41be837706f604cc26884d30b1e284c24994d90e5e4d345a580a10a0e14dc581840b0c41028622e906520121ff43a88df4813f027c17881ab001e16d419181130a5e0904050893b02de1bec5778bcd1822211408a41ab85e21324178852f001e0904050893b0a2e05bcb88847102f3145c635837d0266418c797818722ad04ce28b837d1a3e163a089c00f0b9e003c05091c1001e145c49d824105e214bc0b7971108e216d404f8113064604cc6548b4700e3141c03841338c1616d429186750dc221cc3ee8133183e2bf42839238826719d430585230dc216d4394811512ba2c244b086e51925044e007851712760904178852f02de5c44238809f0992044c0998507223e455c1be81792986163a099cca5048a325a089c6570ce20bc42648241001e14bc0b7893b013e148c30a86e10396044c439887110ea30743c68825102e1c5cbc1869103fa1644099416f8a2e19942da924102da239c0b780730552048c92e416fa48217f428b8479058a5bba099caf5183a14fc29c86db030e096c5ad41138ce20bc4264809f0c2a148c370800f0a2e24ec33293250ae20b3c43787b30396195c089823705e60d3c648817b2c49044e7198b0681f711c4890409f801e173c00785b505e2090404f8507264a31d46388c6f0a4a1324089409fa64a003c1788241013d02869af800e813f027c264852f08e224ec28b97110142149407d8c6f02274f7463640fb98aa01c458a40a188e231d40388b1a813f16d42978c711276145c2388b172e2201c60518f30801f0bc40078071013e2fa4284944d17c64e3c5f28be708b64c945e2409f80e2003c12082f1013e51345ee8c05076a148c9c78c0b181e005c264859b229a50f48b5409f80e2003c178809f289a4e3c05085230646194c26492d9264a2f2a050c5230a1217ac4a28c03264a522c5e6934510c9027e12082f10a1201c4007944d17ae4e3c5ec83a917b501c6120800f00e2027c0509213289a30f46828cff059e45dcb5685db17264c942808c8102ca0fec2f6971c8143003c1208071013e0bc405080fb242630e440c82cf10ba27e4b569691300a2e3a07dc60b17e6586442e89f924265134089859b18760b3c8bb96ad0bb603ec5c84113a426586442e89f903fa0b3c8bb96ad0bb62e3407dd80f2e4902869c7800e813f0bc465b8509271e32d49e18865105232d4a268cb31962166c43f932518d101c60078071013e4e3ca2680a105e2350419183b50c2213242de8d3481430bc40508657099209149a18d2e81430bc46a29325194e11d46a5409f8482) (q (ReplayFast.packedGroup 6 0x7b40f5809305fd09e60638267035a066c00986a904f10a9618383f10bc2174c2b4959713ca01d43bd42979c160e5c73641ad818e099c24286a90026193482f817507e215a40d681ed2aa20bfa0d6c0030736031c13386a50d52004c326848520be26d42b285672b0a30a40ba8707018e1aa400995550d4a27b404d868d000600d4acb81ad01b20af46fe839700a22b746d64175818e121406382670d4a000c1cd831d00261aa404d864d0aca15a42b3905f136a5614614829703d608842b6800307364bb46fe8003006a05d214bc0c704ce1a9435480130c9a417c04d955529e63aea13cd28f02ba19341fb4227873a089a133c2670c92191495a426780261b64063401380265c2a132c0171519004e0638485002505d602892868027031c2b285670026150c2708c2907e217642ef851528dd004e19c86490c8a099c357837b002501460a282968027004c326805104420cea028c6490ad2191495689208027099419c864d0616099c17c831d0ba615942b380c70c92191435784e118521b3c001839b25da026c01a85e102ea0db413c8f8f13ea545c0d195c500a2104c07e8013167505d6152804902e90a96326830b063a176404d868d245a21ec74994f329ba216c726828d167e3622132c64d0c92191419c82670d5e178418586cf06b6031c2f085d304f21384132864d06160be418e85650ace031c614800307364bb404d868d006a0af469d94f31bbe537467892cb1b590a5e0a58dac84cf031c3528ebe844f17842e9827900060e6c16240c78672396c1138267018e0a944448296854b193403c83fc852f39f4063c2a50672396c1708565018e14542b940c78c8a192419c86b10d9e140c13382271d12396c2c880c705c2026c1cf8a1d2a7e0ad417282f4844f0a94133829705e60ce43268e5b111208b4183822729b20c7a179c2971cf90ad6559925315750a5e13385030672396c2c886450c921ac406382e10136000c2f0864d0ba615946cf86cf056a222414b83a700ce082c2b9800504f2104c1ad82f3023e22e44a583cf1d523a9429a8e0285e72aec5198ab5156e17e49eb860729610ad6322864906721ac41bd82b485cb085c73442b58c8a192419c86b10d9e099c72d8d9f018e1a342f0864d05e60b941ad82e7056a35c47038e251cd237a4726832f10350bd604d889505e90ad632686450c920ce435885e104ce1b3c172835b05ce396c6cf82f3063a0ad4063809b0d1a000c01a959d1b2a010494287ab06560ad4001803500824a1a195c32b1bf10b961b282b5063a099c19c8e5b1b3e0bcc34685650ace53641d08e091b8a010c172849d0952579470143a1a9b20ad404d8003006a56cc6e8439fa9a254fc44b4005800a37dc0718d5a873b15a49f8431d800a381a17ac2b50d1a000c01a92af1d610bce17a8af3042a385a063c31d018e382215ec0470082364215ac00307ba3ac204dc003073617642ef864d0ba615942b382f3073a026c15a82bd07e2003c8d5833f2c721cac1cf843f09c2047c614805108cd0af615a809b073a193415e86a9070a003c1d082ff2e2e4bf21d0c39d057a1aa432682b5001e0c1c04d800307360e7c21b93cf2a8a079427695ea873f1934199c48520bd0ad61ce85df28460ad215ec64d066649fc97e42b581360e74324864d0aca19141be8375001e0af4357409b873a0e7c04d41e18e361f0c2df409b83360e7427081e10bbe191415a804900c6026c28a8472873f177ca1141e1873a19140f086a9256e0ad20f0c00f126e0e7435282f300060e6c2ef85d3073e0f1c16083a1090a10ec0f0933712aa3b2c4ff850912d10f1e1ce86a50d564b721d0c00f073a0e7c001839b0bbe121408f8437299613fa1cfc39d0c9a159415e800e873b0e7c3248645073a0e84359439d873e1914324839d0d62003c326837d070a0c1c11687b725f90e761ce839e86670ccc007439f84ce0bcc2b28e1f1d120f1c72d839f264a15ca1cfc6492a7e0e7c73084bb05810f1e13383c71c3d0ff611683f7860e47aa1e3c33323cd0b960018035277a053417243b3867253ea1d3c43108450e861c19314873b0e0c3249381001d0c760a7814d1bf10bd65798e4085e713ac17042e582863712170c70705b5079e13981e685b7192432292bc83c307846ad8e0b0302377216cc331026d0b16716926506410ae603480670ddd07860f08deb030e356215bc2d523ee0c6434496d3061502fe05f91e885630d9400742a79ce226b214fc64b1bcd099692095c484b3086c10a9080812701d403c9514807b000400b400f812606ec01e815f001e04e434583350413130c28e84be833b57140ce4093801e04e404982b104b20824285425983460ac401e80930412058c19a80150d35082600782b1034600f402480e709be0cda0b6c68b1c1900ee0b6803b2fb243da0e4d0231fa605fc894403b8076411a0b6d01f208d01beb21806e822b04547e5410987ca0fac25d8643123100f601e800f021206e40dd81390d160c648d884df0f7d042601e800f027248a418c82df05c260040d18223053a0724104406b85d23fd201ec09326be003c04992dd053e05cc00780930712096401e8109037606e4035836c807b096414f8195001e06ec0dc803d05420134153403d81260e2412c829f032a064c0de800f2dfe04240dd816d02e2071c27b8265264a) (ReplayFast.packedGroup 6 0x407408bd0e706d6111408b8fc12b46069c1c64117834e074c22282830882112c2ac90eb022e109c21b8ff6822f05140888441088a0a0c0e990e70cd2113c21b8ff708c2045c256874121b21dac1d48f6f08aa27ca227c669093a113a225ca61001a19a424e844b1f82113e2308ff7096e0b54170444b82c6041c3ca89330fee1224a2884e715651106141844503a6439c0d390e50a6e11047fb90eb0aae129c530800d077a19a47e08933234608ea220d0e721ca14dc141844503a6069c220866906a511062ab8a60850711140e9843705063fda21fc0dd0877438c00a8f6e850711141738282886f0c3c0cc90d121523dbc15082910829109e2228283a3ce3f04ab38fc113a6074e87390cd02f640740c38f11034e0a0cad190c503a63dbc06e814b001e0b9c182897121d614cc6f241d3a92a5674007819920fe094c17381d31fed0ea62998e0086d714cc87542bd8a6a43fa151cf3d1df614d479c423d80964c420c7c6070479027e04f852f05e22a1207dc50f0aa9027e63b8a8506d6320404f80fb0752320c213938f289a1b0c63e8c7f18f621942f586070b3652ba07dca85001e063c0b2918505462c0c1b280fa85470dac64085f9031e05948c28c69150a003c16b8c1718ee027c9eb886510ba20a48bf82bd1906247c151929116e231fc3538c7a857b31f49c7944d057a5afa0c7ca85001e10dc542800f05ae305c21d8b03046e0dac6408c77013e4f5c42e818f13f231a41a786150c7a215221dca85001e0d941b58c8105ae305c63b809f18fa524442e89f901f65e2c5b8834d086f4e1c641442786d6320432c8c7886d716d463f836b190619b463e83a924fa21cc414893b16062a140078427182e09245b883290b4631e2213ca85001e0d9c1b58c830752063c07d43a9950a31dc2938c69001e0b5c0c78c1686d72a141b5800e857b31fc2cd8c7a831f0d140c7852f015a2a120c7ca85001e0b54a5a8c830656461423b8c7f02ca3204336818f16e25e2c581800d001e14249eb885d22fe219441482bd125a109c6528ca90752327a213c5250bce108e9489470857b0b546418c7d065624b463f82bd18f50bd633e82f48833132427e441594a2108c8bf841914ae105452589391492486c41b83af084e13845294427a2fe106452b8415149624e452487d118b65ddc52382e3149d108e409884f10ba523452a841914ae16d4529866d0cca145c52897971499106e17d94d8883350fc34291a50b9e295420c86fd14a62944a2694ad0bd6293c523866f0b365a04b5f4419a87e105452584191492132437e8a528833173c52a943f2ff6290437e8a5314a245dca26860508fe293a20ac4152fc6292220ac415189a295a20ac6d1234a19d452885eb0c12470c4b68a46881f0504ac982910f4a1d2c39289e3121d102e152800e88031bac86843ff8e7623921fec5f90d810fde3828d5d0da50f3e1338ab10ce22b621e3c66f09e50ef60a1941c8767194ca5c43ab82ca38e21d3c60d0a5901be037862687430afc9ab40918122582a1cfc52f058a0bc21cec3fb0fba52121cbc82905b5000e00188608723000c396435b8006361213ac00304e90236001808c86a7000ca07433b80065c3a199c00307550cbe00195be8657000c9e940978006025a18fc00309210c7600193208617000cacc429b80060a6a184c0030d390bfe00184b885f3000c8d442f580064c12179c00323f50b9600185e485c3000c32742db8bd65e9a15ec6090bd60af2162d7fb001d0af62cd862885731b84948867515510ad62f585f715190a960018726852f0d74470427b8c0e5d5a13cc165031d09de39288f684d329f41b78a5284cf19b4bee4227800652aa0f6c00306a5075e3048615153905b6459816c83a704fc0eb410987e204220d6c09d1b49066e072872082eb0d94729411f829e27a2085c4a7082903361bc8268818f1c1c27840bb9b9e2342057c8b31b91026e1ec83bc812717e44914051842e2432009c2170af5000e001970a800b0b9c5684003800619244b58069000a004c2a3897f286d004e009800512d60e0c95b400592d6143c002401392d63a5400182b9009e013402585651d8e376c71f89bd1d59001600182b9009e013402586490aca25fc6c18dd31352264c4cc899f0b2a55d491b40038006001435492b712d500164b58005256d000e16d896b00060e0ca778e5a800b000c1ba8e8c80070ce495b8003067219340098051060e286c063800502ba042a028c00529b20eca002c19b0b6a140c19c80030612004caaa864d06160014156809b0dfa03342b28a6314ca29aca798a670c1e3912002c0030672074a001c013070e0cfc06381630126000c1cd8005086e256407980130ba619242f094e104ee1cc40cd80058026031c32680af0666031c242809302ea10c400985e10ba609ec06380bb0d4a15a40f68dfd00060e6c05789b5000a104c04d85650ace55540289585117230a4a798eaa8177004c1c880af802617842e9809302ea10c413d80c70d521aac11340938026031c32682670d521c1c05782a5012502be06382670d4a15942b384e1185227b427784ed035a066c00986a901361a343268569063a024c1738307023e02bcb8b81e91c5e15b403a80bb04f227fc9268a8a84f3000c01a8296815f0bfc0f2954500fe02bc4974093835a066c009856904f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3d9c010801500223dd40f38f5f041a012c7a7801f2b4a3d2c09e806500d2019c0318e6304da001400e80b50826013c7c480e5030a3e44af188b91f09005600a8f591db6019400f802702463d2c0c18f7b00db00447ba804d1ece012c7a783731f02066c002402780220cc47ba401580223dd41ba8f7a8023012c19288b0800f519c9f240058022009c7b790e303560014872806d1fee43ac253807b207e14d40038f1101c2004486c84bd07b20b043fa4007802a0014872806d000e3fda00ac0271ede571400a87550ff60014872807b207e01b47fb813f21c601e421890d521ce0f7429b84d4802b0014872807b207e01b47fb813f000e04aa002d0e300f640fc0368ff7004e3dbc002801502ba058c7e090c52ace1d4c3a587ad0ed209fc8de907f219a5254788406d804e3dbc002806d1f82054408590e521d601ec81f8535002204e4006406d804e3dbc03d903f022201b407090e31e22022428d807b207e00140ab843e80db01b40138f6f0332407403d903f02ee2802036c07b207e009c7b7819919d64072013c027017a407403d806d012e3fda036c0bd203a01ec81f811700da12147e080272a9901b6875807b207e009c872814d0a6a38043b692c30ed64aec3b48733017a407408b850301ba004472e8e5921c6590c7888083014e02943f095d10bf608d430c96fb07ba135424e800c804f02f480e807b207e037402081d3001e43ac10c90e5029a14d48719643004e01b486290cd091a06d418290d50ede25c4abc4219817a407403d903f03a61214013964321c505fe968812a817b01ec0b280bd0341057e09f93e680f701ec87540c9801e105203dc00500f643940b080c90875042e00a90e28193032408580bd0349032687190d1032a3dbc03d90e502c2042c7fb800501ee0fc428e8a3500fe436485482a1095a0a4490d88d480f701ec1ba90cc80f743140858ff700f606e480e8103000a22740e690e307e643b203dc10b1fee129c26281951ede05fc02c805f043201ec0ac815f1f82431415388310c56087c4b8875121b243b40e187390482160c140883707a2110c064421984763e7c10c90c512e20c141c4421984761e5483f8219041a43b4854804d0de2438a0bfc10b1fee129c0bf90c502be08ec7cf87952b460b6211dd0d1032a3dbc0858ff7094e13140028fc101fe438c07b828300fe28d411e90a905420a4446a417f82163fdc0a1812b0ea61eb419382e7001e3e7c6d14023aff60032002c023000a05fa0c0c085030246fa0bfc023064a111481f409d808e00d41eb92cc800b00148714079802253c2036d03f004e1604ad190cc80470cd48624007894e43aa002c0f7000a071c7884005800e042c7fb8141041601e403e80f7000a43b4116883f2152008c80e8103010a049c3a9874d0f5a1d6419382e7001e059a011c32502163fdc0ca8f6f21a2096c20782e71f3d001601783250416042c7fb8023203a06547b780db000a3f0431882772a9900160858ff7008612247cf800521c9008e04e810b1fee040c0b281cd121e43943a684890e823f0429093b4800f0c94105807d02163fdc86a802321da0f7c003800f05ce01b480e817f0302289c8738485263d01b6017810b1fee050402181951ede036cac7400787be00bc0858ff70282082c0218007047640740ca8f6f00da036caa6958f01fa3f0417394c68477042c7fb810300db3fdc0e6954d21ca12147e0400782163fdc0a090e7000e036c7b7819509f5008e03c807d01ee20fc854810b1fee008c08180ff203a3f040ca8f9f1ede4344173840e8047042c7fb807900fa03dc41f90a9045a41fc0e0802f0282082c02181270ea61d343c187ad11ee09fc19382811f820b9c7cf8123203a008c04290d10e1a0a441c98f6f00da4362085c1530216438c07b8193032e3dbc8758fc1203a0404141817f010e434411d875b0eba1d0c39c811900ae051cad0838d218905fe80e8fc1002205fc290944321cd0a0e7e083d507e20fac1f290e521aa43640a48393088e12941db87cf0e82046408d827785ce003a11dc1672039042e6e6810b08360e22085cdcd218a041408590e7090a531c24790e505c2053c0cb8f6f05ce43448628389060a41fc4b88317064e42a43d2829104ed042e0c9850309f50046287823b207e0a0c1d480111fee042c872823b06d6055c4ba80148753059411d81a086d7143c11d855885f73a64062423b8a1e00447fb8169832613ea085c1bd0a1e13142ab410787e620fa04bc437071d0046008850f06d50046871852f0aa2152c87590e521ce050c253809721aa0f74090901d2a1e0044af48413082e5d3c7884097a1d6154487284a70a96439c04b8fc1283640742138f1103120ef204bc3a9072a049404b93692bea1a1c9404097a1d6154487284a70286152c092852f1ede025c80e8103010e00e4bdb874d0eaa003c3ac87bd219a19a40b4852b05f60d14221823b0159025e1d480f702b20f8c1058395009e152c873855121ca43ac0838f9f084e3c4401780db02160f84876842d16ea369c22980970056255c93b81ce884f10bcba743a9a1d6154487284a7028614bc86c83d91bda3dbca8784d5088e004450587f0871b24a4854436ba07e045c80e8103207e074c87390eb06d63c444018085191d0dae288852f207e074c80e9589207e0374ae28f6e8507) (ReplayFast.packedGroup 6 0xbe435d8c5b0a4e21cc75b91650fba1fa4415837d06ee1e2c226844910b2419c6e38041050e095217cc5cf158d0af641d88390f6645fc62d8a81147e29b411b82cf2d8213ea143cb3529b2346212ac71b0f361f0c12a85bf0839091e1fd860b0bda1f743f488291056107c98782872d3d035e42c841480e301c4550832900e22a8406b893b145d035e17c921314e22a8c15e85ed009e035c20a404f86de0abc02740d780e22a84635843f22ea4d7cbc08377048e176c06b42f980e2173c55042bd80e22a8430482f880e301c454f8363152e141422d8a9b057a513455142bd80e20af454f436380e22a7c6268aa3057b17b49098a7106c6105415e97a7087720ec1d0c71323010d8e0388a9f06de4c9c54c42bd8b22166c36d8a9a80e3199c9c78aa30c121afc44388830bda104c2388a970a0a283c54a867512721494416807110e64594065804d0cb6069c0728829098a297416d89ef15a20af2194c5b5153d0be62e78aa285cb09ac2938a9e814b48f405242d1804e2aea15cc6db1599099e25b867f1cc9081e0c493b482534c9454940499556012455281171562005c17c404982522ab408b8ab100924c9404f4129822e4e3c55841179556033e0678a5f14e6029420a8117155e1ca42da8266822f029420a812914e5033e052841514e6081c08b8e23155d029605282d115590296172832914be029455282b914e606f40678aaf0e0a0e84518874f154d033e0678a5e86530ae43048207022e2abc71380ea85cb092452f82e5155e182415c8bf285cb0b943738aa485cb0b9422242f98dfe06f40df42b98b22166c36d8aa8822f0b4455686dd079e0d9416a8aa70bd20ae42d1811685a302943338aa48573081c5578aad0b460b6a103c0a50532009a052c0b510de1c4c4398207082a0b9455780a52c32297a052c0b510e6081c20a82e5155e17ac304824905aa29cc15c8a3101260294b0b844e857302d44398207082a0b9455797212f162aa454a8ca1154d081e05a8873105218241038a7305720d8c51882af2f525c1404f42b9955e02d44378713040e29cc4398829238a28c4194919d14be19a411382f91af9081e304836f0472081c55785eb05a1081e1b785b5155a4c9c55340b5840e48c413380b50b6a2aba05ad21314e602d40948414840f02d42208414816b182422580a5057249f421d824b0db645ec103863304ce2abc54a8591075e4ff405a8aa714be027c1e991e503aa28c2052c5270dbe2a5453c96c701aa092c1f28aa92f16473c46d8a3100fe08642f787910542029418a844f86562ab2225d74324be149c554824b152911163048873088a105421d82b90a4e11dc54a444590e616d4556940d08830dbc9098a728877092c54a8c5b08750b961728aa9088220a4a4c809f0f0e111451842e590520b9436d884d013d11162f78673088a2a54052843a888b17bcb5f84418b3610ea172c5fd0c3e101428c82e5048e09b221dc5b51559094628282510bda182440488390a7214f4316862907c20534072821d277910de9c78aab155a01262e7944d155e0124554442d80c6536405344278b46284217cc68905f1108e2dc880f0a710d4632984c90a464b6201bc415087610b45af8423084e2d842648b67006e2db49ee8b62806f108c2138b61019210ec21b8b6b16ce19a42168b5f09921bec01b8017274a2b7c1a88b5a8877109c5b0842d16be148c292843a886f10dc2138b610a12108c216978916bd10de2138b610a12202c3898436884f14bc2168426887710ec5b6443f8a2e09b221dd4b516b910b6162841488472da42118a0f16bd108e5b48423082a003c5b4938f16da10b45b085250a1210dc42e917f25221c0a21bd36516c510c62eb8938885b14bc2138b69037a143c27287ae884f02b420a44238b6a2daa210c625057e5e4220cc641083108861108e6e8837168c32a860905b2101e0e883d287c71a14b9e43d99522173c54943d1827e4afc09542bda0860af488040fb8a9215342a280fa81a308e471c4011802203421dec0110de10ede008842087530044203433780220cda063c011018d0e36008846c86d7004471a434b80221ad21a1c01112290cce00895ea854f0044453402d802200b2147c0111be10a0e00888c484db00444c540f5802203d212dc011130108f600888c2847700444b742358022255a04cc011013108660088950841b00444a341e7802225020e9c011127d00ae008802a80ff004403f419b80220d0a0b1d387001d045e403883c81d752c422c406f80de03aa085c33320bd00460088331116500460078010819718246de40698a4a1b7449c842280cb45b45069152809f224ca06404da39a1b82024c50508b50046a128069009e0134024921b11660e0c1bf833900ca004400282a105161052034c1bd2849019644888a300ca0134034889709ea132485c40bd8bf20b7420a40b59aea1be406540a7a876125423184ba814b181c2cd834b2446025e41e862880f74034254914a80f317dc30a86b90a0a149c98b886510ba1f743f4917f23964c3c93486e10e6a0a3c31d973680db22141704067801e29a2031c4bd049e5e1c2494027804e31aa025c68b05c1009e0068ab70043000441b401f89c2005a00ec2fd063d00560bd95d680233dec00e80111eea0dd400a8f58803b00447ba8f7b06ea01b47ac4015809a)) (q (ReplayFast.packedGroup 6 0x1e602680791b5d015e02b804d1b5e01c473a80530f9601e63a480790326378a03cc0410202003c08c40718ac6157c24383531cbe087c02ec1f71c620c5418b82e080af01346d780410efa1d043e180531cea120474081931bc60404b26405587da0a9ca839477045a00a40e283331b1e5272029c5610aba0e8c1d283d5082639ec2a89638809b01341978e5f02ae0844029404da9b2055c2b1855f009a1c940fb80539c620c5c001404d865e0b9c72f94d5008301046fd8145029a052c09f8daf1cfe397c1978dca808301742b1855f0aba010473f81490286053c6d78dcb1cbe0c3c71881f70efa1dcca6c82e70606015a020c0411b96050472f813d1b5e04ec0268e310622000a026c1411cbe0154029805d0276158c2b0855f0aba07dc3be877f0f061dcc39b8753009a362c07481951d0a378c081870d025a020404284ad1aca39e4aef851d04a608ac5218e18809b1dcc0a08e5f027a36bc02e85630aba013404380831bc635947cf91e105ce015e0ed8e18809b015cad08e728083015c02e85630abe064c0cb8de31ce6362c04380411c6207dc39d95a0808304ec18783171cbe051c0018dae804f07dc718402382c60046011921314ea0b4455b85eb0022105401382dd1579009e9098a750022105411c8026802329841688ab7009a58644328829104a01042e58011146608fc2f591d5253a09ac0f896d125322ad2026c01114660b445308ab70bd62af4b0c972129ce153a020c01114660b44530921314ea2adc2f58e3902ca5c84bf9800c804f29841688ab70bd6009c71c40118022140c9098a75046e0b445308ab70bd638e401ec16509f500469098a75046e298416782d10cb64e2442e89f9069e05940138abd017a003400897f2804f1a140b28ab7295a4904543801f8bda01c40108027003e00f456d8ad7242629fc0208415009a5e9c41c917f18b60294bf182d0809b16442cd82b88083009c010803d15ae01c432f8ac4807b013400f802700e2182c2f6807b008200f405a80670cb601e41358131079e52ea05ac04d00f6009c03897fb155a340c4968aca807b009c17297e300790106013807b1142227c0268071016a19a416a82e10cd6010413580b92ff600f205cc60b0bda1b84065887310de0abc3898415049229f4bac86350c7d01063058527008251fc12840b580f6013435c8021003e009c038841300ce4674432885d22fe48f4556813108e21c2413582e51d7a1414123407b80f65fec02680b500e2089462d923d007a2a9205ac3a110dd01ee0268021003e009c038860b0bda104cb0b852924260124098883708e21c240009124809b007c0138ad92f72007c0138ad900e217b421d96be808f031c1a540278cce009a01ec0710a52492c0b980ce804f007c01080710c16009c01e84c509c2011c00685270a0a013431992d8808f1ae41fd860b0bda2af40558ab10a46108c03d92d90a7210a456783af0c6a20342c8867b26a220ac3f4882901ad00f60138661003e0084038803d157a011c2918ab105ea169c16a80b4808f2af403d83af008e0bbc55840b5815617b453694d90f1212641ce886480f70fec30584490fca1c4c03d404781562af41da8acf008e219403dc977158d011e33d86610c1617b43ee8829116e18a41cd859109321ab435982f313de4cd201ec02700e200f424e800d008317b42948675019648f4439882905b608741fd860b0fd2113406f84490762011c3ee878b10de1c4c282804d12ee22dc26581e0807b009c0388a0f111e222c5528527016a45fc12840278042007c209847100e22b6c16886bb0a4e009c01e80411d66091c439893901722aba020c03d00e2008400f841308e2009c56d82d10a4e19841fd860b04fa3764020853701722abc9a689391a0621cc56687e9105219ec6eb8449293201ec25485912c223fc205cc67d09f20a0c216404180e2008400f841308e200f456d82d10a4e456201ec0710042007c209847115b60b4429386bb07f6182c2f684e1155e19d449c8d03019621cc4378acd0fd220a433d80b9089a187c20a8859051a3a44417402795b60b44293860b0a06009c26284e1009a19d455740278a062b6c1688527114a22a433083fb0c1617b401387e50fd21f8c3ec880d107222dc20f853d2ef65264bf0862c804f149c1fd860b08920ebc113920d243601242c887f91271007e013801f0759009ea2680410d0646c4020868300423134038841308e2009c9c5841515960fec2f6803d09be09542618ba71082120c0b2833b059a487cb8e8a7c84ab274490d4027804e0b4455a845b0a065cea013c5ed004e131412a859b0cde5afc41e881707321a44328865706760b545354255959a4dec43288292d722afa013c68307f6182c2f696cf097e0ebc0138acd26f621943f48449159a4dec42e86832716105412a92130a6a07f4757975a804f19bc0134255959a4dec9098b1f10ba07f4702975a8083104c626847100e20fec00b8041289a095421b8aa484ab0954291800c84ab0a148ac84c915690106626826b289a01c45568acb1afa352a013c5ed0b3609ecb4696be804331ac332851707ee0d9c1b483610b9e16d4038802714fa2b64172802115b2019c450889f1476182c1e786e10dca2b0a013c027082611c41b3836906c2173c03883fb0c1617b415e96b90c525a7c2d685ab055a) (q (ReplayFast.packedGroup 6 0x20c013404d801639d473d83eb085e2794026800b1cea12047408e7b01e610bc0228daf0032372c2a88dfb1d0a12b4abf8e7901ba508422a8d8a809b01146d78e7b0032372c02685511bf600744eb404d9cf6002ca788e74808b002c73a84891cfe00a40058e750032372c2468e81008a35940268dfb0a6e03840c383d0809b002c73a848d1d0201146b2804d1bc600a473d83eb0082158c2af855d01ee05647cf807f05ce3a14105853100a238640ed87710ef21c943fd84d507c23a1c6d38d3f1c6101461058029006200646e58043008208b411582291d0e397c72180e30395013601480310032372c02185630ac2040c042870d0e9a00e2022c00b1cea242473d40319cf6002c73a802f12123592014c01900ae372a013c5630ac20f0a005c5610aba00a400588471cfd002e01485610aba0e8c73d83f1004e37ec0b080f700fe082c0058daf07be0f5c0268e871cf21df41de8b750ee6397c0368e18804f002c6d78e7b003a0064aa68dca801700a42b0855d00163a1c1ef83a2801700a42b0855d07460fd40ae85630aba017c02d83d71cf639e404c8e43001637ec02680f70efa01fc5ba87731c32076c0ec82e704a6095c1e48d6480170fd4020800b1b1603b422a80270e4a1da40da852f1205002e0ae80991c860fd400c8dcb00620a3c41f8e5f001638c2018c5630abe03cc6b280311c620a2c1ff81f48063160c17586a51d1500a63e487c10f061ccc02283d500be0f741ef83d71cfe39ec7438e790062390c0288daf004e03b40798d8b1aca2394ae882810516110c71895b100520902013c5630abe057441f8026806301141ef8e871cf60f7473f80311bf61f2c3a480191b96010404c815d1b5e0074a0f4045806237ec3e0874b0f921ddc00c8dcb008a036402c805c808b01546d780350f96011473f80191b96010c020806100e2390c10d820f042a397c7188e19110a0c4413a40718032372c02180410f9600d4030820b008a39fc02a8daf02ba0d0c73d405d82be378a02ac7c100a31d2c00c95671b9501160188dfb0f961d2400c8dcb008201146d780ff023609dc6dc40458abe00646e587c10f9a017473c80350f9600c46fd80451bc61d2c39987c910021ddc021804100a201cc0ad8e5f00aa3a1c02c8061042e084410d8e191c62390c0e1824105020a746c5890f0012030a02ec4a9015101662b1855d00b203940708e431aca5874436825303b23862028c7c1008a378c1cd80511aca0174262944480bb022caa78e7a80af129c74240518f8200c46fd80451bc61f0c3f9876b008203840288e810a1e3a1429a84d5035e12741604051898a0e6c281944480631f243c18031009b157c1ee83df07ae39fc73d8e871cf2058407b810716ea38c469f8e1880631f2c3a480191b9600c46d793b504ee3142018c7c10e9600646e58041006203f40934031806a05643e48777024600c473f804d1bc601446b287c10e661f2c00c8dcb008601040ca8d8b1ce6036c4728061051a39ec10583431c85014617385630aba03bcb0f974f04a6077470c81e503c614741d4404d8f8201163a580191b9601049f340319d0a1f043a580191b96129c00c8dcb008204aa00ec18302ee06146b28de32c863a0200cc0511c6200740aa80190426083c7438e43013239ea00cc01d006208ac2b1855f00a238c40fb87250ed201c46d7805d1cea39ec1f5895b003237ec07991bd1ac900c62b1855f00a238c40fb877d0ee6017473a801d02aa013473f855d1c32290c129803107c239ec74380990466390c4f582571ac900c62b1855f00a238c40fb877d0ee6157470c8a43003a01c43c288050f0636bc018805d1cea055402280410e3a03641b58e870b5e0acc02b407180ba39d400e8313061a0c7a02ec01d1ce605540288e31009a39fc2b185610abe15741ee805d0426083c7438e4307461f243e087830f9a07ec1488d8b04620fa473c83bb094a3a1200ece5f00a238c410885630abe07dc3be804d1cfe1e1440280551d0e00746d793ad0ee601b470c9507005200942ae800f015e2afa036c5630aba0ba40ed401d809a39fc72f85630abe0144718821103ee1e1440280551d0e04140a8805d1cea048c1f78137003a08b433f942e80bb158c2af80511c6207dc3be87c3009a39fc2b0855d108d014618a831700da0c3c0288151020a04dc0914051861e397c0268e7f1b5e4eb402887a7104e015474397a104fe386202ac55f0aba1a3c10f83e10b6101466d78e5f0aba1d043b9805124063862029c22303cd01360268daf0ac6157c0298dfb00aa121c24083531d02397c9d6818500f604741748e1900ba07dc0388e312f423a1a02ec1850e4a1da40f98e8480ab39d403c805500a637ec0268daf1cbe01ec02e86430c8e120c74081850636480c6278e1880bb39d403d804d0ac6157c24d805d02ae01042b0855d0efa1c943e187a50b7e0e8c1968e791cf60f7c34684b50a8618bc743407b8422085c7188e19062a0c5c036407980aa003c0298dfb009a36bc2b185610abe15741878e731c6201e40fb877d0efe1d043e1873728a636e41d18de30012016c0cc95a11b1501e610780579c860e047454055809a0152029c04d00a6015633483532759014e0268daf0082158c2ae80571d0e0a9c72180790f96014c73a848700aa0d4c70c82591cbe0ba40ed977123d1) (ReplayFast.packedGroup 6 0x449c003912501ee05641f8807f0416000c800802700125644346819b065a43da00ac7530f5a000c800810302ca001c89280f7001205642628143036605ac024800f05ce005403f820b067a0c9c87b40158006449480083f3225a073419890f68013001c00480151f3e000c25e84bf0c9644941f287a3076d00260049113002a449c1ee80032002408c8958121093a005489380032002408c081912b00721d4425e800922260f740a180070a5e14c4894912507ca0edca21820b1e4610d40d58f7a802b137c00a9023224a00660038f9f05ce0564001900101ee01fc19e819521ee443c1c48f7b081e014c8584015890a00f2004c489091a000c8d18062800f41448958031000e1214004800f08ca13e40e393252f8609b42ea80f126c50026008800709ba001c00484850ab2122488980032ce257d4ae48f7b08864d84237819d22523c8c23296408013001c24285592252122488984e920a200740ae912b0006400488d84ad002a408ca6180191c2a0bb404582350011006689480032002414409f8f2308ca200c20b8e2080131564079801900fd001e0df80030366449c8009051027e00341278007091a444c1ee817e800f4144008912908ca05ec811808b092657cc8924003800e04e40218003001200440018007037d00260df82c08007010c0228139006a001c828802d009a273400e8003062e0c4c88790b121ee08440a581b10ed2002439987251fa6006c24484851ef6444c2ac809d223611541e64003800e414409c802d009a273400e81570086011402881af000600263b587410ed21ccc0218045006a001c828957d28a6002481180c503323dea028c157000e41440a2800380063f4a026c3f1224900b601686a306a500b633f868d00860114003905121ee37fc866866102ae00b489240438272001c828912b0a5e14cc29a91252252449c1f88157139a1984242806f04ce0d4c02190f6803b0074892404582720bc2021c68d02ae001c828802d1bfe001200ec0e501c2037402190cd1e463dec234801c806b04e40228007088644ac01a81991ef6111c892911b07ca0f2c0df85432ce100d6022852f000e414401a8fd30886408c3138101224a010cabe40458272003409c8035000e44ac2918527224a01bca1f8ab0806b00d4245800706a60e2a01ac035000e04e40df800c8087039407080dd219a3c8c7bd95c51c7a1094219829a806b001c828912b006314cc29a9129090a449a003d125032613ec02281050326408c0de80f7008600c48938153091e531c24682e72226065c01a85871ef6001c1f282ff00fe510c17b820b1e4643dc1c480db0132047c8964007a24e0f7424e912b223641141c98447000e036c06f8f23019a4332022c0430326408c0de8031224e3f4c08481490202011402881190e86064c8118197009a3dea028d4431b2501167e99023224e44ac89481c90a620444b278749014e1ffc209850c8087064c8118031224e065c7bd808700863f4c02280511b26023428040519fa604048938149010e1d5c08c404d810e1d6c0b34045a0463f4c080912903921d5cb274043a256054c0189127032e3dec08280432252123c1a990f7298e0e4418b90b10422053c17391f5221e44943d18389064e256c04c87a507ca44b439281f92235010e29881bd001900c6018854702d100c609c8193032e00c47e98041890a13ea018c2bb204604047bd8087230e44ac7918d9301b60044024852305f500a60a184a9222644b41ed802f008600a486680410b7e534c3e087cb0f9a02a40db85750aee168422190b100620182020c043225a444c25481430052433426283db005e01043e687f109ae5c4c2d4871101c20dfc8284041805243341ed802f015206dc2ba85770b2a166422190b1277a00c6abd80db1ef500a61ed802f01c6087438d8711277a1f0c3e685bf0b2a02a2013c13b028201fc19a90f6803b4f24129808901ce02dc131827121220c2c71e88f905020a74896879d087a42c4889911b0382594ca02945c80330cf4be583068017009c00e8e7f005200646e580451b5e03fc0188e7b001639d402185630ac200e43a6870d00820204af98d64808300646e580451b5e1d04103850f1d01009e2b085630032372c0228daf01fe00c4021801d1cfe00a401c874d0e1a002c73a8e7b0abe0104221809b1cf20e5422a8d8b004e021c6b28de3085e590c71540418ac2158c00c8dcb008a36bc07f803100861c343a0800b1cea39ec1f589051aca081c0418e811b1610acb1a401d80aa01146d78e7b00b237ec00e804d1aca03840288e790032372c020852f035e3a143b484ad08ad015673d805700aa384c6c5405980ae01546c580511cf201346b2800b1cea39ec00c8dcb0082557c0ca842b1bc63a040c08e8480af014473c80191b9601146d785610abe110c74284ad077e1f543aa883080ab15842b180191b9601146d780ff0062010c0268d6501061c343a6956680a301346b280191b9601146d780ff0062002c73a80430ac615841ca80272b9212740288d8b01064ac2028c055001639d41ca804d1aca39ec74280272b9212742408e8101da5084209805080ab01346b28e7b004e03846d98dfa80a301146d781890032372c02088311c421d3440192bb1bf6579c0ca8de2804f00646e580451b5e03fc0188e7b0086110c22a8d8b01b6)))) (q (q (ReplayFast.packedGroup 6 0x2b6a053c009176902960048d508147002468240a18012336a04ec0091761026e0048d4e811f002462f408d80123502045c00906d902260048c72810f0024610408580122b12041cd2b28a20e1a040ca83003e2a7203fd325145900ce019802f04ba21e203ecd8725e6066a03dc071064501ce3798b4280e3007c547406b8bd61b1c433871710ca20a4291969f2d7e2cf429e821d07c2132cbca4063866200d202ec2df021a08ea02dc5f1158100b62f580ea80431a64354810a801316ec007932500420024546802d0b462a22016c009005a0084546805b082a19b449d8a2d055e17bc6f0836f242629ba02dc021005a002449a8011264a016c51683690bfe5c8415f842101762a2c54181f1151a166c6898c5a80b74c940108a8d264a0084004802d00b6013454486090cae07542d183d280b75f241b38009005a0084546841b1511008633291c108ee016c008802d004200240eb8a9d158229ec62d855d10e65d6449d8a3880b71c1428986810da500b602e8063005a016a031c05d0b9e2b5202ec5bb001d016e2e79325192e173c35f932507b2003c9928ca5001216d41b38299191a0cc409b97fb125a074420c809e80134c9400485b506462a3c016c477004100262da82770b76019a003c0070cfa00241c18019037206ec33084e10d6619f4149802c800f00241c18019037206ec003940b24ce07fc28e4007837206f4003800907065fec00784150032009c0dd805b02f206540b88f9f09ee017c0078997281605b498392031ac21b5c1468f4d13ba3d0a02dc009070600640dd81792ce205c40b64009800e00d40dc800900fa00640dd868b041100260dd8336800f0dd400c837d0b4e017424e81b903765fec41b8997000e499c02f80090a3a0884100805b13ae01ac7fd405b80b63faa02ec37500ad00f60a080be803304e40cb802700320a8401e805d00c61054007807103260b641be800521763e4c815909f01be55dc39d85c080bb2c7c0de819300ba003c0cb802700320a84006807300e201fc16c4071837a064c038807b163e017602e800c80f701c409a81bd001a065c0138019054200f40c9800f29ae0f8cb9e93fd0d1201ec039407f86fa097a03dc00f03a25cc4280918507f21044202802b2cde01ec04f807f06de149c612407f965235a461f8cb90bf65d6c3eb91c680f714942918d69199e335c6188ce118ea2c6c2fa86130b2a1af411c87232f1d01ce8c28073172a148c5c340738a4a149c5bd4071837a065c0138019054200f40c98063082a003c9fe8071060a0f8cbc0805280e300640cb8027054200f40318415001e064c0dd93af06fa05f404791de803b421c84d868f2141006603994d9001e00741be8375007a065c0c98027000a01c47c98019299209cc12989f71e7901c600781bd02720034a1f819300bb484c0388048803b064c09a8317061e01ec02e801c80f7064c0de81392d220c3c8c3813500f6080410283b7125a0034007805f29b2012403f85250a465cc4551802b0c3a0f04206407fa4060b2203dc30f02721e3c09b805f29b20b240078049001a01c62928523230a2a8a01ec03d001e0cc401e800f00e206f401a807b07c64ff470d407b807a003c039c317072100f6038819300e60e0c01e8135062e0e4402f94d900f61b5c0e1823d0a0101ee02f94d929921b5a01ec193037a065c01382a1082a00f4b4892130022461409c804900f31494bbe4073804e065c0388073082a1004187803480e700d40cb8027077101c61be81bd25f63874899406fae8235b2036c3210b2a2c82031c18d1ec60a247b54061a64a28f42828a2c80bf003c026405d85be5cd202dcd7d2a1a0c8a02cd3252e9d015e09c937f001d014e384800280a30a94026ca67009a0164329805314da014402b91a305c6140c532976b0b360e5c432405780ae0044026805314da297c264852527ba298a02cca6b08ee0142026c051009a468a02bd1c300a1013602891c300ce16d45358a670bd6004428a8a5b009a21bc389947a809b00440298a6d00a224e452f82e314ca013492f4055afc60042029c055287e1bf40338a670dfe00440298a5f0a06468c531824514b90156a1f86ff0022014c52f86fd00ce132433885cf14d6299c2f583b30b46298a029d5d900a3299c00f932514b501369158a5906de105407a978b0b6a0ce452f836d14d600d43838a67002260342f340459522007c5694043925a2b2201fc36d0005004e8468fcd21e6004c810403da166433c1458f7c8073055c13340358712009c1c5403181be0302016c19b1b4100a627684ef00fd009e1c28379000500760f7850080375ee456c4019a0563fa48838013213d0056321803e80130fd441f4007a3ea4cfa001c0071fa6000c8008009000e3f4c001954d2001002600782e70141001e89280152046001c1f88018800f002400181b318d60074024801520464494004801b000e003489591270a6244a4b218f23091a03dc0019001004e52d4089847922360fcc01440278012006c003801520464494006912b224e14c4894801d0222069c0c5876710d21d7c4fc96431e46000c0d981950a2a027c05193b7164e30f46868911069a2e4a00ec007002a408c16b8f9e803706f40034015800640040818007224a03dc00a801b07e2009c093401b8006400489381b3007100563a987ad002a) (ReplayFast.packedGroup 6 0xae01980090022005c027809f0ca60c8c01585e6809f016c01980cf007e002406680b7012e11f402740338022016c01980a9016e24e443988250f264b8405a80d70d1a002400b80850dca029402680bf27fa11f40f8841506de0a52019c051002e002411b805b0bf20ff4432878d0066027c043805b002e027c56a88af002201ac551877513f60b3419540a58cee226c92482ab0099027e1fe885d22fe17e40088675017a2ff449c806904962a72028c09f002e002402d80a9016e035c3468011127202d404286e500a10026008805b018628e451f80090bcd00ae992802a810f02ac094405b810e19e402d8087264a52d424e807b01023134008847109920d44132915a810f1bfc008805b296a021c54e86fd0bd62a7c32986c110c6205c1218a98810f1bf437f801100b602940438322814b016ca5a944d014a1bfc008960f264a01ea052cacb1592182c6be802c80b752d462680bb014a1bf402d944d017d0296a5a80bb189a4a9c05f867900b702dc1da86110022148c06684c90fdd011e2f5805a8057141454740178056011c00b8a81296a00ae9928a6f003e29ea00bca7b0056007c00b402b805629da04fc65b00a100ae0608659005607f41718049264a20b42828a6e805703040158017a64a005a04bc0bf013e025c90980c0813f19540424097812e17a404240978b360d1430480970b3619b43049223102e5b1434883af243601242528c1a81270d1433685eb0ca6024c360885d22fe0b7420a809f1536035431280f5239e236c024893900220e34a67409f8d8221748bf923d17fa015408b40938bd6194c4e18653102e5b2419292232da207c41a2831902720f1c024404f882a0abc2f7860d009e18b4060883b0e2646744968a5881130abc30680a9084e2b1a023d1c30021010e33480b7147217e416b8a7b00860b540448ad506de1054bfd8331125a2aac564860f0126004456a8ac90c1e02dc02383232c2e14a48e18a9c812702dc292961706560c8a044c0b7296a4e3c626833b153a0c8c0088aab010f0d449928a8c8087021cb9d8ad505ae29ec05b80930c1e010a043c087287e2b5489a809f0646283c044409f810e484c53d9135287e2b5405b86530cda027cb35804c813f50fc56a97fb01132aac292850f0021021e28180fb242629ec00880b7010e033cb569387082a23240264087816e1bf433f8a0f15aa2aac292808707220132043c34910de4fa494d919880cf0cc44798019070d00de01b80cb15ce17ac51d8087168e027c0334087806e058c51d406785ba2bf201bc087073e021c0338089014a00dc1358509074d022601b860d055e17bc05380891179029e04380a7018a0e7c0438253014e019c13580cf0a1200fc2f397fb00c1029e0438067013f003c19897fb06ba00d4178852f019d021e01b8087019a247c9098a7c810f019c56c4037810e484c01b408780ce2edc30480a7068a024c13482c505e210c4030406780ce4e1c0644067a70e0abc2f78067013e586443288292d3e021a04fc00f0199021ea5a800f153d0186556806100f30b5c0074061987602b40438b9100f221740448d0b296a018465a408984720dbc30b86e280c302b400793871a16149c0304087815a021c0b18060810f02b4b568d0b010e149c4328cb5104a29e4b63824b01aa0ebc1f28cfd2d5607c4b8391cf0431018600780c70a120224437871300c102266859291125a33f2043caad00f3031c2848061a6ca33d2020d16d06fa41b2015c5930055006e152801a805721fc91a897680372b540158415003602a432c847d11be2b3c0e8860707a500ae00d80a90cb2183420388de802f29bc2058087183e194c00b8c2300c2027c0208c150056468c281882c8083018404f8017184648f443988252f0607f4496804080c35fec02040598a4e125a020c00f14dd005e53782c5008252d404f938f183e3064264809f182a30642918c1d08e2005c8ac40418a5e00ae0568a6e804306ec0de802b004213140ac8041002e52d402c84f526962aac1918a9d1592242c56040598dfa016401a4041808200ac02940418056056402c80410069016619f8309024501060ac801907061a646db402b890a00ac02c84fa80570084008837d053e009c244802b2646010421c97451306459403c809e80830064020402b803200841be829f082a00ac020d61b2b2100ae008848908720d6c335802b1306484c27d8a6f04f22a4a015c679002e52d419180b7151a2aac1a88a9c8043003c242801900425204ac840218082036c01a8089001e0064244802700c210e402c80dd05fa0084bf380b103c6100c087802a804310e48eb802503d200846aa40dd80820b6400740db8112003c0138061067e12146cb8059233d022601392cf00c30184ba795c500320692030c041001e121427c8d7f0032393a020c1bd090a006414f8061297a0df402080db00b20034244815909ea3554ac88d9707ce096c4c191611a66142404440db80320694020c19500810186180800e8013002403040538012014a01fc009007d0116004804481b300246b540d38012034a055c0090155035e00488a4819f002438440cd80122b5a065c0091689031e0048d08818b002463140c3801228f2060c00914fd02fe0048acc8177002455040b980122a4205bc00915a502d600488a8815f002460540a98012)) (q (ReplayFast.packedGroup 6 0x1433481a7287e041c0098111060a15f41f583e50926002c281806103161b5400e876304ae20945948b2100da20ca009c01900dd0006205800106ee015c056852f001e4e1c067400385aa4e1c001400186ba0002008c0212ff6000690980008017002c0329007094e453a006d7e3004500261b2835f0001001e198801a80070cac0674001801e0024001883709ba00040034003801e00240018055001e0024006800f004a007a006c00f004a14bc06c400b875e28348078064800f00340058007003d002ebf193252426002cbfd8a0f058a017c19180cf15aa005c54680112e8e354c01f978d082900360158023001a0cc416a82d7001624b419593870722002419180cf00521424009801b062e4c942d281a710ba219c8bf8765005a0444037402d801614240c8818b00e6059402c8069230a32ca011c52f05e2008a015c00f0041008e47480088043484c004401fadea5764b7f81392de2067cb80809100ea007c1bb861a8017002c16280b68017008c05b80210136028c292852f0cea002c04e8079011e034c2cb80af05aa0cac067913480434e1c010402986620b5497e82f1063214bc00c80cf0035002e05b802b0646008401480a3015a002cb56809a8017132429783310dba1494067801b00c6069c00580408057028c010847d011a00a48ea93fd013607c405b80ad0a4a46b41d783b514f20282014c2490041008e17880b68043003c05b401f803e1a0c37a86232bb200846268029026641248908533223e12147e5938f2ebe008c0cc8b052dd63ff408a807713b9008e7bb92d3088e445200fcc4d0046576434186f50c46102434186f50c46576400f8133289a4e3c04190cb22464124885912101ca0874299911f090a12047e58b37222205141ef802b12fa00c46a68f77160a0452015c21d01ca00dc0b1859b12f24a1a00fc01f0d06576458296f0803f1a0c37a82d32dfe0e04311944d05a60b1c00f4021833e04e40d0802b005a2cac010402d833e5134b56868529b25cf43c782d880571a141ac4003a426000ca5a802700125bd42044003a3120024bf191890012000c50780ce803700d400d838e805331340114025800e0022010c7b10011007e34587448037009c00f81a3003600a41b989ba803f006c014802106f60dcc013801f005600940cc97d90546161c0d6802f001e0b9c1618d73025e026401681a9030600e40199105220d00e68b7853522e500ce10f8ad12b1e3f941ef848d228500b6823906f15a241d2015c1992fb2055c0158371004a121400782d5045e0a9415489d10c5e28946cc803b059634cc77d8fad1eb241d41408147043e0252015c15701f2399404c803900f900960b98008803f006c014802106f6009c0d0802502ae0b0c00f8e6680530d7c0154025804e008400d837b0066093401480250a0100a615f802d041900962f1824d05be00940d08553039e08a401480b31c3a0b0c2428d8d001100ce09a8027034214042ea85db03a607bc18e402d8dd200ae1588008805335cc1a183708043006c006401f81aa23ba00dc13906e6006c2809731082205b200dc13906e60c64714937f0d16088c02581ed0986017404584f7057e09bc130858502dd0056003800b802a002400580191c75002e0058021002a002414b81bd02c23554732801900360df4408401b809a0d540f58cc0802b002c010800f003206f400a801b1aaa0ada00dc0192902003a00ac019001e520400c800f004206f40058d55275a35b418c82032559002e0de801500160dd4029401583760d04014400b870650fa004c0490016002402d801b00120054bc5841500b6002c0548ad50bd6005c00f804c8037006c563401f8eea034200ac00b00b62b5400f8128801719d4004801700160ce400a802b059a0b5402693f7082a0afcbc5802d0e0e4be2016c1d70cb600440238a0880570cac0054015802e00ac004800b009a0ce433a802d0632005409280330e521052019c0b70c125e2cb9080bb017e14a438083b50b220f146e0402d809a0b3c33a81f127ee1054bc597210176117c05f402b854a002e015800900160d940ba8331006a03ec136400b8cea005c00584150e520132015c0110a4a19d400584150012016c0678013002e165c026401386ca018a005c00b00220024bc5805b03ae033c51b886f0e2600ac026802d2e42004a016c04728f900ae1a3800880174b3c0054013816e025c066400b80125e2c0eb804500f6020415a81de8013002400593250171002e0048013016d0026004802b002e002c01585f9046e010c92583ab0099002e0058017123e1054004849d2386143c96796710cce59a404980708027004c004402b947201fc009d1c3003d002e02d8ad50012199c02d8a3f15b2022420a800b0a06004cb6d80a915b2194c1fe8863102e12741e783990d261314192847d2cf63844a6c926c802702a456c91d1159e181c016400b80b628fc0548ad90ca60ff443188170112105424e83cf115e22ac00b86bd0016474456783990d26181c0c788fb099e1334108835705660b3cac7400b80b628fc054865307fa218c40b8017046e17e400486bd08fa1b6cb3d804d007e022c2c88b2f059a38e407d800b07321a4c0b2884b09460c9400994d91ffd002602d849d0022002401983cf019e00fc01580a9010e2b6456a84c901121d1c20a847d23a1) (q (ReplayFast.packedGroup 2 0x6403380352902033a001c39f001e000c0034001800200140068007001d0016006800f05ce000400a8375004e006400480051c3a1402004c00106ea003c00a801905ce009c0048005a20600148b2900d22b6129c01e4009801200041ba800f002a4e5c0b28019063207c4b1186890376277c0dc8057004e) (ReplayFast.packedGroup 0 0x88001001e0cc40018027037a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34297 : (runProg 6 (evenMask 217) (s34297,get4 s34297 0) p34297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h40 h64 h78 h79 h91 h96 h106 h109 h111 h114 h120
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s34297 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,(R (R Z7256 u30 30) u64 64),(R u1 Z4 1)⟩,⟨(R u91 Z952 91),Z4701,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1900 117),(R Z5408 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2789 117),Z6318,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z175,(R Z3993 u78 78),(R Z7512 u30 30),Z175⟩,⟨Z1129,(R Z4825 u78 78),Z1129,Z1129⟩,⟨(R u106 Z2173 106),Z5678,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3036 121),(R Z6553 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4290 u114 114),(R (R Z7720 u40 40) u111 111),(R u1 Z392 1)⟩,⟨Z1326,Z5114,Z1326,Z1326⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),Z5810,(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,⟨Z3302,(R Z6800 u40 40),Z3302,Z3302⟩⟩,⟨⟨Z661,Z4542,Z661,Z661⟩,⟨(R u96 Z1650 96),(R Z5264 u120 120),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2645,Z6042,Z2645,Z2645⟩,⟨Z3503,(R (R Z7008 u64 64) u95 95),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,(R Z7358 u30 30),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),Z4726,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1949,Z5530,Z1949,Z1949⟩,⟨(R u117 Z2846 117),Z6374,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z243,(R Z4039 u78 78),(R Z7566 u64 64),Z243⟩,⟨(R Z1176 u95 95),(R Z4857 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2191,(R Z5702 u120 120),Z2191,Z2191⟩,⟨Z3092,(R Z6626 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u106 Z482 106),Z4374,(R (R (R Z7756 u30 30) u40 40) u111 111),(R u106 Z482 106)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5160,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u106 Z2391 106),(R Z5848 u120 120),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3355,(R Z6846 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),(R Z4605 u120 120),(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨Z1735,Z5297,Z1735,Z1735⟩,⟨Z2675,Z6102,Z2675,Z2675⟩,⟨Z3568,(R Z7058 u30 30),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3830,(R Z7434 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4768 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1976,(R Z5566 u114 114),Z1976,Z1976⟩,⟨(R u57 Z2929 57),Z6450,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z297,Z4169,(R Z7637 u40 40),Z297⟩,⟨Z1211,(R (R (R Z4890 u78 78) u114 114) u120 120),Z1211,Z1211⟩,⟨(R Z2239 u105 105),Z5735,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6674,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4408 u120 120),(R (R Z7807 u40 40) u64 64),(R u4 Z554 4)⟩,⟨(R u96 Z1438 96),(R Z5187 u120 120),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z5864 u120 120),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3413,Z6888,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),(R Z4657 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,Z5337,Z1797,Z1797⟩,⟨(R (R Z2718 u114 114) u120 120),Z6162,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩,⟨Z3632,(R Z7117 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3875,(R Z7473 u64 64),(R u4 Z158 4)⟩,⟨Z1104,(R Z4792 u78 78),Z1104,Z1104⟩,⟨Z2026,(R Z5583 u120 120),Z2026,Z2026⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6494 u30 30),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4238 u120 120),(R Z7676 u40 40),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5064,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2271 106),Z5751,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3232 u64 64),(R Z6738 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4503,(R (R Z7839 u40 40) u64 64),(R u68 Z590 68)⟩,⟨(R u96 Z1530 96),Z5228,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5982,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3454,(R Z6965 u40 40),Z3454,Z3454⟩⟩,⟨⟨Z891,(R Z4676 u114 114),Z891,Z891⟩,⟨(R u4 Z1838 4),Z5383,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),Z6250,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3679,(R Z7161 u40 40),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R Z7279 u40 40),(R u1 Z12 1)⟩,⟨Z966,Z4706,Z966,Z966⟩,⟨(R u117 Z1909 117),(R Z5412 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2808 53),Z6330,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4008 u78 78),(R (R Z7522 u30 30) u95 95),(R u65 Z202 65)⟩,⟨Z1134,(R (R Z4843 u78 78) u114 114),Z1134,Z1134⟩,⟨(R u106 Z2177 106),Z5690,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6562 u30 30),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4297 u120 120),(R (R Z7733 u30 30) u95 95),(R u65 Z421 65)⟩,⟨Z1337,Z5135,Z1337,Z1337⟩,⟨Z2364,Z5814,Z2364,Z2364⟩,⟨(R Z3311 u120 120),(R Z6809 u95 95),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z670,Z4549,Z670,Z670⟩,⟨(R u96 (R Z1654 u95 95) 96),Z5278,(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨Z2660,Z6058,Z2660,Z2660⟩,⟨Z3528,(R Z7021 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R Z7394 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z4732,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1959,Z5537,Z1959,Z1959⟩,⟨(R (R Z2880 u40 40) u64 64),Z6382,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z251,(R Z4043 u78 78),(R Z7577 u64 64),Z251⟩,⟨(R Z1180 u95 95),(R Z4871 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2198,Z5706,Z2198,Z2198⟩,⟨Z3097,(R Z6642 u111 111),Z3097,Z3097⟩⟩,⟨⟨(R Z515 u15 15),Z4386,(R (R Z7765 u30 30) u64 64),(R Z515 u15 15)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5164,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2418,Z5852,Z2418,Z2418⟩,⟨Z3373,(R Z6863 u40 40),Z3373,Z3373⟩⟩,⟨⟨Z771,Z4612,Z771,Z771⟩,⟨(R u106 Z1743 106),Z5304,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2681,Z6118,Z2681,Z2681⟩,⟨Z3583,(R Z7072 u30 30),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3835,(R (R Z7447 u30 30) u40 40),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4775 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1998 u40 40),Z5570,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u121 Z2936 121),Z6466,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z306 u15 15),Z4182,(R Z7644 u30 30),(R Z306 u15 15)⟩,⟨(R u96 Z1222 96),(R (R Z4894 u78 78) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2248,(R (R Z5739 u114 114) u120 120),Z2248,Z2248⟩,⟨Z3196,Z6694,Z3196,Z3196⟩⟩,⟨⟨(R u4 Z561 4),Z4417,(R Z7821 u40 40),(R u4 Z561 4)⟩,⟨(R Z1469 u30 30),Z5192,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2494,Z5868,Z2494,Z2494⟩,⟨Z3420,Z6899,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z849 65),Z4661,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,(R Z5357 u114 114),Z1808,Z1808⟩,⟨(R u53 Z2728 53),Z6186,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3639,(R (R Z7128 u30 30) u95 95),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3879,(R Z7477 u40 40),(R u68 Z163 68)⟩,⟨Z1114,(R Z4796 u78 78),Z1114,Z1114⟩,⟨Z2058,Z5654,Z2058,Z2058⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6510 u40 40),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4246,(R Z7685 u111 111),(R u68 Z365 68)⟩,⟨Z1302,Z5071,Z1302,Z1302⟩,⟨(R u106 Z2279 106),(R Z5798 u120 120),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3237,(R Z6754 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z4508,(R Z7845 u64 64),(R (R Z625 u15 15) u45 45)⟩,⟨(R u96 Z1541 96),Z5232,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5994 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3469,(R Z6976 u40 40),Z3469,Z3469⟩⟩,⟨⟨(R Z913 u114 114),(R Z4683 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u68 Z1854 68),Z5388,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),(R Z6270 u40 40),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3684,(R (R Z7171 u64 64) u111 111),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R (R Z7291 u64 64) u111 111),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R Z4713 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5416,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2818 53),(R Z6346 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4016 u78 78),(R (R Z7530 u30 30) u64 64),(R u65 Z212 65)⟩,⟨Z1146,(R Z4847 u78 78),Z1146,Z1146⟩,⟨(R u106 Z2182 106),(R (R Z5694 u114 114) u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3073 u64 64),(R (R Z6577 u40 40) u95 95),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z440,Z4303,(R (R Z7742 u30 30) u40 40),Z440⟩,⟨(R u91 Z1376 91),(R Z5142 u114 114),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u109 Z2376 109),(R (R Z5839 u114 114) u120 120),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3323,(R Z6828 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z678 u30 30),Z4594,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u96 Z1658 96),Z5282,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2666,Z6074,Z2666,Z2666⟩,⟨Z3534,(R Z7033 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3805,(R Z7405 u40 40),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4759 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1965,Z5541,Z1965,Z1965⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z6409 u30 30),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨Z264,Z4125,(R (R Z7596 u30 30) u64 64),Z264⟩,⟨Z1195,(R Z4875 u78 78),Z1195,Z1195⟩,⟨Z2214,Z5720,Z2214,Z2214⟩,⟨Z3101,(R Z6654 u40 40),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z526 79),Z4396,(R (R Z7785 u40 40) u95 95),(R u79 Z526 79)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5177,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2455,(R Z5856 u114 114),Z2455,Z2455⟩,⟨Z3380,(R Z6870 u40 40),Z3380,Z3380⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4616,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1770,(R Z5308 u120 120),Z1770,Z1770⟩,⟨Z2690,(R Z6130 u30 30),Z2690,Z2690⟩,⟨Z3589,Z7087,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3859,(R (R Z7452 u30 30) u64 64),(R u4 Z144 4)⟩,⟨Z1070,(R (R Z4780 u78 78) u120 120),Z1070,Z1070⟩,⟨Z2007,(R Z5575 u114 114),Z2007,Z2007⟩,⟨Z2946,Z6474,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z321 79),Z4218,(R (R Z7659 u64 64) u95 95),(R u79 Z321 79)⟩,⟨(R u57 Z1253 57),(R (R Z4898 u78 78) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2259,(R Z5743 u120 120),Z2259,Z2259⟩,⟨Z3204,Z6716,Z3204,Z3204⟩⟩,⟨⟨(R u68 Z574 68),Z4470,(R Z7827 u111 111),(R u68 Z574 68)⟩,⟨Z1473,(R Z5202 u114 114),Z1473,Z1473⟩,⟨Z2498,Z5872,Z2498,Z2498⟩,⟨Z3427,Z6933,Z3427,Z3427⟩⟩,⟨⟨Z864,Z4665,Z864,Z864⟩,⟨Z1816,Z5362,Z1816,Z1816⟩,⟨(R u117 Z2737 117),(R Z6210 u40 40),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3647,(R Z7135 u30 30),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3883,(R Z7485 u64 64),(R u68 Z167 68)⟩,⟨Z1118,(R Z4815 u78 78),Z1118,Z1118⟩,⟨(R Z2077 u120 120),Z5660,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3002 57),(R Z6530 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4265,(R (R Z7691 u30 30) u40 40),(R u68 Z372 68)⟩,⟨(R Z1311 u30 30),Z5086,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2285,(R Z5802 u114 114),Z2285,Z2285⟩,⟨(R (R (R Z3260 u95 95) u111 111) u125 125),(R Z6778 u64 64),(R (R (R Z3260 u95 95) u111 111) u125 125),(R (R (R Z3260 u95 95) u111 111) u125 125)⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),(R Z4529 u114 114),(R (R Z7850 u64 64) u111 111),(R u109 (R u79 Z640 79) 109)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),Z5249,(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨Z2583,(R Z6006 u40 40),Z2583,Z2583⟩,⟨Z3488,(R Z6986 u40 40),Z3488,Z3488⟩⟩,⟨⟨Z917,(R Z4690 u114 114),Z917,Z917⟩,⟨(R u68 Z1862 68),(R Z5399 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R Z6290 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3725,(R Z7196 u40 40),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R Z7306 u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R Z4719 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1945 u40 40),Z5525,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2822 53),(R Z6361 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4025 u78 78) u114 114),(R (R Z7556 u40 40) u64 64),(R u65 Z219 65)⟩,⟨Z1154,(R (R Z4853 u78 78) u114 114),Z1154,Z1154⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z5698 u120 120),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨Z3084,Z6610,Z3084,Z3084⟩⟩,⟨⟨(R Z462 u42 42),Z4309,(R Z7752 u30 30),(R Z462 u42 42)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5146,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u109 Z2382 109),Z5844,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3341,(R (R Z6839 u30 30) u95 95),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z742 79),(R Z4600 u114 114),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1706 u105 105),Z5293,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2670,Z6086,Z2670,Z2670⟩,⟨Z3548,Z7042,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3826,(R Z7428 u40 40),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4764 u78 78) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1972,(R Z5555 u120 120),Z1972,Z1972⟩,⟨(R u57 Z2918 57),Z6430,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z279 u78 78),Z4154,(R Z7626 u64 64),(R Z279 u78 78)⟩,⟨(R Z1207 u32 32),(R Z4886 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2235,Z5724,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6662 u40 40) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4403,(R Z7797 u40 40),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5181 u114 114),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z5860 u114 114),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3386,(R Z6877 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4650 u114 114),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1788,Z5312,Z1788,Z1788⟩,⟨(R (R Z2714 u114 114) u120 120),(R Z6146 u40 40),(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩,⟨Z3596,Z7107,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,(R Z7467 u64 64),(R u4 Z153 4)⟩,⟨(R Z1098 u30 30),(R Z4785 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2016,Z5579,Z2016,Z2016⟩,⟨(R u57 Z2951 57),(R Z6489 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z334,Z4228,(R Z7672 u64 64),Z334⟩,⟨(R u121 Z1270 121),(R Z4902 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2267,(R Z5747 u120 120),Z2267,Z2267⟩,⟨(R Z3208 u125 125),(R Z6725 u40 40),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u68 Z583 68),Z4493,(R (R Z7834 u40 40) u111 111),(R u68 Z583 68)⟩,⟨(R (R Z1497 u95 95) u125 125),Z5207,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2504 u111 111),Z5966,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3443,(R Z6945 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z887,Z4671,Z887,Z887⟩,⟨(R u4 Z1827 4),(R Z5369 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),Z6226,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3672,(R Z7151 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3977 u78 78),(R Z7502 u30 30),(R u68 Z171 68)⟩,⟨Z1125,(R Z4821 u78 78),Z1125,Z1125⟩,⟨(R Z2081 u120 120),(R Z5674 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3026 121),(R Z6541 u30 30),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4285,(R (R Z7699 u40 40) u95 95),(R u68 Z379 68)⟩,⟨Z1319,(R Z5109 u114 114),Z1319,Z1319⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R Z5806 u114 114),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,⟨Z3293,(R Z6787 u40 40),Z3293,Z3293⟩⟩,⟨⟨Z654,Z4535,Z654,Z654⟩,⟨(R u96 Z1646 96),Z5256,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2634,Z6022,Z2634,Z2634⟩,⟨Z3496,(R Z6999 u30 30),Z3496,Z3496⟩⟩,⟨⟨(R Z942 u27 27),(R Z4696 u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1871,(R Z5403 u114 114),Z1871,Z1871⟩,⟨(R u53 Z2762 53),Z6306,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3730,(R Z7242 u40 40),Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3754,(R Z7271 u64 64),(R u1 Z8 1)⟩,⟨(R u91 Z954 91),Z4702,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1903 117),Z5409,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2805 u114 114) u120 120),Z6322,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4005 u78 78),(R Z7516 u40 40),(R u1 Z176 1)⟩,⟨Z1130,(R Z4838 u78 78),Z1130,Z1130⟩,⟨(R u106 Z2174 106),Z5679,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z3037 121),(R Z6554 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4291 u114 114),(R (R Z7722 u40 40) u64 64),(R u1 Z398 1)⟩,⟨Z1328,Z5129,Z1328,Z1328⟩,⟨Z2348,(R Z5811 u120 120),Z2348,Z2348⟩,⟨(R u96 Z3303 96),Z6801,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨Z663,Z4545,Z663,Z663⟩,⟨(R u96 Z1651 96),Z5265,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2649,Z6046,Z2649,Z2649⟩,⟨Z3505,(R Z7010 u40 40),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,(R (R Z7361 u30 30) u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),Z4727,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1950 u40 40),Z5531,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u117 Z2847 117),(R Z6377 u40 40),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z248,(R Z4040 u78 78),Z7567,Z248⟩,⟨(R Z1177 u95 95),(R Z4858 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2193,(R Z5703 u120 120),Z2193,Z2193⟩,⟨Z3094,(R Z6630 u40 40),Z3094,Z3094⟩⟩,⟨⟨(R Z487 u78 78),Z4377,(R (R Z7757 u30 30) u40 40),(R Z487 u78 78)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5161 u120 120),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2406,(R Z5849 u120 120),Z2406,Z2406⟩,⟨Z3357,(R (R Z6847 u30 30) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),(R Z4606 u120 120),(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨(R Z1736 u42 42),(R Z5298 u114 114),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2677,Z6106,Z2677,Z2677⟩,⟨Z3570,(R Z7067 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3831,(R Z7438 u40 40),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4770 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1977,Z5567,Z1977,Z1977⟩,⟨(R u121 Z2930 121),(R Z6453 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4174 u120 120),Z7641,(R Z302 u15 15)⟩,⟨(R u96 Z1213 96),(R (R Z4891 u78 78) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2241 u105 105) u111 111),Z5736,(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6678 u111 111),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4409,(R Z7811 u64 64),(R u4 Z555 4)⟩,⟨(R u96 Z1439 96),(R Z5189 u120 120),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2491,(R Z5865 u120 120),Z2491,Z2491⟩,⟨Z3415,(R Z6891 u30 30),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z840 65),(R Z4658 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1802,Z5338,Z1802,Z1802⟩,⟨(R u53 Z2721 53),(R Z6166 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3633,(R Z7118 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3876,(R Z7474 u40 40),(R u68 Z160 68)⟩,⟨Z1105,(R (R Z4793 u78 78) u114 114),Z1105,Z1105⟩,⟨(R Z2027 u111 111),Z5584,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2976 121),(R Z6498 u95 95),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4241,(R (R Z7677 u40 40) u64 64),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),Z5066,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2272 106),Z5752,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3233 u64 64),Z6740,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4505,(R (R Z7840 u40 40) u111 111),(R u68 Z592 68)⟩,⟨Z1535,(R Z5229 u114 114),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5986,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3455,(R Z6968 u111 111),Z3455,Z3455⟩⟩,⟨⟨Z895,(R (R Z4678 u114 114) u120 120),Z895,Z895⟩,⟨(R u68 Z1848 68),Z5385,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R Z6253 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3680,(R (R Z7162 u40 40) u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R Z7281 u40 40),(R u1 Z13 1)⟩,⟨Z970,Z4707,Z970,Z970⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5413 u120 120),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2809 53),Z6334,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4013 u78 78),(R (R Z7525 u30 30) u40 40),(R u65 Z206 65)⟩,⟨Z1135,(R Z4844 u78 78),Z1135,Z1135⟩,⟨(R u106 Z2178 106),Z5691,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6565 u30 30) u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4298 u120 120),(R (R (R Z7735 u30 30) u40 40) u95 95),(R u65 Z424 65)⟩,⟨Z1338,Z5136,Z1338,Z1338⟩,⟨Z2368,Z5815,Z2368,Z2368⟩,⟨Z3317,Z6818,Z3317,Z3317⟩⟩,⟨⟨(R Z675 u30 30),Z4550,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5279 u114 114),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2661,(R Z6061 u30 30),Z2661,Z2661⟩,⟨Z3530,(R Z7025 u40 40),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R (R Z7396 u64 64) u111 111),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z4751 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1961,(R Z5538 u120 120),Z1961,Z1961⟩,⟨(R Z2881 u64 64),Z6394,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z253,(R Z4045 u78 78),(R Z7582 u40 40),Z253⟩,⟨(R Z1181 u95 95),(R (R Z4872 u78 78) u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2200,Z5707,Z2200,Z2200⟩,⟨Z3098,Z6646,Z3098,Z3098⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4388,(R (R (R Z7767 u30 30) u64 64) u111 111),(R (R Z518 u15 15) u27 27)⟩,⟨(R Z1418 u27 27),(R Z5172 u114 114),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2423 u15 15) u45 45),(R (R Z5853 u114 114) u120 120),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3375,Z6867,Z3375,Z3375⟩⟩,⟨⟨Z773,Z4613,Z773,Z773⟩,⟨(R u106 Z1749 106),Z5305,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2683,Z6122,Z2683,Z2683⟩,⟨Z3585,(R Z7076 u40 40),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3837,(R Z7449 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4777 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2000 u40 40),Z5571,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u121 Z2938 121),(R Z6469 u40 40),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z307 u15 15),Z4186,(R (R Z7646 u30 30) u40 40),(R Z307 u15 15)⟩,⟨(R Z1231 u120 120),(R Z4895 u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2249,(R Z5740 u114 114),Z2249,Z2249⟩,⟨Z3197,(R Z6698 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u4 Z563 4),Z4418,(R (R Z7822 u40 40) u64 64),(R u4 Z563 4)⟩,⟨(R Z1470 u30 30),Z5194,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2495,(R Z5869 u120 120),Z2495,Z2495⟩,⟨Z3422,(R Z6900 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),Z4662,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1813,(R Z5359 u120 120),Z1813,Z1813⟩,⟨(R u53 Z2729 53),(R Z6193 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3641,(R (R Z7131 u30 30) u40 40),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3880,(R (R Z7478 u40 40) u64 64),(R u68 Z164 68)⟩,⟨Z1115,(R Z4797 u78 78),Z1115,Z1115⟩,⟨Z2060,Z5656,Z2060,Z2060⟩,⟨Z2999,Z6514,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z366 68),Z4250,(R (R Z7686 u64 64) u111 111),(R u68 Z366 68)⟩,⟨Z1308,Z5079,Z1308,Z1308⟩,⟨(R u106 Z2280 106),Z5799,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3242,(R Z6763 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u79 Z637 79),Z4510,(R Z7846 u111 111),(R u79 Z637 79)⟩,⟨Z1544,Z5233,Z1544,Z1544⟩,⟨Z2576,Z5998,Z2576,Z2576⟩,⟨Z3470,(R Z6979 u111 111),Z3470,Z3470⟩⟩,⟨⟨(R Z914 u114 114),(R Z4685 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u68 Z1857 68),Z5389,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),Z6278,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3686,(R Z7172 u64 64),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R Z7292 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z4714 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,Z5417,Z1924,Z1924⟩,⟨(R u53 Z2819 53),Z6350,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4021 u78 78),(R (R Z7533 u40 40) u95 95),(R u65 Z213 65)⟩,⟨Z1150,(R Z4848 u78 78),Z1150,Z1150⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z5695 u114 114),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R Z3074 u64 64),(R Z6594 u95 95),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z446,Z4305,(R (R Z7747 u30 30) u64 64),Z446⟩,⟨(R u91 Z1377 91),Z5143,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u109 Z2377 109),(R Z5840 u114 114),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3331,(R Z6829 u30 30),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z732 79),Z4596,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u1 Z1663 1),Z5283,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,(R Z6077 u40 40),Z2667,Z2667⟩,⟨Z3540,(R (R Z7035 u64 64) u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,Z7412,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4761 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1966,Z5552,Z1966,Z1966⟩,⟨(R u57 Z2914 57),Z6418,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4133,(R (R Z7602 u95 95) u111 111),(R Z275 u78 78)⟩,⟨Z1198,(R (R Z4883 u78 78) u114 114),Z1198,Z1198⟩,⟨Z2215,(R Z5721 u120 120),Z2215,Z2215⟩,⟨Z3102,(R Z6657 u40 40),Z3102,Z3102⟩⟩,⟨⟨(R u91 Z529 91),(R Z4397 u114 114),(R (R (R Z7786 u40 40) u64 64) u95 95),(R u91 Z529 91)⟩,⟨(R u91 Z1424 91),(R Z5178 u114 114),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2458,(R (R Z5857 u114 114) u120 120),Z2458,Z2458⟩,⟨Z3382,(R (R Z6871 u40 40) u111 111),Z3382,Z3382⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4617,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1771,(R Z5309 u120 120),Z1771,Z1771⟩,⟨Z2700,(R Z6134 u95 95),Z2700,Z2700⟩,⟨Z3591,(R Z7094 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3860,Z7461,(R u4 Z145 4)⟩,⟨Z1076,(R Z4781 u78 78),Z1076,Z1076⟩,⟨Z2009,(R Z5576 u114 114),Z2009,Z2009⟩,⟨(R u57 Z2947 57),Z6478,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z322 79),Z4219,(R Z7661 u40 40),(R u79 Z322 79)⟩,⟨(R u57 Z1254 57),(R (R Z4899 u78 78) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2261,Z5744,Z2261,Z2261⟩,⟨(R Z3205 u125 125),Z6718,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u68 Z577 68),Z4478,(R (R Z7831 u64 64) u111 111),(R u68 Z577 68)⟩,⟨Z1479,(R Z5204 u120 120),Z1479,Z1479⟩,⟨Z2499,Z5954,Z2499,Z2499⟩,⟨Z3428,Z6934,Z3428,Z3428⟩⟩,⟨⟨Z879,Z4666,Z879,Z879⟩,⟨Z1817,Z5364,Z1817,Z1817⟩,⟨(R u117 Z2738 117),Z6214,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3649,(R (R Z7136 u30 30) u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3884,(R (R Z7487 u64 64) u111 111),(R u68 Z168 68)⟩,⟨Z1119,(R Z4817 u78 78),Z1119,Z1119⟩,⟨Z2078,Z5661,Z2078,Z2078⟩,⟨(R u57 Z3010 57),(R (R Z6533 u30 30) u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4270,(R Z7693 u30 30),(R u68 Z373 68)⟩,⟨(R Z1313 u30 30),Z5087,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2287,(R (R Z5803 u114 114) u120 120),Z2287,Z2287⟩,⟨(R (R (R Z3261 u95 95) u111 111) u125 125),Z6779,(R (R (R Z3261 u95 95) u111 111) u125 125),(R (R (R Z3261 u95 95) u111 111) u125 125)⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R Z4530 u114 114),(R (R Z7852 u64 64) u111 111),(R u109 (R u79 Z641 79) 109)⟩,⟨(R u96 Z1643 96),Z5251,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2585,Z6010,Z2585,Z2585⟩,⟨Z3489,Z6990,Z3489,Z3489⟩⟩,⟨⟨(R Z938 u27 27),(R Z4692 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1863 68),Z5400,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),Z6294,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3726,(R Z7201 u64 64),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,Z7339,(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R Z4720 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1946 u40 40),Z5527,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u117 Z2843 117),(R Z6362 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z225,(R Z4029 u78 78),(R Z7560 u64 64),Z225⟩,⟨Z1158,(R Z4854 u78 78),Z1158,Z1158⟩,⟨(R u106 (R Z2187 u105 105) 106),Z5699,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨Z3086,Z6614,Z3086,Z3086⟩⟩,⟨⟨(R Z464 u42 42),Z4310,(R (R Z7753 u30 30) u64 64),(R Z464 u42 42)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5147,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u106 Z2385 106),Z5845,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3351,(R (R Z6842 u30 30) u40 40),Z3351,Z3351⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4602,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1712,(R Z5294 u120 120),Z1712,Z1712⟩,⟨Z2671,(R Z6090 u111 111),Z2671,Z2671⟩,⟨Z3550,(R Z7043 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3827,Z7430,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4765 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1973,Z5556,Z1973,Z1973⟩,⟨(R u57 Z2920 57),Z6434,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4165 u114 114),(R (R Z7631 u64 64) u111 111),(R Z280 u78 78)⟩,⟨(R Z1208 u32 32),(R Z4887 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2236 u105 105) u111 111),(R Z5732 u114 114),(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6666 u40 40),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z546,Z4404,(R Z7802 u64 64),Z546⟩,⟨(R u91 Z1429 91),(R Z5182 u114 114),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2477 u64 64),(R Z5861 u114 114),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3388,(R Z6880 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4652 u114 114),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1789,Z5331,Z1789,Z1789⟩,⟨(R (R Z2715 u114 114) u120 120),Z6150,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3606,(R Z7108 u30 30),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R Z7468 u40 40),(R u4 Z154 4)⟩,⟨(R Z1100 u30 30),(R Z4787 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2022,Z5580,Z2022,Z2022⟩,⟨(R u57 Z2953 57),(R Z6490 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4230 u114 114),(R Z7673 u40 40),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R Z4903 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2268 u42 42),(R Z5748 u120 120),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3209 u125 125),(R Z6730 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4498 u120 120),(R (R Z7836 u40 40) u64 64),(R u68 Z586 68)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5223,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2505 u111 111),Z5970,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3445,(R Z6953 u40 40),Z3445,Z3445⟩⟩,⟨⟨Z888,Z4672,Z888,Z888⟩,⟨(R u4 Z1828 4),Z5370,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),(R Z6230 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3674,Z7156,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3982 u78 78),(R Z7506 u40 40),(R u68 Z172 68)⟩,⟨Z1126,(R (R Z4822 u78 78) u120 120),Z1126,Z1126⟩,⟨(R Z2082 u120 120),Z5675,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3027 121),(R (R Z6545 u30 30) u40 40),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z384,Z4286,(R Z7711 u64 64),Z384⟩,⟨Z1320,Z5110,Z1320,Z1320⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R Z5807 u120 120),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,⟨(R u96 Z3294 96),(R Z6792 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z656,(R Z4538 u120 120),Z656,Z656⟩,⟨(R u96 Z1647 96),Z5259,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2635,(R Z6026 u64 64),Z2635,Z2635⟩,⟨Z3498,(R (R Z7000 u30 30) u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z943 u27 27),Z4697,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u53 Z1874 53),(R (R Z5404 u114 114) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),(R Z6309 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3732,(R Z7247 u64 64),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R Z7272 u40 40),(R u1 Z9 1)⟩,⟨(R u91 Z958 91),Z4704,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5410,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2806,(R Z6325 u40 40),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z180 1),(R Z4006 u78 78),Z7520,(R u1 Z180 1)⟩,⟨Z1131,(R Z4840 u78 78),Z1131,Z1131⟩,⟨(R u106 Z2175 106),(R Z5687 u114 114),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6557 u30 30) u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4293,(R Z7726 u64 64),(R u65 Z415 65)⟩,⟨Z1331,(R Z5132 u114 114),Z1331,Z1331⟩,⟨Z2362,(R Z5812 u120 120),Z2362,Z2362⟩,⟨(R u96 Z3306 96),Z6802,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z665,Z4546,Z665,Z665⟩,⟨(R u96 Z1652 96),Z5266,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2658,Z6050,Z2658,Z2658⟩,⟨Z3506,(R Z7015 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R Z7384 u40 40),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),Z4729,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1954,Z5533,Z1954,Z1954⟩,⟨(R u117 Z2848 117),(R Z6378 u40 40),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z249,(R Z4041 u78 78),(R Z7575 u111 111),Z249⟩,⟨Z1178,(R Z4869 u78 78),Z1178,Z1178⟩,⟨Z2194,(R Z5704 u120 120),Z2194,Z2194⟩,⟨Z3095,Z6634,Z3095,Z3095⟩⟩,⟨⟨Z493,Z4378,(R (R (R Z7758 u30 30) u40 40) u64 64),Z493⟩,⟨Z1394,Z5162,Z1394,Z1394⟩,⟨Z2407,Z5850,Z2407,Z2407⟩,⟨Z3359,(R (R Z6850 u40 40) u95 95),Z3359,Z3359⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4607 u120 120),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1737 u42 42),(R Z5302 u114 114),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2678,Z6110,Z2678,Z2678⟩,⟨Z3581,Z7070,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3832,Z7442,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4772 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1988,(R Z5568 u120 120),Z1988,Z1988⟩,⟨(R u121 Z2932 121),(R Z6454 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4177,(R Z7642 u64 64),(R Z303 u15 15)⟩,⟨(R u96 Z1216 96),(R (R Z4892 u78 78) u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2242,Z5737,Z2242,Z2242⟩,⟨(R (R Z3182 u30 30) u64 64),Z6682,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4413,(R (R Z7816 u64 64) u111 111),(R u4 Z557 4)⟩,⟨Z1447,Z5190,Z1447,Z1447⟩,⟨Z2492,Z5866,Z2492,Z2492⟩,⟨Z3417,(R Z6892 u95 95),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z843 65),(R Z4659 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1803,Z5354,Z1803,Z1803⟩,⟨(R u53 Z2724 53),Z6174,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3635,(R Z7122 u40 40),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3877,(R Z7475 u40 40),(R u68 Z161 68)⟩,⟨Z1110,(R Z4794 u78 78),Z1110,Z1110⟩,⟨(R Z2028 u111 111),Z5585,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6502,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4242,(R Z7681 u64 64),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),(R Z5067 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2274,(R Z5796 u114 114),Z2274,Z2274⟩,⟨(R Z3234 u64 64),(R Z6742 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z599,Z4506,(R (R (R Z7841 u40 40) u64 64) u111 111),Z599⟩,⟨(R u96 Z1537 96),Z5230,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5989 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,Z6969,Z3456,Z3456⟩⟩,⟨⟨Z901,(R Z4681 u114 114),Z901,Z901⟩,⟨(R u68 Z1851 68),(R Z5386 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6262,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3682,(R Z7166 u64 64),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3761,(R (R Z7282 u40 40) u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z4710 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),(R Z5414 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2810 53),(R Z6338 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4014 u78 78),(R Z7527 u30 30),(R u65 Z207 65)⟩,⟨Z1137,(R (R Z4845 u78 78) u120 120),Z1137,Z1137⟩,⟨(R u106 Z2180 106),Z5692,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3052,(R (R Z6566 u30 30) u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z430 65),Z4301,(R (R Z7739 u30 30) u95 95),(R u65 Z430 65)⟩,⟨(R u91 Z1370 91),Z5139,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2370 u42 42) u45 45),Z5816,(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨Z3319,(R Z6819 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R Z676 u30 30),Z4551,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u96 (R Z1656 u95 95) 96),Z5280,(R u96 (R Z1656 u95 95) 96),(R u96 (R Z1656 u95 95) 96)⟩,⟨Z2663,(R Z6062 u30 30),Z2663,Z2663⟩,⟨Z3531,(R (R Z7026 u40 40) u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3801,(R Z7397 u64 64),Z35⟩,⟨(R u68 Z1012 68),(R Z4756 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1962,Z5539,Z1962,Z1962⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z6398 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z254,(R Z4046 u78 78),Z7586,Z254⟩,⟨Z1182,(R Z4873 u78 78),Z1182,Z1182⟩,⟨Z2207,Z5718,Z2207,Z2207⟩,⟨Z3099,(R Z6650 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4393,(R (R Z7768 u30 30) u64 64),(R (R Z519 u15 15) u27 27)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5174 u120 120),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2425 u15 15) u45 45),(R Z5854 u114 114),(R (R Z2425 u15 15) u45 45),(R (R Z2425 u15 15) u45 45)⟩,⟨Z3376,(R Z6868 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4614,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1761 u114 114),Z5306,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2684,Z6126,Z2684,Z2684⟩,⟨Z3586,(R Z7081 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,(R (R Z7450 u30 30) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4778 u78 78) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2001 u40 40),(R Z5572 u114 114),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u121 Z2943 121),(R Z6470 u40 40),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z315 79),Z4206,(R (R Z7651 u30 30) u64 64),(R u79 Z315 79)⟩,⟨Z1235,(R Z4896 u78 78),Z1235,Z1235⟩,⟨Z2250,(R Z5741 u114 114),Z2250,Z2250⟩,⟨Z3198,(R Z6702 u111 111),Z3198,Z3198⟩⟩,⟨⟨(R u4 Z564 4),Z4419,(R Z7824 u111 111),(R u4 Z564 4)⟩,⟨(R Z1471 u30 30),Z5199,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2496,(R Z5870 u120 120),Z2496,Z2496⟩,⟨Z3424,(R Z6907 u30 30),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z854 65),Z4663,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,Z5360,Z1814,Z1814⟩,⟨(R u53 Z2735 53),Z6202,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3642,(R Z7133 u30 30),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3881,(R Z7480 u111 111),(R u68 Z165 68)⟩,⟨Z1116,(R Z4798 u78 78),Z1116,Z1116⟩,⟨Z2061,(R Z5657 u114 114),Z2061,Z2061⟩,⟨(R u57 Z3000 57),Z6518,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4252,(R Z7687 u64 64),(R u68 Z367 68)⟩,⟨(R Z1309 u30 30),(R Z5082 u114 114),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u106 Z2282 106),Z5800,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3258 u111 111) u125 125),Z6765,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),Z4518,(R (R Z7847 u64 64) u111 111),(R u109 (R u79 Z638 79) 109)⟩,⟨(R Z1551 u78 78),Z5234,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2581,Z6002,Z2581,Z2581⟩,⟨Z3471,Z6980,Z3471,Z3471⟩⟩,⟨⟨(R Z915 u114 114),(R Z4686 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u68 Z1859 68),(R Z5397 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),(R Z6282 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3719,Z7191,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,Z7295,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z4717 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1931,Z5521,Z1931,Z1931⟩,⟨(R u53 Z2820 53),Z6354,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4023 u78 78),(R Z7540 u40 40),(R u65 Z214 65)⟩,⟨Z1151,(R Z4850 u78 78),Z1151,Z1151⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z5696 u114 114),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R Z3075 u64 64),Z6602,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z452,Z4306,(R (R Z7748 u30 30) u40 40),Z452⟩,⟨(R u91 Z1381 91),(R Z5144 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z5842 u114 114),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3335,(R Z6833 u40 40),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z733 79),(R Z4597 u114 114),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1689 65),Z5284,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R Z6078 u40 40),Z2668,Z2668⟩,⟨Z3545,(R Z7036 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3808,Z7423,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4762 u78 78) u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1968,(R Z5553 u114 114),Z1968,Z1968⟩,⟨(R u57 Z2916 57),Z6422,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4141,(R (R Z7604 u64 64) u95 95),(R Z276 u78 78)⟩,⟨(R Z1203 u32 32),(R Z4884 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2224,Z5722,Z2224,Z2224⟩,⟨Z3103,(R Z6658 u40 40),Z3103,Z3103⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4401,(R (R (R Z7795 u64 64) u95 95) u111 111),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5179 u114 114) u120 120),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2461,(R (R Z5858 u114 114) u120 120),Z2461,Z2461⟩,⟨Z3384,(R Z6872 u40 40),Z3384,Z3384⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4618,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1782,Z5310,Z1782,Z1782⟩,⟨Z2701,Z6138,Z2701,Z2701⟩,⟨Z3594,(R Z7098 u95 95),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3861,(R Z7462 u40 40),(R u4 Z149 4)⟩,⟨Z1079,(R Z4782 u78 78),Z1079,Z1079⟩,⟨Z2010,(R Z5577 u120 120),Z2010,Z2010⟩,⟨(R u57 Z2948 57),(R Z6482 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z327 79),Z4220,(R Z7666 u64 64),(R u79 Z327 79)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4900 u78 78) u120 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2264 u42 42),Z5745,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3206 u125 125),Z6719,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u68 Z580 68),Z4486,(R Z7832 u64 64),(R u68 Z580 68)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5205,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2502 u111 111),Z5958,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3430,Z6935,Z3430,Z3430⟩⟩,⟨⟨Z882,Z4668,Z882,Z882⟩,⟨Z1818,Z5366,Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z6218,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3651,(R (R Z7139 u40 40) u95 95),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3885,(R Z7488 u64 64),(R u68 Z169 68)⟩,⟨Z1123,(R Z4819 u78 78),Z1123,Z1123⟩,⟨(R Z2079 u120 120),Z5662,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3011 57),(R Z6537 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4277,(R (R Z7694 u30 30) u111 111),(R u68 Z377 68)⟩,⟨(R Z1314 u30 30),Z5103,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2293,(R Z5804 u114 114),Z2293,Z2293⟩,⟨(R (R (R Z3263 u95 95) u111 111) u125 125),Z6781,(R (R (R Z3263 u95 95) u111 111) u125 125),(R (R (R Z3263 u95 95) u111 111) u125 125)⟩⟩,⟨⟨(R u109 Z645 109),Z4533,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1644 96),Z5253,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2613,Z6014,Z2613,Z2613⟩,⟨Z3493,(R Z6991 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z940,(R Z4693 u120 120),Z940,Z940⟩,⟨(R u68 Z1864 68),Z5401,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z6298,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3727,(R Z7214 u64 64),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3783,(R Z7342 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z4721,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1947 u40 40),(R Z5528 u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2844 117),(R Z6366 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z228,(R (R Z4033 u78 78) u120 120),(R Z7563 u64 64),Z228⟩,⟨Z1161,(R (R Z4855 u78 78) u120 120),Z1161,Z1161⟩,⟨Z2189,Z5700,Z2189,Z2189⟩,⟨Z3088,(R Z6618 u111 111),Z3088,Z3088⟩⟩,⟨⟨(R Z466 u42 42),Z4312,(R (R Z7754 u30 30) u40 40),(R Z466 u42 42)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5158,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u106 Z2386 106),Z5846,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3352,(R Z6844 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4603,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1718,Z5295,Z1718,Z1718⟩,⟨Z2672,Z6094,Z2672,Z2672⟩,⟨Z3563,(R Z7052 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3828,Z7432,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4766 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1974,Z5557,Z1974,Z1974⟩,⟨(R u57 Z2922 57),Z6442,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z281,(R Z4166 u114 114),(R Z7632 u64 64),Z281⟩,⟨Z1209,(R Z4888 u78 78),Z1209,Z1209⟩,⟨(R (R Z2237 u105 105) u111 111),Z5733,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6669 u40 40) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4405 u120 120),(R (R Z7805 u40 40) u111 111),(R u4 Z548 4)⟩,⟨(R u96 Z1431 96),(R Z5183 u120 120),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z5862 u114 114),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3390,(R (R Z6882 u64 64) u111 111),Z3390,Z3390⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4653,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1790,Z5333,Z1790,Z1790⟩,⟨(R Z2716 u114 114),Z6154,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3613,(R Z7112 u40 40),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3873,(R Z7471 u111 111),(R u4 Z155 4)⟩,⟨(R Z1101 u30 30),(R Z4788 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2024 u111 111),(R Z5581 u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2955 57),(R Z6491 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4233,(R Z7674 u40 40),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5057,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2269 106),(R Z5749 u120 120),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3211,Z6733,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z587 68),Z4501,(R (R Z7837 u40 40) u111 111),(R u68 Z587 68)⟩,⟨(R u96 Z1527 96),Z5224,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5974,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3446,Z6957,Z3446,Z3446⟩⟩,⟨⟨Z889,(R Z4673 u114 114),Z889,Z889⟩,⟨(R u4 Z1833 4),Z5371,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z6234,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3675,(R Z7157 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3984 u78 78),Z7510,(R u68 Z173 68)⟩,⟨Z1127,(R Z4823 u78 78),Z1127,Z1127⟩,⟨(R u57 Z2097 57),(R Z5676 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3028 121),(R (R Z6546 u30 30) u40 40),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z387,Z4288,(R Z7715 u111 111),Z387⟩,⟨Z1322,Z5112,Z1322,Z1322⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z5808,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R u96 Z3297 96),Z6794,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨Z657,(R Z4539 u120 120),Z657,Z657⟩,⟨(R u96 Z1648 96),Z5261,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2636,Z6030,Z2636,Z2636⟩,⟨Z3500,(R (R Z7006 u95 95) u111 111),Z3500,Z3500⟩⟩,⟨⟨(R u91 Z945 91),Z4698,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u53 Z1883 53),(R Z5405 u114 114),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2787 117),(R Z6310 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3746,(R (R Z7251 u30 30) u40 40),Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3757,(R Z7277 u64 64),(R u1 Z11 1)⟩,⟨(R u91 Z961 91),Z4705,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1907 117),Z5411,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2807 53),(R Z6326 u40 40),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4007 u78 78),(R Z7521 u64 64),(R u1 Z186 1)⟩,⟨Z1132,(R Z4842 u78 78),Z1132,Z1132⟩,⟨(R u106 Z2176 106),(R Z5689 u120 120),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3039 121),(R Z6561 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4294,(R (R Z7731 u64 64) u111 111),(R u65 Z418 65)⟩,⟨Z1336,(R Z5134 u120 120),Z1336,Z1336⟩,⟨Z2363,(R Z5813 u120 120),Z2363,Z2363⟩,⟨(R u96 Z3309 96),(R Z6805 u64 64),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩,⟨⟨Z667,Z4548,Z667,Z667⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5267,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2659,Z6054,Z2659,Z2659⟩,⟨Z3527,Z7020,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R (R Z7387 u40 40) u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),Z4730,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1957,Z5535,Z1957,Z1957⟩,⟨(R Z2857 u120 120),(R Z6379 u40 40),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z250,(R Z4042 u78 78),Z7576,Z250⟩,⟨(R Z1179 u95 95),(R (R Z4870 u78 78) u114 114),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2196,Z5705,Z2196,Z2196⟩,⟨Z3096,Z6638,Z3096,Z3096⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4385,(R (R Z7762 u30 30) u64 64),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5163,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2409,Z5851,Z2409,Z2409⟩,⟨Z3372,(R Z6862 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z758,Z4610,Z758,Z758⟩,⟨(R Z1738 u42 42),(R Z5303 u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2679,Z6114,Z2679,Z2679⟩,⟨Z3582,Z7071,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3833,(R Z7443 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4773 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1995,Z5569,Z1995,Z1995⟩,⟨(R u121 Z2934 121),Z6462,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z304,Z4181,(R (R Z7643 u30 30) u95 95),Z304⟩,⟨(R u96 Z1219 96),(R (R Z4893 u78 78) u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2247,(R Z5738 u114 114),Z2247,Z2247⟩,⟨(R Z3183 u30 30),(R Z6686 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u4 Z560 4),Z4414,(R Z7817 u64 64),(R u4 Z560 4)⟩,⟨Z1458,Z5191,Z1458,Z1458⟩,⟨Z2493,Z5867,Z2493,Z2493⟩,⟨Z3418,(R Z6895 u40 40),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z845 65),(R Z4660 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z5356,Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z6178,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3637,(R Z7127 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3878,(R (R Z7476 u40 40) u111 111),(R u68 Z162 68)⟩,⟨Z1113,(R (R Z4795 u78 78) u120 120),Z1113,Z1113⟩,⟨(R Z2029 u111 111),Z5586,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2979 121),Z6506,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4245,(R Z7684 u64 64),(R u68 Z361 68)⟩,⟨Z1288,Z5070,Z1288,Z1288⟩,⟨Z2275,Z5797,Z2275,Z2275⟩,⟨(R Z3235 u64 64),(R Z6747 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4507,(R (R Z7842 u40 40) u64 64),(R (R Z621 u15 15) u45 45)⟩,⟨(R u96 Z1539 96),(R Z5231 u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5990 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3458,(R Z6970 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z911,(R Z4682 u114 114),Z911,Z911⟩,⟨(R u68 Z1853 68),Z5387,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z6266,Z2753,Z2753⟩,⟨Z3683,(R Z7169 u64 64),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R Z7286 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z4712 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5415,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2817 53),Z6342,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4015 u78 78),(R (R Z7528 u30 30) u111 111),(R u65 Z208 65)⟩,⟨Z1143,(R Z4846 u78 78),Z1143,Z1143⟩,⟨(R u106 Z2181 106),(R Z5693 u114 114),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3072,(R Z6570 u95 95),Z3072,Z3072⟩⟩,⟨⟨(R Z436 u105 105),Z4302,(R (R (R Z7740 u30 30) u64 64) u95 95),(R Z436 u105 105)⟩,⟨(R u91 Z1375 91),Z5141,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u109 (R u106 Z2375 106) 109),(R Z5838 u114 114),(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨Z3321,(R Z6823 u40 40),Z3321,Z3321⟩⟩,⟨⟨(R Z677 u30 30),Z4552,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u96 (R Z1657 u95 95) 96),(R Z5281 u120 120),(R u96 (R Z1657 u95 95) 96),(R u96 (R Z1657 u95 95) 96)⟩,⟨Z2665,Z6070,Z2665,Z2665⟩,⟨Z3533,(R Z7030 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3803,Z7399,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4757 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1963,Z5540,Z1963,Z1963⟩,⟨(R (R Z2884 u40 40) u64 64),Z6402,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z257,(R Z4047 u78 78),(R Z7587 u64 64),Z257⟩,⟨Z1186,(R Z4874 u78 78),Z1186,Z1186⟩,⟨Z2210,(R Z5719 u114 114),Z2210,Z2210⟩,⟨Z3100,(R Z6653 u40 40),Z3100,Z3100⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4394,(R (R Z7779 u95 95) u111 111),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1420 u32 32),Z5175,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2454,(R Z5855 u114 114),Z2454,Z2454⟩,⟨Z3378,(R Z6869 u40 40),Z3378,Z3378⟩⟩,⟨⟨(R Z780 u15 15),Z4615,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1765,(R Z5307 u120 120),Z1765,Z1765⟩,⟨Z2689,(R Z6129 u30 30),Z2689,Z2689⟩,⟨Z3587,Z7083,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3858,(R Z7451 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4779 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2002 u40 40),(R (R Z5573 u114 114) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z6471 u40 40),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u79 Z316 79),Z4210,(R (R Z7657 u95 95) u111 111),(R u79 Z316 79)⟩,⟨(R u57 Z1242 57),(R Z4897 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2252,(R Z5742 u114 114),Z2252,Z2252⟩,⟨Z3200,(R Z6710 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u4 Z566 4),Z4420,(R Z7826 u64 64),(R u4 Z566 4)⟩,⟨(R Z1472 u30 30),Z5201,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2497,(R Z5871 u120 120),Z2497,Z2497⟩,⟨Z3425,(R Z6916 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z859,Z4664,Z859,Z859⟩,⟨Z1815,Z5361,Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z6206,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3644,(R (R Z7134 u30 30) u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3882,(R Z7482 u64 64),(R u68 Z166 68)⟩,⟨Z1117,(R Z4814 u78 78),Z1117,Z1117⟩,⟨Z2065,(R Z5659 u120 120),Z2065,Z2065⟩,⟨(R u57 Z3001 57),Z6526,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4257,(R (R Z7688 u30 30) u95 95),(R u68 Z371 68)⟩,⟨(R Z1310 u30 30),Z5085,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 Z2284 106),Z5801,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3259 u95 95) u125 125),(R Z6769 u30 30),(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z639 79),Z4526,(R Z7848 u64 64),(R u79 Z639 79)⟩,⟨Z1568,Z5247,Z1568,Z1568⟩,⟨Z2582,(R Z6005 u40 40),Z2582,Z2582⟩,⟨Z3472,(R Z6981 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R Z916 u114 114),(R Z4689 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u68 Z1860 68),Z5398,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z6286,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3721,(R Z7192 u30 30),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R Z7297 u30 30),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R Z4718 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1942,Z5523,Z1942,Z1942⟩,⟨(R u53 Z2821 53),Z6358,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4024 u78 78),(R Z7546 u40 40),(R u65 Z218 65)⟩,⟨Z1152,(R Z4852 u78 78),Z1152,Z1152⟩,⟨(R u106 (R Z2185 u105 105) 106),(R Z5697 u114 114),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨Z3076,(R Z6606 u40 40),Z3076,Z3076⟩⟩,⟨⟨Z461,Z4308,(R (R Z7751 u30 30) u111 111),Z461⟩,⟨(R u91 Z1387 91),Z5145,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z5843 u120 120),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3337,(R Z6838 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z736 79),(R Z4598 u114 114),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1698 65),(R Z5292 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,Z6082,Z2669,Z2669⟩,⟨Z3547,Z7038,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,(R Z7424 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4763 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1971,Z5554,Z1971,Z1971⟩,⟨(R u57 Z2917 57),(R Z6426 u40 40),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z277,Z4146,(R (R Z7620 u40 40) u111 111),Z277⟩,⟨(R Z1204 u32 32),(R (R Z4885 u78 78) u120 120),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2225,Z5723,Z2225,Z2225⟩,⟨Z3104,(R (R Z6661 u40 40) u111 111),Z3104,Z3104⟩⟩,⟨⟨(R u79 Z532 79),Z4402,(R (R Z7796 u64 64) u95 95),(R u79 Z532 79)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5180 u114 114),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2467,(R (R Z5859 u114 114) u120 120),Z2467,Z2467⟩,⟨Z3385,(R (R Z6873 u40 40) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z784 u32 32),Z4619,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1787,Z5311,Z1787,Z1787⟩,⟨(R (R Z2713 u114 114) u120 120),Z6142,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3595,(R Z7106 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3862,Z7466,(R u4 Z152 4)⟩,⟨Z1088,(R Z4783 u78 78),Z1088,Z1088⟩,⟨Z2013,Z5578,Z2013,Z2013⟩,⟨(R u57 Z2950 57),Z6486,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z330,Z4226,(R Z7670 u111 111),Z330⟩,⟨(R u121 Z1268 121),(R Z4901 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2266 u42 42),Z5746,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3207 u125 125),(R Z6722 u95 95),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4490 u114 114),(R Z7833 u40 40),(R u68 Z581 68)⟩,⟨(R (R Z1496 u95 95) u125 125),Z5206,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2503 u111 111),Z5962,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3441,(R Z6940 u40 40),Z3441,Z3441⟩⟩,⟨⟨Z885,Z4670,Z885,Z885⟩,⟨(R u4 Z1822 4),Z5368,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),(R Z6222 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3671,(R Z7146 u40 40),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3886,Z7501,(R u68 Z170 68)⟩,⟨Z1124,(R (R Z4820 u78 78) u114 114),Z1124,Z1124⟩,⟨(R Z2080 u120 120),Z5673,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3013 57),(R Z6538 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4278,(R (R Z7696 u30 30) u64 64),(R u68 Z378 68)⟩,⟨Z1317,Z5106,Z1317,Z1317⟩,⟨(R u109 Z2330 109),(R Z5805 u114 114),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3291,(R Z6783 u30 30),Z3291,Z3291⟩⟩,⟨⟨Z653,Z4534,Z653,Z653⟩,⟨(R u96 Z1645 96),Z5255,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2623,(R Z6018 u111 111),Z2623,Z2623⟩,⟨Z3495,(R (R Z6995 u30 30) u40 40),Z3495,Z3495⟩⟩,⟨⟨(R Z941 u27 27),(R Z4694 u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1865,Z5402,Z1865,Z1865⟩,⟨(R u53 Z2761 53),Z6302,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3729,(R Z7237 u64 64),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R Z7352 u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),Z4722,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1948 u40 40),Z5529,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2845 117),Z6370,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z237,(R Z4037 u78 78),(R (R Z7565 u64 64) u111 111),Z237⟩,⟨Z1165,(R Z4856 u78 78),Z1165,Z1165⟩,⟨Z2190,Z5701,Z2190,Z2190⟩,⟨Z3090,Z6622,Z3090,Z3090⟩⟩,⟨⟨(R u106 Z476 106),Z4373,(R (R Z7755 u30 30) u40 40),(R u106 Z476 106)⟩,⟨(R u91 Z1391 91),(R Z5159 u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2388,(R Z5847 u120 120),Z2388,Z2388⟩,⟨Z3353,(R (R Z6845 u30 30) u111 111),Z3353,Z3353⟩⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z4604,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨(R Z1734 u42 42),Z5296,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2673,(R Z6098 u64 64),Z2673,Z2673⟩,⟨Z3566,Z7056,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R Z7433 u64 64),Z88⟩,⟨(R u117 Z1053 117),(R Z4767 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1975,Z5558,Z1975,Z1975⟩,⟨(R u57 Z2927 57),(R Z6446 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z291,(R Z4168 u114 114),(R Z7633 u30 30),Z291⟩,⟨(R u96 Z1210 96),(R (R Z4889 u78 78) u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2238 u105 105) u111 111),(R Z5734 u120 120),(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨Z3158,(R (R Z6670 u40 40) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z551 4),(R Z4406 u120 120),(R Z7806 u40 40),(R u4 Z551 4)⟩,⟨(R u96 Z1433 96),Z5184,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5863 u120 120),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3412,(R Z6883 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u96 Z804 96),Z4655,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1791,(R Z5336 u120 120),Z1791,Z1791⟩,⟨(R Z2717 u120 120),(R Z6158 u111 111),(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3620,Z7114,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3874,Z7472,(R u4 Z157 4)⟩,⟨Z1103,(R Z4790 u78 78),Z1103,Z1103⟩,⟨(R Z2025 u111 111),(R Z5582 u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2973 121),(R Z6493 u30 30),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4234,(R (R Z7675 u40 40) u111 111),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5059,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2270 106),Z5750,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3230,Z6734,Z3230,Z3230⟩⟩,⟨⟨(R u68 Z589 68),Z4502,(R Z7838 u40 40),(R u68 Z589 68)⟩,⟨(R u96 Z1528 96),Z5226,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5978,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3451,(R Z6958 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z890,(R Z4674 u114 114),Z890,Z890⟩,⟨(R u4 Z1834 4),Z5372,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z6238,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3677,(R Z7159 u40 40),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3985 u78 78),(R Z7511 u64 64),(R u68 Z174 68)⟩,⟨Z1128,(R Z4824 u78 78),Z1128,Z1128⟩,⟨(R u57 Z2099 57),Z5677,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6549 u30 30),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4289 u114 114),(R Z7718 u40 40),(R u1 Z389 1)⟩,⟨Z1325,Z5113,Z1325,Z1325⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z5809,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨(R u96 Z3300 96),(R Z6796 u30 30),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z659,(R Z4540 u120 120),Z659,Z659⟩,⟨(R u96 Z1649 96),Z5263,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2639,Z6034,Z2639,Z2639⟩,⟨Z3501,(R Z7007 u95 95),Z3501,Z3501⟩⟩,⟨⟨(R u91 Z948 91),Z4699,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u53 Z1887 53),(R Z5407 u114 114),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2788 117),(R Z6314 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3749,(R Z7253 u30 30),Z3749,Z3749⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34297 ok34297)
