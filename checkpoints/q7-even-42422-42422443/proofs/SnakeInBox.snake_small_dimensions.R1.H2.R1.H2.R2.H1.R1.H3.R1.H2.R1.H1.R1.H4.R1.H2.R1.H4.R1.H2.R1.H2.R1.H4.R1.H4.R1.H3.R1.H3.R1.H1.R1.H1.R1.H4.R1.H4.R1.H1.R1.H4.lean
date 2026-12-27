import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s9982 : Store4 := (node (node (node (node (node (lf 548899) (lf 9003074083391570215076) (lf 124807858454598) (lf 548899)) (node (lf 12550627467) (lf 1859795) (lf 17181376688) (lf 12550627467)) (node (lf 1098979476296204436) (lf 3195205) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 62127843434573) (lf 15033810990) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 319495) (lf 8855486620552901755048) (lf 15235514516) (lf 319495)) (node (lf 7046766629) (lf 8121147479) (lf 7046766629) (lf 7046766629)) (node (lf 1613893) (lf 3424633) (lf 1613893) (lf 1613893)) (node (lf 14564384967) (lf 2064468) (lf 14564384967) (lf 14564384967))) (node (node (lf 1646737) (lf 16175177933) (lf 124806919143462) (lf 1646737)) (node (lf 95119232770189) (lf 141303956054201) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028805) (lf 15436144742) (lf 7047028805) (lf 7047028805)) (node (lf 120960373571738) (lf 1144027567130394702) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 9731956877) (lf 1657386792662171752) (lf 1022435876628267088) (lf 9731956877)) (node (lf 1080961229026328720) (lf 141304358953151) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1695947) (lf 125356808904804) (lf 1695947) (lf 1695947)) (node (lf 15101272273) (lf 138553901662310) (lf 15101272273) (lf 15101272273)))) (node (node (node (lf 1204359) (lf 9076870068535266394278) (lf 127558583681128) (lf 1204359)) (node (lf 1351717) (lf 2007157) (lf 1351717) (lf 1351717)) (node (lf 136351858458792) (lf 3424599) (lf 136351858458792) (lf 136351858458792)) (node (lf 132506252353741) (lf 16107602032) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 1368199) (lf 1941707) (lf 1022425977131155478) (lf 1368199)) (node (lf 11879653541) (lf 8523800631) (lf 11879653541) (lf 11879653541)) (node (lf 1026930679425286276) (lf 3359103) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136903762043081) (lf 16644833400) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 7379454317793767374980) (lf 16980484269) (lf 1044959919260631078) (lf 7379454317793767374980)) (node (lf 792728653582860428) (lf 9445854497302812229816) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13490512069) (lf 2064519) (lf 13490512069) (lf 13490512069)) (node (lf 139103322218701) (lf 1117018063994028132) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 10403094675) (lf 132506789224625) (lf 127558584336488) (lf 10403094675)) (node (lf 12148170915) (lf 141304358904033) (lf 12148170915) (lf 12148170915)) (node (lf 121510062301381) (lf 139650460065918) (lf 121510062301381) (lf 121510062301381)) (node (lf 827491) (lf 8855464093750886432854) (lf 827491) (lf 827491)))) (node (node (node (lf 7158066364012550996100) (lf 66527500755045) (lf 124805576818724) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 16980582645) (lf 125906229502117) (lf 125906229502117)) (node (lf 104466155454618) (lf 3424613) (lf 104466155454618) (lf 104466155454618)) (node (lf 8855446076609906933904) (lf 1835062) (lf 8855446076609906933904) (lf 8855446076609906933904))) (node (node (lf 1253511) (lf 1859787) (lf 124807724351556) (lf 1253511)) (node (lf 15637815465) (lf 16712130775) (lf 15637815465) (lf 15637815465)) (node (lf 56630687948871) (lf 1409157) (lf 56630687948871) (lf 56630687948871)) (node (lf 1008925627905540248) (lf 16913317990) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 13624369291) (lf 7449927759) (lf 127558583976040) (lf 13624369291)) (node (lf 1062946280693858444) (lf 1153060609204256988) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564270277) (lf 12483657861) (lf 14564270277) (lf 14564270277)) (node (lf 2089185) (lf 1117024661063794800) (lf 2089185) (lf 2089185))) (node (node (lf 7748434236364146507923) (lf 9445818464107209818288) (lf 17181130892) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 141303956250849) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117504253868195217548) (lf 1035945571099918422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859779) (lf 1135033564296691798) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1220741) (lf 136905372803273) (lf 15235268756) (lf 1220741)) (node (lf 127005338427555) (lf 16980549813) (lf 127005338427555) (lf 127005338427555)) (node (lf 17047216302) (lf 3375473) (lf 17047216302) (lf 17047216302)) (node (lf 1728659) (lf 2064570) (lf 1728659) (lf 1728659))) (node (node (lf 1253509) (lf 7584194661) (lf 1022431475628900388) (lf 1253509)) (node (lf 12550791339) (lf 1693419988264583256) (lf 12550791339) (lf 12550791339)) (node (lf 8486466157489772093574) (lf 1106004) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 14832787611) (lf 17047715966) (lf 14832787611) (lf 14832787611))) (node (node (lf 918828891447050372) (lf 16175194287) (lf 124809335308356) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 139104597410012) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15638143177) (lf 16912842885) (lf 15638143177) (lf 15638143177)) (node (lf 139653010866382) (lf 138552827101238) (lf 139653010866382) (lf 139653010866382))) (node (node (lf 12416393365) (lf 2007267) (lf 14765211796) (lf 12416393365)) (node (lf 1098979476296319140) (lf 3260681) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1695823) (lf 16107536496) (lf 1695823) (lf 1695823)) (node (lf 107598678076773038304280612) (lf 15234973836) (lf 107598678076773038304280612) (lf 107598678076773038304280612))))) (node (node (node (node (lf 1138821) (lf 57731273252903) (lf 124808529543248) (lf 1138821)) (node (lf 102264984453258) (lf 1859763) (lf 127558114279528) (lf 102264984453258)) (node (lf 136901614280873) (lf 3342663) (lf 136901614280873) (lf 136901614280873)) (node (lf 1513254010252525640) (lf 16912859182) (lf 1513254010252525640) (lf 1513254010252525640))) (node (node (lf 581639) (lf 9150634525732254580904) (lf 127558583746664) (lf 581639)) (node (lf 11342766245) (lf 8121147447) (lf 11342766245) (lf 11342766245)) (node (lf 55531042086981) (lf 3449251) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076770979996205891734) (lf 16913186902) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1384601) (lf 16175177901) (lf 1022425978204897318) (lf 1384601)) (node (lf 97318390243469) (lf 136904835801273) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973352521) (lf 16107233392) (lf 5973352521) (lf 5973352521)) (node (lf 15101305037) (lf 139650057355348) (lf 15101305037) (lf 15101305037))) (node (node (lf 11879456911) (lf 141303419363505) (lf 1044959922079203408) (lf 11879456911)) (node (lf 1080961229026295952) (lf 17249067199) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1663171) (lf 131953878671472) (lf 1663171) (lf 1663171)) (node (lf 17248821465) (lf 1135024767532449868) (lf 17248821465) (lf 17248821465)))) (node (node (node (lf 1597575) (lf 9076843046387410583718) (lf 17181728908) (lf 1597575)) (node (lf 1315073083908046852) (lf 8121131109) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 136351858458776) (lf 3473751) (lf 136351858458776) (lf 136351858458776)) (node (lf 8855446076609906966728) (lf 16644472952) (lf 8855446076609906966728) (lf 8855446076609906966728))) (node (node (lf 1630343) (lf 1941675) (lf 124809334931478) (lf 1630343)) (node (lf 12416524453) (lf 7986798679) (lf 12416524453) (lf 12416524453)) (node (lf 1026932878448541828) (lf 3383707) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136903762043033) (lf 2064608) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 9597722763) (lf 15906480301) (lf 140752723427366) (lf 9597722763)) (node (lf 1062946280693907620) (lf 9187586568371679461560) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027399367) (lf 17046741118) (lf 14027399367) (lf 14027399367)) (node (lf 138553499295948) (lf 1144039661758300260) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 10403111059) (lf 141303419117745) (lf 17181728988) (lf 10403111059)) (node (lf 12148170899) (lf 141304224751857) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301325) (lf 963882479503720524) (lf 121510062301325) (lf 121510062301325)) (node (lf 843875) (lf 9150611998930776129622) (lf 843875) (lf 843875)))) (node (node (node (lf 303109) (lf 66528037642343) (lf 124805711036454) (lf 303109)) (node (lf 6641602578041397330052) (lf 16712114405) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 102816283967642) (lf 3457381) (lf 102816283967642) (lf 102816283967642)) (node (lf 5839167571) (lf 2064438) (lf 5839167571) (lf 5839167571))) (node (node (lf 1384583) (lf 1859755) (lf 15235514522) (lf 1384583)) (node (lf 15637881001) (lf 2039929) (lf 15637881001) (lf 15637881001)) (node (lf 98531217785703672605851654) (lf 1474695) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117015867454455960) (lf 136355548954736) (lf 1117015867454455960) (lf 1117015867454455960))) (node (node (lf 112711552868493) (lf 8523735119) (lf 17181728944) (lf 112711552868493)) (node (lf 1433647) (lf 140754468897004) (lf 1433647) (lf 1433647)) (node (lf 15638012101) (lf 125355869380708) (lf 15638012101) (lf 15638012101)) (node (lf 1761487) (lf 1144046258828066928) (lf 1761487) (lf 1761487))) (node (node (lf 83572884127876) (lf 9445818464106941382832) (lf 120960238846032) (lf 83572884127876)) (node (lf 101716973625493) (lf 1157564759124345056) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854109071898132620) (lf 1035953267681312868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859747) (lf 138553901973606) (lf 1859747) (lf 1859747)))) (node (node (node (lf 1351813) (lf 136905372803241) (lf 124807724302404) (lf 1351813)) (node (lf 1035920284480454790) (lf 16443547829) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4765294659) (lf 3441009) (lf 4765294659) (lf 4765294659)) (node (lf 12544308436063486623812) (lf 17047175294) (lf 12544308436063486623812) (lf 12544308436063486623812))) (node (node (lf 1384581) (lf 7315693645) (lf 1044959919126413348) (lf 1384581)) (node (lf 12550758563) (lf 141303956299961) (lf 12550758563) (lf 12550758563)) (node (lf 4899528773) (lf 14362402902) (lf 4899528773) (lf 4899528773)) (node (lf 14832722075) (lf 138552827805782) (lf 14832722075) (lf 14832722075))) (node (node (lf 918828891648401540) (lf 16040911023) (lf 140752723673156) (lf 918828891648401540)) (node (lf 132503030833321) (lf 1720444884832141422) (lf 132503030833321) (lf 132503030833321)) (node (lf 13893214411) (lf 139649520541822) (lf 13893214411) (lf 13893214411)) (node (lf 15101305049) (lf 138552291049550) (lf 15101305049) (lf 15101305049))) (node (node (lf 14563877013) (lf 2007219) (lf 17181130900) (lf 14563877013)) (node (lf 1098979476296319124) (lf 3326217) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 44535523106831) (lf 16644407416) (lf 44535523106831) (lf 44535523106831)) (node (lf 107598678076771388835266596) (lf 124805576753188) (lf 107598678076771388835266596) (lf 107598678076771388835266596))))) (node (node (node (node (lf 1204357) (lf 108203214782563847118798918) (lf 124809066414168) (lf 1204357)) (node (lf 2617548835) (lf 1728691) (lf 140752253911108) (lf 2617548835)) (node (lf 136901614280857) (lf 3342673) (lf 136901614280857) (lf 136901614280857)) (node (lf 1513271052884082760) (lf 13691682892) (lf 1513271052884082760) (lf 1513271052884082760))) (node (node (lf 1171591) (lf 1958125) (lf 17181728916) (lf 1171591)) (node (lf 11879653543) (lf 8523800679) (lf 11879653543) (lf 11879653543)) (node (lf 97926681079912863791333380) (lf 3473785) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66526426882133) (lf 15302656100) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 1646745) (lf 16980484325) (lf 1022431475763118118) (lf 1646745)) (node (lf 130304007577765) (lf 9445854497302812360920) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047094345) (lf 16644104312) (lf 7047094345) (lf 7047094345)) (node (lf 16980386013) (lf 1035953270701211748) (lf 16980386013) (lf 16980386013))) (node (node (lf 11879456909) (lf 141303419314385) (lf 124809335472216) (lf 11879456909)) (node (lf 1080961228892078224) (lf 141304359002361) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1663115) (lf 136351925182584) (lf 1663115) (lf 1663115)) (node (lf 17248821457) (lf 1135033563625603148) (lf 17248821457) (lf 17248821457)))) (node (node (node (lf 1204363) (lf 1908841) (lf 124804637294614) (lf 1204363)) (node (lf 10773348921001831055364) (lf 8121131093) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 136351858360472) (lf 3277145) (lf 136351858360472) (lf 136351858360472)) (node (lf 8855378520966094717072) (lf 2064564) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 1188989886728814596) (lf 1958115) (lf 15235219610) (lf 1188989886728814596)) (node (lf 15637749925) (lf 17114800375) (lf 15637749925) (lf 15637749925)) (node (lf 1026932878649892996) (lf 3441023) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904298930377) (lf 17047486590) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 10403029131) (lf 8523751535) (lf 15235219632) (lf 10403029131)) (node (lf 1062946280693907596) (lf 1040507) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564270279) (lf 17046757502) (lf 14564270279) (lf 14564270279)) (node (lf 1843415) (lf 1080990366486626406) (lf 1843415) (lf 1843415))) (node (node (lf 12013756563) (lf 9445818464107210014928) (lf 140753059471464) (lf 12013756563)) (node (lf 12550824099) (lf 141304224751841) (lf 12550824099) (lf 12550824099)) (node (lf 121509793800333) (lf 117656804573268) (lf 121509793800333) (lf 121509793800333)) (node (lf 1876195) (lf 8855473100950141190230) (lf 1876195) (lf 1876195)))) (node (node (node (lf 565253) (lf 66528037642341) (lf 15235154068) (lf 565253)) (node (lf 8412490009117514285188) (lf 16712114357) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 855786745484361882) (lf 3457383) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1761491) (lf 1835194) (lf 1761491) (lf 1761491))) (node (node (lf 1646727) (lf 1663147) (lf 17181728922) (lf 1646727)) (node (lf 11745468587) (lf 13872496543863466164312) (lf 11745468587) (lf 11745468587)) (node (lf 8486430125394151096454) (lf 13691314252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810643) (lf 16913399920) (lf 1810643) (lf 1810643))) (node (node (lf 774698310208405636) (lf 8523735087) (lf 15235268792) (lf 774698310208405636)) (node (lf 105015240155303) (lf 140754468896988) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564335817) (lf 131952939147376) (lf 14564335817) (lf 14564335817)) (node (lf 2089167) (lf 1144050656874578040) (lf 2089167) (lf 2089167))) (node (node (lf 98966046916740) (lf 9445818463007429755056) (lf 17181671564) (lf 98966046916740)) (node (lf 134702591025317) (lf 1157564758855909600) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707854107422429315212) (lf 1835180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 57731139018789) (lf 124804100358158) (lf 57731139018789) (lf 57731139018789)))) (node (node (node (lf 1613957) (lf 9150666052579048063176) (lf 124807858520134) (lf 1613957)) (node (lf 2751782949) (lf 8523817079) (lf 2751782949) (lf 2751782949)) (node (lf 13356277955) (lf 3457393) (lf 13356277955) (lf 13356277955)) (node (lf 48934106488855) (lf 16913104972) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1253521) (lf 16175177957) (lf 140752723410980) (lf 1253521)) (node (lf 12550758539) (lf 141303956185305) (lf 12550758539) (lf 12550758539)) (node (lf 5436416069) (lf 1835141) (lf 5436416069) (lf 5436416069)) (node (lf 1728667) (lf 139650057355318) (lf 1728667) (lf 1728667))) (node (node (lf 783705509597364358) (lf 16040714415) (lf 124809335324742) (lf 783705509597364358)) (node (lf 132503030833297) (lf 1720444884832141422) (lf 132503030833297) (lf 132503030833297)) (node (lf 13758980291) (lf 12483723397) (lf 13758980291) (lf 13758980291)) (node (lf 15101305041) (lf 138552827920470) (lf 15101305041) (lf 15101305041))) (node (node (lf 14564139161) (lf 2023651) (lf 14765457556) (lf 14564139161)) (node (lf 9002839869819446395028) (lf 3195173) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027448519) (lf 2064556) (lf 14027448519) (lf 14027448519)) (node (lf 9003074085041039229124) (lf 15235154060) (lf 9003074085041039229124) (lf 9003074085041039229124))))) (node (node (node (node (lf 1138823) (lf 9076870068535266394310) (lf 15235514508) (lf 1138823)) (node (lf 11208532131) (lf 1108019663920054450) (lf 11208532131) (lf 11208532131)) (node (lf 101716906541208) (lf 3424597) (lf 101716906541208) (lf 101716906541208)) (node (lf 132505178595533) (lf 1835188) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 1237127) (lf 1941731) (lf 1022408384944848918) (lf 1237127)) (node (lf 12416524455) (lf 8523800663) (lf 12416524455) (lf 12416524455)) (node (lf 8412634141899923931268) (lf 3219847) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1549304248486510664) (lf 16107962480) (lf 1549304248486510664) (lf 1549304248486510664))) (node (node (lf 1646761) (lf 16980484301) (lf 124809335062566) (lf 1646761)) (node (lf 130303739076749) (lf 9445854497302812360888) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047159881) (lf 2064517) (lf 7047159881) (lf 7047159881)) (node (lf 16980353229) (lf 1080989266974998628) (lf 16980353229) (lf 16980353229))) (node (node (lf 14026940557) (lf 141303419314353) (lf 1044959922616074328) (lf 14026940557)) (node (lf 12550840499) (lf 141304358969585) (lf 12550840499) (lf 12550840499)) (node (lf 1679437) (lf 16912957573) (lf 1679437) (lf 1679437)) (node (lf 1153045214430691536) (lf 8486529212276024311894) (lf 1153045214430691536) (lf 1153045214430691536)))) (node (node (node (lf 1597579) (lf 62129454243941) (lf 15234973844) (lf 1597579)) (node (lf 99517413531813) (lf 7852564565) (lf 99517413531813) (lf 99517413531813)) (node (lf 104466155454634) (lf 3342681) (lf 104466155454634) (lf 104466155454634)) (node (lf 8855446076609906966672) (lf 17047126142) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 1187975) (lf 1958091) (lf 15235268762) (lf 1187975)) (node (lf 12416589993) (lf 16712130791) (lf 12416589993) (lf 12416589993)) (node (lf 1630279) (lf 3473791) (lf 1630279) (lf 1630279)) (node (lf 136904298930329) (lf 16913301604) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 10403045515) (lf 7584211023) (lf 15235514544) (lf 10403045515)) (node (lf 1062944631225090188) (lf 141304224719069) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027399365) (lf 12081004677) (lf 14027399365) (lf 14027399365)) (node (lf 1843407) (lf 1117019163505655910) (lf 1843407) (lf 1843407))) (node (node (lf 14161240211) (lf 9445818464107210014896) (lf 10335977612) (lf 14161240211)) (node (lf 12550824083) (lf 141304224686305) (lf 12550824083) (lf 12550824083)) (node (lf 8707854109071898132676) (lf 1026938371845161046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1892579) (lf 9150621006130030886998) (lf 1892579) (lf 1892579)))) (node (node (node (lf 1155205) (lf 136905372803301) (lf 15235219604) (lf 1155205)) (node (lf 8412526037914533249156) (lf 16980549861) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17047216314) (lf 3285391) (lf 17047216314) (lf 17047216314)) (node (lf 1728707) (lf 15302344804) (lf 1728707) (lf 1728707))) (node (node (lf 1187973) (lf 1071986468854513834) (lf 1022408385884373028) (lf 1187973)) (node (lf 12550774955) (lf 1693419988264583272) (lf 12550774955) (lf 12550774955)) (node (lf 8486466154191170060422) (lf 13825531982) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810587) (lf 16913465464) (lf 1810587) (lf 1810587))) (node (node (lf 918813498284261508) (lf 16175194343) (lf 127558584041576) (lf 918813498284261508)) (node (lf 131404458762415) (lf 140754468831452) (lf 131404458762415) (lf 131404458762415)) (node (lf 15638077641) (lf 136350985658488) (lf 15638077641) (lf 15638077641)) (node (lf 17114521807) (lf 1144027563506122806) (lf 17114521807) (lf 17114521807))) (node (node (lf 98966248267908) (lf 2023669) (lf 114359545266256) (lf 98966248267908)) (node (lf 828761849185206420) (lf 3211529) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8707854109071898083468) (lf 15302230116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 107598678076773038304280644) (lf 15234924684) (lf 107598678076773038304280644) (lf 107598678076773038304280644)))) (node (node (node (lf 188423) (lf 9150666052579048063144) (lf 124809066479704) (lf 188423)) (node (lf 7046766631) (lf 8121147495) (lf 7046766631) (lf 7046766631)) (node (lf 14161600707) (lf 3482023) (lf 14161600707) (lf 14161600707)) (node (lf 12618104419557713788998) (lf 16913121358) (lf 12618104419557713788998) (lf 12618104419557713788998))) (node (node (lf 1384593) (lf 16980517101) (lf 124806382272550) (lf 1384593)) (node (lf 97318390292645) (lf 141303956185273) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286981) (lf 1835143) (lf 5973286981) (lf 5973286981)) (node (lf 1663131) (lf 16912957620) (lf 1663131) (lf 1663131))) (node (node (lf 927820697673220230) (lf 1974385) (lf 140752723689542) (lf 927820697673220230)) (node (lf 1080961229026328744) (lf 210015244730486) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1679563) (lf 16912908421) (lf 1679563) (lf 1679563)) (node (lf 17248821469) (lf 16913268922) (lf 17248821469) (lf 17248821469))) (node (node (lf 12550627475) (lf 2023635) (lf 17181671572) (lf 12550627475)) (node (lf 1098977826827436180) (lf 3350935) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8781587041621250719886) (lf 17047060606) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9003074085041039229092) (lf 15235219596) (lf 9003074085041039229092) (lf 9003074085041039229092))))))
set_option maxRecDepth 524288 in
private def p9982 : Prog := (q (q (ReplayFast.packedGroup 6 0xa4c0ff400580e601dc0068005011e0152115c06501a107de033816b0919075e005812881d303a4008415385220ad2099c24504e90306060816e81a3013402a40c1849601540b840a3826208440fb406f81460c340d3406d80de01b2046c0c1046d0006000808c8193032411580d08237003402a410582a604a207ac34d06960122052c0690149001600280090091000e0018007009103c607a80f1050d03ce08d8203026501860308054814b01ec0394071814a01c403483f900e20924052800d03ae025c11982bf01e6041215fc0cb019e019402b4097846607b40f981c900ae00fc0328097019501c6052807100d6103a038c0a5049209e416c8281050606dc03841d7849209e424f410581861132052c24904f20b640e3824904f20b4c05282eb05b209e413e82bf05ba08cc245828304f2033c0eb840f00ea01cc08280f8857f08cc245828304f20afc224807301f60f1216ec2dd04cd0f160e481d7081d0b7603a807301e601ec1654267836e103a0ebc43f0945072611980cf082203320d9c1ed03de0f141e48213078d022e04582dd087504d6133821c814b107c1198249014a04d406780a9019904d61248233014a010c01f803303e207b413c82d9085a04a420d848b05a6013424684a50616072403581b3026a02a420a4135846607bc0f880cb01b60bd41f3813703ae04d2052c24904f20b640528417005e10340e3848c881b00c4004824904f208cc14181ed03e6033c2068096882f029420b80a507fd122e00d8017019d10b60528035083e0ffc20bc4a5082d0fae119828303da07cc13c80cd019612941f5441f814a10b220dc0a5049209e416981ed03de0874133844c882307b40f9848a881b01cc07d43eb81f6025a1e8c1ed03e20fa21e7c3d1079d022e050809f086d0216042808a87d305b409543e784fa0a040d181ed083a108c206841b083e10440ce81f507ce0fac10983e888a30b4c0ef82d8887f001c0178056814b0924119843f014a032c055c0f30155029621f8079015e043204dc0a5013510fe20a80af050607b40f9827907ee0c7c07f810887df114404f843e82d305340b443ed883a067420643e783da07bc1f383ef042a0fb21e8c20f07a112be0348074815707b40f980aa8853008c00f8428895b09f414081ef03e2068c0be8134895707b40f980ad012d06860f681f1025105a60f781f1034204da093c169029e049a252c019094912a60f681f1094f054409440ab8156025a252c06909470134185444983da07bc0228043044109d614b82d8823b047409440a7814e026a139c06500a9089611f844883d709d41128272837b09040c4826c81db07ac07640bb837a02ea250c247093f071c16c449d8232043a24bc20d04c1118e126829d020105de0bb832e8653039c19480f900f201ca0cac463065905de188826080bf0654143405d8096018402a805700be01740ad825d092d05c60bb822902e1126e0338190893308941178172892f092c19344958492124e14c82d88923057c0b9406d80da0a1a247c06900e51236026805680bf012c030805e891702a404b4463861e0ada0a1c14308c5122601f848887870f5414683c2891300f4086431f81860252167c2cf052e04a40b7411182260c7c088448780f601da12ac27b022508ee12a810083f708ec0fd444985320b4a193c0b5046d07ee09181fa8123024407f42df85360b7a0fec29b03f9066e0d2819a8647039c07d432181ce0a1a18fc0b902310c7605b8486825f08340978206856b072415a43198166088218bc28b04220ada18ac21103d308ec0f442df812203e215ac24705a10aae058822083d3048c0f44205834a0ad20fbc1eb040903b615580ec83d307a40fb408d80260232092c015024904ce0118132859b0b3416f4311863e0c72187c32306410c1e1918306860b0c8c18842ff85fe0c3a181c2ff06090c0617f830285f70c9c180402d85f600b217bc2f7005907e60f481f883f707a40fd4313816e0c5a153c253054d026e014809a826f00ac09b4135805604d209cc02b0271025600d809480b3005c02c4057802e015a03ac01900e901ce00c807280bb009402e405f804a017a02dc01700b501de00c807683ff07b40ff420b83de082a104c1ef0411081e0f782068127006c04940978036025a093c01d024d04ae00e812a82530074094412d803a04b2100c1ed04010b6e0d682da820f0b14163807d020d0c2600c801b052a0ca216ec09d0891087e18f8312811700b410f808a85b706bc02442058556067c16d8204846b04840cd421f83160bda0e0c07d009106661918308832f0c7c18a40ef84620a040e040ed8262081205dc0bb0226087c07680ee8147028c01640bb846a02ec05e819882cb065c00840e1817208da06fc0e1007e037a0b1c2cd05520b72077c0ef02ca058c00843178492032a185c1f103e60042153c2a702010b5e0e4824705ad0a16142831885f3093408042db862a0c7c1854101859a0b6a051c31705f1021e00d80a3010e025a07bc0f704f6040215dc2bb0219121e073810e814b029405180ca865702dc11b42fd816a096c06c418f8496032a02ac01700a9062e19382fc8083062c020818e8653039c07f41fd83da07f2085c15f03810426085804302110a161958328843f07041428112833307040cb81990021087610e8047043d) (ReplayFast.packedGroup 6 0x9040ae40b1851607f203fc0a3065100ee061822a8073005c03f80ee806f0bc40f5401d802e01240be80b1058d006e11e8217011d005e1a3833d038a005c0e8801b05da0a44168824906b5006e00b81d101c9005e00b803900360c240928350803702d401b803b0072038c087834e802f0074064801d016a00dc01d803901c6005c00d831306a9007607b80b5006e00ec01c80e3002e007400d817701d60c4c1a940f7802e02d401b803b0072038c00d836506260d5a064c03906c5005e01c80b5006e00ec0718017003603241ac4039825600e411f80f70262122c05b835c826304ac01c80f7069d04ae1a38127847e0a4409340f7847e028c07b812785d60b4a092c0b5006e00ec071810e816b0d1c05a8330820b0934130403986ce0d7c073803881d70d8400e836681cb0e3c01c80e706d1007614b801c816b02d4124848a800307d40008124815f09f414081a3029612b2055c157030d022e13281908047053c254814f03da07c40828022808b07b40f983ef023a022a011c0230342027c0228413032a0672031c19507dd0116011819d015606540454023829e01140f681f100460fa42024023829e07b40f88199008a053c0938143033a03ac09580af0046066c016830305fe018a057c3d1029d018e0a7812703de100c200818502f6097c1fa840b07fa077c03180af01ca051c038813107e504ae011814f024e07b40f8812b02da066c01683030306100a0cdc01303360fda011c195004503ae075814e834310240a783d1008906760a7804503da07c4095816d07fd066e1fd80ab07fd01162108045091e03ba022c045029d008e0118021088503f607e845c809f07bc0d9819b009e08541e6419b83de0f3c0d9418783da07bc13482aa81fb11940ce842a81d707b4075406b804e01ac07e416b84fa0a04013802b0345053e22c81b70861016e0b581ca804b05ac02d4019804a00620a3c14f034d03f60f981f1002e03f2059c0b30586061a0a2c28304f203ec208404f8422083c1d94019803207cc0f8804f00d200420a1c143028e051423041438286119a093c1ed03e2049a0ccc1670255064e0c9846c808b01140d0419583de07cc05341938896080c22f405588da116c0fa843c8007000c02a418f82b208820c3c157026d057e10c821b0091054e0a783a8829b092416c4141849202dc12a82d8826f07bc0f68222812b02b404a4091810e039c048807905bd03f602680108073028c01d801b003200e407e412f816e063a051c1950426028a042c0210109028e14c80a3077104060af81c302dd028e08080a3030e0652051c195048a053c0a6829905120cbc196821f060e0c3c051812f026e054c1f283f1048206240e1815f034a064c11a816e826f048c0cc819b07e104be0a081948147028c09b8195029e073413b8195048a0cb4097829907b104de13b8195048a0cb40978257061e053c14d8299051204dc0e4820d040e03ac1288241038608740de413784ee0654122832d025e0cbc10f814f029a0a640b381fb011208dc0e683ba820306540a6829905120ed410a813681470a640ca8245029e0a740a68277039e07341ed83dd04a604040d2819301460cb409783e084a307341f1424585320e82121c065091908de05b8243019e021a0cac299052a0eda0c3c29d0599042e0e1810a829b0a6c14c83ae826f0a740ca409d829a04da042c09d0109056e03280e4828307340a740bd82b6061c0b7405980b2092c05e8112821b09040864125828204920fdc28f03f507a614781e882e30904137415d831205cc0b8849902ba04140de410d831209c200ec245003903de01d801b003200e408680f6842707440a740ed85320b52062c21301d902fe05f80c5046d07ae0c481ea84030974100419f848609ba097c257025d066614683148203094c08040cd84860332097c2a1034a064c0cc830f033e04bc102414f870e0dd415983ab05320924038849505a60e5418e8087037206ec19082e105ea0464070c25901c101fe040807f061504b60a7812c84030924038832682a30544096401d803a006c100406f828e01ba0ffc09903fd04960fa8124849f0abc1034205851a08120b2c28d02c9066e0c9819a843b057c0f2816e840b0a84102405180a207441cd410f8036005c064409185360242028c05105d20bbc1dc405183a2014203cc079091d021e05b80e7022501461bf83b900a2071424a83d280a3014402ec1c5092901461288275038a0bb408483c300e2092405b813305b20f2c13d8239021e0f5410a805d01ae0cac0288087057e056c1e0824f04c20c6c18781fd0779021e10a8239011207e4182821f039e0c6c192826103fa093c1eb405d816e0924099807106260334043805d05fa08742414275816e0924089827b08a109460e280b704920b6413d849c819f0afc02680ce84130abc10441658542069415c40d180ce034208ac115050e01b4040816481fb043407e424b809a01620ffc25b092e08220fec21503930a8c15b40cb816e032a0cac19508c505de126823908c608540bb41c1844e0faa0dac247059d025e1138096817706d405d40f3828203ca0a9c29f062d052611381c881db0944076411d81520c7a030c2ed02a5012e025806081d7052408e40e981d603a20bec0af0381016e033805a8273052c0be81388127024c0fe8094811f)) (q (ReplayFast.packedGroup 6 0x4017803503ce0b5c0c6400783a2006a000c349001200040038083002a01cc23c401580e6007c175811a800308fc19984930002071c21f40018666089411f84930012005403f80b7019a021c13181bb000100560738493014600c40048033094201cc03f801501ee06e415d8018803f07140a9401b80360cfc1ca8153070e0ab4050801e80370e541ba838700360e041c88027075a09340b1832d061e028c073808701220e9405883a9004a06fc0ec82010755006e06981190035009e1d38153024e0eaa00dc375063a0e1a007c1c305e206240f3801b001e0bc40c48241035e0b0c08080db00ca120200dc00f042e0bc40e180b4801f00dc17881890262070c0a1824102de079c0d781ad001e00cc00584a70186006a007c0370312070c17881e7035e06b40248131028609040b78065010a02a40478129001e09ca012c2b10049004e0e280128003000405f40258002017a011c00101c1008600080e8803f0004075401d800201b200cc00101e1005e00082868027070c009401580b211ba009c1df036e0e641c68471010e0452002c1c7024900060098015002e07840b58001026e00ac0148027000a07bc234844708ba03f40a34017802a006400280230242043c015802702d603f400b4019800a078c2354015802a0014077803900d2101a00ac421000b004c0008005026e00ac01481ed03e6077c2298019023a102a002c005002700040a9400583ba076c0db83f903be00142528434800b0014035840e800b00140008023002a08cc14181ed044e07bc0f9840f084a008409a811d048608ac07181670076026c00f801d005a0c0c012825f030a11140098438804b0004012403b850607b40f9811d01c600040844021889a00842074025809e108a010c1c300021224246401d88ae027c2204019804604840f681ef00aa03fa00bc02303da0dac1b6812306dd0016011813d027e1182000c0250002018c0008005004a043401080a50865000600283f7004a0554086800103a6126c00b82c104d6113200bc025000206ac1fb8005081e0344033848d009a0554086822d0506074c24d80170012020c00c80e3019200ec059819e803308b400283f700ce103c24680d1004a00040d58155002e00cc13e8231044e09e404680ab020d00061fb8005081e03440fb8067091a059c035802502aa0434011801504fa08cc11381ef03e607c413c809d01f6010c03e8429083a070409d81450156026c1638469008a09ac17b802d09360004180817901e610da002c025009602940778025021a006402580a507f201ec03b81a9003a008c0908283044e07cc02082c101ca001401f809300e2014c0e54019804a0104160804b021a016c1fc8019018e0764171845480b7009402082c100960a0c0f681f300de016a031c0a507f10106025806300f20102025c02500460484141842505820fdc20780c9036e043c04b80f8803b012c01282bd003a01e41fc401d804a01ec15e8159058609f4116828303da089c0f7827900b601cc00e827101ca02b40c7405b890e0092025c3f7004a0b0c14180c90956008c0908233044e099c08780ef019e092a012c0250096052403984a480970fe4025812b004a0a0c0f681f300b601c404a80e50195016e086805a80df039408e844c80970fe40378025045a08cc0f781f3008201c417282eb0096032c08180a702b6036408c842e80df0104031c22704f20b4a02dc2330506044c1ef404184660a0c0898398804b09f413c808b0596016c0f7802504ce101c077806b015e04e407c8071009a119408681f1017a0b9c0ea8041006a00e4031803b01760efa031c4690566018c011801508520fb403740bd80d602bc06e80f900e2008c086812105e602f40ec408b80b6099c20380ef004a019c07c8071021a099404581d505e5016e133847e804b099c20380ef0046048402682310181008602d8071004900060c582fb0001007e010801f084d04360a7810d00f2055a086c3f7022e008c090810d03b607840a5410d821a055e11981170506044a086c14f036e04320a7c11703be079420380230242052e087843f0071045e0a581d1022e10ba060c0c100ca113a0a5c14b00d2074408b8418821b09f411681ed03de09e416281e70592055c05580dd021a0c620a5c3f9029306dc203407984fa09e40528079059101ce004803100e5051e1018370826f00d40198136823706dc23d408d811a09ba07cc0230242092c068810e80d301a407c40cb80ee01d401e811a811b032c255808c80fb01f40d84143831209040b9405784b6093a00bc049002e05c2006c00d00ae11d2061c0650186000a098c229045e09b2095c27904fa0b2a092c24709210376033848c812f025c026814881b70864092404981b603740244125842e075c00b40ff83260dca020c0230242126c07f8040820b0be41428104817702ec071401d80ca007208ac0e700b1043e113823102dd03fe113823102e903ee01a80310361031e0b480fa8183030402b408d818e023205ec241017903ee118822d02fd022e0ab808a808f0a3c0fc4043808e010c0d840f9809a020a00bc01702bd03a600b81148177005c07440a1802e02ea042c01705b5004600b80108093005c024400181420002009c013010903de051832281d7028c19040e5814603e2071c0a301fd032605180fa816b) (q (ReplayFast.packedGroup 4 0xcc0b080228043009c048801e801f003c01040238046008201ec2f1004100ee12080208073097c06f400d84720032014c007005100de0e781cd001200cc0038029054e0cb41878165005500d6096815103cd002600483a2806700241cf403180120e0a017c009072500b600483b6805700241d0402980120ee2013c0090731009600483b0804300241da401f80120e3200cc00907390056004837c802300241d7400d854a0032004c01b002a00440e280ed00120e1200ac2d700230144176801105de077c00c8495002a0e2200cc01505de0de200ac1df02660bb400a8019092a04240a08495095e11f200cc177072d00560ef813302ee0dda008c3b706f601741c5400d841e0412004c47f02ce03b403b8075007a0032001c0810005001606a82088003000401040038022000600d800103c6076c039847e80030d2400a81b7037e00240e7833700020d0c0f38003000a0cd40c08472802b00c40178033006a00540e880f4802b00540e78336802b002c19d8001068600ac0148019068a118c197832d032e0c3c062834106720054102810b041a09fc1054019802a01841a4401580e600041a18009066a060423b400b839a006a004c00b00360d240f081cf03ca0022005c01b038a0d22001c031005e002c0198035087e000c0da814c8013) (ReplayFast.packedGroup 3 0x6c0108011005600bc0138001001600240018019024600dc0168013007a00d424240038076008c196830f02ca00b4007801a8003007c014802f05520be4197821f0042004411c80270056000400380250006083400240078472083c002c015008e07a4044812f0031000e002802701ce00a4010801102ee00b4003800302210016013800702320c7400a4003855e028c00e80e7002e096c02b8209023e02640014001804e039c0518007005200bc15482f9065e0c44010801102ee00b411c824d001a0414012820d055e001418e8039017207fc00040058232035c002402180420052011c0290552058c11d82530062))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9982 : (runProg 5 (evenMask 217) (s9982,get4 s9982 0) p9982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  intro h14 h16 h30 h32 h64 h78 h79 h91 h96 h106 h109 h111
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u30 (R u16 (R u14 Z655 14) 16) 30)
  have u10 := (R u30 (R u16 (R u14 Z664 14) 16) 30)
  have u6 := (R u30 (R u16 (R u14 Z666 14) 16) 30)
  have u46 := (R u30 (R u16 (R u14 Z668 14) 16) 30)
  have u80 := (R u16 Z758 16)
  have u15 := (R u32 (R u16 (R u14 Z761 14) 16) 32)
  have u12 := (R u32 (R u16 (R u14 Z770 14) 16) 32)
  have u8 := (R u32 (R u16 (R u14 Z772 14) 16) 32)
  have u48 := (R u32 (R u16 (R u14 Z774 14) 16) 32)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u14 Z1503 14) 30) 32)
  have u26 := (R u32 (R u30 (R u14 Z1512 14) 30) 32)
  have u22 := (R u32 (R u30 (R u14 Z1514 14) 30) 32)
  have u62 := (R u32 (R u30 (R u14 Z1516 14) 30) 32)
  have u31 := (R u32 (R u30 (R u16 Z1609 16) 30) 32)
  have u28 := (R u32 (R u30 (R u16 Z1618 16) 30) 32)
  have u24 := (R u32 (R u30 (R u16 Z1620 16) 30) 32)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s9982 := ⟨⟨⟨⟨⟨(R u1 Z17 1),Z2611,(R Z6002 u6 6),(R u1 Z17 1)⟩,⟨(R u109 Z645 109),(R u121 Z2942 121),(R (R (R Z7642 u24 24) u28 28) u64 64),(R u109 Z645 109)⟩,⟨(R Z1340 u94 94),Z3633,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2033,(R (R (R Z4930 u15 15) u48 48) u79 79),Z2033,Z2033⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),Z2715,(R (R Z6154 u10 10) u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),(R u57 Z3002 57),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1712,Z3860,Z1712,Z1712⟩,⟨(R u111 Z2220 111),(R (R (R (R Z5019 u15 15) u62 62) u79 79) u106 106),(R u111 Z2220 111),(R u111 Z2220 111)⟩⟩,⟨⟨(R u68 Z170 68),(R u117 Z2782 117),(R Z6406 u28 28),(R u68 Z170 68)⟩,⟨Z1108,Z3097,Z1108,Z1108⟩,⟨(R u4 Z1834 4),(R (R Z4104 u15 15) u79 79),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5372 u26 26),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z2881 u24 24) u64 64),Z6654,(R u68 Z361 68)⟩,⟨(R Z1232 u96 96),Z3244,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z4398 u29 29),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u111 Z2485 111),(R (R Z5579 u29 29) u62 62),(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2661,(R Z6022 u6 6),(R u65 Z25 65)⟩,⟨Z864,Z2946,Z864,Z864⟩,⟨(R (R Z1442 u91 91) u96 96),Z3719,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2070,(R (R (R Z4948 u15 15) u26 26) u79 79),Z2070,Z2070⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u117 Z2740 117),Z6206,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R u57 Z3012 57),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1762 u106 106),Z3880,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2276,(R (R (R Z5039 u15 15) u48 48) u79 79),Z2276,Z2276⟩⟩,⟨⟨(R u68 Z174 68),(R u117 Z2788 117),Z6442,(R u68 Z174 68)⟩,⟨(R Z1123 u94 94),Z3101,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u68 Z1848 68),(R (R (R Z4116 u15 15) u62 62) u79 79),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2388,(R Z5405 u26 26),Z2388,Z2388⟩⟩,⟨⟨(R u65 Z418 65),Z2904,(R Z6694 u46 46),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z3298,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1961,(R Z4418 u29 29),Z1961,Z1961⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5803,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2668,(R Z6114 u10 10),(R u65 Z34 65)⟩,⟨Z908,(R u121 Z2973 121),Z908,Z908⟩,⟨(R (R Z1496 u94 94) u125 125),Z3778,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2081,(R (R (R (R Z4959 u15 15) u48 48) u79 79) u91 91),Z2081,Z2081⟩⟩,⟨⟨(R u68 Z161 68),(R u117 Z2747 117),(R Z6262 u13 13),(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),(R u121 Z3028 121),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1782,(R (R (R Z4050 u15 15) u22 22) u79 79),Z1782,Z1782⟩,⟨(R Z2290 u106 106),(R (R (R Z5049 u15 15) u62 62) u79 79),(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨(R u65 Z219 65),(R u53 Z2818 53),(R Z6486 u24 24),(R u65 Z219 65)⟩,⟨(R Z1128 u94 94),(R Z3205 u125 125),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u68 Z1859 68),(R (R Z4134 u22 22) u29 29),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u111 (R u109 Z2430 109) 111),(R Z5412 u26 26),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩⟩,⟨⟨Z436,Z2909,(R (R (R Z6778 u6 6) u13 13) u64 64),Z436⟩,⟨Z1316,Z3307,Z1316,Z1316⟩,⟨Z1972,Z4604,Z1972,Z1972⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5809 u62 62),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z2709,(R (R Z6134 u10 10) u31 31),(R u68 (R u65 Z63 65) 68)⟩,⟨Z956,(R u121 Z2979 121),Z956,Z956⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z3826,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R (R (R Z4977 u15 15) u29 29) u62 62) u79 79),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩⟩,⟨⟨(R u68 Z165 68),(R u53 Z2754 53),Z6378,(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),(R (R Z3075 u28 28) u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1816,(R (R (R Z4084 u15 15) u79 79) u106 106),Z1816,Z1816⟩,⟨(R u109 Z2328 109),(R (R (R Z5056 u15 15) u62 62) u79 79),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z279 u78 78),(R u117 Z2836 117),(R Z6614 u46 46),(R Z279 u78 78)⟩,⟨Z1178,(R (R Z3209 u94 94) u125 125),Z1178,Z1178⟩,⟨(R u68 Z1864 68),(R (R Z4182 u22 22) u62 62),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u111 (R Z2452 u79 79) 111),(R (R Z5479 u62 62) u91 91),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩⟩,⟨⟨(R u68 Z586 68),(R u121 Z2932 121),(R (R (R Z7064 u10 10) u13 13) u46 46),(R u68 Z586 68)⟩,⟨(R Z1336 u94 94),Z3355,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z1977,(R (R (R Z4917 u15 15) u22 22) u79 79),Z1977,Z1977⟩,⟨Z2582,(R (R Z5966 u6 6) u13 13),Z2582,Z2582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2623,(R Z6006 u6 6),(R u65 Z20 65)⟩,⟨(R (R Z646 u78 78) u79 79),(R u121 Z2943 121),(R (R Z7728 u28 28) u46 46),(R (R Z646 u78 78) u79 79)⟩,⟨Z1435,Z3651,Z1435,Z1435⟩,⟨(R (R Z2052 u8 8) u48 48),(R (R (R Z4935 u15 15) u62 62) u79 79),(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z2716,(R Z6162 u10 10),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R u57 Z3003 57),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1729,Z3861,Z1729,Z1729⟩,⟨Z2239,(R (R (R Z5027 u15 15) u62 62) u79 79),Z2239,Z2239⟩⟩,⟨⟨(R u68 Z171 68),(R u117 Z2783 117),Z6422,(R u68 Z171 68)⟩,⟨Z1114,Z3098,Z1114,Z1114⟩,⟨(R u4 Z1836 4),(R (R Z4108 u15 15) u79 79),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u109 Z2376 109),(R (R Z5381 u26 26) u106 106),(R u109 Z2376 109),(R u109 Z2376 109)⟩⟩,⟨⟨(R u68 Z366 68),Z2894,Z6666,(R u68 Z366 68)⟩,⟨(R Z1233 u96 96),(R u111 Z3247 111),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z4406 u29 29),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u111 Z2486 111),(R Z5678 u62 62),(R u111 Z2486 111),(R u111 Z2486 111)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2663,(R (R Z6026 u6 6) u64 64),(R u65 Z27 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R u57 Z2948 57),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R Z1443 u91 91) u96 96),Z3721,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2077,(R (R (R Z4949 u15 15) u26 26) u79 79),Z2077,Z2077⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u117 Z2741 117),(R Z6218 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R u57 Z3013 57),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1763 u106 106),Z3881,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2278,(R (R (R (R Z5040 u15 15) u48 48) u62 62) u79 79),Z2278,Z2278⟩⟩,⟨⟨(R u65 Z202 65),(R u117 Z2789 117),(R Z6446 u64 64),(R u65 Z202 65)⟩,⟨(R Z1124 u94 94),Z3102,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u68 Z1851 68),(R (R Z4118 u15 15) u79 79),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5407 u26 26),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩⟩,⟨⟨(R u65 Z424 65),Z2905,(R (R Z6698 u46 46) u64 64),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z3301,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1965,Z4480,Z1965,Z1965⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5804,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z2671,(R Z6118 u10 10),(R u4 (R u1 Z38 1) 4)⟩,⟨Z911,(R u121 Z2974 121),Z911,Z911⟩,⟨(R (R Z1498 u94 94) u125 125),Z3780,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2086 57),(R (R (R (R Z4964 u15 15) u62 62) u79 79) u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨(R u68 Z162 68),(R u117 Z2748 117),(R (R Z6278 u13 13) u46 46),(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),Z3052,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1788,(R (R (R Z4060 u15 15) u26 26) u79 79),Z1788,Z1788⟩,⟨(R Z2294 u106 106),(R (R Z5051 u15 15) u79 79),(R Z2294 u106 106),(R Z2294 u106 106)⟩⟩,⟨⟨Z270,(R u53 Z2820 53),(R (R Z6490 u24 24) u64 64),Z270⟩,⟨Z1129,(R (R Z3206 u94 94) u125 125),Z1129,Z1129⟩,⟨(R u68 Z1860 68),(R Z4166 u22 22),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u111 (R u109 Z2438 109) 111),(R Z5414 u26 26),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z2910,(R (R Z6870 u6 6) u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨Z1328,(R Z3314 u96 96),Z1328,Z1328⟩,⟨Z1974,Z4676,Z1974,Z1974⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5845 u48 48) u62 62),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z2710,(R Z6138 u10 10),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z967 u91 91),(R u121 Z2981 121),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u1 Z1663 1),Z3828,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2157 u46 46),(R (R (R Z4978 u15 15) u29 29) u79 79),(R Z2157 u46 46),(R Z2157 u46 46)⟩⟩,⟨⟨(R u68 Z166 68),(R u53 Z2759 53),Z6394,(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),Z3085,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1822 4),(R (R Z4088 u15 15) u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u109 Z2330 109),(R (R Z5163 u22 22) u62 62),(R u109 Z2330 109),(R u109 Z2330 109)⟩⟩,⟨⟨(R Z280 u78 78),(R u117 Z2845 117),(R Z6626 u64 64),(R Z280 u78 78)⟩,⟨Z1221,(R (R Z3232 u47 47) u64 64),Z1221,Z1221⟩,⟨(R u117 Z1900 117),(R Z4186 u22 22),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u111 Z2481 111),(R (R Z5540 u29 29) u62 62),(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R u68 Z587 68),(R u121 Z2934 121),(R (R (R Z7067 u10 10) u13 13) u64 64),(R u68 Z587 68)⟩,⟨(R Z1337 u94 94),Z3359,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z1984,(R (R (R Z4918 u15 15) u22 22) u79 79),Z1984,Z1984⟩,⟨Z2585,(R Z5974 u6 6),Z2585,Z2585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2634,(R Z6010 u6 6),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R u121 Z2944 121),(R (R Z7814 u46 46) u64 64),(R u1 Z814 1)⟩,⟨Z1436,Z3696,Z1436,Z1436⟩,⟨(R (R Z2056 u8 8) u48 48),(R (R (R Z4940 u15 15) u26 26) u79 79),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u117 Z2737 117),(R (R Z6166 u10 10) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R u57 Z3010 57),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1735,Z3862,Z1735,Z1735⟩,⟨Z2245,(R (R (R Z5036 u15 15) u48 48) u79 79),Z2245,Z2245⟩⟩,⟨⟨(R u68 Z172 68),(R u117 Z2784 117),Z6426,(R u68 Z172 68)⟩,⟨Z1115,Z3099,Z1115,Z1115⟩,⟨(R u4 Z1837 4),(R (R Z4112 u15 15) u79 79),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u109 Z2377 109),(R Z5403 u26 26),(R u109 Z2377 109),(R u109 Z2377 109)⟩⟩,⟨⟨(R u68 Z372 68),Z2902,(R Z6674 u46 46),(R u68 Z372 68)⟩,⟨(R Z1234 u96 96),Z3291,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z4410 u29 29),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u111 Z2488 111),(R Z5700 u62 62),(R u111 Z2488 111),(R u111 Z2488 111)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2666,(R Z6102 u10 10),(R u65 Z28 65)⟩,⟨(R Z887 u22 22),(R u57 Z2949 57),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z1445 u91 91) u96 96),Z3729,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2079,(R (R (R (R Z4950 u15 15) u26 26) u62 62) u79 79),Z2079,Z2079⟩⟩,⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),(R u117 Z2742 117),(R (R Z6250 u13 13) u28 28),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨(R u68 Z1012 68),(R u121 Z3026 121),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1764 u106 106),Z3883,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2285,(R (R (R Z5041 u15 15) u48 48) u79 79),Z2285,Z2285⟩⟩,⟨⟨(R u65 Z206 65),(R u53 Z2808 53),(R (R Z6450 u24 24) u28 28),(R u65 Z206 65)⟩,⟨(R Z1126 u94 94),(R u57 (R u53 Z3116 53) 57),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u68 Z1853 68),(R (R Z4120 u15 15) u79 79),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u111 (R u109 Z2428 109) 111),(R Z5408 u26 26),(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩⟩,⟨⟨(R u65 Z430 65),Z2906,(R Z6710 u64 64),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z3302,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1968,(R Z4556 u106 106),Z1968,Z1968⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5807,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z2677,(R (R Z6122 u10 10) u24 24),(R u4 (R u1 Z39 1) 4)⟩,⟨Z913,(R u121 Z2976 121),Z913,Z913⟩,⟨(R Z1499 u125 125),Z3789,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R (R (R Z4972 u15 15) u29 29) u48 48) u79 79),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩⟩,⟨⟨(R u68 Z163 68),(R u117 Z2751 117),(R (R Z6290 u13 13) u64 64),(R u68 Z163 68)⟩,⟨(R u117 Z1053 117),(R Z3073 u64 64),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1814,(R (R Z4076 u15 15) u79 79),Z1814,Z1814⟩,⟨(R u111 (R u109 Z2322 109) 111),(R (R (R Z5052 u15 15) u62 62) u79 79),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩⟩,⟨⟨(R Z275 u78 78),(R u53 Z2821 53),(R (R Z6498 u28 28) u31 31),(R Z275 u78 78)⟩,⟨Z1160,(R (R Z3207 u94 94) u125 125),Z1160,Z1160⟩,⟨(R u68 Z1862 68),(R Z4174 u22 22),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u111 (R u109 Z2441 109) 111),(R Z5416 u26 26),(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z2911,(R (R (R Z6880 u6 6) u46 46) u64 64),(R (R Z491 u78 78) u106 106)⟩,⟨Z1329,(R Z3315 u96 96),Z1329,Z1329⟩,⟨Z1975,(R (R (R (R Z4914 u15 15) u22 22) u48 48) u79 79),Z1975,Z1975⟩,⟨Z2576,(R Z5954 u6 6),Z2576,Z2576⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z2713,(R Z6142 u10 10),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),(R u57 Z3000 57),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1689 65),Z3829,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2198,(R (R (R Z5000 u15 15) u62 62) u79 79),Z2198,Z2198⟩⟩,⟨⟨(R u68 Z168 68),(R u117 Z2780 117),(R Z6398 u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),Z3095,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),(R (R (R Z4094 u15 15) u48 48) u79 79),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u111 (R u109 Z2334 109) 111),(R (R Z5326 u26 26) u91 91),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩⟩,⟨⟨(R Z328 u79 79),(R u117 Z2848 117),(R Z6638 u46 46),(R Z328 u79 79)⟩,⟨Z1224,(R (R Z3233 u31 31) u64 64),Z1224,Z1224⟩,⟨(R u117 Z1903 117),(R (R Z4258 u26 26) u29 29),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u111 Z2482 111),(R (R Z5557 u29 29) u62 62),(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R u68 Z592 68),(R u121 Z2936 121),(R (R (R Z7124 u10 10) u28 28) u46 46),(R u68 Z592 68)⟩,⟨Z1338,Z3489,Z1338,Z1338⟩,⟨(R u111 Z2008 111),(R (R (R (R Z4919 u15 15) u22 22) u62 62) u79 79),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2607,(R (R Z5982 u6 6) u24 24),Z2607,Z2607⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2660,(R (R Z6014 u6 6) u46 46),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R (R u121 Z2945 121) u125 125),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1441 u91 91) u96 96),Z3710,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2059,(R (R (R (R Z4945 u15 15) u26 26) u48 48) u79 79),Z2059,Z2059⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R u117 Z2738 117),Z6182,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R u57 Z3011 57),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1761,Z3868,Z1761,Z1761⟩,⟨(R (R Z2267 u12 12) u48 48),(R (R (R Z5038 u15 15) u48 48) u79 79),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩⟩,⟨⟨(R u68 Z173 68),(R u117 Z2787 117),(R Z6434 u46 46),(R u68 Z173 68)⟩,⟨Z1121,Z3100,Z1121,Z1121⟩,⟨(R u4 Z1838 4),(R (R (R Z4114 u15 15) u62 62) u79 79),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u109 Z2382 109),(R Z5404 u26 26),(R u109 Z2382 109),(R u109 Z2382 109)⟩⟩,⟨⟨(R u68 Z373 68),Z2903,Z6682,(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),Z3295,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1924,(R (R Z4414 u29 29) u62 62),Z1924,Z1924⟩,⟨(R Z2506 u80 80),Z5802,(R Z2506 u80 80),(R Z2506 u80 80)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2667,(R (R Z6106 u10 10) u13 13),(R u65 Z30 65)⟩,⟨Z901,(R u57 Z2954 57),Z901,Z901⟩,⟨(R (R Z1495 u94 94) u125 125),Z3732,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2080,(R (R (R Z4951 u15 15) u26 26) u79 79),Z2080,Z2080⟩⟩,⟨⟨(R u68 Z160 68),(R u117 Z2744 117),(R (R Z6258 u13 13) u31 31),(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),(R u121 Z3027 121),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1765,Z3884,Z1765,Z1765⟩,⟨Z2287,(R (R (R Z5045 u15 15) u62 62) u79 79),Z2287,Z2287⟩⟩,⟨⟨(R u65 Z212 65),(R u53 Z2809 53),(R (R Z6478 u24 24) u46 46),(R u65 Z212 65)⟩,⟨(R Z1127 u94 94),Z3196,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u68 Z1857 68),(R (R Z4126 u22 22) u26 26),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u111 (R u109 Z2429 109) 111),(R Z5409 u26 26),(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩⟩,⟨⟨(R u65 Z431 65),Z2907,(R (R (R Z6732 u6 6) u10 10) u13 13),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),Z3304,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1971,Z4600,Z1971,Z1971⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5808,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z2703,(R (R Z6126 u10 10) u28 28),(R u68 (R u65 Z62 65) 68)⟩,⟨Z914,(R u121 Z2977 121),Z914,Z914⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z3823,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R (R Z4973 u15 15) u29 29) u79 79),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩⟩,⟨⟨(R u68 Z164 68),(R (R u117 Z2752 117) u125 125),Z6350,(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),(R (R Z3074 u28 28) u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1815,(R (R Z4080 u15 15) u79 79),Z1815,Z1815⟩,⟨(R u111 (R u109 Z2325 109) 111),(R (R (R Z5054 u15 15) u62 62) u79 79),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩⟩,⟨⟨(R Z276 u78 78),(R u117 Z2833 117),(R Z6526 u28 28),(R Z276 u78 78)⟩,⟨Z1164,(R (R Z3208 u94 94) u125 125),Z1164,Z1164⟩,⟨(R u68 Z1863 68),(R Z4178 u22 22),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u111 Z2444 111),(R Z5463 u91 91),(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R u121 Z2930 121),(R (R Z7062 u10 10) u13 13),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1335 u94 94),Z3352,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z1976,(R (R (R Z4915 u15 15) u22 22) u79 79),Z1976,Z1976⟩,⟨Z2581,(R (R Z5958 u6 6) u10 10),Z2581,Z2581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z2714,(R Z6150 u10 10),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R u57 Z3001 57),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1700 65),Z3830,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2210 u47 47),(R (R (R Z5010 u15 15) u62 62) u79 79),(R Z2210 u47 47),(R Z2210 u47 47)⟩⟩,⟨⟨(R u68 Z169 68),(R u117 Z2781 117),(R Z6402 u24 24),(R u68 Z169 68)⟩,⟨Z1103,Z3096,Z1103,Z1103⟩,⟨(R u4 Z1833 4),(R (R (R Z4096 u15 15) u48 48) u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R (R (R Z5338 u26 26) u29 29) u62 62),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩⟩,⟨⟨(R Z329 u79 79),Z2859,(R Z6650 u64 64),(R Z329 u79 79)⟩,⟨(R Z1230 u96 96),(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z4306 u26 26) u62 62),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u111 Z2483 111),(R (R (R Z5570 u29 29) u48 48) u62 62),(R u111 Z2483 111),(R u111 Z2483 111)⟩⟩,⟨⟨(R u109 Z644 109),(R u121 Z2937 121),(R (R (R Z7169 u10 10) u46 46) u64 64),(R u109 Z644 109)⟩,⟨(R Z1339 u94 94),Z3613,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2026,(R (R (R Z4920 u15 15) u22 22) u79 79),Z2026,Z2026⟩,⟨Z2608,(R (R Z5986 u6 6) u28 28),Z2608,Z2608⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9982 ok9982)
