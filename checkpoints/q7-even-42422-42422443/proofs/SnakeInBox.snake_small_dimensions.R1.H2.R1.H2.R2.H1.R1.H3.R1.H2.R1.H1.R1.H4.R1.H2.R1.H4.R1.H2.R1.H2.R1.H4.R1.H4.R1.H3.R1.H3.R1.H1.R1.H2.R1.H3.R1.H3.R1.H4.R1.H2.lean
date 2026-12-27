import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s27460 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 963882479369502796) (lf 90119) (lf 90119)) (node (lf 33538393350181) (lf 981886979388424246) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107603027) (lf 1130525565012131902) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 846773497706807344) (lf 2056411) (lf 2056411))) (node (node (lf 10403045515) (lf 8926511228) (lf 10403045515) (lf 10403045515)) (node (lf 12550824083) (lf 1035930175722487866) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210304249880) (lf 7231979437793722482700) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3506491) (lf 8191210143922015158310) (lf 3506491) (lf 3506491))) (node (node (lf 10182981046451145187332) (lf 1026938369496236060) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1564861) (lf 1035947768579670106) (lf 1564861) (lf 1564861)) (node (lf 130307497435301) (lf 999920073085534222) (lf 130307497435301) (lf 130307497435301)) (lf 3277173)) (node (node (lf 1288081174635429910) (lf 954857687458938924) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 14698520779) (lf 137999447965722) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 8191147084731138834454) (lf 7315497005) (lf 7315497005)) (lf 94565516541959))) (node (node (node (lf 1335443) (lf 116557159039060) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 116556554731574) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307530389) (lf 138003475005528) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178761) (lf 891816091050360892) (lf 3178761) (lf 3178761))) (node (node (lf 112711552868493) (lf 954858784151683100) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730988573316399126) (lf 954875278705459276) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610379350219) (lf 720658413281001486) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490125) (lf 122060555403320) (lf 3490125) (lf 3490125))) (node (node (lf 1677910037) (lf 1035953265466703900) (lf 1677910037) (lf 1677910037)) (node (lf 55531042086981) (lf 125352782200932) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 120957017686036) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473791)) (node (node (lf 125905692565667) (lf 1035922480617537580) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301381) (lf 138001461280830) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 8191291199919214952470) (lf 62129454063665) (lf 62129454063665)) (lf 1026916381478387758))) (node (node (node (lf 581639) (lf 1035947767908483077) (lf 581639) (lf 581639)) (node (lf 105015240155279) (lf 125351842578486) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232641372183) (lf 6051207673089068548108) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 999906880153960516) (lf 3162391) (lf 3162391))) (node (node (lf 3288473613) (lf 7516635164) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276699) (lf 8412697198885266473044) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 990876589946519566) (lf 1826911) (lf 1826911)) (node (lf 3391835) (lf 1044956072580546622) (lf 3391835) (lf 3391835))) (node (node (lf 3959660571) (lf 783720899605282860) (lf 3959660571) (lf 3959660571)) (node (lf 13490512067) (lf 1022425976460066828) (lf 13490512067) (lf 13490512067)) (node (lf 893027) (lf 990896381558767636) (lf 893027) (lf 893027)) (lf 117656804573212)) (node (node (lf 1384489) (lf 8043618181331607306286) (lf 1384489) (lf 1384489)) (node (lf 14027415751) (lf 1022424878559035428) (lf 14027415751) (lf 14027415751)) (node (lf 2023651) (lf 6494001596149522546714) (lf 2023651) (lf 2023651)) (lf 126450682740741))) (node (node (node (lf 1384581) (lf 125353251962980) (lf 1384581) (lf 1384581)) (node (lf 11215841098488869093392) (lf 8043735281518988918842) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976533143) (lf 120957017620492) (lf 122609976533143) (lf 122609976533143)) (node (lf 3457327) (lf 7010510435711887654948) (lf 3457327) (lf 3457327))) (node (node (lf 1812111379) (lf 112156629106716) (lf 1812111379) (lf 1812111379)) (node (lf 12685107373) (lf 981902372954128470) (lf 12685107373) (lf 12685107373)) (node (lf 193520556818512) (lf 7010510423617259749390) (lf 193520556818512) (lf 193520556818512)) (lf 3539303)) (node (node (lf 1279038238836817932) (lf 7822257251347178405932) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7047159881) (lf 1022424877485293588) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 855771900197453846) (lf 1958059) (lf 1958059)) (lf 94566925910060)) (node (node (lf 15637815465) (lf 8412697177994545545262) (lf 15637815465) (lf 15637815465)) (node (lf 999913480043151502) (lf 1022439173015715888) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8523800663) (lf 7969849208440028119066) (lf 8523800663) (lf 8523800663)) (lf 102263507648570)))) (node (node (node (node (lf 548875) (lf 1035940073541779532) (lf 548875) (lf 548875)) (node (lf 90673421238057828838834188) (lf 102262903357494) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698586323) (lf 124809335308356) (lf 14698586323) (lf 14698586323)) (node (lf 1711436586065756220) (lf 972874287273410608) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 13624369291) (lf 954857684640038940) (lf 13624369291) (lf 13624369291)) (node (lf 12684927125) (lf 8486529196882861523002) (lf 12684927125) (lf 12684927125)) (node (lf 14564368585) (lf 8191210129628363997196) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 7010609521500759752752) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 117656200593436) (lf 1237015) (lf 1237015)) (node (lf 1548465) (lf 1035953265466703968) (lf 1548465) (lf 1548465)) (node (lf 1062975421309026468) (lf 7674521155976508391444) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3219847)) (node (node (lf 10805772432) (lf 963864886713696300) (lf 10805772432) (lf 10805772432)) (node (lf 1663115) (lf 1130507970409906202) (lf 1663115) (lf 1663115)) (node (lf 130307430383788) (lf 120956345843734) (lf 130307430383788) (lf 130307430383788)) (lf 94566926499884))) (node (node (node (lf 106501) (lf 117656670437462) (lf 106501) (lf 106501)) (node (lf 8707709974640019669132) (lf 1035945568885194806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510599237781) (lf 127558584336488) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293449) (lf 999902482107449404) (lf 3293449) (lf 3293449))) (node (node (lf 918828891648401540) (lf 1026916379263352860) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1531963) (lf 8412679180088710447180) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 7305586271203111387150) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342673) (lf 990900782289698876) (lf 3342673) (lf 3342673))) (node (node (lf 5972893717) (lf 126451354222620) (lf 5972893717) (lf 5972893717)) (node (lf 125907840311491) (lf 126452293927014) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498697) (lf 990882087907393556) (lf 57731273498697) (lf 57731273498697)) (lf 94560953008133)) (node (node (lf 15369314469) (lf 94566456721452) (lf 15369314469) (lf 15369314469)) (node (lf 121510062301325) (lf 138001998151750) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488242360368) (lf 792721505682587674) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 95666572230702))) (node (node (node (lf 1630343) (lf 126450683084805) (lf 1630343) (lf 1630343)) (node (lf 7010555477762724118670) (lf 126452293746742) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103367511432038389123694614) (lf 720660612170072076) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3490077) (lf 120959567921222) (lf 3490077) (lf 3490077))) (node (node (lf 10805715087) (lf 954865381221548060) (lf 10805715087) (lf 10805715087)) (node (lf 9224227824150619963546) (lf 981901275455766612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701911) (lf 792721504877281294) (lf 69825498701911) (lf 69825498701911)) (node (lf 3318163) (lf 999920076709412932) (lf 3318163) (lf 3318163))) (node (node (lf 120409073868947) (lf 837764092583657516) (lf 120409073868947) (lf 120409073868947)) (node (lf 15503909063) (lf 1130525561656688652) (lf 15503909063) (lf 15503909063)) (node (lf 909355) (lf 6493947550754970746902) (lf 909355) (lf 909355)) (lf 9060483100)) (node (node (lf 7046766631) (lf 837765195719196718) (lf 7046766631) (lf 7046766631)) (node (lf 16040730823) (lf 124805710282790) (lf 16040730823) (lf 16040730823)) (node (lf 2056403) (lf 990888685379911706) (lf 2056403) (lf 2056403)) (lf 8926494774))) (node (node (node (lf 1646737) (lf 125353252077668) (lf 1646737) (lf 1646737)) (node (lf 97318524526737) (lf 954865383100809274) (lf 97318524526737) (lf 97318524526737)) (node (lf 9076798002144061571222) (lf 7305649320498383061004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309873) (lf 792724797640802342) (lf 3309873) (lf 3309873))) (node (node (lf 12013707411) (lf 112158508154908) (lf 12013707411) (lf 12013707411)) (node (lf 4228341815) (lf 117655261151318) (lf 4228341815) (lf 4228341815)) (node (lf 1876195) (lf 7674638246268285353998) (lf 1876195) (lf 1876195)) (lf 3391851)) (node (node (lf 1279055281468375052) (lf 8486340038001930223660) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 15638012103) (lf 124805308399638) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 972865490509299734) (lf 2056363) (lf 2056363)) (lf 918828890909671468)) (node (node (lf 3959808043) (lf 95665833902126) (lf 3959808043) (lf 3959808043)) (node (lf 1071978770662473870) (lf 124807320944696) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2023655) (lf 999920073890840602) (lf 2023655) (lf 2023655)) (lf 1026922978682372154)))) (node (node (node (node (lf 1335429) (lf 112159246745676) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 1026932871938015286) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134467) (lf 1022435875957178438) (lf 14430134467) (lf 14430134467)) (node (lf 14093884496544902529086) (lf 103364830920760) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 42334217805837) (lf 1026915279751708700) (lf 42334217805837) (lf 42334217805837)) (node (lf 103366039732372) (lf 1035930176393625658) (lf 103366039732372) (lf 103366039732372)) (node (lf 52232909840411) (lf 999920072951316492) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260741) (lf 855787287454646328) (lf 3260741) (lf 3260741))) (node (node (lf 5838921751) (lf 119854284357660) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 126451354222688) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 7674539170375017906196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441021)) (node (node (lf 11476967587) (lf 1035922479141093420) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 124805576917028) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210991) (lf 7674701301061115166742) (lf 7584210991) (lf 7584210991)) (lf 837765197262700590))) (node (node (node (lf 1155205) (lf 1035945571099918422) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 1026940568519524406) (lf 26941189316623) (lf 26941189316623)) (node (lf 990910679573217428) (lf 7010402336126691033100) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3244301) (lf 936853186835775550) (lf 3244301) (lf 3244301))) (node (node (lf 9731956875) (lf 102258474139676) (lf 9731956875) (lf 9731956875)) (node (lf 94905178124558541550665770) (lf 981896876469731404) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675162) (lf 8191029986742780477454) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490135) (lf 990899682912272446) (lf 3490135) (lf 3490135))) (node (node (lf 14563877015) (lf 8456634396) (lf 14563877015) (lf 14563877015)) (node (lf 125908377247941) (lf 1022399588180606988) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282160193960214593576) (lf 7674638249566820237332) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3624108037)) (node (node (lf 56628540203047) (lf 95663954509870) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886822541) (lf 138003206111320) (lf 130305886822541) (lf 130305886822541)) (node (lf 958547) (lf 882793498230161434) (lf 958547) (lf 958547)) (lf 95666572345390))) (node (node (node (lf 598057) (lf 9060614240) (lf 598057) (lf 598057)) (node (lf 8781505959783715618958) (lf 7822338323837052616762) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804653084887) (lf 990876589812301836) (lf 135804653084887) (lf 135804653084887)) (node (lf 3522847) (lf 999913477223727184) (lf 3522847) (lf 3522847))) (node (node (lf 11879456909) (lf 1026922976333217820) (lf 11879456909) (lf 11879456909)) (node (lf 33539064438813) (lf 116556554829908) (lf 33539064438813) (lf 33539064438813)) (node (lf 6376087639) (lf 882793497424855054) (lf 6376087639) (lf 6376087639)) (node (lf 3490145) (lf 1044957174105440350) (lf 3490145) (lf 3490145))) (node (node (lf 119859250946194) (lf 981879282806997036) (lf 119859250946194) (lf 119859250946194)) (node (lf 5436416071) (lf 1022413881966198798) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 7969687076654419230742) (lf 1958125) (lf 1958125)) (lf 8321728517)) (node (node (lf 3825606697) (lf 7896125293534955274286) (lf 3825606697) (lf 3825606697)) (node (lf 16040730767) (lf 1044959919260631078) (lf 16040730767) (lf 16040730767)) (node (lf 1728691) (lf 7010609509406131847194) (lf 1728691) (lf 1728691)) (lf 918836587491065914))) (node (node (node (lf 7379454317793767374980) (lf 126452897906790) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879686289) (lf 8412679170193105797178) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 7010555458514021908492) (lf 1777753) (lf 1777753)) (node (lf 3178809) (lf 846767993437749286) (lf 3178809) (lf 3178809))) (node (node (lf 14161207443) (lf 116554675683356) (lf 14161207443) (lf 14161207443)) (node (lf 8523341883) (lf 1026938370301657174) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 990895281644470286) (lf 1876069) (lf 1876069)) (lf 3408241)) (node (node (lf 4228079631) (lf 7896125292435443646508) (lf 4228079631) (lf 4228079631)) (node (lf 14564335817) (lf 1022420479572934678) (lf 14564335817) (lf 14564335817)) (node (lf 7584194661) (lf 6936723451720333836310) (lf 7584194661) (lf 7584194661)) (lf 94564442800133)) (node (node (lf 12550774955) (lf 1035923579323858990) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192777) (lf 138003608223800) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023641) (lf 120957286219812) (lf 2023641) (lf 2023641)) (lf 102263641997370)))) (node (node (node (node (lf 1597575) (lf 1035944469373550597) (lf 1597575) (lf 1597575)) (node (lf 130304812916909) (lf 981901273039798326) (lf 130304812916909) (lf 130304812916909)) (node (lf 1744981) (lf 1022435876628267088) (lf 1744981) (lf 1744981)) (node (lf 3416479) (lf 14765260856) (lf 3416479) (lf 3416479))) (node (node (lf 81000834017453136398098436) (lf 94566456066076) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34638441930775) (lf 102263038017594) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696389844702937114) (lf 6493920524759159963662) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227975) (lf 120959432949816) (lf 3227975) (lf 3227975))) (node (node (lf 963853893275631750) (lf 126450683084828) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14161584323) (lf 8456634464) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 846764700808478740) (lf 135805189808295) (lf 135805189808295)) (lf 3359103)) (node (node (lf 1351717) (lf 1026915280557473836) (lf 1351717) (lf 1351717)) (node (lf 12249124496039062568972) (lf 16845635640) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958119) (lf 8560145016600784257046) (lf 1958119) (lf 1958119)) (lf 963865986695086126))) (node (node (node (lf 1105927) (lf 117656804884566) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 7516979254) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 666609714423037964) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 1044939577892864062) (lf 3195157) (lf 3195157))) (node (node (lf 1187857) (lf 119852807667740) (lf 1187857) (lf 1187857)) (node (lf 94905178124557991190806554) (lf 1035940071998275660) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733455565) (lf 6493947546356924235790) (lf 121510733455565) (lf 121510733455565)) (node (lf 3277145) (lf 8191291221909447508030) (lf 3277145) (lf 3277145))) (node (node (lf 972865490711134356) (lf 7527055302971760164908) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8412670172895966150788) (lf 1022413881831981068) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 7969840197942238478356) (lf 15638241481) (lf 15638241481)) (lf 102263641554972)) (node (node (lf 8486285992611741450374) (lf 95665967775790) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707800064226900869260) (lf 138003608764510) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811091) (lf 120957017735194) (lf 811091) (lf 811091)) (lf 117656670355510))) (node (node (node (lf 1384583) (lf 8926511200) (lf 1384583) (lf 1384583)) (node (lf 62125695688745) (lf 8486421110491804434490) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631495) (lf 855771899526365196) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260711) (lf 1044953871544025176) (lf 3260711) (lf 3260711))) (node (node (lf 14027202705) (lf 102263037575196) (lf 14027202705) (lf 14027202705)) (node (lf 1423171021246398492) (lf 1035944470044786772) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 14967062742) (lf 120957017636878) (lf 14967062742) (lf 14967062742)) (lf 3457381)) (node (node (lf 15944730714125) (lf 94565516623916) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286981) (lf 138003474399246) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 747685509140365334) (lf 1941675) (lf 1941675)) (lf 8926511132)) (node (node (lf 11879653543) (lf 8043735274921919152174) (lf 11879653543) (lf 11879653543)) (node (lf 14966907023) (lf 1022425978875985968) (lf 14966907023) (lf 14966907023)) (node (lf 7852564565) (lf 8191201130125690634266) (lf 7852564565) (lf 7852564565)) (lf 963872583899070522))) (node (node (node (lf 9597722763) (lf 8926494832) (lf 9597722763) (lf 9597722763)) (node (lf 1532083) (lf 981886979791339578) (lf 1532083) (lf 1532083)) (node (lf 12691792317210438565960) (lf 120955674755084) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326265) (lf 1044926379994841126) (lf 3326265) (lf 3326265))) (node (node (lf 1220629) (lf 116556554731548) (lf 1220629) (lf 1220629)) (node (lf 8523341871) (lf 117656200904790) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076771388835266596) (lf 990896381156114446) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359091)) (node (node (lf 6375530511) (lf 8043735273822407524396) (lf 6375530511) (lf 6375530511)) (node (lf 5167996995) (lf 1022425977131155478) (lf 5167996995) (lf 5167996995)) (node (lf 8389501029) (lf 990883187553255446) (lf 8389501029) (lf 8389501029)) (lf 1035922479140667397)) (node (node (lf 11745452171) (lf 95665968349230) (lf 11745452171) (lf 11745452171)) (node (lf 14027432137) (lf 124809335242812) (lf 14027432137) (lf 14027432137)) (node (lf 1024123) (lf 855775199403425830) (lf 1024123) (lf 1024123)) (lf 102263642095674))))) (node (node (node (node (node (lf 286727) (lf 963882479503720524) (lf 286727) (lf 286727)) (node (lf 26941055082509) (lf 102261024309302) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1022425980218163268) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 855780696961564720) (lf 2056379) (lf 2056379))) (node (node (lf 11476787339) (lf 783720896249823260) (lf 11476787339) (lf 11476787339)) (node (lf 12685041829) (lf 102262098362426) (lf 12685041829) (lf 12685041829)) (node (lf 14564384981) (lf 7674701295563557027852) (lf 14564384981) (lf 14564384981)) (node (lf 3522875) (lf 990906278371524646) (lf 3522875) (lf 3522875))) (node (node (lf 14295408787) (lf 1035945568885194780) (lf 14295408787) (lf 14295408787)) (node (lf 1564849) (lf 119855089844314) (lf 1564849) (lf 1564849)) (node (lf 1062977070778040516) (lf 720658413683654676) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3252619)) (node (node (lf 1288081174635429902) (lf 963864884700430380) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 13758980235) (lf 1022408385213284378) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 846759197344727062) (lf 15906676941) (lf 15906676941)) (lf 94566321848325))) (node (node (node (lf 1597587) (lf 116557293256788) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 116556688949302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510330785941) (lf 1022439175700070488) (lf 121510330785941) (lf 121510330785941)) (node (lf 3211529) (lf 936852087324147772) (lf 3211529) (lf 3211529))) (node (node (lf 774698310208405636) (lf 963865983540641820) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1405154423445192728) (lf 954875279510765644) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 122610379350171) (lf 6124994650483552600078) (lf 122610379350171) (lf 122610379350171)) (node (lf 3539277) (lf 7674701321951836094524) (lf 3539277) (lf 3539277))) (node (node (lf 3825410071) (lf 125351842578460) (lf 3825410071) (lf 3825410071)) (node (lf 97926090784102505085681668) (lf 125352782299236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 999887088139354132) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506559)) (node (node (lf 15369281699) (lf 1035922480751755308) (lf 15369281699) (lf 15369281699)) (node (lf 130306155323589) (lf 124807724400708) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510992464) (lf 990910675344359446) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1026916381612605486))) (node (node (node (lf 1171591) (lf 119855693824090) (lf 1171591) (lf 1171591)) (node (lf 131403519221903) (lf 125352647884854) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038939215151174) (lf 6936651388628737638412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326231) (lf 1044942876427747396) (lf 3326231) (lf 3326231))) (node (node (lf 5435957261) (lf 8321941532) (lf 5435957261) (lf 5435957261)) (node (lf 105015911211163) (lf 8486484175180238897236) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 8191048001141289992206) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440987) (lf 7969930296323065118788) (lf 3440987) (lf 3440987))) (node (node (lf 6107144219) (lf 8412499018511429255212) (lf 6107144219) (lf 6107144219)) (node (lf 15503794375) (lf 1022431474018287628) (lf 15503794375) (lf 15503794375)) (node (lf 893003) (lf 8191210134026410508308) (lf 893003) (lf 893003)) (lf 119855827861532)) (node (node (lf 2751782949) (lf 837765194645454894) (lf 2751782949) (lf 2751782949)) (node (lf 14966989003) (lf 1022425978070679588) (lf 14966989003) (lf 14966989003)) (node (lf 2023635) (lf 7010510430214329516058) (lf 2023635) (lf 2023635)) (lf 8926396470))) (node (node (node (lf 1646725) (lf 125353386180708) (lf 1646725) (lf 1646725)) (node (lf 11216124826914660876304) (lf 954865382027067450) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804116066455) (lf 999887087602483212) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522863) (lf 855774093315080228) (lf 3522863) (lf 3522863))) (node (node (lf 1812127763) (lf 1026932871938015260) (lf 1812127763) (lf 1812127763)) (node (lf 1548461) (lf 981902374027870294) (lf 1548461) (lf 1548461)) (node (lf 1859683) (lf 8191102044336818536462) (lf 1859683) (lf 1859683)) (lf 3228009)) (node (node (lf 1279055281468424212) (lf 7896044227642150830124) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 13490512069) (lf 1130525562193559572) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 882793497961725974) (lf 1859787) (lf 1859787)) (lf 837764092583575557)) (node (node (lf 1400875) (lf 1026916379263762478) (lf 1400875) (lf 1400875)) (node (lf 1071971074081079438) (lf 1130525564072607792) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8523800631) (lf 990896381961420826) (lf 8523800631) (lf 8523800631)) (lf 102263641866298)))) (node (node (node (node (lf 286739) (lf 112159112429644) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 102263037575222) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 1022439174357893188) (lf 14295916739) (lf 14295916739)) (node (lf 1711436586065690684) (lf 120958091526192) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 7453250302387237781643) (lf 963864884028997660) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12617924772) (lf 1026922977138868282) (lf 12617924772) (lf 12617924772)) (node (lf 14564368537) (lf 7674728317161321299980) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 990896383437815856) (lf 3547567) (lf 3547567))) (node (node (lf 3691192343) (lf 119853210615836) (lf 3691192343) (lf 3691192343)) (node (lf 1548449) (lf 125351842578528) (lf 1548449) (lf 1548449)) (node (lf 1892455) (lf 720660612706942996) (lf 1892455) (lf 1892455)) (lf 3375485)) (node (node (lf 1335331) (lf 8412697176895033917484) (lf 1335331) (lf 1335331)) (node (lf 14698504387) (lf 1022424877887946778) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 7010609507207108591638) (lf 1957999) (lf 1957999)) (lf 95666437537838))) (node (node (node (lf 172037) (lf 117656804655190) (lf 172037) (lf 172037)) (node (lf 8707709976289488437388) (lf 117655261069366) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311307415701) (lf 1130531064717836382) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 1044938478381236284) (lf 3326217) (lf 3326217))) (node (node (lf 1171471) (lf 95665028186140) (lf 1171471) (lf 1171471)) (node (lf 34638710399003) (lf 963882477960216652) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245066907) (lf 7674521152677973508110) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424597) (lf 990910677894496316) (lf 3424597) (lf 3424597))) (node (node (lf 5973155865) (lf 126452159528988) (lf 5973155865) (lf 5973155865)) (node (lf 125908377182403) (lf 8456732784) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243913) (lf 6494001592850987663380) (lf 62129454243913) (lf 62129454243913)) (lf 94567060045852)) (node (node (lf 15369347237) (lf 837765192095285294) (lf 15369347237) (lf 15369347237)) (node (lf 130306155323533) (lf 124808529707088) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312604388730732592) (lf 87971265445914) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 95666438111278))) (node (node (node (lf 204817) (lf 126452897726560) (lf 204817) (lf 204817)) (node (lf 8781505959783715651750) (lf 8322416694) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110882003) (lf 693631312187310092) (lf 122610110882003) (lf 122610110882003)) (node (lf 3359007) (lf 1044943975939375174) (lf 3359007) (lf 3359007))) (node (node (lf 11879456911) (lf 963872580610506780) (lf 11879456911) (lf 11879456911)) (node (lf 9224218816401005428890) (lf 1026937269984690260) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338135) (lf 87970460139534) (lf 6510338135) (lf 6510338135)) (node (lf 3375457) (lf 990910679236673616) (lf 3375457) (lf 3375457))) (node (node (lf 120409073868939) (lf 918828887084285996) (lf 120409073868939) (lf 120409073868939)) (node (lf 8486466154191170060422) (lf 1130488178395004942) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 6936669408524805292054) (lf 811083) (lf 811083)) (lf 125353251864604)) (node (node (lf 3288670245) (lf 837765196524503086) (lf 3288670245) (lf 3288670245)) (node (lf 14027382927) (lf 1022420480646676518) (lf 14027382927) (lf 14027382927)) (node (lf 2056371) (lf 846761396367982618) (lf 2056371) (lf 2056371)) (lf 8926511158))) (node (node (node (lf 1384601) (lf 125353386295396) (lf 1384601) (lf 1384601)) (node (lf 11879702697) (lf 954865383906115642) (lf 11879702697) (lf 11879702697)) (node (lf 9076770979996205891734) (lf 6494001588452941152268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326257) (lf 6936768496512700645414) (lf 3326257) (lf 3326257))) (node (node (lf 14161191059) (lf 112158642372636) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705591) (lf 117656066457686) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 8191147080333092323342) (lf 1892579) (lf 1892579)) (lf 3457387)) (node (node (lf 1812127759) (lf 837764096207568940) (lf 1812127759) (lf 1812127759)) (node (lf 14027399365) (lf 137999447932950) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 120957017702422) (lf 1663147) (lf 1663147)) (lf 954857687928700972)) (node (node (lf 3959775243) (lf 95665968119854) (lf 3959775243) (lf 3959775243)) (node (lf 1712209) (lf 124807723647032) (lf 1712209) (lf 1712209)) (node (lf 2023639) (lf 792723705108496420) (lf 2023639) (lf 2023639)) (lf 1035930177802911802)))) (node (node (node (node (lf 1597573) (lf 963886877550231636) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 112157702848566) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 124809335324742) (lf 14430134419) (lf 14430134419)) (node (lf 14093884496544902398014) (lf 104464342564920) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 80999653353768227677749252) (lf 1035922479140667420) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12617810068) (lf 1035930177198932026) (lf 12617810068) (lf 12617810068)) (node (lf 50033349713947) (lf 1044956069225103372) (lf 50033349713947) (lf 50033349713947)) (node (lf 3342661) (lf 936853181466918968) (lf 3342661) (lf 3342661))) (node (node (lf 84023517546404981246148614) (lf 119855089664028) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4765294659) (lf 126452159529056) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 990876590349172756) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473789)) (node (node (lf 12013838499) (lf 94565516967980) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 124805711134758) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735143) (lf 7969849206241004863510) (lf 8523735143) (lf 8523735143)) (lf 918829990421299246))) (node (node (node (lf 1220741) (lf 117656670568534) (lf 1220741) (lf 1220741)) (node (lf 34637904994319) (lf 119854284357686) (lf 34637904994319) (lf 34637904994319)) (node (lf 972894631594852500) (lf 990869992742436876) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326221) (lf 972881983854805054) (lf 3326221) (lf 3326221))) (node (node (lf 11745239183) (lf 112155286749212) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550665754) (lf 981896877409255500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 8559964868217642598414) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178841) (lf 8191237178713918963774) (lf 3178841) (lf 3178841))) (node (node (lf 10805780629) (lf 8456732700) (lf 10805780629) (lf 10805780629)) (node (lf 7822338331541218279556) (lf 1022401787203895308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257893) (lf 846758097833099284) (lf 15638257893) (lf 15638257893)) (lf 8925921308)) (node (node (lf 88858040197222780681601030) (lf 1026916379263418414) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306960629901) (lf 15235514528) (lf 130306960629901) (lf 130306960629901)) (node (lf 958515) (lf 891800697484918810) (lf 958515) (lf 958515)) (lf 102263507337270))) (node (node (node (lf 79791760605869320014184452) (lf 8322285573) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959233624260750) (lf 7896125300132025040954) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110881943) (lf 792721504743063564) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195173) (lf 1044949473497514064) (lf 3195173) (lf 3195173))) (node (node (lf 14026940557) (lf 1035930175722176540) (lf 14026940557) (lf 14026940557)) (node (lf 68723570860077) (lf 116556689047636) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523604059) (lf 891800696679612430) (lf 8523604059) (lf 8523604059)) (lf 3514795)) (node (node (lf 119859250946186) (lf 94564442882092) (lf 119859250946186) (lf 119859250946186)) (node (lf 5973286983) (lf 1022424877082640398) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 990876590483390486) (lf 1941731) (lf 1941731)) (lf 8926494748)) (node (node (lf 7046832169) (lf 8412634127599762243630) (lf 7046832169) (lf 7046832169)) (node (lf 13624729743) (lf 124806381371440) (lf 13624729743) (lf 13624729743)) (node (lf 1126035161941164210) (lf 7674692296060883664922) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 918836587625283642))) (node (node (node (lf 1138699) (lf 126452293746693) (lf 1138699) (lf 1138699)) (node (lf 797232803100295312) (lf 8486466146488078221370) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287348821) (lf 7231916387398939181068) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227961) (lf 855775192826708006) (lf 3227961) (lf 3227961))) (node (node (lf 12013756563) (lf 1026937269984591900) (lf 12013756563) (lf 12013756563)) (node (lf 4228309039) (lf 1026938371241181270) (lf 4228309039) (lf 4228309039)) (node (lf 57731139018789) (lf 7231979438893234110478) (lf 57731139018789) (lf 57731139018789)) (lf 3441009)) (node (node (lf 6375563279) (lf 8412634126500250615852) (lf 6375563279) (lf 6375563279)) (node (lf 15638077641) (lf 1022421579084578838) (lf 15638077641) (lf 15638077641)) (node (lf 8389533805) (lf 7010510428015306260502) (lf 8389533805) (lf 8389533805)) (lf 94566926254124)) (node (node (lf 11611234443) (lf 1035923580263383086) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192721) (lf 127558583386168) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577798361) (lf 792724804620124198) (lf 16577798361) (lf 16577798361)) (lf 102262903357445)))) (node (node (node (node (lf 1204363) (lf 1035944471588290644) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 116554675683382) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972254741) (lf 124809335406672) (lf 48933972254741) (lf 48933972254741)) (node (lf 3514795) (lf 122056528871480) (lf 3514795) (lf 3514795))) (node (node (lf 95117487743115) (lf 95661135872028) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339772698647) (lf 102263038115898) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388194831515674) (lf 7010429358823966933006) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3342663) (lf 120960238354488) (lf 3342663) (lf 3342663))) (node (node (lf 117657945956486) (lf 7516979228) (lf 117657945956486) (lf 117657945956486)) (node (lf 14161600707) (lf 8456732768) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 855771900063236116) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3383707)) (node (node (lf 10773096719422698307588) (lf 1026915281362780204) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12249124497688531337228) (lf 124807187529788) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040911023) (lf 990899680227917846) (lf 16040911023) (lf 16040911023)) (lf 981880385204600878))) (node (node (node (lf 122887) (lf 117656670683222) (lf 122887) (lf 122887)) (node (lf 91277957943849737030778894) (lf 8322285622) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232775721031) (lf 7010429357724455305228) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227925) (lf 891820489096872004) (lf 3227925) (lf 3227925))) (node (node (lf 1140973581) (lf 6442893340) (lf 1140973581) (lf 1140973581)) (node (lf 105016045559979) (lf 112158642667596) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832845012) (lf 7010456380421731205134) (lf 14832845012) (lf 14832845012)) (node (lf 3293529) (lf 8191327250706466537534) (lf 3293529) (lf 3293529))) (node (node (lf 1269787) (lf 7822203208151649861676) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 124803965452300) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 990895282047123476) (lf 15638241449) (lf 15638241449)) (lf 112159246352412)) (node (node (lf 1035920284480454790) (lf 7527109347266800336942) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898132620) (lf 127558583844968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 679987) (lf 999887088542007322) (lf 679987) (lf 679987)) (lf 8926265398))) (node (node (node (lf 1646727) (lf 9060728928) (lf 1646727) (lf 1646727)) (node (lf 62125695688721) (lf 918836586081779770) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609976631447) (lf 882793497290637324) (lf 122609976631447) (lf 122609976631447)) (node (lf 3457325) (lf 122060555944030) (lf 3457325) (lf 3457325))) (node (node (lf 7674638256168252850316) (lf 954875276826345500) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1423205656064000028) (lf 116556554960980) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 53332690018385) (lf 999887087736700942) (lf 53332690018385) (lf 53332690018385)) (lf 3408231)) (node (node (lf 33537051025429) (lf 94566321930284) (lf 33537051025429) (lf 33537051025429)) (node (lf 7047028805) (lf 1130525561790906382) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 792721505414152214) (lf 1958115) (lf 1958115)) (lf 9060728860)) (node (node (lf 15637749927) (lf 954858784957300782) (lf 15637749927) (lf 15637749927)) (node (lf 16040648847) (lf 1022431476434206768) (lf 16040648847) (lf 16040648847)) (node (lf 1675407238955302996) (lf 7231979445490303877146) (lf 1675407238955302996) (lf 1675407238955302996)) (lf 981886979388424197))) (node (node (node (lf 10403029131) (lf 9060712560) (lf 10403029131) (lf 10403029131)) (node (lf 1466531) (lf 8486484160886587736122) (lf 1466531) (lf 1466531)) (node (lf 12691792317210438565912) (lf 7010609501709550452748) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3359035) (lf 7010609516003201613862) (lf 3359035) (lf 3359035))) (node (node (lf 10182728842672787832836) (lf 116556688949276) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819325103) (lf 119854284406874) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132933) (lf 8191210130727875624974) (lf 130307766132933) (lf 130307766132933)) (lf 3424627)) (node (node (lf 6375858199) (lf 954857685445673004) (lf 6375858199) (lf 6375858199)) (node (lf 6107537483) (lf 1022435872735952918) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 8191102048734865047574) (lf 7315693613) (lf 7315693613)) (lf 1035922481221517356)) (node (node (lf 12550758563) (lf 918836583665713206) (lf 12550758563) (lf 12550758563)) (node (lf 14027432081) (lf 1130525564877914172) (lf 14027432081) (lf 14027432081)) (node (lf 1040507) (lf 120957420437542) (lf 1040507) (lf 1040507)) (lf 102263037575173))))) (node (node (node (node (node (lf 548871) (lf 1026932874152804428) (lf 548871) (lf 548871)) (node (lf 33538393350157) (lf 1026922976333217846) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107586579) (lf 1022431477776384068) (lf 6107586579) (lf 6107586579)) (node (lf 1711436586065756268) (lf 891809493980594224) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 13624270987) (lf 94561624227868) (lf 13624270987) (lf 13624270987)) (node (lf 12685041813) (lf 102262903668794) (lf 12685041813) (lf 12685041813)) (node (lf 14564384969) (lf 7969849200743446724620) (lf 14564384969) (lf 14564384969)) (node (lf 3244349) (lf 8191291208715307974694) (lf 3244349) (lf 3244349))) (node (node (lf 14295441557) (lf 117655261069340) (lf 14295441557) (lf 14295441557)) (node (lf 1564833) (lf 119855224062042) (lf 1564833) (lf 1564833)) (node (lf 1062977070778040484) (lf 6936651393026784149524) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3449251)) (node (node (lf 1288081174635397134) (lf 8412679162496524402732) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1663171) (lf 124804904976410) (lf 1663171) (lf 1663171)) (node (lf 15906676909) (lf 855766396733685782) (lf 15906676909) (lf 15906676909)) (lf 94566926483500))) (node (node (node (lf 1597603) (lf 116557159055444) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 117654187327542) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 117112149942421) (lf 1130525566756962392) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 972880884343177276) (lf 3227913) (lf 3227913))) (node (node (lf 918813498284261508) (lf 981880382318559260) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1405154423445192728) (lf 954875279644983372) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 121510733439131) (lf 6493929531958414721038) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244369) (lf 990896384243122236) (lf 3244369) (lf 3244369))) (node (node (lf 5972893719) (lf 125352647884828) (lf 5972893719) (lf 5972893719)) (node (lf 97926681115941660810297348) (lf 126452159610982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 1044923084413141012) (lf 1908841) (lf 1908841)) (lf 3539327)) (node (node (lf 11611218085) (lf 94566322405420) (lf 11611218085) (lf 11611218085)) (node (lf 114912724033677) (lf 138001863934020) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992432) (lf 999920073622405142) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1035923578652311557))) (node (node (node (lf 1237127) (lf 119855693922394) (lf 1237127) (lf 1237127)) (node (lf 105015105904783) (lf 125352782102582) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511432038939215151126) (lf 7010438364923710062604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3375389) (lf 936857584882286662) (lf 3375389) (lf 3375389))) (node (node (lf 5436219409) (lf 8456159260) (lf 5436219409) (lf 5436219409)) (node (lf 9224227824150620029098) (lf 981901274516242516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701915) (lf 8559982882616152113166) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490139) (lf 8560226106682844512324) (lf 3490139) (lf 3490139))) (node (node (lf 50031738724379) (lf 783720900679024684) (lf 50031738724379) (lf 50031738724379)) (node (lf 14430036163) (lf 1022435872064864268) (lf 14430036163) (lf 14430036163)) (node (lf 892971) (lf 999920073488187412) (lf 892971) (lf 892971)) (lf 8926265372)) (node (node (lf 3288670247) (lf 8412553062806469427246) (lf 3288670247) (lf 3288670247)) (node (lf 14027415695) (lf 124809335046180) (lf 14027415695) (lf 14027415695)) (node (lf 2023603) (lf 7010555466210603302938) (lf 2023603) (lf 2023603)) (lf 9060614198))) (node (node (node (lf 1253521) (lf 125353252061284) (lf 1253521) (lf 1253521)) (node (lf 97318524526761) (lf 8412670162993851039802) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798002144061571270) (lf 1044923083876270092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211569) (lf 990895283120865316) (lf 3211569) (lf 3211569))) (node (node (lf 10134659219) (lf 1035940071326973980) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 981902374967394390) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 6936768483318561112078) (lf 827491) (lf 827491)) (lf 3309929)) (node (node (lf 1279055281468424204) (lf 837764095133827116) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 14027399367) (lf 1022401787874983958) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 891800697216483350) (lf 1859755) (lf 1859755)) (lf 837764097616855084)) (node (node (lf 3154485291) (lf 1035923578652721198) (lf 3154485291) (lf 3154485291)) (node (lf 1071978771065159822) (lf 1044959919931719728) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986798647) (lf 8191210137324945391642) (lf 7986798647) (lf 7986798647)) (lf 1026922976333217797)))) (node (node (node (node (lf 1138821) (lf 112159246647372) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 954875276826345526) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 1130525565414785092) (lf 14295916691) (lf 14295916691)) (node (lf 14020088513050675347516) (lf 999895885037682736) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1155085) (lf 981879282806915100) (lf 1155085) (lf 1155085)) (node (lf 12617924756) (lf 1026922977944174650) (lf 12617924756) (lf 12617924756)) (node (lf 977398781112287384) (lf 8560172032700990390284) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3195205) (lf 8191210149419573297200) (lf 3195205) (lf 3195205))) (node (node (lf 5838675991) (lf 1026940568519524380) (lf 5838675991) (lf 5838675991)) (node (lf 1450145) (lf 125352647884896) (lf 1450145) (lf 1450145)) (node (lf 57731273252903) (lf 693635710233821204) (lf 57731273252903) (lf 57731273252903)) (lf 3391869)) (node (node (lf 2617548835) (lf 981879284283686956) (lf 2617548835) (lf 2617548835)) (node (lf 14698504331) (lf 138003474497562) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 7674692293861860409366) (lf 7584211047) (lf 7584211047)) (lf 837765192095219717))) (node (node (node (lf 303109) (lf 1026938371845161046) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 117656066375734) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 720654015100207116) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 882809991307231294) (lf 3178765) (lf 3178765))) (node (node (lf 9961448974183116652550) (lf 95665833492508) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33539064487963) (lf 963882478765523020) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610245001371) (lf 7969669057857863204878) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359063) (lf 999920076172542012) (lf 3359063) (lf 3359063))) (node (node (lf 10268893333) (lf 126452293746716) (lf 10268893333) (lf 10268893333)) (node (lf 117111747322053) (lf 1022395190134030348) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454243881) (lf 7010510426915794632724) (lf 62129454243881) (lf 62129454243881)) (lf 95666437472284)) (node (node (lf 8412490009117514285188) (lf 918829986595913774) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306960629957) (lf 138002669240400) (lf 130306960629957) (lf 130306960629957)) (node (lf 974965) (lf 846764701211131930) (lf 974965) (lf 974965)) (lf 95665967710213))) (node (node (node (lf 598033) (lf 7516979205) (lf 598033) (lf 598033)) (node (lf 8781442908838841073806) (lf 8456634422) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441748167) (lf 7010456379322219577356) (lf 119311441748167) (lf 119311441748167)) (node (lf 3408159) (lf 972891879459455056) (lf 3408159) (lf 3408159))) (node (node (lf 14026940559) (lf 981886979388424220) (lf 14026940559) (lf 14026940559)) (node (lf 9224227823600260169882) (lf 1035944469373648980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523620447) (lf 846764700405825550) (lf 8523620447) (lf 8523620447)) (node (lf 3408225) (lf 8560262142076933308496) (lf 3408225) (lf 3408225))) (node (node (lf 102264984453258) (lf 954857684640120876) (lf 102264984453258) (lf 102264984453258)) (node (lf 1646665) (lf 124805308334094) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 7010456384819777716246) (lf 614443) (lf 614443)) (lf 126450682527749)) (node (node (lf 3825541157) (lf 837765196658720814) (lf 3825541157) (lf 3825541157)) (node (lf 16040845521) (lf 1022421580158320678) (lf 16040845521) (lf 16040845521)) (node (lf 1859795) (lf 855768595756941338) (lf 1859795) (lf 1859795)) (lf 9060728886))) (node (node (node (lf 1646745) (lf 126451354222597) (lf 1646745) (lf 1646745)) (node (lf 11879702673) (lf 954865384040333370) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061472918) (lf 7010510422517748121612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3424567) (lf 8191147093527231856678) (lf 3424567) (lf 3424567))) (node (node (lf 10403111059) (lf 963886874261880860) (lf 10403111059) (lf 10403111059)) (node (lf 4228341807) (lf 117656200675414) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 855761998687174670) (lf 1859779) (lf 1859779)) (lf 3285391)) (node (node (lf 4228079639) (lf 837764097147093036) (lf 4228079639) (lf 4228079639)) (node (lf 14564270277) (lf 1022408384944848918) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023323630321834) (lf 999887088273571862) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 963864887183458348)) (node (node (lf 11745468587) (lf 1026916380069101614) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192781) (lf 124807857881144) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781975) (lf 90170691354660) (lf 16577781975) (lf 16577781975)) (lf 1035930177937129530)))) (node (node (node (node (lf 1138823) (lf 116557158809684) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 112158508154934) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569923) (lf 1022439174492110918) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544365527102) (lf 114359947362360) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 81000833945388945089052676) (lf 94565516541980) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339772796951) (lf 1035930177333149754) (lf 31339772796951) (lf 31339772796951)) (node (lf 12765696389844703002698) (lf 720657313769357326) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162439) (lf 120959030247480) (lf 3162439) (lf 3162439))) (node (node (lf 118207768879251) (lf 119855223881756) (lf 118207768879251) (lf 118207768879251)) (node (lf 5033746499) (lf 126452293746784) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 792721505279934484) (lf 131407277777095) (lf 131407277777095)) (lf 3506557)) (node (node (lf 12013854883) (lf 94566322274348) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 124806382223408) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 990896381692985366) (lf 7449927727) (lf 7449927727)) (lf 954858787440328750))) (node (node (node (lf 1351813) (lf 117656804786262) (lf 1351813) (lf 1351813)) (node (lf 34637770711055) (lf 119855223881782) (lf 34637770711055) (lf 34637770711055)) (node (lf 990909030104334484) (lf 720657313635139596) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3162383) (lf 120959031050302) (lf 3162383) (lf 3162383))) (node (node (lf 11745222795) (lf 116553870131228) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550600218) (lf 112157703012428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224362949183415074970) (lf 720660612304289806) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211609) (lf 7969930293024530235454) (lf 3211609) (lf 3211609))) (node (node (lf 14563877013) (lf 783720896786710572) (lf 14563877013) (lf 14563877013)) (node (lf 8412634141899923931268) (lf 124805308317708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 855765297222058004) (lf 15638257865) (lf 15638257865)) (lf 9060139036)) (node (node (lf 127005338443943) (lf 95665028251694) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707854109071898132676) (lf 16846127264) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974931) (lf 936836693758705690) (lf 974931) (lf 974931)) (lf 112159112134710))) (node (node (node (lf 1187975) (lf 8926494816) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 918836585008037946) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 87970325921804) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227941) (lf 120960775880792) (lf 3227941) (lf 3227941))) (node (node (lf 11879587985) (lf 102262098051100) (lf 11879587985) (lf 11879587985)) (node (lf 68723570860061) (lf 1026937270790029396) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523604055) (lf 936836692953399310) (lf 8523604055) (lf 8523604055)) (lf 3391845)) (node (node (lf 981886983751221386) (lf 1026915279751790636) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 7047028807) (lf 1022431474152505358) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 8191048005539336503318) (lf 2056429) (lf 2056429)) (lf 8321728519)) (node (node (lf 7046897705) (lf 918829989951537198) (lf 7046897705) (lf 7046897705)) (node (lf 14966939791) (lf 1022420481317765168) (lf 14966939791) (lf 14966939791)) (node (lf 8389566565) (lf 7969840201240773361690) (lf 8389566565) (lf 8389566565)) (lf 954865384510095418))) (node (node (node (lf 1006739467) (lf 126452897923174) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 963872583160873018) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 846753699786588172) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277113) (lf 936839987327336486) (lf 3277113) (lf 3277113))) (node (node (lf 14161240211) (lf 1035944469373550620) (lf 14161240211) (lf 14161240211)) (node (lf 69823216672815) (lf 117656066588758) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280644) (lf 7674701296663068655630) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457393)) (node (node (lf 6375858203) (lf 918828889500385324) (lf 6375858203) (lf 6375858203)) (node (lf 8560262142083443769540) (lf 1130507970141470742) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194637) (lf 7305658333195195957270) (lf 7584194637) (lf 7584194637)) (lf 1026915281966759980)) (node (node (lf 11745452195) (lf 95665834033198) (lf 11745452195) (lf 11745452195)) (node (lf 12396644407632368042000) (lf 1022421581634715708) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1908953) (lf 91270202982438) (lf 1908953) (lf 1908953)) (lf 102263507877946)))) (node (node (node (node (lf 1335435) (lf 116557158940756) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 1026937269984591926) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308436063486623812) (lf 1130525566220091472) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3547567) (lf 127554087092280) (lf 3547567) (lf 3547567))) (node (node (lf 112709673787531) (lf 837765192095219740) (lf 112709673787531) (lf 112709673787531)) (node (lf 34638307581975) (lf 8412670172889455689804) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825607806998102042) (lf 990873291411587086) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3375437) (lf 999913472794427448) (lf 3375437) (lf 3375437))) (node (node (lf 117657878806662) (lf 8322285596) (lf 117657878806662) (lf 117657878806662)) (node (lf 8338874188302428700867) (lf 1035953266137808996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 936836693356052500) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408255)) (node (node (lf 95119098552483) (lf 1026915281496997932) (lf 95119098552483) (lf 95119098552483)) (node (lf 114912724082829) (lf 138001327063100) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958063) (lf 990900779739562006) (lf 1958063) (lf 1958063)) (lf 95666437881902))) (node (node (node (lf 188423) (lf 117656804900950) (lf 188423) (lf 188423)) (node (lf 97318524510351) (lf 8456503350) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232775720983) (lf 990873291277369356) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277077) (lf 936856485370658884) (lf 3277077) (lf 3277077))) (node (node (lf 3288473615) (lf 125351036895260) (lf 3288473615) (lf 3288473615)) (node (lf 105016045559963) (lf 963886874932985940) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832845004) (lf 7674539167076483022862) (lf 14832845004) (lf 14832845004)) (node (lf 3342681) (lf 8560262132181328658494) (lf 3342681) (lf 3342681))) (node (node (lf 1946378259) (lf 7895990184446622285868) (lf 1946378259) (lf 1946378259)) (node (lf 12027664485213765386246) (lf 1022421578413490188) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1049465172316979368) (lf 7674701299961603538964) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 116557158711324)) (node (node (lf 1035923583082487942) (lf 7822257252446690033710) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707854107422429315212) (lf 1022413883442593828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111830139851395718072385586) (lf 1044923084815794202) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 9060483126))) (node (node (node (lf 1187973) (lf 1035953265466703877) (lf 1187973) (lf 1187973)) (node (lf 62125695672361) (lf 918836586887086138) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211661586583) (lf 936836692819181580) (lf 118211661586583) (lf 118211661586583)) (node (lf 3506477) (lf 127558114082920) (lf 3506477) (lf 3506477))) (node (node (lf 1204243) (lf 963882476215304220) (lf 1204243) (lf 1204243)) (node (lf 1548475) (lf 116556689178708) (lf 1548475) (lf 1548475)) (node (lf 1585320401457315920) (lf 1044923084010487822) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424615)) (node (node (lf 33537051025421) (lf 94566456148012) (lf 33537051025421) (lf 33537051025421)) (node (lf 5973352521) (lf 124805308383252) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 87970997010454) (lf 2056431) (lf 2056431)) (lf 783720902088310828)) (node (node (lf 11879653541) (lf 8412670156396781273134) (lf 11879653541) (lf 11879653541)) (node (lf 16040845455) (lf 1022435874480783408) (lf 16040845455) (lf 16040845455)) (node (lf 2023543) (lf 7305766421785276301338) (lf 2023543) (lf 2023543)) (lf 981886982408585274))) (node (node (node (lf 11476770955) (lf 8926511216) (lf 11476770955) (lf 11476770955)) (node (lf 1466515) (lf 981886980865081402) (lf 1466515) (lf 1466515)) (node (lf 12691760790363645214744) (lf 7969840193544191967244) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3391803) (lf 7674701309857208188966) (lf 3391803) (lf 3391803))) (node (node (lf 83418980732527781374738436) (lf 981902372551442460) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819316910) (lf 119855223930970) (lf 12819316910) (lf 12819316910)) (node (lf 130307766132901) (lf 8560145012202737745934) (lf 130307766132901) (lf 130307766132901)) (lf 3506547)) (node (node (lf 6375858191) (lf 8412670155297269645356) (lf 6375858191) (lf 6375858191)) (node (lf 1679563) (lf 1022439171270885398) (lf 1679563) (lf 1679563)) (node (lf 8389501005) (lf 7010555464011580047382) (lf 8389501005) (lf 8389501005)) (lf 94565516541957)) (node (node (lf 12550758539) (lf 954865381221548086) (lf 12550758539) (lf 12550758539)) (node (lf 114912656949392) (lf 1022424880303865918) (lf 114912656949392) (lf 114912656949392)) (node (lf 1007707) (lf 1044926383753330726) (lf 1007707) (lf 1007707)) (lf 102263507894330))))) (node (node (node (node (node (lf 155659) (lf 1035940071326973957) (lf 155659) (lf 155659)) (node (lf 90673421184014633310388236) (lf 102262098051126) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430150867) (lf 1022435875822960708) (lf 14430150867) (lf 14430150867)) (node (lf 14020088513050675347516) (lf 936845490254381104) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11476885643) (lf 918828887084204060) (lf 11476885643) (lf 11476885643)) (node (lf 12013838485) (lf 102263037886522) (lf 12013838485) (lf 12013838485)) (node (lf 14564384921) (lf 990896381021896716) (lf 14564384921) (lf 14564384921)) (node (lf 3309885) (lf 1044931877552980016) (lf 3309885) (lf 3309885))) (node (node (lf 954846693886673028) (lf 117656066375708) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685025441) (lf 119855224160346) (lf 12685025441) (lf 12685025441)) (node (lf 1044961022799544484) (lf 7010438369321756573716) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3187075)) (node (node (lf 10551960982613441822734) (lf 963864885774172204) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1794251) (lf 1022421579353014298) (lf 1794251) (lf 1794251)) (node (lf 15906480301) (lf 936831191234314262) (lf 15906480301) (lf 15906480301)) (lf 94566456066053))) (node (node (node (lf 7158066364012550996100) (lf 981902375437156438) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 1026938369496236086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510599237829) (lf 138003609256030) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260681) (lf 120958896832572) (lf 3260681) (lf 3260681))) (node (node (lf 918828891447050372) (lf 95663954444316) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 171527639466008) (lf 963882476886474828) (lf 171527639466008) (lf 171527639466008)) (node (lf 121510733373595) (lf 7010438366023221690382) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260753) (lf 8191210156016643063868) (lf 3260753) (lf 3260753))) (node (node (lf 3825410069) (lf 125352782102556) (lf 3825410069) (lf 3825410069)) (node (lf 117111747289283) (lf 126452293828710) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243941) (lf 7231862348601457147924) (lf 62129454243941) (lf 62129454243941)) (lf 9060139013)) (node (node (lf 125905692598437) (lf 94566456623148) (lf 125905692598437) (lf 125905692598437)) (node (lf 130306960662733) (lf 124807858618438) (lf 130306960662733) (lf 130306960662733)) (node (lf 13577312605488510795824) (lf 747685509408800794) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 95666438012974))) (node (node (node (lf 1368199) (lf 125353251864672) (lf 1368199) (lf 1368199)) (node (lf 105015105872015) (lf 126451354222646) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215052822) (lf 990874390789013516) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3391773) (lf 972886381901316166) (lf 3391773) (lf 3391773))) (node (node (lf 9731956877) (lf 918836583665713180) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150620029082) (lf 981901275321548884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338139) (lf 747685508603494414) (lf 6510338139) (lf 6510338139)) (node (lf 3539291) (lf 8560262135479863541828) (lf 3539291) (lf 3539291))) (node (node (lf 6107389979) (lf 783720901618548780) (lf 6107389979) (lf 6107389979)) (node (lf 15503777987) (lf 1022439170599796748) (lf 15503777987) (lf 15503777987)) (node (lf 909387) (lf 720660612841160726) (lf 909387) (lf 909387)) (lf 6442680327)) (node (node (lf 3825541159) (lf 8486340039101441851438) (lf 3825541159) (lf 3825541159)) (node (lf 14966988999) (lf 1022413883576811558) (lf 14966988999) (lf 14966988999)) (node (lf 2056419) (lf 7674638252865355120666) (lf 2056419) (lf 2056419)) (lf 8321941509))) (node (node (node (lf 1384593) (lf 125353386279012) (lf 1384593) (lf 1384593)) (node (lf 11879702701) (lf 8486457139288823463994) (lf 11879702701) (lf 11879702701)) (node (lf 8191327264458147414166) (lf 7231862344203410636812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244337) (lf 990896382632509476) (lf 3244337) (lf 3244337))) (node (node (lf 10403094675) (lf 112157702848540) (lf 10403094675) (lf 10403094675)) (node (lf 34638576148527) (lf 1026938369496318038) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 7010555459613533536270) (lf 843875) (lf 843875)) (lf 3359083)) (node (node (lf 10478020865789331144716) (lf 8412553061706957799468) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14564270279) (lf 1130488178931875862) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 936836693490270230) (lf 2056395) (lf 2056395)) (lf 918828887084204037)) (node (node (lf 3959791659) (lf 95665028595758) (lf 3959791659) (lf 3959791659)) (node (lf 1071978771065127054) (lf 124807186710584) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7986667575) (lf 8560145018799807512602) (lf 7986667575) (lf 7986667575)) (lf 1026922978548154426)))) (node (node (node (node (lf 1204357) (lf 112158508154885) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 963882476215304246) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 1044959921273897028) (lf 14698602707) (lf 14698602707)) (node (lf 14093884496544902529118) (lf 1044931881311469616) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 42333143965709) (lf 94564442800156) (lf 42333143965709) (lf 42333143965709)) (node (lf 11946721428) (lf 1026922978078392378) (lf 11946721428) (lf 11946721428)) (node (lf 1794139) (lf 990900779068473356) (lf 1794139) (lf 1794139)) (node (lf 3227973) (lf 999920075367235632) (lf 3227973) (lf 3227973))) (node (node (lf 47832447000599) (lf 1035947767908483100) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466222547104) (lf 125352782102624) (lf 104466222547104) (lf 104466222547104)) (node (lf 108203214782563847118798918) (lf 7010456383720266088468) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3416479)) (node (node (lf 11208532131) (lf 1026915279752134700) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1130525562596212762) (lf 1679437) (lf 1679437)) (node (lf 8523751535) (lf 990895282181341206) (lf 8523751535) (lf 8523751535)) (lf 837765197128482862))) (node (node (node (lf 565253) (lf 1035945570965700694) (lf 565253) (lf 565253)) (node (lf 34637904994343) (lf 117656200593462) (lf 34637904994343) (lf 34637904994343)) (node (lf 990910679573217476) (lf 6124958620587021942796) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3195149) (lf 891817190561988670) (lf 3195149) (lf 3195149))) (node (node (lf 96216999387275) (lf 95665967710236) (lf 96216999387275) (lf 96216999387275)) (node (lf 34638576050203) (lf 963882478899740748) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 990874390923231246) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424599) (lf 7674728344649111994430) (lf 3424599) (lf 3424599))) (node (node (lf 10805780631) (lf 8322416668) (lf 10805780631) (lf 10805780631)) (node (lf 125908377215173) (lf 1022398488668962828) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454227529) (lf 7010555462912068419604) (lf 62129454227529) (lf 62129454227529)) (lf 95666571690012)) (node (node (lf 1368103) (lf 954858784151748654) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 124809066578008) (lf 121509793800333) (lf 121509793800333)) (node (lf 958563) (lf 855771900465889306) (lf 958563) (lf 958563)) (lf 95666438127662))) (node (node (node (lf 598041) (lf 8926396512) (lf 598041) (lf 598041)) (node (lf 8781505959783715651726) (lf 8456732726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610110881991) (lf 7674539165976971395084) (lf 122610110881991) (lf 122610110881991)) (node (lf 3490079) (lf 120960239009872) (lf 3490079) (lf 3490079))) (node (node (lf 10805715085) (lf 102261024309276) (lf 10805715085) (lf 10805715085)) (node (lf 1548349) (lf 116555749523540) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 855771899660582926) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473761) (lf 999920077514719312) (lf 3473761) (lf 3473761))) (node (node (lf 119857170497674) (lf 963864884029079596) (lf 119857170497674) (lf 119857170497674)) (node (lf 4899528773) (lf 137999447867406) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 7674539171474529533974) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 9060614172)) (node (node (lf 7046766629) (lf 7822338317239982850094) (lf 7046766629) (lf 7046766629)) (node (lf 14966988943) (lf 1022424878693253158) (lf 14966988943) (lf 14966988943)) (node (lf 1859763) (lf 120956614279194) (lf 1859763) (lf 1859763)) (lf 918836583665713157))) (node (node (node (lf 1646761) (lf 126452159528965) (lf 1646761) (lf 1646761)) (node (lf 11879686313) (lf 963872581281824826) (lf 11879686313) (lf 11879686313)) (node (lf 9076798001593970114710) (lf 990883186882166796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522871) (lf 8560081975002093977638) (lf 3522871) (lf 3522871))) (node (node (lf 12013723795) (lf 981901273039798300) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705583) (lf 8486529212276024311894) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 7010609502809062080526) (lf 1859747) (lf 1859747)) (lf 3375473)) (node (node (lf 6375563287) (lf 7822338316140471222316) (lf 6375563287) (lf 6375563287)) (node (lf 15638012101) (lf 1022413882503069718) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 1044923084547358742) (lf 1941613) (lf 1941613)) (lf 981879285692973100)) (node (node (lf 11611234467) (lf 1026916381008625710) (lf 11611234467) (lf 11611234467)) (node (lf 62127843418129) (lf 124808529051704) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023657) (lf 855774099891798052) (lf 2023657) (lf 2023657)) (lf 102263507779642)))) (node (node (node (node (lf 1204359) (lf 1026937272199315540) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 112158642372662) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 1130525565549002822) (lf 14698569875) (lf 14698569875)) (node (lf 115457101795695841518534718) (lf 118757993939000) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 81000834017446539126980612) (lf 94566321848348) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638441930791) (lf 102262903799866) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765696389844703002650) (lf 6124985643284297842702) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211591) (lf 999903577189630008) (lf 3211591) (lf 3211591))) (node (node (lf 83573018345606) (lf 125351037239324) (lf 83573018345606) (lf 83573018345606)) (node (lf 13356277955) (lf 8322416736) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 87970862792724) (lf 128108608413863) (lf 128108608413863)) (lf 3539325)) (node (node (lf 8338730055520019054755) (lf 8486529189186280128556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12248998395249496195084) (lf 15235022904) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523735087) (lf 8191210135125922136086) (lf 8523735087) (lf 8523735087)) (lf 954858787574546478))) (node (node (node (lf 1613957) (lf 117656670666838) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169894) (lf 125351037239350) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 990910679573102740) (lf 6051198665889813790732) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3178773) (lf 999903581619077182) (lf 3178773) (lf 3178773))) (node (node (lf 783705509597364358) (lf 117653515976732) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 94905178115550791936065562) (lf 1026932873548824652) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956382669815962) (lf 6125012664882062114830) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227993) (lf 990906279982137406) (lf 3227993) (lf 3227993))) (node (node (lf 14563942553) (lf 6862972516317008347180) (lf 14563942553) (lf 14563942553)) (node (lf 8412670170696942895236) (lf 1022408384273760268) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257833) (lf 7010609506107596963860) (lf 15638257833) (lf 15638257833)) (lf 102263507337244)) (node (node (lf 783718705347707014) (lf 95665833558062) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8117504253868195217548) (lf 124809469231198) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974899) (lf 972865490777735194) (lf 974899) (lf 974899)) (lf 116557158711350))) (node (node (node (lf 1253511) (lf 9060712544) (lf 1253511) (lf 1253511)) (node (lf 62125695688749) (lf 8412634134196832010298) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415255) (lf 846764700271607820) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260709) (lf 999917875270238296) (lf 3260709) (lf 3260709))) (node (node (lf 14027071633) (lf 102262903357468) (lf 14027071633) (lf 14027071633)) (node (lf 68723570745373) (lf 1026937271729553492) (lf 68723570745373) (lf 68723570745373)) (node (lf 14967070935) (lf 972865489972428814) (lf 14967070935) (lf 14967070935)) (lf 3424613)) (node (node (lf 981886983751221386) (lf 1035922479140749356) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5436416069) (lf 124809334865934) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 8559982887014198624278) (lf 1941707) (lf 1941707)) (lf 9060712476)) (node (node (lf 11342766245) (lf 7896161322331974303790) (lf 11342766245) (lf 11342766245)) (node (lf 16040845511) (lf 1022424879364341808) (lf 16040845511) (lf 16040845511)) (node (lf 8389566549) (lf 990895282449776666) (lf 8389566549) (lf 8389566549)) (lf 954865384644313146))) (node (node (node (lf 1812045835) (lf 8322416645) (lf 1812045835) (lf 1812045835)) (node (lf 3959873587) (lf 963872583295090746) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348761) (lf 855760899175546892) (lf 53332287348761) (lf 53332287348761)) (node (lf 3309881) (lf 120957419585574) (lf 3309881) (lf 3309881))) (node (node (lf 7748434236364146507923) (lf 116555749425180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341879) (lf 117656200806486) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280612) (lf 7969849201842958352398) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3482023)) (node (node (lf 4228046863) (lf 918828890305691692) (lf 4228046863) (lf 4228046863)) (node (lf 1663051) (lf 1022424877619511318) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 7674593214670058078230) (lf 7584194605) (lf 7584194605)) (lf 1026915282100977708)) (node (node (lf 12550791339) (lf 95665968250926) (lf 12550791339) (lf 12550791339)) (node (lf 12396716465226405969936) (lf 1022424880169648188) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16510681304) (lf 846768000148668454) (lf 16510681304) (lf 16510681304)) (lf 102262903357447)))) (node (node (node (node (lf 1597579) (lf 116557293158484) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 116555749425206) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237843) (lf 1044959922079203408) (lf 121510599237843) (lf 121510599237843)) (node (lf 3383707) (lf 855787294031331388) (lf 3383707) (lf 3383707))) (node (node (lf 112711552835723) (lf 918829986595848220) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855638) (lf 8486457149184428113996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610379350227) (lf 5682272792713718054926) (lf 122610379350227) (lf 122610379350227)) (node (lf 3457357) (lf 120960775290936) (lf 3457357) (lf 3457357))) (node (node (lf 1253401) (lf 8456503324) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 1035953267077333092) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 972865490375082004) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3441023)) (node (node (lf 11611185315) (lf 1035922479812231212) (lf 11611185315) (lf 11611185315)) (node (lf 121509793849541) (lf 124807321747518) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856913457) (lf 990906277297782806) (lf 62129856913457) (lf 62129856913457)) (lf 95666572099630))) (node (node (node (lf 319495) (lf 119855693693018) (lf 319495) (lf 319495)) (node (lf 97318524477583) (lf 1035953265466703926) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106488855) (lf 720658413146783756) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293461) (lf 120959433703492) (lf 3293461) (lf 3293461))) (node (node (lf 5435957263) (lf 126450682740764) (lf 5435957263) (lf 5435957263)) (node (lf 103916399648923) (lf 981901273442500692) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832795852) (lf 7969687072256372719630) (lf 14832795852) (lf 14832795852)) (node (lf 3359067) (lf 999920076306759742) (lf 3359067) (lf 3359067))) (node (node (lf 1946378251) (lf 8043564137036567134252) (lf 1946378251) (lf 1946378251)) (node (lf 12027736542807803314182) (lf 1022424876948422668) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 909421) (lf 7969849205141493235732) (lf 909421) (lf 909421)) (lf 116557292929052)) (node (node (lf 1035923583015338118) (lf 7896044228741662457902) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 124805576065060) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056439) (lf 7010501423015074758682) (lf 2056439) (lf 2056439)) (lf 125353251864630))) (node (node (node (lf 1253509) (lf 1035953267681312868) (lf 1253509) (lf 1253509)) (node (lf 62125695672337) (lf 918836587021303866) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653068487) (lf 972865489838211084) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522861) (lf 1044957170078908510) (lf 3522861) (lf 3522861))) (node (node (lf 1543675923) (lf 981896874993221660) (lf 1543675923) (lf 1543675923)) (node (lf 12685107373) (lf 116556689277012) (lf 12685107373) (lf 12685107373)) (node (lf 193520556818520) (lf 6936723447322287325198) (lf 193520556818520) (lf 193520556818520)) (lf 3457383)) (node (node (lf 33537050976269) (lf 7527109346167288709164) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047094345) (lf 1022413882368851988) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 846764700942696470) (lf 1958091) (lf 1958091)) (lf 94561624227845)) (node (node (lf 15637749925) (lf 8043744282121173909550) (lf 15637749925) (lf 15637749925)) (node (lf 1071978771065159878) (lf 124809335144496) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8523800679) (lf 7674701303260138422298) (lf 8523800679) (lf 8523800679)) (lf 102261024309253))) (node (node (node (lf 13624254603) (lf 9060728944) (lf 13624254603) (lf 13624254603)) (node (lf 12550824099) (lf 981886981804605498) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210438467608) (lf 990895281510252556) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3473723) (lf 990896382766727206) (lf 3473723) (lf 3473723))) (node (node (lf 10182981044251920580612) (lf 117654187327516) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819341473) (lf 1026940569324912730) (lf 12819341473) (lf 12819341473)) (node (lf 128108474179749) (lf 990906276760911886) (lf 128108474179749) (lf 128108474179749)) (lf 3195253)) (node (node (lf 1288081172219478030) (lf 954857686519414828) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 13758980291) (lf 124805308432410) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 990888685111476246) (lf 8389500973) (lf 8389500973)) (lf 94566926385196)) (node (node (lf 1417261) (lf 963872580610506806) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 138003474792510) (lf 5839167571) (lf 5839167571)) (node (lf 1007675) (lf 96767761121328) (lf 1007675) (lf 1007675)) (lf 102263642112058))))))
set_option maxRecDepth 524288 in
private def p27460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2daa320c7070c8118e638486388c5f18bc79282629fc30d2c1f4466d8e0a19b237dc7050df616f231ac7070c693f7e2ef859308d611a4260833b0c2e1b74287467f8dbe19fa7eec7090c5d3f6e06b80709fb3194c31146278902014c31386b890d721ac31246b78d6e21ae38186a48cab1c0c32a486990d221ac0384153819a01c20a8c153003605427ebc1e705a60ad2302cedf0bae150c3024fd59f7a12d42b68417082a07cc0f780269fa70c6c18b842e9fa31a0c34586c69f9f17fc1758f969f73179c7dc46af8e0a1aba7e6c0d900e13f2e34586828dbf1bdc36f4f578bfe0bac7ab47198bfe09dc17482b08c231c6433d85fb0c2216dc1584fc98bc213543074fc79e161c2a7e2c5ff028e131c24c4fc39ede15b27e0c70f0d993efe2ef85930c1d3ef62b185cd09693eee1c3856c9f7304441504f718da23dc27dbc59d0ad93ed61f684e09f670df41da4fb186de01c27d7c381081212e425a4ed78c063b541658ed704fe0a047bd4fad8c4e014a76ac6030ad607ec0fe8ed48ce71c0c3394fab8d7619de36486769f5305ac11d4f798b1e1afa30fc61f0c1d1bae2c7860e8a9f1bac2a74f598c06174413f82811ef212da30cc6190e19187e2fe87190e3a187c30c870b0d823d642a1860a9ecf17f41bd857d1ecd3e9e30181f705f60b227d2c33107691afe2fe86d10d7e3dc27c5cf8b0d5d3d362e884308d7f1afc307861f0b5a3d327d1c71b0d7d3dc62fe8499092e151c7b84fa18b2e3c4a781c60302960e347818f9e8c2b17ec30a4f9f8c0607f40a582ca9f3b01a403681889f370c1475f4f998222365a7cbc5e30c251b462fc87190e3a187c30c870b0d823e5a30dc61b0da13cfe0298f3f054d3e5e24c84970a8616c43024f9581da04727c9c58f1e253e4623984449f1f05746444f818afe3e04307446d88161034013446788da170c2334f8d8b2e17ec2f182f50c213e2e382871e870b0e241c280269f1317ec30286631f0f17ec2ef85930c21144e27385129f0b13ac2cc83490bda148a7c1c37d1e613e06331860a9eff076c0eb8504837313ac27781b88dcf187c373854e8d431a84369865c8d8b186c3624f7d8e1e1b027bdc38d1ef30e2c0134f7787060dfc0134f059e0a1b027bac023029d3dce29385108dbb1b7438f4f718b6a183a7b7c4ed09de009a34fc6f70d3d3db6386870f0de13dae76d86ee9e63161c7984f6986f617ec7b3c71d0c321b0438c861f0e1618142d884949ecb163c7b1c5fb0c213d8605583e29ebf13a42c28f308cc73d2438c461d8c3a198a36ec7050db93d760f28257046d1ba6374854e9eb7185c7a3cf47046d3d662fe84950b6218227abc27705613d560f4827705713d4e09881169ea315cc7a7c5f90c09183e2fd860e9e9b1c2c3024f4b8d7e3d2638d870a8cc31bdc3304f478cc21bdc3904f45836e166c0dd4f43808e06dc2cd8f189e830a940298f3f8cea189e3768626814700c410b80a281d7103c25840e981d603a42e94f3d8b8a17442324451889611442e94e0f9e7a37fc0ea8e0e9e7b07440e98e1c9c9b3cec72c835f1c993cee1b0835d1ca5117e28b836908bd3ce60c781ac9e670b4c7784e459c5e0d5471c4e4383b2075c1114e3d9e66390c1ab8e529c7738ec1a8834f1c7938ee72283571c753cde2c1853c9e6b2e9c1a88baa9c973cd4725834f1c853cd61aa835b1c753cce1af835b1c793cc630181f10ad93cbe2cc837d0ad9117e023845e9e5b074c0e78dea9e5705340a782c3095a15b2794c6011e360294793c1ed0b0e0e042b64f258e121992791c06900ce015422fc1bb004a0d2a22cc45f08b2174a790c2fb12d93c7e024836900e13c7610e8f1b8062028a329c7090ca53c5e0238f169e33075c023818f03753c5e0dd801100e11a5638386948c1b187c385860c9e2b17e433d86810c3e186c38586c5092e12642d885430c193c4e2fd85e305ee185a788c37300e13c3e032848c9e1b16741f44f0b8e3619ea784c5fb04ee178c15c8ef30c213c1e77584dc9e0b186438e4f038ba212da769ced3096d3bbe30181f105be0b222c0c5811ddd3c0613c82909df711cc26e450389d2140a77cc601070212d277bc5fb05e2050416881e705693bb60a382b89dd73b6c365499f964e3be44cf8b249dcf04440c0499f933e2a441788eeb1ded3b661948026963b06940384ad98c02103c26b8387095d2ae6300840f09ae0e1c25b499f899a17ec776899f0e16187c38c8efa933f17ec13c8ed9133e3b9c304860b0baa175c2b7857d163a2b6455c8eff83563bf627483310a113b9e2fd8eff1db2267c77e85d51dcd3bfe30182cb03e23b644cf4efd8bf63b64302899f0af23b9e7738b1c9df32c9c7768b270bf63be45488efd0c3e1c2c59282cf0c1615fc170899e9dfb1c6459384cd0bf63bee30985e3148d3be61678b251def3bd44944ef18bf63bc277ac4cd0bf60504778cef10c3e1c2c30485ad0b66184c1598ef38e3a19f6387867c9de317ec33d8719056616dc3094eef81220822776c2f7148d3bae16a89289dcf07c477382cf05823ba60d5828a9dcf180c1678ee584f20b12771c5fb0d7e1b0430f86190e161c74302853f0c1d1ba638786e89dc309dc15b4edf8bfa100424a4edd8bfa051c15a4edb8e361c6276cc57f0c160b5c4944ed7896a17441654ed5896a3b4e20a8417004d) (q (ReplayFast.packedGroup 6 0x41d60a184990d8a1c5430482d505ae281c4ac907383e241a2838c1fb03fa11b2837c07d1e3541b60cf8222a0bb100482e505b8bd2416a7ebc5ed1fad41ae2eb85e108e6418c26f506985ba3b92812c5e90802417481285e1148228ac29983490a41419e29990209faf0e1c275840f06923f5c232505785f640da771cee3092a150c2a39056a0bb175c3028ee3092a1c7482e50659f161112831c6cd0d96186476d90619e9e14fc307505f9db6125482ec5470c1d40962ec84010af23d3c3858fa32049416e2998520a0b31b1424b50578c1e414638e86191e9d148628d85210aa2166c7bf9051036d4156204842ea0a7198c3035051831e1412800c6071f8e0aca358c141200116f635885bca09f101c21740af83f202bc1274fd19fa21b02826c1db036d412e38a8f4ea0933df424a50478bae408a029c3230d12014a822c08507c5410e204832d097210ba820c1f704a540fe04080b6a07b0d7c7b4503b83e20b2a813c70b1f46409a81cc6690c5140de0fb82c4a06b00740a650338afe181a818c40909720cc421746059efa1864302502f8c8218827d2c5831f4940b6076814ca05712e4814c409095d409e7ad8498a04b3d6c24b50238afa3d3a810c5830662140a800c1e920013f962be8fe5201b3d2c7a7500185aa181c7e382b49fd7035c0c44fe588063f8e1bd84949fc307447a04fdf83c214f2137c27104de01c27ebc40f096e174c23780f31ea53f5607681169f2f15fc7c44f8186f612627b4c6290cd2098a7aec1e905713d6e0a188c087c3157c1f04f55862e0d2a3bdd0010ef517ee2fd8fde9e9318047ea4f298bf63d6a784c5f91f013b760f38edc810b010c0424ef5802a3f82776c5f91fc918162fc86049da718047694ee180623ca271fc5731ed11c6e16a8ef48e1f17fc776470985d63c22382c5fb2041144627385108e0717ec71f47018c02403237fc6031fd51bf62738fe28def17ec7a446f58bfe3f5a376c5911eb91b961738f548dc717ec7cb42b58bfe0ad227ac4e509e903ee01580fa8a1f139c287419b805a066a191c02f06450c960178324812f00a404b40938052024a04ac029012902660148098822700f408940ff805603fa056c03b015906ce01f81b2820300ac08040fd805603f236ac5ff1dc10cfe020833e867b010419e46138bf6184a323c70f0c8d1b4e38786d48c571c6c31546ad8e361ab2325c71b0c951a4637686908cb31bb432c46578dda195a353c6ed0d4d1a6638186e28d1f1c0c347463b8e0618ea345c7030d3119be345866e8cbf1a2c32f46518d161942358c6d30d61193e369864e8c931b4c324454f8dee153a36bc6f70de91aae38286aa8d271c1436b46898d121a4a35ec6890d791aa634486a88d371a2434d46c98d921b92343c6c90d0d19a636486688df31c2437c468d8e121a322edc7010bb51be637f85da8b7b1bf42de462b8df216f2029c62b00a518a631480528c47188c02946218c42014a341c6830d161c9430b4f738b1a139c7b946c189a60bc40a382b30b7617ec15a854d0b6e152430b871d0e1e1b0424e42b18bfe0ac215cc5ff05710ace2ff82b2856f17fc15b460b8bf2182a30bc5fb0c2d12662fe8498893b17f424e44958bfa125224bc5fd092d126e2fe849a89ef139427b44f989ca13e27a9c0451ea53d0e0eb8f429e8b011c7a240a381a2028a7bfc4e91efd3e560228f9481d718040754ee58c063b9279cc1d71e71117e0ed845e836f011c0db41bb808e06ea0dfc047037d0d2e024834a837b011c0de41ad806a06b2259c601096512c630084b0859b180c16644b78c0212da257c601095d12d630084b4814f00c405340a5806202920cbc4ef032d0c76276831c820f00cc083452389d6148a08cc04502310476022811c8237011408d40b7808602da054c0310151045e02281168a0b13a4282450789d2141a290c4eb0a41147e275851e8a3b13ac28e451b89d6146a19ac03706690cce01b8332867300dc19c4337806e0cda162c60305890b1e30182c68593180c16442cb8c060b2a284c4e90a113ebe3008fae9f7b18047de41b9808e06e276ec2d3028e3c5476e502185f2135471f4085816e020c042856ca03f128c0a8501d869613b418d85d2a03730fc68181591a8d40662e980f72025405e2b281fd03f6174c80ac4110826009a809c5650ac6022c7b745118b261442808c043008e093271fc5950bbe185a6f8ce3f09e637c27f0c01f07123f82807c4070865403620485d2a01732d46168159192940266688d6302d636c2803cdb91ad605ac66c5005802a005c0a7460d8bf21832801c2ef05ce1f2a800c7610eba0b9c3b24fed89ce16542f290028ef71dec3b0875d0eca139c2ca85e5036207a47f64fc185de4002386cfc10e19400e0d88510a003165c308c5f90c213ffe0938f409ffb17542bc86078bf2181a32dc6f70cb53fee33687109ff305645bf4ff7806600d47804ff59b5234540ac8c528c1317e43044f498806133c24b46118c0e3d243084ff3899e183a33dcc5702b236b2306c60d0cf53fc60198035051d3fbe2ff81e905ce0ac27f6c5110cfe0ac27f5c23d04820b327f4c033006e10cc23884dc9fcf120c23246d98dee1b627f2c4c51f013f8e2c9850e8c4b1c0c312805290d721ac0294fd980a63f640cd4f258dae1c14388470797722e045a7846102d6) (ReplayFast.packedGroup 6 0x267c7cb90ff21ba1c7430c908115b625fc88bc2d7222b15fc3055081a1022bd487a8986a1ff1f145958af7022243fa7cbc92f126223dc44a85d71f2d444e26b85faa223180c13c82cb0aca174a887c1f10591443609b848d00d20622885c6630c1544262eb90b4a20f06ec126510585ae09e481d8992a20735846229101819e02a287fc9f70f8a180c13c82cb0aca07c40fd85d3134e17a416b899f037e06c46b88df721fb04bc08d50fb8b3215b287cc07b029d1bde040814e8bf71bdc2fd8b02a1ef05ac66746ad88e61ab47c850f585ae43ce2eb9032a1e311cc26f50ef9f5a1ae423e50ed8afa182a875c0ed02311ab626f86ad0d9543a62da90e78a8e1252872c7230e2a1854309853f0b5a3d3a871c5e30f89438603281069e53165c79450df8b3217b41a4851aa1bb0bdc37150db8a9a0ae286cc2f90c251bde24786f6a1af0be42cb8614a1ab25d4305508385be420a869c5d70c1143460f68226a19f07b412750cd83da15b2865c147056d25d62be8974a14f15e42bf8998a10b050c813c401092d405e0d582909bb309e480b8ee4970f0afc2e946f7970e2cac5c387c5160624bc0a1902715ea0bdc08886f7210a06025c3d0a7170e17ec6ec50c983623ee26ecc7c514fa0ba4488815105aa05046ec83011bc943163338673054d17ee16e8279170e1f1458282f7214e12ec2fd8ae3051a0444082811b1b2e42fe1828d6ca16b3d3c3318612970f1f145c390bf05ee42d285fc7c5170e0bdc2f190af028604ec86290a70c061f147ad82dd04f20b2c146828b0aca108c08281030ba6045c2f585e91e3242fa863d017059542fe48288ab1252044485f50c58f8a2e1c17b85e320ba430e857814311ed2e1e3e28b8715320ba413b814721260b5449850c18b06140a2a5c54b09292e1e30190a70f8a3d6c16e827913ee0a3417984bb08460414081811721822e1c1828f9915ed43066b68bb70222174c2f58af6a17f06c46bd50bd80f2009a85cc5e90a4527c62cb89f09eb70bec7ad50b3825a045a853c4d9214e2cac813cb17160612ec25e892f02860e3c20c87c505ee10e437187230c9e186c0c1818109c2137c05f810b204d429e26c90a70bf62c12580c1ab0a0917ee2f58afb0f8a0bdc25d8911080e120c38d8a7d0c060b7413c85f7051a174c2928105020613ac27181170bf62c02853cb8709b125d62bf8974a1431b747f6486b86be21aa83bc4e70bca1bea5c3c7c5097612f483b90bd170e0bcc17b82e913ee3d6c54c502786ba0fdc35b847c970f17ac203902702a242cc5c38b890da2174c37182751262429c54c5027a04e04ec0a190a1126215fc371871d0c32182c16790b784f20b1a813c5eb090617dc2928f5b204d41de2f584830f8a0b9418283010bee41dc85c8b18a0ef0b943e2907702a242cc36886e312622a6416a8daca0ef149417285eb080e180c17d9027028624c445586e30e421b7c7f6899f09d616641a485370ba6148c13f81b6a04f180c1be84070da21b8c4fb9077216e175413c9027164141de389870b0e2a1b7c325861b1fda060c2708b2701560fac2cc9076a17b2c6417b90b98bc642e285dc2e9153142e658c90b1123542de7a7856f0af215fc5908eff134d42d62f190af2167051c0a188d4a163050c857c6d10c2542b60fe82c8a157149428e50a986163742853c2d5212542961748277028e0ae42a68fc4a14706ac28450a18276050c7778894a13f15047a7509d823a3e5407782c68c5718ac385509b84ee3ee22dec5bd0889426608885e71f230ffc7c850978ad6089a84ac2770565424e78a82b2a12304c408d50858ca21b1a812c0cf07713f5e2c181ac9f87019c03581889467052c0a482c31f8528ae203843094273d2c24c49b5864e10ba3e2ca2b204a1f144da8a0788123f5a4dac7c51472409451984c7149a284c75f82f105f2281c4da8f5b83ee41a2509c3051cb51f1651c8a2b149640943e287c31eb6102425c88c114262934266871b140e4214811870b0e2a3b6c30d84e107d63efc4cf84eb0bd20e1c2cc8701096e0f7c140827f02960d1c0135085899a16b42ea90851481423e03283fca11b05041594f5b947228cc5158a4b1eb612f283ec27905193d6e2638f5aa0eb0c241254fd7870e12ba523c12f022d28ae51c90751496287c4608a4d099a18042eb902520d628ac20785eb20fa1c2c7eb8edb1f7e291a845c1ab211316142845075943e28cc25d8a4b0802175c51c84c7204a23040a18e5b092e1b14182871520ea150c7a7508783ce0ad2812d025149542062f084730c26418e77584dea04b40945268a390982420450f90630b5a175452088c1210b13a438d8a0704f20b74380828b0bd206ac52389590b260b5c784471b85e21c6a831d0252102287c2048a4d1472180426084d71456178483184df08e242143858edb1f7e184c4cf82f109d617a483f8a06a10b408c7a78a130af240c4520508383e20b12840d025149a28e426084d720d628aa83fc2790ba541f63048f4f05aa15e45038a4104f2409e27485d290d721ac1fb50258982136451990251472284c525837b149a3d9c7df899f0692416c52085d5204e408a812ca33204a287c5258a391eb73d6c5268f710da21b147df8715133e419c520907b8af241e62ea8f4ea04b4094525507786920f8a812ca4d147241742ef9025133d))) (q (q (ReplayFast.packedGroup 6 0x11c44df89c50992419c810860f138e1494390871f0dbe1abc2888445053a26aa44ec2f111393bfe4dd82eb13593bae2b990230c1616b48b2858f22d63bac30744958f2e11c42b9858f0c163d3c16785ad1dfe12548b7d0630c1d45b67b5860ea24b0bdc44d437788e21e5c8928377092a163c8318614a2d70fb426e437786ee44942b9860b059e3bfe214907c86ef44943cb84710ae6163c3058f4f0b6216b42ea8f630e46186c1bb84271dfe0fb426e9165899226fc16a88a29dff3bfc25c8b1d05aa45944e04effa2d6422c4e94b1d9152220c2c190a286ef163c7b187230c3611c424a84dd07da0ddc16a82d71376271449b89df8b0e3bfa24ac4c10992131450389de86ef163c7b187230c361c747be8471163a131424a84dd06ee0fac44f88830b0e0ed419888a8963b227444188a5163a227a441c89d05a6220a8b5c93905a626ea58ec58f1f5e04ec167848909162c740f1870911352c762c3872f0e5a09bc113822301422c728b4c9391f5e24fa892c79708e215cc8ae89d70ae6457489291678e46186c8b1c4c909bd1e5e2b984830f2e458a580c58516011e5e8ae82e50f2a1e5c2f5860b059e37644de82eb135d37663018dd8a2c715cc8ae84830bd611c42c7860b1e9e16b42ea8f6313ba1c8c274861b22c627648b2c4c509bd458e300840f0ba609e445082d5137945762eb8f4e9623267c588466f9fda06c4150c6e10cde0a8288dc3fd019a0fa208ac0210036045488d513d81d244f28accf2f0695455608c914d81e203bc2e9514b80f2031c78d80a5016e450e1be859d219945060a68f5b016d42e62a8855f07710efe85c853c876f0efc2ab83b6a27f09fc0fd82caa27b04cc083513b8b0a14126c0c5590ad60eea344c37307f90f9e21c843f023236021f0c3e107cd18ce19186890c6544e606c83fca26b0ea41fe5133873a0ff2815c381205544be2a8855f077543362c390cc9c8b03b47a94515885245821cec39d075615b21e0c1cd005a00f40918fac84a717a42e94051869a450c71980511c06094c06c8e3106a20d5c7178e2d062e0f04897833287830144701825301b238c41ab8e2d06a238bc8a18e3322720d341e0844f225e12321e0ce3700a2380c12980d91c620d5c71680cb199e0d7c71c83511c5e450c719837d07ca145489a8f5484a7014470191431c6644e41a68e451c5a0d6c1a783571c7238bc71881e11e3e00c489d83c707920f2c1e09133077a156479b85870a2e094c139513b9c8a38b41ab8e31069a0ff2722c0511c0644e401b8e451c620d441af8e2f1c72078478f4e459c6a0d348ac444d81a60e941fe405180a231648a6834d173e2e8471c8e4506be0d6c7188e2d01a60e9418b833507920f0489d80a880a30d34028914d1c7239141af835b228238c220fc4ff066d064e07985d280a3450c7198051227d040606f80fc80a3450c71980511c5e0d3c89e4051a28638cc2f991551bde077c89c80351e3e10648a18e33069a2e7c5d0914b1c5a0d5c71880cd199e064c080841f0ba601441168231036e37e220fc0490ba21134299901c820345546f781df227200d478f83571c6203346678419228638cc1a68b9f1742454428b8df90462107c028d15d1a3645546f7804f0506387c0af8051020218ec3334193a2aa37bc8a18e33173e2e840c9841f8ba6107c71a516181d2041a8afc1d7036d45768aa8def04aa0a24187515b8856041a8acc3a107f9455e8a48d60a2ab06641a6914d1c7239141ad8e2d062e452c8a9c3370666160c282515180ce14f28a7c0e7020d45368a185f51c65452e8a1912f1c65450e8a183531c5e0d747188d61078e0f2c71b914982f2333a8a1c3531c5e0d7471891430796333a8a1c3531c5e0d7471883c71c6e44e40b98fd51b5d44e68a18e3306b238b41ae8e31069a019489c83fca28f01ec0525145810e053a8a1d1431c620d7c71c83571c5a0d447178487069a122c8a25143891617d48a15145862e3d542998336a2870d3471c8e4506b64506716831722720cca89fce3906b644f68978e2ca27716142b6820f0a0944e61d08e34a26f01d40564051809a01441028260a26738dc1d08e2d069e38bc1e58ccf226e04c48995137999e38dc1a68b9f174244d424685f3083e174c0bc8d6101de046289ac455226705e46b051318852041a897c4271c6944b67b1912b9de60ac2894c38521f542be26290aea24f04945b54fb1806e3ec2892c5e10c263d8c264859713b5448e2368432a24302f4703511f817e332288ec0651e351b2631486c90a613b762638edca237405423451198bbe3e1c36e86fca22717142e884689eab0d8c7aa5111831a066a882c213035943fe2ea8f88a1ab15e42bf8984a103178c85a4f978c2a2ad677584e08bf70b747cb85fb09461f148408b1712362c6455a90dd0afa1c7430c91050c1542062fd84a30f8a3e9c7cb84bf093e1284889908121ba1c8438e86df0c32178c7d382791fe244441658f9f051a0a2c2f785e90ab207c40fd8103085a140c4cf81ad0b260164013831d0676144c0d889f51156251416b90d4a10343fc4984f9785ba3e5a81dc2f70f893e5e88985fb0972128c3e28f97162e2c645678ae90bf2175c17b85e321ba0ffc85a871f0a8215fc37d899304ea40ea7cbc5fb09463e9c88984b9093e1f1413c911105960b1c2f481f105ca) (ReplayFast.packedGroup 6 0x15b290dc39d0149486601783571f59485e00b800f026a0dc4038521586ce01c2909c1331fd5484606491dea41f3eb435c847ea41b0e3c1fa520b874a0292904c4a309b146be06991aea40f17c48a6422b81f618fc33b82a6844308842ac822aa247006c00b800f0042448a902c6410225480e09b91cca40309f414651ff80363c6a28bc517037547f625184baa3f70c4c19e51f986de0cda8fbc369069547d606783af014947ce0678f1a86670c5c1b18332a3e30db424651ef81860e5404a51ed86a20cf28f5c409096947a603c80c70149479e0ef8f1ea3cb102425851e381ce44c28f0c27908a1477e007801700e10036006801500e147768a68130a3b717ac2f4834aa3b301041898052a3af166428e407d80fa01fc2b651d589023eae7d582a6a3a713fc19a441f86de107a07ec02b01f9456e073915a812f01d41ca8096a3a3031c78d51cf880e11ba8e6c031019e01c21edc34f06260cf4191868d0d2d0f4e1e983db0ad9090e11e82430ad9472e07080faa393080c04b4fd9838e3f62098c13108a60462151c677054503c622d80f1023144c609a91309e1f01a478751c7880e120c2194f1181b23c428e2c02f06b23eb2369c4f70da61b6a8e1c107026a17da8e0c0811edd46fe2d08baa81330e5406180989fb30a5c1514c1f9fb2303c1ab8c1e81fb3eb431e80fca37b031c03c80b6a37700d40188228a37315942e7822723120a328dbc675054d2d5606280bd16a946d606791b3826606228d8c12d01ca041a8d7c3a9014946b6017802d17813f661af835b180906360c68fd8a35710b41d78338a353005402a80a4a34f156c2b183de889f0d9c22751a5975e2edc26d8baaa347306c2d08bde97df2fbc5f583951675468600d80a4a33f13cc5d1519d808200f45bc519b8b82173423583c708d1466627584ef0375465e2a6849aa32b2e8c20d8baea327130c2018496a32313a42768427066d113e27584ed089e0d2a8c7c3a1231b0dac19a518980664622226c36b0899462e38e867d056544d627484eb00b6016429e4c2381a644d260ad03904c12df660a8c23087e2df28c4c0e700f63dba8c3c4e909d64616036806b0a79460e3638fcb056546062a88559049d45fe18b833688c70e1c1f2445d88ba118c2e9517d81ca04b408c517b81a23c6a735c2351cd545e62e28503062e14828bbc27f03f60b12826c523209a146a8bac50903be140a8b9c583065214228b8c14b2159409606b9024a2df033c1dd516b99b635b40bb8e36a2d3032481f419d833a22aa77fc5d11dfd45962b581fb03fa3b4a892c5e31ec5428e27585ed208541e621983af0861410e20385d29fe7414c3074f5982ee333276ac5d1093e12ac76a82cc9e5f04446b6419d833a22ba77fc4b7071a3d62775c40f08c93b9e0cf88829c7f0d242f68464963b17847f9493b89563b5a456c585044d229e1f585250b450676453893b099a163c307871d0c32067445649e189d63cba4eecedb1f7d275e7e587251ec5274e060826101263f7433249c584fa03a414849c19ec6152415849bd8a6617da4a0c58f0aea0fb42d1493f8a4a09542d2493d83562296111822904e2029224ac57320f21252451c1df0a79228617b8ee6892b12540ce851105aa270a44fc5c5051514462b9860a892b15cc2888494910709e414547978c9e060224ac19d0ae6182c16b894104f212523c8c1ab0b0a088a24ac28b0356278a1bbc6d30de106762b9915d033a408c30585d506ee2774450915d092a227413c89bc86ef067481185ad0e5e15cc30582cf0baa0fb41bb858f0f2e227416b88830f1e1e444e2893703561614149850905160414081832b065e09ec013826f03e6088a441c2d7059e09e414588831286420c1728f63099a2ad2441c27905ae13a40d5893f0e0217ac49e84c9156a183a3cbc5730b1e44947b187210dae168c29287230c3617dc2f588a309921382397c58f098a38fc307472d885a0a4a0cec573033a1446167860a833b14442b9915d033a26f444e88a08d7f160c1da83bd0a06034c29d853900e1067628883770ae61afc44f819d113a3d3c4e085d5206227120cec72f0e5a22943cb9043097210247d78ffd085e10c4441832701ce161c082826f1152028404f8071004e06744dfc27b051522a61158227033e07cc013489f9376227c44ec2d50c151afe28885730b1e131435f860b1e9e175444e89bb028a227a44ec89d11520cc458e82d505ae24da454c9c505a6250a44ec8a906622272454c587214622764e2814511511e8e29384f48a2315cc288860a8f2f22a481888a48a2314441bb85730b1e0b3c44e82d71e9e16b42ea8ff704f20a3414581050f2e26fc17287a3098a42c23d1c79704f2274c16187a3128640c449f47a38b0e06ac0d287a313c2410c038826f0142089a4e9c2cb03e245a24dfc2c7210604ec4a19031127e131435f489d859e144444f91250b1e22743908f631277178c44d489d84f20a2c146872f1fee180c2b9858f0dae227483c88a89273170c2fb489d820613a419890210b06068c29285ef1eee168c2e983eb08460ed23cbc9d3035624e2288c57322ba182c7a785d513ba09e44508495859e0b5c774893a86ef15cc8ae858f08e21e5c1bb89d70bc213248b7437786ee1e5c23885730b1e12547758eff1ea2182c2d885ad0baa144416a889c8a23)) (q (ReplayFast.packedGroup 6 0x3d5e13b82eb08f2181c7ab9332a66f163c4eb5335841608542b652238b2e488a194c5831eee0ca401348ad83e222b2194c32907694cce23c90529eaf1c2c2a48f0b1ead4cc62568a32a65f079412b8206a65b06ac84583af04414cae38e93298c3241ea993c27705714c96077811c8c1b1834158471985a61c627a5d0f502863d2a991c06504e54c862698496872715d412b8393040d18ae272862b20f54c7e1a2831ca6270a040a482c68a43099c98943338a060ccc290531d83ce275a98dc021029917b620784d70bda2ae22a5c7110e161bec7d1854aa633453408e5317881e12dc98b80ea8cff1b9433f8feca62f0e0425f53158b1e4142989c1ed0f21409e0f382d3204e3f1c15845ed8bda0d2471f93119c8a11ba987c2f91ec544b6177859703d244b2986d2490299462e0a082f123163d8a985c2570b494bfe3538674a1e70b4c97f90f2a6131584113527fa4fa49fc25753078b26144a7e0c2d303ce15fc7e0460985aa1822813c2d321e53d2e7a59026a60b429c7a7530389d23ce414551bb8ad60e2c1c691bb004d4c06053929100fe12d238cc1e70e314bfe7e386f485070a0c2e952fd806a00cc14852fb82762ae297cc3490bda16648264ae189aa2b8297bc1b10a254bd6267905ca59b3ef496684b4a5e741ec48b52f1829605247b752cba4924b2a966c415082e4b342b652ef86fa0ee295fd249257d4bb60af8c48a5d71b5c36752e9806e00d42844e6598fe080c73252e78ac6174a972c361241d3dee13d8f7aa5c7490c2e952e19602249a96fc38709654b760a3814112294b6e2c183b8a5b3056463052d78b3a0f9296ac99d0a4e268a28dc5e90a354b4e2e285f6a5a305ac68052cf83621bb28d0c06523414b360fc81f5004d4b2e0c9814ca593103c2e94fbb8b3a3eea855c01b020d08de33086d7046e16940d790aaa58f397c66e81791add4b1601a803104414b0e0a0814712250e4e1c985a6a583007c011814c956f15d42b88ab682af008c0ab52bf8326055a95ecd2f1b8a056463852bb9c1a36a40b78d5aa57333440bc8d62a56f35a40bc8cd6a56b33346af81791c514ace0af8e26a56333646b581791cb54abe70d8d5d02f2332a956d2ab02be340c691817919294aae6318c2d02f230fa93cd279228d4aa60f8827905c20b2a77fd1651dfe0b2a953c5eb08d14a9603e80a4914b229403d822886ef0ddc2d252a381a202a2950c5910b494a7e299929d8bd2147276cc5830a063b642824f75803e3dd294dcda902ba314a94cc0d3244d4a5e2938b28a08b15842b2856b20894a56044807b07753cf679e8f5308dd49be13f926f05994a4e1db83bb006e3dda824d1651dfe0b3276cc1a31db12c7658e8403099e412438e529180f6029a946c279251a4a3e073828ca51b09e444181ad00d6041c146506d83de41b2945c6d90dae13dc10085a4a51314942d2528783ee3b92942c083059504b608d812d05194a0e2bc85d509ed3dee2e8827d1ef612da940c2791f3e05242078f6f20fd49fe1c68026a4fb10541c584aea4f7161c1de527987023cc2509c37b142641ea38cc6071f8e1c6293bc67d057149d626981431ee149ce0f88222a4e344fc937c01d0042053a936c01d03de2292369c5710a4e1b4c9355053a0a63d8a935c5271fd9475609591d4a267034c89943e788760f9a894c4eb2251431e30190c69467180c51950518ae64142151c1cd054547661a791d8a4d313ac12951b98aa646e280ec0492039275e2f189d6a4cf01948a7468f86c21a3a8f0c60323c148ee26a923a91431354450411580be0452859c0e5216519be2f2866e9277127c49d525f84ee497a892c58f2249038e09280e29fb701147ed5265824e472a1d5c3a90755472606091c8812f02fc04b522b871648aa888c1c32221498e0e6819a8bf713042fd5261899a4372891c1032245456e09a915aa3a70dbc8e9451783b6145a89bc0bb226d44160ee9104a24302fc890511f818a447a4bac57312e9429e2b990a68dfb177c37e46e58bfe1b928e8c07923a14646099914ea2ff0d8c8bf4f4386da46420c7c18f1e853ce601a8f3893af0bac4eb8f56a4bf079c17582b0a0a34144892524384fa490a24cc145093149765688573159d3c1616a88f088f73c1430b44798a7e1514896404f88f2013c23d525b81a602a2212c4250ba5038e21f80e3022549662ce903ea4af00f40928624a4ab140c0d651df8b3a0f8a347c1d502561892191c1070036477c0d28f1a800b00bc3478625000a0c8a929c0d1244d4946065903ea49f034c1d49146a49b15442b08222a49717ac2374f1183c23c42924c089010e15b2923c0d903c209ca922c0d707f9482e069920aa48709ec0135241804a06b28afc18f22bd48fe7698149004d3f6e0978fdaa0ff180c83f425181960212124c2510ac2092211cc5910471425638e867d212948ee91d88a0a47b09e416e828ca47719443928f12875718041d5807b1f7a01f2910d221076948be26a922ea473105c257523785a6233a91acf6f062e174c13f8026a4671c4c36c84f8a46313b427483368f4715c43d1522fa1ba22843278722a45b1714146522b803e008c20a814d096948a6067922780f63c6a912c1f30115488e0f48708a443161c78d83b682030484080419381ea064a90fc075243d3bf62c18efca43f02ec04a521d841e) (ReplayFast.packedGroup 6 0xdb61b69230842313a427782110ff307740d647f1a34630a23f4cbbb237e2e523f1cbc509e6302219cc5630b9a13a42a984ed06d60db41dd843106711f7607691c08fb3050449847d7a5fa376236ec46908d6130419d86dc82a70dc40a946dd9f7e1b7498345058b0a14cc28246cf82a20534204801d24fd147e28f87e28c970ff41f0451f8a3e012402286cf0fba192c3e9c40f2495192e36787dd0ffe147c02b805b08e21f6424685e1099240ac1c3864a8d9f1b3c26287fe8d9f1b3c3e9851f0092010c23883e106fa0fac1f484dd0b321b2c4ee87fe8d9f147c024804307c20e3c302c05500b60ff228fc4710fc61fe43f487dd0a3e1f4c26086050d9a13741f687f08c0b3df430c8fe30b62408a28fc4c10092010c1be87f10ae6418c1f183eb09ba1b3c36686d71efa18643028f4f0fae16c4873851ea0c713042cc87ff02fe418c7df47e98ff2130402b805b08e2135c1c387d9091a1ffc2f0864b09721fc42b986eb0b1e1c8438e86d70a3e15441e683b506624ca43f4451f8fe20124023804307c60fac2d185252042147c93687e88c971f8c02a80490086016c3e9864b07fa0f8a4eec9dd02fd192e2c5860f0c961fc2936c52702fd0d9e1b3837107bd1ba62bf86e8a3cf00d48f3487f8b0a0684936487da74a21f443f53a7808a0124237487d90fa13344278851157205249d4487fa74a21f426a84cd15d121f643e93a715ed21f655c814910fe21f49d4c14b1ede103c2f5907e9e7b171479e53a789962c629d2ca99099a2a0a773cf6f0c02174c20a8ee7004d4e8e26d8e308487090c042521580924852843c37d064e4c7a469c27911a535067528c8702be3502289c2d1210d0a861508512a743165c308539f8afe0b5c30350ad85aa3bc284dc2e921351c9605b903f2159127626784030e4a127415c871d25c7152430b436586ca0d2a7e3c5e109aa185a304cfc70c110e363008563071a4b8a973c60125ce12da9cec70b0c150e6e0698688872f0e6c2a183969dc31804770512b9f961c5c30546118c224e742d9912aa73b3d8c2d68610a7370b4c92f539985d644924e0c5e313814e5e32d87130c154e568af828aa727077c0d64ee38806133c771539185c209e4774538f80f6009a87fc57921fd4b2630092c8a71b181c7e382b68d5b0444356538b99ae05dc6b450cb828e432c2dd8496a7134ca437846f585a61bd49c3cfc71ff94e1616a88eea2cb0b0c8b2538383323c92358c2ed0d611c36270870d20f54e064ea82f3142d4dfe17b89aca6fb0be417889caa6f70bdc4fe505f9f46417a9bcc37b16394dde073814ca6eb0b444ad537385ae0b4c46450d7899a435a9b8c57922b94dbe0f386d4a6db0b4c7ab536b85de18529b4c0d1228d1ba60f286e8a0a7079c17882b4883b0ffc239841ca0030b540a090530b6e40021f7c3ef073603042d3536785ee4c529b1c2f11e654bd62f092f4a61f163c30a50858e1a22922dec3ff08e617fc13b81110bce16f2826c52726a1412e1a3904c952b178c7ab4a938b2e4c3a540c387096d29ee2b9915c94e70e0425b4a67877212fa4e3c2f92629234e16e82c68fd73dac7b1464b87da3c1a0bfca930fd6299c5408a95099a4d8c38a861b09c21fac5338a81152a13349b187150c36137c238870b1db6435c4e3864b1f4641ac53985eb07d616744698fc914f6103c26b8ab908c611a409d80ab021205fa7e4c4c721092a46040902c9513163c7e44a5987be25a61b3834a914b132c87847eb95022a445448a5907da1fac38a861b09c2133454a47eb95262a442b988d3114a29ec30582cf05ae1fac4b44a8995022a4c54888a514f612e4815904b09821c7439186190c3641ec26f8a8908e240c29b0c0e7267302040a650e58bd617da825c8a514f62a0456c8a7326ca2a52806c3cd0ad916d62be85b50b5a40347f14f719ece439430986c50b6a4ce2452c8d302862a042638a930da22a547b886c50e2a4d842d686eb15211fb63688f71215e185436285ad0a7e412a3f5c4090fd61fb483d88a515114d9626485e10dd53b8e2f08ee29fcb133c7f25361a6c23d3a9b1d15d26c315cc548535f86d6446a9aec1f51f754176262905c8387101c2418468831b070c0c6535b842e494a9acc11b022e17ac8a6533d814e4a440fe82ca9f6f07dc7db4f25a5063c9483d40fd81be03f2981c37b0a9d49be2e793028c13175c30441fb83f649ba08ac057022914861718520a60f177c9834ab78ae62ada91ac04924693b7e133933c8a97157c25745418802152c30385410a861bec3618edea6af1664231535583be0a4a38cc57f0e314d4e16a908d84ee0ba484653518b1a168a11dc61d04753fbe13b8feea37707a415848a58356422c2c289df06563ba4936829304fa490c21691bb03e6229425a534f862e0cd224ec67d1efa12729a6c63b02014d2e1f685750b4d4d262c785a2a68f15d44bb4f278c0213ac2cd8f269f7718047dd5341898a42d286dc2eb262924fe580893f0f210cb62178431065a4d0224ed0db09391cb62ff859703d2153a387c1e70e1d16e60d5872d2115124e2dc8493268b17fc0f385770a9d4d0e26684de88f7165c23d5341820a01c299fc31f08694cf60f682228e4b3f2c39286810d8a100c26786170a8e127299dc56b04994ce62628fe29dc301f47705337a1be267a999c1e7266d)))) (q (q (q (ReplayFast.packedGroup 6 0xf1c7888bcd0a7a300c5eb83cf03be01041a98b53235a02f479f4653826640940c446418752496a0cdc00716c2066c9098ba28c6f10a425d436580862d92115c4eb09da0d920cdc00716c2156c2b18ba3026603ee0c480c907c9038606481888017039401980451ede156c2b1807907c9001e5d18007167e033c4f98bd717d6049c07c855b0b9a15941828bfd1f8606248cc812f026e2f3c1258b77180e10cc11782971fb2037c4d789b10ce211cc90240078016001c5d1815f1795002e5f580f903a207345eb82111781001e1158c0517d6049c0038b7701be03ec31e800b0cae1bca005c0df007a30145f58127005613ac27686370c7a19047d6834d183e0d44601834b0872044c14d8875179d001e1158c0517d6049c01580450ffe2dcc31e8be70fba2d4c01d86230ca6001c5e0926501f62e2c06e800b0336024c59f820317c9024e27784ed00624e3a003c22b180a2f9c01587ff17d6049c3ee8b530076188c7ee8b730c7a011407c855b0aca13a427784ed006a08445eb80fb01ba001c0708027171601ec59f809303fe4e4c79c8c0f179e09342d0823111551f765b9863d008a2fac093926501f62e2c06e8bc70fb92f9e0628be593e62f5a5b9c22b180a195c5b986f3818a02fc3798bd716a62f3c0dcc1d9047e06e25b9c02b045630143ff8beb024e3eb401f8bcf01f2173c2758f19051d1ffe1a6835d06a21ffc603422b96e62e2c0708beb179a049c1154bd580ee03040494bcb86162fda5b9c0f90b9e0a3c5b98b530b9e03e41468ba317aa2f2c5bb4bd581ae2f460978188979705dc17f8bfc96e7173c07c828d006a2fac0938043079e02043ee8f6f18162ddc06e8b7301f618dc3208bcb02252f3627484eb0382075460783730a792f2e27484eb09de3c645e7829b16ee03b408b806b1fc52f2609381cd054d2f1e02f8116970b090481f46f3980a13a427780c5017e030c5eb8b53167e44143798bc103fe44425b9c43909d613b421e8441180e25a46014a49807e072431149f3861a2e8a3ffd19f180508462e7821105191bce03c917a814701e405141b3838e0a6c0d945298a523da2271c55b0aca21d483a437789d613bc3ff81bf0de6138c5248297170a1ffc27584ef037e138c3798a49052e0a645b6804516e627cc1bb8bca970b0c2c5c94b738de60bcc2714a8f8baa1b4a524c7ff09d6159427182e520d21bcc27781bf17920ba49d747ff89c60b942ad85650b9e13ac524824b049e3c6443a828b05c647441858bbb23821ffc4d34a4989c60b9413383090ab615942e7926f051649fc12546f3949a2a3c18484eb14922dcc4dc859509d22914527857904aa173c29385a50de61a4c9c3928296e72a3c2e7826724fe0c241454a8f949a2a3c2758a4909d229142938b731e322e0c1858bba96e72a3c5f284e305ca156c2b2824b17a208bc4dc4a8f949e14945b984e9148a15e42ad84e305ca159443a824b13720b3c1858ffd0e261b5c2758a490b2a21d429284e3149a16941178b9289c713ac2718a49149a13a45228527149e2a3c5b9cb731707173c1454b7389d24e0c52249ef93de2f1a5b8cb6902d62d325b2c03309de13b404080e7004d2c9e2b985791641138e2718a8f86020c2c5cf49ef85362dba43ac4eb09de1ec60ed81ba89c7138c5fa83051735138e59388750b9e0a2c3d8837786ee138c4f782d505a226a24f7c9ef128e0b5c4fc49ef8b9e415c94b896c89c7173c27188d920ae22ba271c37712660b4c44c437789d6173c1458f1903320a347f885c10ab617342b284e309d2154c27784ed06ee089c8dc82cb13de093403c80272166040c5b28a8f11b224cc49388fb0baa051c48a8ab925ce242426085bd123d2a3e547814115352d965c18b6505362e12547c2d5153213a454785271e4927be4fc89cd05aa22ba1bbc4e909d6095413389ef13f227dc9d4857920c60dda3d8c4eb1e32156c2b284e909de016402187b1035a099c1264b2997d22f3414d8b7286ef0ddc9414b2789d62ca443a89f30b9e2f545f38b71051a49bc8598b2696e313ac5f385cf0aca154c13382231e322f2c14d8b7121660a325eac4eb0b9e415c9d9817e90eb13ac277822d037e21d40d88bcd060a2e4a4d1d18900aa489a43ad1bb09d615942e7887502fe2ca49da93b1276e0c04165892d2372268a593cb7105362f2a4d1c4eb13460b5c5ea93ab164d4ede2b29068a76b15942e7830306120b129d8c4eb165246ec0bf856520d213ac2748b1f0b9e0c04792938783320a2a8ddd1bb055213ac277822d037e06c49d851bb84ee13ac2748b1f16524ed49c391baa76b13ac9d9c2d512594ec617e8bcca75f05fc0d889cca75b4a5c44c53ab84ae1ffa9d4c4e909d627cc4fb852713dd4e969d28ba6a31f13a4276918ea74b2e4c2868bbaa46715e42ea923320f54bf627584ed09ae0d2a3e6c7cd10ea06c43d85195a32a2d727a7cf4f17b94b5694b89a911320b544b65297a52e2a6c16b88d8a52f0b4c1688932801b003478d527f89d213bc3fc524ba0f20cd28e0cb35172a080c5c851bf846206127fccff916b92ef60e681d11779468e18f8432874b0e9419a519f89d613b422a834a86db10ac1b65151a33e2e42873d2971645418e2c8858d13e53f8e17181ac9e9f2d7c20d8bd69bb3076c0dc4bc589d213ac4eec06922a11ffe27484eb25a9) (ReplayFast.packedGroup 6 0x128c09b8115203a0f7a0cdc0df017246ca0a9cb5516a202fc5ed40df809613a427780df175602fc0628b4d172a44140518b8281bf054c02580df16fe012c0268b7082a7012c0a981131755054e02584e909de02fc0628b4d172a01341b291050521044e9278bb282032dc45bf40df803646bc5d9404d806213bc276819a8097012c060804d01be466c115810117b22dbc0608bdd087e2e5405c91b30182001c18f85cd08663d3c476808f07b5040606f82a3009a02b206fc0df00950136025804d01bf030c5d580c1061a2f6a026c0070226012c06080bb16a20f2c5ec831316de037c09b8371009a17042e683cf08de2f84246844108320cf41ed8697011e18e45ef810108522d7a089c30d01bf012c06080bb169a2e541e783cb054606e49d28bbb174e010c5b48007063e17042e684e909d62edc237844115de20bc8a881dd042204d40a9404b80962d0459a80df0c5a2cb206fcb3507961272025cb31074a2cbc06f863d1156012c0bc8b2c809711040038313166a012c0269169067a05ec34d8b3d0c86091c0898b3705362cea455c16f166518f61d2863d1686031459c868f8b9e0844147463d968e18f41e78b2c8c7b2cd4316c0bf017a2d0c59c862d0546170409b85f68c5b2cd405c8188893b2d0c062830d16710e961d28b43018a2ce41868b34874b484c59a43558bc609dc24e42a386e62cfa10bc1d303aa2f4a0c6c0cb170903960e981d117e5037602280e480eb13a40c64007800e037403a821716f6038210bc21706aa001a03ac21700ea001c1aa8b56842f03747e184e9000e0dbc0c6c4eb0a79037600383a506de2cfc5bb800700ea2d3431684e9074a0dbc275853d172e2e540e88bab018a2d74093802b09da13a48fc841906de0cd402180370ac6154c27781db03be2e4c5c8803f031a2ebc7a183bb00f2009c06e80ff0c7a18fc7d682a31e6a0a6c8cf8b68831b00fc5ca80c516ba00ac238835d1156085c0c6462d89da13a41d2862d23f1195e5d7812b172d18b62168bb2852317342e780f726b60a421d2c35517650db623885f686ab17047a185f6842f13a427781ff27264702056c5c10bed01d610b800700ea02b45d3835509d213b41b1833522fe13ac7aa80ab0ab6158c1f2846116d20db41d78bb286db0e3c20c85630aa62cd41dd921f085a18c49a68b5c86ab13a45d3836322fe17348c783c7176e05e45b4919f216610c2056c00706aa001c055855b0ac60db405683e286db02ac2ad856307c600dc2e0855b0ac617342e785c709d213ac276804906c63d548bf83e5066a113c23090790862195c80c40ad8ac613a42768363066a45fc2a9842d22de02b203ac217000e27cc1b6807481fb048407e436d867602ac5a98355a31e035c056cb7b031101d627484eb09da2eac1b583a5066a2cd41c7802900ea02ec04a86310c5a18d4056822d06aa37645c982311fbe2e521aac03b17760d543478baf06da2d745cb812703aa1892347c03b0d1e2e5a4f9c33b0156156c2b183eb07c5195e5b2901e86730b4c3034217800e0ce432b8b7f13e62ecc1d28bab017e00ec27484ed1e8646ac1d78baf11562d7419a8f3b02522eec015815b00d22e6c05481ff043a085c5ca8f2d16fb1fa47b449f38156156c2b18b7d1765195e19c80ab000e156c2b1865713e62df68c783e3231e00dc2ad85630b9a173c27484eb00923d548bf901307ca10b423080f696f700dc2e684e909da01b4035805700ca04dc918832d066927ce055855b0ac613a42768b7b07c60dac06b833516fa04dc4f94b7d8156158c2ad8b7b1fd60f8a5bdc563006e1704274855309d613b402483631eaa404c19a83bb07f60f1c0c481370229195e05580070ab6158c27484ed019e0e9432b836307ca0cd422783af031227ce01b85cd00da01ac02b832d2461195e2b18007074a156c7b043a589d213b41b583a4867302ac003855b0ac6195c4f98b8b067201ec90583e48673001c2b185cd09d2154c2768b7b067248c419a843116e60eea5bdc0ab000e156c2b1918f07c92de65be8b7b087610f45bc4b7b982211045bd4b8b93e602ac003855b0ac62ddc1f24093808a03b40494b77a31e2eca4f9c657000e17344f9836b231e48c42188bb316e7035c5b0c137031127ce00389f316c20d8c97e815116cb15942e7830506160b125b0c0ab16a7156c2b183e2967f13a42758fde93e7001c4f98f43176527ce32b8b5d0156001c2ad85630b9a13a427584ed07c60d8c7aa917f066a1184218907916d2407c59a815f17360af40bb8b9e9157173427484ed06de492c8fc4657800e039c32b842d11562ecc0738657085a158c274855309da3e7419a83bb252a268c0a689af860a41ca455c0e70cae10b49098bb28ce3156c1f24657a46201b4083419b808642f2003c00716c22e8c099819b0cae156c2b186708fff0b8c78d47dd885212fa379c3a9097d19c60c48f9d01ae032497e83e281cb03947b74659a1563c6a32bc6570b8217dc0038b610c6e30220d9c123053606cc15286590ce9195e8c38bc5226a17d46038beb0256195c602835d17ca30140cd81d1018a19c45a986f31e7e01041ec8c028de7001c5b080330ac6154c0148b3f00f247a47b783b5020612ea338cc05018a07442ad8563015600ec79f91ad23ce0f8a32bc12b230e44d40cd800716c200cc27484eb06e6)) (q (ReplayFast.packedGroup 6 0x1dea220c4410a121d2c169875d0b22095c3db829100be017403080630e8a21a23aec74b05a614243e1912b1fdd142600782910f5d11063a58035006e15bc28484408ea7326469582351a5d1d2e14888808e7b15ac1dc4733801e07a40f3875c85231ccc1488033006a18b43fa81e90ea61cf43994745806a00dc97485070ade4a2239ec597052218b43e489d70fe91cce148800f0f550a4631687450e7a1d2c148800f0e661e3c86d878a8e6718b4399474b8bae175407e88168e7b18b43a28291001e1ccc3c987950f1e411c3858edb0e951cce3a282910e661f543d985d7138d1cce148857305de1da416a87450e7a0a442c785d720a21cca3b4c2ef0efd1d2e9cc878a8e8b003c3a2874b0e163b6c3b487931f1a1ed23b4c74b0e163b6c00787690f4e1e723b4c79909721da43a5870b1db60a4400787850f36131437547698e961c2c76d829126ca3e343dc8033006e471a3a5c745052215cc2c7803520f6182c167876f0e421b5c3b48efd0e963fdc44e87e68ed3003c01a80370f262014283908b0a4a4c2c3b4476f806e00cc3a282911ea2471c2d686eb0982209c81587bb26ca20023a2c7450522163c3b99365001e00cc01b91c70edd1dce1f68573001e00d401b87210e3a1b5c30c85a30b4e2cc4305852504aa0b3c28392c50f42095c3ba4745852215cc0198037238e1d143dd871d0c3241ec305884705ae422c3b947bb9052178414884d50dd51e9e7c687ba8f3300dc01984350ba23fc23b7c7991f1a1ee2148c00f0f4e165c148881d0ede00cc01b91c70f8620cc7c693790e46210c30d84090866213c23891628f0b003c01980370bc2471c3cc477f83d24e823b7c76f006600d43bf82e305251dbe148800f006a20743d3880b1dfa21842ea8fc10c5a1fba3b6c2d30c210a463e1800f0f4e3e3438e8619208e41ec148476b806600d43a9c2cf052518b6019803505ba3c02115c6eb0403198c7a8400f845618b47ad800f0f761ecc38d8732801f08ac00785d70c5a4d9c3e1803500660a4c17182cf1eb6003c11585d70c5a178c1008f570ec90806007822b0bae18b41008b328523218407e880a84573d6c3fa822b0f91097639086d7269108ae43c822b006600d4149422b859e18b42c7822b263a1e12100c5e326d903f601a80370b061422009c58f0b49003e3a9876b001e00dc01991c70c5a00d43df87c90f72141c77e85250f6a1f0c539858f10b21c8436b85a307da1eea007c05f001e00dc019876b238e04643a9862d00ba004c01a806100c6097443285070a12149429988790aa215642b785851e2e0d2c2c7878501fa1fd417d824b04aa080207ec58f27324c7439082d10dae03f42d2425d8ed61d4c12e87e105221dd4115c2e304550a46316858f006e00cc8e380351dfa14242c2876d0ed24de43b78409107e0a443b9872307da186c7f447e1806a00dc43085090b0a1dfa12ec76b04ba1f8438e80370066471c41f47e18c5a19f49cd8b3284bb15fc02f800f006e00cc3b591c702321d4c3168013006a018c2c787e105ae0b4c41d85070a6614941a580fd0403169459786ee81fb00cc0188035006e097412f8201040a319c6208c3718d20d3c01e80fc8fc318b42c7857f00be017401a803700c2018c98e883b0a0e3bf429985090a4a3c5c2a885590f6e168c2d2825504960bec3e883ed0fc11ede37886190c151dae3a9862d006a00dc3db881710422074284858f0b0a1dac3168f5b0faa4dcc98e4753902a2bbc3a9907b0f911d4e3a9907b10a91d4e31680370066471c59b8b2d0e3a1c8c30d907b006600dc3a98845081210cc41bc47109bd1d4e01b8033238e20dc7be8403092e050c3a94b2d8c5a00dc01991c7165a2cde264907b106d2cce7ad87ee966317548114aef902a41ec41048158c5a1c2c76d8aef0f6e4374266881495df2bbc01b8033238e1c2c597cedb107f18b459684d5099a20a2413c83f105213144134b2da1ba18b241fc4c9099e20fa577c0370066471c3858edb0c5a1ee43e18859a6ca1eea41dcf5b0fcd1f2e1278f4504911d66219840909791a5e1be83bc8c5b00dc3168033238e1d6426c805f00ba062434b47598c5a003c02f80370066471c08c883b00ba00c420484350eb2062434b84a3203604443e546978c5a00dc01991c710762164007805f02321a5c3e54a738ade15e42b992e910c127ce68f8c5f02b236da455cfc50a9a432a417c17302d635b2412ccdb02de32823c4c5d108651a6e6d790f71ac11a5e2658f2e8c87460c24b463d9a424b646dc462d904a00cc01a87cb1eb60a4c3fe82e311021e242eb8718893b37c472e44418af215fc3ba429185221db21d2c5d726090a463c484c90ee508ae13392c483730d8c9a7419b846209820a9c4210ba504562f188b081bf12fc53984ba8097012c08a80df24b60ea48e881530335037e06f80b916c204542e081b9054617da0dcc0df0372001c18f85cd085e08ac08a804b0172066c2a985650446173c14691e902660fe4191422b8616037a0dcc0df01722d840258115075212fc2e680df000e0c7c909843283372f7c05e8b56822b012c08a8007063e158c2a983b523d2306c05f8b56822b066c06f80b9000e0c7c2e6811516c210ca08ac11502a70c3406f41158336037c02580b90b82156c2b185cd0b9e171c2758153009a03dc25d81891f3a) (ReplayFast.packedGroup 6 0xb4017802b1a5230dc1d78d26840f1cc416b875e82d317c43c9416785ba037410382e3059e00a4016802b02ce1d443f9878303ce21dc2bb82090cba19240b4416787321ca43b1878702ce164c4eb875e855f15cc885936482cf00a401585450c161c2c38a8edb0c921e1c7c382af02cd0e660178007005a0e640f1854903ce07943ef878d0ff6177c77692330fb61f942c18fba873315fc014802d1021081e16782e3005200b4351839910a61fcc43b878303ce15d410386a104110e66014802d005e15f430587130d3e196c1cc854d04121dc4103877c8d4700a4016880f0ece1f3c4ba88128d3b323c637850d1925081e014802f040d197e03d814c89f30a041c2437b89aa0444832837a893703441394397a676477a1bdc4d51e25081e1f6839681bb21bc436837b040e03721bdc37b100e15cc014802f0c161c4c34f839707da2122103c37b100e081c420802d005e0b3c3a6817f03e248cc13c885d1f3e161449e437b86f605fc3a6802f000e0dec0bf86c1108218042b9849b0ef2450c3d2876910e5126e014802d05a6204a1bdc37b1eb61e921bdc37b0e4221cc7c687c086f70df401780070dae126c2ea885d0b060dec38287a48937196c36c837d0ae600bc003802d09f221742c187050f4a126c9c88778893700a4016932e86f716442b985d7103240849c8852526161de206ec0dd0ef1081e360817f0ae600a4016802f06f60e6434e86a30d3e3e8c32f87130c16408c16785b1093604ec13c92a905961de40f181f7040e095c3d246c190da15cc3a6912b0d811d3616a874c9027079c408d39704111b06360887281bb0b5c3a6400f801e0372406c00f1dcd0e36007838c9017003c90a4809801e4122367c00f0d9d20160079164865b003c1964329801e0ca2401c00f1dfd200600793308ffb003c96647f5801e3b623f7c00f1ef51f9e00792808fc3003c7ed47d7801e490a3eac00f247d1f4e00792348fa3003c76a47cd801e22a23e4c00f20e11afe00786be8f87003c49d47bf801e44a23dec00f218d1eee00790148f73003c51947b7801e404a137c00f04dd1ed60078f488f67003c76b4385801e0e123d7c00f1eed11b6007846c8f57003c7b747a7801e3b4a3d1c00f1e3d009e007802680e3003c03847a18c0618040a8479f844e07cc0f8814c8f3b173499f80068f3717342e185c926311e6600783711f9916f626585bc8a8317e42a0479585e643223c9c13522c106ce0e381b28f1709e43eb46e98bf21ba23c2c5d11e791dee2628f708063175401846b18bae1ac2004c569001102d62e480b48e0b180c7db407586e601d219cc57f06711c0e264906a87130d3c8fd405384f2014a019c389006510462089086872715341c9462b8ae24a2a04ad2491e5500c62fc862a801315648224005805e4762000c395000a18c404a8001001200c2355c00f25e23ef220ec04300920f84260877f0f161e1426c838707c6477c2cc870510a21ea441a8b1105f21c0c38f871d0d5619b430c887b05f210742d990c90f8910763bd9023101a0ed47d2831f083a207a382c78b0f0a012402183e109b20e1c1f1859923be1e4c3ca882b0f3e212c382871d0c323d4442b47958f261e2c3c2804900860f8426c83870efe13043ca8fbf0e421c7439186d90c32186c7a88799076a0c7c3d1883910ce22947d288228f33010c024878b07c21e4c3ca84c11f7e1c7430c8f510e46186c7da88108f2b1e2c3c987850092010c1f084d9070e0f8c2cc883126ca1c7430c8f5110e11e4e3c587850092010c1f084d9070e0f8c2cc84c10b5a1e4c42586eb0e3a1c8c30c861b10e229ec2ea8fb51036217c3b988088f2716cc3c587850092010c1f084d9070e477c3c9882b0f3e1c1417c871f0cda43243de47938b5a1e2c3c2804900860f8426086eb0e46186c3c987951f6a200a3cac5ad0092010c1f084c10f161bac38e86190f0a136441c8a7b0baa204c3b9882c8f2716b4024804307c213043c586eb0e46186c260805700aa062402480451c9235ac21f84de8edf101c3b7478595b21e123c7c407090610c23c5c78b0b3a166402b8055008e06243e68dfa8f17010c02483e3070e1e1602b8055008601140c49005200d1dfe2a8855707c51dee43d907b10c51dd60bb8d668337071481c819a8ee70e047d2476f809201143b5c4830ecb17ac235476185e243ca3aec049008a1f4a3a5cf9b1cb51d1653d866326c9145609a84290a2a1cde2f5848c8a2b04d428a473387ba0f542b6425187ba0942316c20502ba2f520a9c13502a64582306c5710ae6290a284c313069e0c92220c02901761882148d25b014a086c03e422980f6128c0a74157880e17ac7f340fd86e244e205ac13508424582031c00f25e24b22030c0811de9017e13390cf0492063c926405d803e055a029c2e1051500de09281231d3d00d600785c50ba24e9c98f8026806707e405a808a806300bc1ca835700a500462a885610451003e018874b002217542bc8291001e00cc01a8ff1052609d416782e30e661ebc801860c806318b414887fc802318b4007805d0062004401a803700c2017c3c787e701fa141c84581b70f661f443b282730fde095c299873702fe02440d88c6a80bf0a4402f805d006e01840318441211621a2220c4410eea1d8413b8035006e141c292862d0e9617e4007876b0a66))) (q (q (ReplayFast.packedGroup 6 0x3cfa28fc2e91db9130e1178233192d0d9e611844d06e210ca155c5850a0503860708bb9098e03845dc82ab099a2dac3008603122a29fc58382d5173a0c045cc8ba1053228d2155c0e117721804155843910410aae0708bb9175a2ed44b086010976109c5d284bd071e10641ed8ba908aa208207dc4c909862452070c51f06ce18042e4830d060a0c2c07d8bfb184e12f407081330f4241e4155451f86ce25d407d830d091217d4615813717c61684182830b1802147c7e189848a3f15a42ae86030a3e404417687a8930b2fec6008be30ad215742aa91cd00e22d2411380c9040a2d6c127823312890d9e4c289750ace15744c584db131e04dc1b3498f8c0212ec610498b8c0212ec613436786ce1232155cb4917c62fc45c78b631802081409382aa930b03844bec5c90b7e04bc09b846892eb307407dc6010b9216fc2b3855d102e25d4234813701f525d609780e181c225ce2b3855d07c925b630084d892cf154c2b183b892c32ee426d8bb092ab317c0ae8db69287318c6dd815d1c5124f614385d2927700fc01d8cc6839324ec0e481d3038a39e20e4c93b1cd20724743493b838e07540e88e6e8d0f07240ea8df48c7f37f40e38e1c85b34a8c78d858300f9076611f81d9036d0aae0ad91cb055618fc34382d886f717841bd493785f24dfa3b1c4010ec513e617d90570e0a45dc27c4935999a36b40b58d5e9153056c0ae8c348cf719ec68c482f8d3605c40b68ca0904b22a44178824915332d46a381791b7500061ab8000914b131447e46e783d21b9a43dc27911ae09e4467827911b222c443785c524c21c8438e86d70c32235453d88c910f6231c4a083ed0a4a17dc238848310521324465487b84f221ec46885d111622364930871d0c32235453d88c920423bf41988287112317d42194881864e009a43dc27911622364995926090f304446b948778e223d42439c7af07710dae1b583fc8ee712e43b9486f90de0bc4438c2e9118921be13c88b105ee23621aac14706a921b60f684e90b0a15b23b6c1e70ed921a67858edb04ee0bac4e0486783ce0b4c4eb4865a1423e32431c0e721f121861b5913890bf04a40958d1690bb15742b383e290b3108c25d485789fe49048e9485586be0fda429d22901ce41cc32f4851a2be076c3c3484f8b364a7a408c06b264513762c784c909b91dde3bb8810909706540dd42e785ce2312424c9530222260a26ec3ed09b9133e47f84cf1215211e2f185df0bc228a2422c5e31109210e6ed8ddf072a3132420c2e705de285a408c81112d920fe0ac8d1a89030d74240483b819601c241cc839119e050c53c48398282051c4854821902e208457684d115f920d66488de902b23512419c525128120c6779930e905b011c0ed807090533c1c987482783ce4c9a411c15f1a4520862698ae0903f316470f815f1a351c3e13b870e89ef176427b481d85ea06723c5c2f10f15206e4a682eb12c1070e2f581c290330ba450b478b8f1628f240bc4cd0996131c572478b85d22a1a3bbc7770f152056017802d0052319a409c813150e28f417389ea9027204c4e182f51405204e17782eb13611b2617682f9141513ce4e682f7135501be037806b09190f16279835b0d91091612283c50ad9204617c89368f17257417389468eef0bbc1758934828b05144c743a58bc2135430941458eee259c1d2897d0f16262c204899b028a204c408871f0e3a19b430c8279102a3ebc16589730aca07dc811907f128616cc2f585e912aa26143ca8996902b1e2c4c5899d027620544aa922f09ae261240ac81310221c8c3c5898b0c3613841d2897d205625cc1f68998902713344ce414593360e944be878b131610243bb8967028a0b3c15e8faf12e615f4305870b1db620442608a8090230514172899d0dc625523f6c3ed15691e2e448899d028a0b9435186c524ea266a1d2c99b133a05141728999074a198c3784777933a263c4cd871b11211bc6266930e8b77129c0a742b585e213340a387ec828b266c4c78891133a25542dd898b028a259c15a813b11a516ee4aa899d0b7626644be86f107da25cc25c8faf15b204ec91789848de316ec4be90a7133222444ce8777102226142f584830bee14949a486f10c32182c44e82cf0f16259a408c4c9156a4d922ddc5d7133a25549b389988b6f09ec0d642b5933a178c85782f51eb6250a0a2c4d3028a0b5415a82eb12a90ad678a85b721260ad436285bb232d0e361c5838c901f174c217831f000d201e84a93988ff701ac8b0828c8fcb165497b47df81ce053a373c5910dcd1f6e7bf81b68f9f01b484747c183be0a3a3d2c57507da4d42100c20126c91e3682f870a866f164c2c789f086330dbc18c83368f0f0a2c13d81b68f0701f490d4779805203047d640e3807a038c1a9902e8ee304941a9843f08fd1d9e46882d3124918ce8f783950c651d8e35184c520b11d7e16e878a8e9b131435186130c2a1b148744731826a10ac8f845f3a04217cc818472982223e42360c1f705f6093a351c4c50e46184c2628723261e438a321c277028a0ae22dbc7230d020acc2dd8643056a16dc97146a182563d022c0c57d05ae4e5c2c044dd89ba4bac2d1465d9eaa0f8a2fec257254115162fe930286ff0dfc18e40238046009418e846d020d0e6658080a7075e4302053c0a70152006c87042098052) (ReplayFast.packedGroup 6 0x29cc5dd8b9f195214ac9574ca985d20bd427946879bbe320c0ac8d3c88971a1c22545678aaa159c1dc4ca599a635940b58db2969f2ee45c08173169d328e98b84ba857f17d42098483097e12ec1c085eb081e180465184851572135c5c3819305060afc960814d22a6020485c83e497432ee45c081751741328e2098483097e32748fe84bb0c020e9c2f5840f170e4b2c0c992c907921e1264ec4130906324e55c84ba974703b487c490b9746247c269890a9747131c266891488270c2c20985f517490006061800086ab0bac1aa470f85d21c3a2fec5770bf928fe227867093e30b8c4f8485783be215a05ac5c30169069e29d81a6846f164411b419b807e066a2bac2f120010fbe2ba83ee8727151c1c948ab898e22aa3fec6010ff91f4e30187d28827104c1858bb288ab36546f1816f1d7d112e6738ca502da32e2209c4870616104c5da8a3e8827112c1e58ad9079e0c2c2f5846f08261bdc615444b890e112c5d1845519264d625d1c30b256128fe90381168897114c225830b060217ac51f8b870d3528fe56c830b08a60c045d1452b9e8214bc2958a3e85670bc41594c9985f20bc427942bf8ba6064c15f4c97970e0542418c3cf02010ace41882b297bf01045ef4c938aba159c1f446718ac619c25c3c603170d323e62c82031bdd323614c82971af1322e1188c6c98e70d447a04c6f86fa4882635c4d9070e47aa634cecf19220e547644aef95de37ac0e68dfe98cf3d947b5801294b313b427585630ab62962452ce5f1c1a168472846359b5236f42d08db4899f18d470a426984d2099403840fb899e247c07d8908899f133c07d88a497b334845ec8e26988317843078f8b088d26fe8af89bf037d30de32f8b6297cf0b0417e4b55a4a62d8a4ddc25717cd204e40983ed16aa275417589ba834f069c89d4c3580563ffa2d3c58f108e45b42d34c338ae215dc0a24be797ce05124f2cc9d18660564660499193ca095c4c842c99dde41bc164465d86fa44bc32e83b6985736e46b5816f1cb5309e6248c3f02de318a5bbc0cd207d1b3e5bb86ce984312f425f8c1d881212da4bac07b02a248e40a64245848a021205dc9750175306e95692b496af36d45ab8d1c9343051429389a0932305142938990966f41fc0a846ab8d562cda608c58701291dd675b877519fd27964f2852713c5303e03d865f24f2053a605c27f004d0afe03d82bf029930261be91de8a83175c2a04c0782b2056c63f4c058b0e089a5fdcbfb1a9e32f40bb8dde97f730145fd8caa980b05c40b58d90980733746de816b1add0f568d4826f2545090e1ea82428367382c6b58cd91bf6386411881b2980336a4664816b1ab52ff66b38cd502d636d25fdc16d19e92fde29b8070950310245404bf59ad605dc66c4bf39c62359c0b68db497e3380c0b68da897d70df47d24be99c02314c0af8d1497cf149c449473d8ab21cf25f2c24f23021cf21c1c38301152f8e13c933c915322a45724be19e32212c1474507885613a45bd850697bf00f46ce4bdd8aa6158c1da45b78b6e0a325b7cb6f1c5522063d78881169116de2db829297b7128c25e4bd982b636e25ebc7d705192f5614682930b9e2d425e7c23119fd2f3609a914e930b00f44c24bcb84f60a3a5e3c041007a3592576c02f00522bb25e0c4a509752ede68e88a982be317233dc67b11524bb46854bb19ff22cd25d6c28502a52ea67138c6102ba36e25d2ce5d1c161684727483b83ba20ea5d1c1510d352e766b58e3502da36e2227c44f16a52e661be927a972334c40ad8dc6971708845c18b7a970b31740ae8db48437083410d856c9707154c2b2822696f70a1c0a94b77802a05325b8d22101492dbe70085a11c452dae2ab909696cb15449844b639a424acc6304b5f9c5634940af8c6496b7349463281591b792d5e0ac8c5c8777161c1dd4b1f89ca139c58f4b55935a0fb44d8429d9b063a4414e8e7096a3087c90e4b49804e11b418e4b478ae615dc9a34b438342009a4c2c041130904860908d030246345a5a0c1c1037a0722576caed18e52cf601f803d1ab1275e4eb80c50182317259dc02b005a00a461b4b399c0638340bd8d5a966f0b042e94b3396663a4c6c8829b1cf92cce5998d87052e35da599c299053a39d2597c299053a39da596c299053a37d24cec99d19a92c1e0e881c51be929e60b68dac94e700f4539482f807a29e234dc69b105e32d40bb8d4695cb2b9468e4999852e35624c7c98f13312bf665585a119652bbe0e581d11bd9263e062898e95db32342d08c8a95cb34542d08d248c6b37fc2d08e1c8883110431a913695c306e418b915894f3010401f8d7494e700fc01d8ca2946b0fc47d64a33807632ba3d4c03d024a0752343c6871b8a05dc6a4468782e205ac6be41d583aa1ea2090c1270242357231fc6870c7d20ee021883a9453071c6f94a0b85d226e24f8c1a50525275e62980c31c0d271e1c28f0c8177332405d8c529383270405fc0c3017e30b24e0cc5d017633524cecd6702f239424cdc043018e01c24ccd121223e33a22d5ccc91ab605e470644438806179c22145a98b5614fc2d447eb8b1e4d2442387ea8d2f1a5c1fe40db85363d02059c0b301b5265e862826092c32584684498f817a33524c5c01d0359261601d8ca892eb02f40608c2c86370c6c21a49619a2205b469e47a986c2)) (q (ReplayFast.packedGroup 6 0xc3c0d382710366098c3448381095e1744774426392720aac257838110c106ce1388601095a0f340d993350d1244ea0d3c161061e18040d383810b0e098c257902b12720c641b98fdf077a08344f0426382c20c3c0d383810c0206ce2c38f95079a0fe4798930d04de039c09c41a7861e09c43e788610d12415496981a1a29e0a320b0c601034e0f1418184ad02c216140d982fd02960524939826303420ca2131c601078a12b40d9830309562f9c3558ba510fe18041e284ad0366161427884ab060607fc3ed8be705fa1aac0f88e5d03921ccc4c78e0b04c6199c34c853106be0d8476541b38b3a21b20b0c1a7078a12ac256830303fe18040b0858707764a548a5898f072a039c608865f249a0f5c160818f0d5639740e481b30b1641b4440914f023e382c2d089971d35162e70585a1179e3a0a0d9c1c91cba039c4c78587252a0e3c0ff906d1102453c08f8e0b04c6199c33586730d520a9c42a8e9a8317062c0d9444da45e2caa1cac60122862f9c1464161834e0f14255830303fe1804226917d02c241548a7806b00ca047c8a389d704420a1c0cf86ab0ba639742f481bb039206e45768e0b0b42367c74d87a91d9506e64eb8e0b04c6199c33586730d520a9c74d8e9918f20e5442a4161834e0c0c1e284ab089a45f407384c105ca07fc300831f037205844eb82210f3e06641438d490d5649a417d8e5d137e2e944178b4114ee0d7c7058037131105860dc81a706060f14255844d01ce03e4256813b0c0202348f4865f07c61dfc16092730b1616643558199174a0c7c1e284c113fa285438e86190c8e0584491892f10032cc4473444da0fa11323d1cba50d5717bc2e9444d9f2a069c1e292c1089a154425683030c0204e435582fd01662f5c14689f101024b4c3d183e28d5715445ea444d860641f4226822703da0bf2226d2c100f62f5a0d3c6ab0b0a0c0c0d3880112ea039c3cf844d211525d61c085850c0225d493e84af082e1e7c226807b168642224bac3cd07f20fec04a807101da04e2400c5850c022ad41c38b6510da1ee417e46ab8d560c0c2c38381100212ac20b89390f3e0dcc0698975181e49cc2cc88a2900318043558587070212bc1e6880122860bf257cc40908611aae3e786ab229e0c0c57c8b1f8ba20a3257ccab50f9e453c5b1838707d612bc260907d15f12bce57989328e5323e4483872911852be6172822103320bf40f68227051a15bc969852515be09742de8af39e4a249a12ec25d261d2b7e4978f2512452ad606991468d570e1c3e783eb05ca180420490290862415426083c721d60c7c430844d231a08849158199050e0bec35592690bde29dc55a8ad79cba439c3868d6f15e52ad655a8dda94ef1f144fe8ab50dc52856423860e93572cac4d382d31531260685d87c4908305144ae84e5130116f656f8b2315f22a6c52784e50bb216f240dcaf50e522b6a174c267168e095442385a70dd60fb438e861905d2457440d42e994ba0ba450a477590820fb43ba46c9a6fa1ddc65482d30d9226aa538c5a707da24da536cc8b17752996705820518c127f659592331641262606e8f688fd74e2c6f882e913111a7617289fd05fa37d461987eb163e1a744c0898921e61bd456b498994ee11cc5364981828a3c844c089890baa16f23f5c58f0fd61c24538847314c91fae2c787eb0e1249b24fec7c51be22884619930f0cc627f26facb110a563efc2c9871d0e12186454b8a8b26e229a2505ca0b09e537c65118473145d1a7656f847315f10376014869d01b9075609581d493fb45744a68f3313f928865168473144137b60918d689bd7211c3094ddb866e185250bcaaf0222285a6e3c2f3118936ce9b988889b3b0a2c44f85d1071a12d240dc81b05a64dea6c8c2f30d91361e17882f71411360e391861b0e3a18648ae8efb21a935e62ac824c9aef0cac82a4d7583724d7a6b7cd6b1c9210fc72a4d4f93ba1a226a4c1b9245605348c680810efd35161c384b49a7b1ecc0a4814b110241548bb83a3100134c6754843f1b1d00de01b8d6a9a5b4b4c14543c59caa396c26d8e4e839f073c1e24d2b83de009a694c40918d612c2693c0e72619348e0cf828a9a4317547f94d1999b605dc6b64d119bca350c0ac8c889a13159c85c92be996f027c4404cab9a46318c0ac8dba99170bc46554c2f996e322c1178233185d322e6458c30996f130c0ac89d593aa08bc1198cb693ab32ec1188dc28987130c6968231193521064ea884114bd340e6d292d11bd133fe0b881771aa533a60f3938c99ab382c0608c6099a7010c02483e0991f323c7014cbda4c22862659c71b11ed287e00e931a913b0b746598a1f0906018c167847105c632f447b897f113a29a265ec5d7197a2a543e24cb3943e120c03182cf15ba434c3858f0b05ba24c41678a9902820b8c4d381e71965287e16e80630bea2c5c50f8b2b152e0b3c17189a5263a292a50fcb2b0b264cda44ec57f113a1c2c4348a1e997b29a454190d30e2a186c9a14cb38daa2932655c2f9139132761788a9697772a6417689f68a572cac54c8add21e6269a209c5731ef1018e1848062857f05cc6674063857e018c2fa830b0fd1018e180830b08260afc64e91e31c8a04842e085cf009617d4003802f0ab617342b284e909d613bc24184bb23fa0ddc9d3846f00c60f2c12781bf1682) (ReplayFast.packedGroup 6 0x137212ec1a1012a09720dcc8d5125e0b4c44a41a1812a03c41c391eb096a170c2e8860105161fec20a84b3051a458403680650f9e0f1c1e681a10bee107c1de8f370b063ce429141a187563c6a078c09501e22f645d481b91b3a0a1c6a28417034224e20dcc09501e22f640dc825d98d60f120dcc601070e47ac25a84b30b8645843e78587079a1ed2078c0f1078a130404a86011a5235142e884a9082e24e429281b9077636741468ee90332041c56f9185156e166499a830f05ca2bcc2c7861504ba1c841f686d911b613dc47141b99272105c2e881a18c0236741468d231dd2083c10f81070f7e4612078c095070e12d425983cd079e1ed42c387cf01e2401a0b0c2f705e222c204ac16103720c3c71a826b012a052c0a49177004e35dc7ad881104da453c5aa409584d605840dc80951c6a0c3c1e284ab095a130471386012582098c2ce82ab03422d541ca914f23be01b41a591db13790686131859d03424eb443785d3051a17a407382e90b064c32135c095037238d418783c5095a0584135814b029245dc0138f5b24a220441368b55229e3f4c772856107c509b60ce82f91b8d06864d581a1193a0b5c16a896a84d7058404a83c51c4e06e41878e35095612b4300826304da09ac2ce8271065e2d541ca80e723be45fc22f432f90de0a3414580e7206a06b2138c6010862039c986832d0b11098e36492970eed06e604a83c50956058430083031f2a098c0a5814905821aac0dc8ba51cba382c0e98e270fea00dc9488e551c9e275c532835d0f021df47b441b9812a0c0c7058601078a12ac13182c10d56397416182fb02c23e5409d827106d62e9472e8e0b03a6389c09d907d20fe00dc8a785e900ca0cbc9138a6503710dae09d8161012a0f142558f9504c60bec16086010d5639741818e0b04e20b0c82a87010bd22e94197cf551cba382c0e983c51c4e1f1458889bf006e2f7c1978733131e0dac16b844d15e90dae0e981450efa14a2197c58907620e3c4eb8e4f01ba21aa138c19d20fe17a44dd87c5126248bc482426382c202541e2830305ca12ac25684c11c4e04ec30082fd2582167413182ab04e20dac1ca91df065e453c0368ba50a660d2a197d2c107f109c69d6827111aa225447b90f3125d0aae96086010862415419780e7029a4c34040877f09f6476c2fb4263878a16742608e270276098c155836b072a477c8bf845f01e61e8a22fc65f261a0edc2c443f9986e006c5eb4395a29602049bb8b6286d714ac3e286e30bc61c7c357881b215a0b5c4b542aba75a0aac138c27106531784176c5e3116d0aae46a8923112a1bd449742638b3a10c4073865f029a4c3404380810b121dfc126865d0a32117c2fb41a1918223541758930812b025418780d9070e058430081a1095e174420b8939248e1a242ce9037029a4c3414581b3803a160c9c941a1812a0c3c06c816104c606cc0d0905709f24b4c2c1868883430f1c82d83cd079e12ac7ca825507d6180419481a116aa039c8a782ed2619068626082ab03421fac0c585a683670254187816104c609ac1e383cd079e12ac2608f9504aa0fac30081b306520dac5aa80e7029a4c3400e856f035a34b42928e3506fe16a43778edb0fd6163c3078f9326ca16b4516857513fd0dfe81d89808367052c0a484f922ee06cc2c4436b812a0c3c0b0826304d60f1c7ca82ab06d6039c0a6886f13160a2a1b5c26b0b6d0ca6300843120aa039c43083a326190aae7528d611c5e38cc21f890711960b4c4454263861e0364923827325a6077414541a18f8a0bdc498418b8ae615dc44b40958606062c7ca816125320e1c04a927d095e105c49c85330a7647dc0d082fb029a007404089c683430dcc1c384af0ba249f417e81bd02960b0c3ea819709fa13fc34b80cd256102560c582e502c24a6409d8601098212ac1e783cd078e416c0d082fb04c60aac5b180e7229e0254176c5830f9d0aae15588471bd609c438e87c511aa225433e882685574eb471342718de21c7c38e86af0c321ca453d8db31de22322131d03108624154073836b029a019c00e8087220d06861e6838705fa2f9c3dc85830f9e068482a85010515062e181818a8367009c1d1837e83170e1c0b0818b05f606cc25785d1082e24e40a6801d041b4e4c14541b383160bec96082e502c24a641f5813b09820f3413181b316c6382c10680e7229e30cc0a6806b003a06b4696852504ba16f442092971cc9098e0b0813b07d60b940c582fb09824b041e681b3041a30cc1e784ab0c02098c2ac824d1e7234b429286ab04ba09d444c85bd11f6409c46c4263827605841f582e503160bec26092c1079a06cc10683c709563e5430080951f7603cc0f186ab24d21a744148ad6841b14ac3e286e30bc61c7c38e86af0cfa206c6c18a6912fe144c47b41b389561804218905501ce46341d1809483173e541c382fd20fa062c81481a7a29e019481f92b0831705845f3828b1e720bf40a48f950c020f3c1e68095078e162469e818b251905860b081a70c0241cc2c281ab113e2714986865f0021069e0b081a7078a12b471a830f04ce09c4300903f1f2a06cc131858707760ed4106836f13c23f7a131d07314da393c40983ed05da24dc52f41b3861e099c12a92d3210606cc1dd82131a5906ce71a8a6d078a130455b85f70bd229c43ba41a782c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f5203fc06500fd20fe0e18bc108d120a6414815d02be3432414cc3902b6312a14bc29d05320a5c6b84823987e05746a3481b80ca47fa409cb2f191a36223c1c0d30f05203e182830117511fee62a815d1b551fbe203846a8f0308bc3c047ed9cf63a241188cee81c738146298e031bfe38246ad8da91be600a414b81c704ba038a3f5c4db13e513de2b184f68ec331fc3b08dd68fab07b43ea82248f530f2c23346b789b638221adc7a90d6e3b341ad8ec28eff1dfc6d447db8efa388a3d4c35d0f511f56867818f04911ed642f87b48f9342e45f247b58f6a385a3dcccc90b4233723dac1271a3d1ea61ab835f1d8d1ade1ac83611d89066e1ae83f50d6e066a0e9c1d325c91e8e243848500e114d629a8bf68f3f375463e81591a711e364cc8d5c8f1734146a5815918851e061198cde8eff056c68a477d9b6a056c68e47778c5a38aa0cdc35d08fd02f605e819a8eeb39ac672476182b234ea1cfc431073e10ca399d1850bed1ca626487ed26c91bee1168c148a7f14fc201878c8deb41ec0a2461fa042229c5f5453f8a7e187a377c1af0ce51b3e29285fc868716641a185350a3514de2e18432836b06d429b929c8d93066436946bf85d6178c35f45058356141235fc27705aa11e2354c2d50ae63d943b4871d0c32125223cc86908f24e7234ed0690f9241fa34cc10301ed19ce2cc929c8cd70b94469440b881626d232ed08b085a405a226c5c10899191e29288648963037c258462f8bd226f2316cdbd02b634922dec5e704ee1bea2d4c1d1132d14fe29f860a8b170cc435f40a79de6029a2b7cfcb0e2e14422afcdaf107e31622abcd1718aa05646d5453b9c52208c631452b9d2e14ac6cb45319176488c467407fa056451c052807f1839110601d84408a570a6c7404529846608d473645239ba234dc0ac8c7a8a270e145a444fb98ea34cc0ac8dca863725a47aa831a89f330bc95e44f78c02155c2af8381254913766d6816f1abd06860d08e36887710f421d8d64806f00dc6d7817b1a8d12b62e691a3000d0eee1dd8d1a8953001c18f896688bf374c751816d1b1911565c1893d044111362e785cd101d0fe618b91d2878b0f1467c8d9502d6378a1e2ccff198205b465743bb992a05c468543b59b6e38cc0b68d6880bb41f402e8bd6865f0cbc1da8d9302d633da1dac16d02e232b2174c2e904a605b465843b183a2274a155c0c103a20aaa0c8c1910ff10e567198db702e2335a197ccbf1bc205dc6a842e982e2094a155c2050c5e18b2135c1711b71094e67d8de502d6365a120cde91b4a05b422a41a787be49641f0409584820bf201bc16f02ea3582008cbb30556208404a803700220aac135814b029249f4013838704fe3e54814905704a6069c5b191bd25610aae01b8e5a84c711b44da8026802300dc008826304d74b7c4104263812a004401b8de9185620e48be87ef051900460a88037012a00441c384af0ba2105c146917d0436053406ec0812569004601b927d01ba09ac0088387095e174420b893906320a340a68b99229e02043e79357230900465808ee9035614cc29c87d700220182129c91f09aa23fa06ecaf901ce1b3a01bc095006e0374131825281bb136404a803704c6037430084c11a5235148a584a907ba2ea43da891d123e23fc46788f10ade1784178910884c71ecc26c40dd806e13646a28417023a401a01bcf95012a00dc15584d909560f6406e8e2707b247441318f5b24a2382c17482d71ade260a174c99515d628ec1028111188d098e48f88ff11760bdc0888f5b04c6365206ec7a1072a037410d88ff1a623aaa155cf95012a00dc1298e2707460bec131832f05ae21246b5426385ca136425584c105d1094e713821b8556086c16b82d512c9086e4ca82d11509037609d80ed22fa30dc218891d123e233c447876111e100de10d83cf0f4213648a584ad09560f741ec8f950f4202040ff8bdf04a63d7c727827920e63d6c0c680b71c163354110806900ce457c01b83bf039249a472e80dd174a40f2129c08104c6053210dc0950982136425684ab04a64e4483982e520fe17747ad83b1076a014c0cc83bb163227ac58785e904350eee371871f0e3a17a4336861920f62c2c4f18ae716124d9c2d98794876b28f43e28a370ae60bb21d8c5dd09822c6c51d89e9162e2c3486c87210dbe49ac2f48b12875717549b343a397ea38d21b5c59724750cbe5758a3b022235aa129c09505224b043d08e3505fa099c2ce81ed1f7621b4126856f065e0fe4073865f04420a1c1298f18865f247448f88bb122e178c176c5d521690ba648f88ff111e246c45d819d0bc2095c0f28f29036241fc2f489188557247491b888e85231e2c54382f7140509c61d1900c84d7197c131c0f3251d086e5478b1481b3036410d425d824a09720d9cb5101a606cc92d425d8256357210dc291043606ce837839c834336ec0b68d6c812b068404a88171cb5068604a84d881e30a349aa92d2814f0bbc7ae409581e2025430081a103662f645d4825d014e0e0477c85d10b8610548b085f70ff60a2c032841f24420ed400e8fd684bb10247d793008367068471383c501e202543d981b904ba36749d684c10c02351491585d10b8612a449c828d22c2149420f806504c60ed40d98c6e84c7062c1318db30bae0804176822a84c7241c47c88e908e6) (ReplayFast.packedGroup 6 0x1640e08d4f01260e3c0398419020600143db83cb174d01ce00580010b9a46c441880de80030c24000404d839a2fba000c00b0512195c0018007063e158c2a9804d02260ee425f8419166a00045d5406180061d1c3a4806100e61eaa089c00b05c60a2402680790096195c003802f23a22d3401d8fad0cea0a9c5cb400b8b9e0a34056800b00ea02b42e787c0801712b4003831f0ac6154c53380ad09d213bc00580e58b9e0a3a063d189044a46943a44093972a030459a4079975603145ca40618096000c003802f0c46189c7ee8c1923de2d12026cadf177a072c5df404b800e0d5c1ac8c18801f001c18f91948007003c00185cf09d213bc186828b00962e0c7e181ac8097173c007828d236a000a007c30b0007000c003831f0b82158c2e685cf0b8e154c277800f06e201340258061150e478c1de85f501fa0a2c22a925500ce1a5a030c04d0006003c5d984290de5012e001804d026a003c1b8889d091a040c08c800709d613b4001889d12d2013409a800f06e21234214806118260d3c144831f0ac6154c1de8419005e012c8ce8a6d0bea03f4614821700f2188c346850880f3001c18f87e280c3013403089a305c221fa030c04d000604d40078371113a12342148fbd00c2208472d40618006013409a800f06e2227424684291f7a1362026c00f009a26d40898a8e809b2ecc02680611762003c2e7828f042213ac2768003113a25a42ad85630aca13a41f48b7705c60c0479c824a80c301345d88003113a4822026c4eb0006227400783710ab6493c8d7801b00f23bd40988100801f2ecc001800f113a01842418bcd150e04d4242804d000e0c7c2e7855309de0a2c191806724aa028425f400f818e000c030800f000e0c7c2b1855307721f745d9400f800601848be8a6d09d613b44b4919d009604d4003831f009a307c01785cf09d213bc0078f0f0cb207fc171828b220a2e540728b7c80c3001c18f804d183e000c01785650aa6018444e8485090e26d45478093009628fc8de91d1133608b413281ff0382390c55b8a6d172e30544f78f4080c30184063ca590005018600185cf018e018444e828c818f001c18f85630aa62ecc5d883b917b501860018007063e158c063807b00c24824063ca8f0006173c51f80c700f2038e78e828e80c32dc43ce8f0e809b17d4001400f8006040c026844e801708749c940038cce000c2ad84eb09de13b4071800b01ce0d94056867100ea0dcc02c802700c242cc8cd400b8016038c00185c10ac617342b285cf25ce2ebc5d984bd01be12a420c80ad00ea07040ed83df001e022c1e5846522f90f7e00383590b82173427584ed08d2012c55b91f716f21132005c0e3000602b4005839b1765002e00585c10ab6158c2e684eb09da11a48fb83de81c7000c2e780e3044a02b42718bb317b612a450ac07510eb077c14544e3815a000c071918705ba28b2226c007005e2b5c877422581ce171c8c48a7904521132071c003216602b40018ae7150e0a2429284c10aca173c274855309d60c241808377226a21d42718225059a0cdc5328c3301c60fac8cd85a31ed62852071c04b1766001c017831f0ac6154c1dc84bf02061edc1ec80e295cf2ecc57380ad230e2f141cd80030b9e0a2c8f38aef020601345a94aef89d613a40568ae70b9e000c14581df0a7a0d34277939303fe44141878bc5230e479c2b282cb2362012c536919d10ea0bf41168b95000e00bc5838c1495cf02b48c38bc50736000c17191d10cb202a47d784d916a61184080439b87520e6a001c0030ccf02b432ac4e909d63e747e1853c80072ecc2e080030bee028e2e787c100e9000e00184ad0083001c18f85630aa6299a001c041000612b42e085cd09d613b4379809308d2469c8fb85f68083000c25685c10b9a173c97384bb1765000e5d984ad00061bcc8fe8bb0800712b48fe84ad0976135c27584ed015a47dc3da800717560d5c5478bb116a646f48e880a3045a07fc10e8b95018a2bbc003802f04c230543338041000619545f6926317852b7e5de8bd295af04945b44ab7807e00f45b64a8f97362dfc0ad8b5c950f2e6c59a815d16fd0e5e2ce8396950b03b432f4a2983a228a253cc01700ae041a53bcc9502be30b2538c151228a3b92536cb9702462da2532c7c509d613bc0df8a6d165128b6003831f0b9a407c217914e93ff457c5e581b693fb00a40ea425d8ac215a42ac8d2681c720bc0718bf3076a0d7412e89fd137f26fc70949fd93123f824f8c42d074212fa4f4d00906b20d3c723499988da10c242cc49f10b126264c48299133126264c48d608c6b18d44f1c15d18c9274e94d8e008ff71fec70849c7853637ea4e2c123025635a24dfcd5d02da36aa4decbf11ab526ee6d58ccb02d635724dacb351736057c5ae49ab9c06168471c49959c3e29e46af498b9c26262614d8df88eef16843bb49838cf6128c5b1498199de362c0b58dd092eb05ac618496799e205dc6c7477f8efe38024aac25d1bda385a49cc02f0052316a453c4eb0c020e1c87d487f81ce197a436c0d5236521ae4aa8e2490d311b4420482996ca2dac1f144fb905213ea42fc26b19b12156181869a8f03203c5ce47758f021dd2405c407239e202c234483f8bd620fa423cdcd1a6a056c748429d83e241ba14bc297053a362c14d8e7a90830cc421947d5a302)) (q (ReplayFast.packedGroup 6 0x1a3c22b909088a31144872476d85ba220a18cc4ff050e169421283188e8f04bc8599201022d1c1602a805b07fa1072314c35d025618a2380c8df028e231a341c285063d190e1b9882c81db03b4523454da3d20da48e841a1894606822a3c1e504ae08da24cc2eb0bc61a8c36284990a9a151c34186428def178c9a044d189a219c2379c89d21c91aae3d885f68d3b368474e829b1d091a3e1ef8f528ab7128c2ad85eb09b10e961d28ad28c170bcc43c43a591e20e9455f84d30d56276c17c85970c2a1c747be927515a10e9635589db05f21a3c531925d15a20e9438e86190c1641ec16b869d15951aae3478f5b14c51a769c8897a8d1f2b3c50d8ad30b1e2b449cc88670e3a25ec30c868f0a422b2c7828ffc8d1f2b4c5678a1b15a20bac2f186a911e11a362f584a8874b3e1c56685ed074a2af2338c8dd154e2ab43468971155e19c438d8a5320e64e441728a0f1552178c2bc82ec8d1b23745538aad0d1a294c38d8aae8d1b2aac7ad89d111ba2ab416b8aa70a221c2c76d90d7155d19c62668aa68ccf17ac1f4465984f6348a32bc5d108460a3232ad15f0f0d194e0f98d2a8c674b7446c814314fd174e23183e10b3225a22e7c8f725ea2442173c5cf115e0b9c46c45cf903a22c4177889a8b0b4bfc15343338a66161419945cd8bd61eec0c84225a58208922e3cedb0b83083454488b6843b207c10e853a800300043c1425d800209722dac0010d391696000893c8b27000498c4271800209c22bac00126b9036600080d88adb00043554565800234220d9c0010365158e0008bac8ab7000464b455380022e1a122c001048914560008b3684870004121450980022b82277c00122a913b60008b7a8507000414142d980020b620b4c00102d10946000825089d7000438240b5800202d20a9c00102a513a6000851489c700043c944ad80023b82254c0012591121e0009358890b00047c144698002492222ec001228511660008fba884b000421244518002478203ec00100f9113e00091dc832700040c943d380020f4a226c00122c1104e000845c87d3000482143df800245321cec00122950e2e000913c86ef00048ac4371800244ca1b4c00121990d96000839c810b0004042435780021c02074c00101d10d3e0008458864700042284321800215b218fc0010ba50c4e9c8897e85d3050c99041b5828606d2162c58f0b262c9215fc5730afa239a151c17b1ab901de8f4807684cb0cac0d6424b83560a4a112c01f004a0e2c3d3421d82f6357a051c0a3103d085e6c88a0a84230b542ba85ad0b66462a106c2f72249082e6768ce10536329a0eec1c50396398203bc0770d3504e6082813883af3c2c0e7d3530f8906d626984128343039c37b4191800241fa09ac1611eb609b2098d2b71cad04b604091408147028c29d411986060c045f48b5f0b4222a471140ad8cf62d5c5ad83090159044e1c392d68203207c7188309135503962d0877e818f05ec6b340ad8b423fd2054c8030602202201bc0370341028e0be8a771999026e04d80a302ea05f465a40a3813636ec0b88cda813738dc15f8dae81334aa45f14093838e1a8201ac3871e0609fc01a407990e2236203bc11b2342047203ac13b05d1006600f801880e74c94096406f89964262030c59b03690136105819080973d9c2da86ea808309e44064023805a073a00cc019004500fe2bf876c801f015c02a81888017128c802400782fe224c169892a8007135c25e4001800600045b98040800700041868041001e002c2a98001000615942e785f5007e122418282c5000e089c5fc87f10371001e003831f17ba04dc2b185650aa6033c5b880a900360134111400f80820004003831f0ac6154c00784290ca612fa007c00b001d01060568655000100fe003831f17ba00fa005c30b00030184000800b008a1a3c021810123c62eca005cbb30002012c030800b085204d42e784e909de0a2c88281dd0f320102030cbb3001600042e78061051a10a41b88135091a478c6494061801600042e7806108520a32030c001001617d400184e909d61fa44978929124623dc18785d70af20b947c48376809b2e0c0d291a900e2026c3d5403f800600fa025c00f0017002c5d9403f8fe2001c27488f712460c84473400b800222740058001026a10a4083801b1e1e01bc90b87dd0ffe12a2005c30901ca156c2b283010016075c125800304da2e7a005c4e909de3f8a000c0ad0002002c03a803f1765002e2e7887480032ecc00580ad0002159427484eb007e01d40358d4f229e12e4180906902a100fe005800106ca039c05685250cae000c003831f0ac613a42a980c7077227045ed84bf234a106403988e1009a0182007c5cf0519002e0058001015a2ecc25691fd01464692005c003095a003c47840019766000400585cf142a02b2005c5cf000202b400184e909de002c59f8369007e01e41068b35000e012c0ff8baf17562dfc5d3809900ee0c4c31886330d1611cc8f64079801600042e784e909de4414145403f807e002a039c9171e4a247201fc0ad04aa149400184e909d6245c48c891b0ae216342d293891239002e00085cf015a13a4277820d00162e5c0e88b94801707fc03c804b0cae02b4003802f172e2e5415389970cea08b47d68dd9007e2e4a000c00b015a195c00384e909d6000403a82a30736) (ReplayFast.packedGroup 6 0x1c7430c915d11da277c83d89008b8f13342e383ed0d9613823d7c3270ca513ae1be84ea8f3b134c2668afa89e7232c3ce88c8892b272c4e689c3139213cc378871d0c3212540ce47a7a10a29ea3d1ccd902fa396a3aec09f0539029e053875c8f3336bc0ad8d1a8db3064c32f426f8d52194c13746a98b32412a199c2f10de10bd670b8e1509b6386a122c0cd048907965528aa303ca273c5508f5b14a20bd47a8870b1db64e6450642f583ca273c7ad8a5115462a842c785d5153a14844b78867141907960f28aa1154615cc17a8525045a0ccc52887990ed10cce3b6915f0ce50bd650682f514a20bbc1168aa10bc62a8c35488da85eb0794506876d1546066455085730bd2178c17a8f8d18ce1c8412b86d912de4a0c1998a9c83cb2a7c3d38a9f1542149c54e87a314a2163c9c8896f03ca095c50681b105ea3d1c7c647a395422a8c54f858f05de00fc4b787af0a4a149c3d147af953e1e9e4328a0c8f472c0454e479985aa236a3a5cac90e961e64530474b9eb6276450c8ac90bc6165c3d18979158e23bc3a582d709823c223d1c7a315911e6656393850f311e8e3cc82cf158e41cc9c882e51582220c87f8ac30e960bec8af869c8f331e643858edb197a0e923cccac70a222b123a5c3a50976286417b84cd0e951e3670680c118c51dbe26d88a48ebf15842ac80cd01091d762cb936a8113180493e91e52052102418f8089000300043f1475b80021eda3abc0010f311d3e000875e8ca7000432945cd80021732112c001044902a600080a88e93000443447438002266229ac0010a691cd600087a28b6b00042da45138002144a2c5c0010b150176000805c84c7000413146b7800232da008c001002109a600082688d430004949464b80022f5a302c00116911236000888088db00049014041800201021c6c001071910be0008808883b0004402432d80020cb21fec00110050f6e00087fc879b00043fa43c380021f9a1c2c0010fad0b0e00091cc857700043e8429d80021f32139c0010f8509c60008fb084df00043df41ef80021ef206cc0010f7501c6000826e80b700043d9405980020e1202bc0010f5d0156000846c809300043d340278002009a023c00100e101160228b2d131501163c68d6080870004216810310e500e625e8357097d005e2bb8546802b00041be89e103de412c329400f9c1a1adc703400b860219ea000c05700aa062402180450002003c20e800b10a9003e00080150c06123402a8047008601641e683c30c0a03642428049208209ca000c0150c06123402b805500b2016c00791a9001a0a742c3800100b6015c02a8059001e003400a848d002e107411492a8801f015c00780550312005c0218045017609c420e800b0fd21a6c6008bfd06a20c0439a867b13760714898886b00720a6c4118d5e8017002c2464271802a015c02a81890092029616e830e809318141c78055091a0f0c1e680150c06015c0078189002e010c02280490fd202941d383a10642402415d867b020e106425c83db08721362052c049101e003a024c60500aa12341e180150c06015c0c48017200a12ac25182c30c9609c4083842f0be2064200ac057002e003c02a8189002a053402180450d3612341808743014a19ec083805b07fa01243b784d90d420bf239ac05700aa062439a474380ae003c02a81890086011400b8015029a1a6c246874306021d2433d810709721dbc26c4749802e00540a6804500ae01540c480430d360bf4021874300b6308c0248c088e87015c02a81890086011400b8015029a401a000c3cd0001192e0078017002a18f4325814c8e7707448ea464b801e010c022863d16c60af41d1448d891a334c02b8055008601140c48605104a40148158a790c96493c39d448d8092011424684670e861354265885a8e8720ac266883c8c97011402192b0891b192c3a1902b00ae016c3ae848c8e87015c02a8017002a010c022814f03122092325c0550092010c02d864a8e8305dc6aa473f82a60a3239dc00f002e00540a68043008a14ec15e916a8e6b011c02180450e091cae2b8904c8e4f3c1c30747059ab2331c0b58da68d430e1c8ef439784aa0e5a01cc0390e4e1a82007c00f0ead1a767c284d8801f1d043ad874f0b1e0154023804500b6003c17286150e3a1864382872b200a1cd43a48a7b0e7e40ac39d83fd07da1a72395c043008a0c144124705801e1cac3a7875b0b1e1d0417286150e3a186453d873f0c061dbc26c838708121d0c25182c305821c1420e827106ae17c4217474380ae01540c487490e9e010c022805b1f5e1cec1fe873987da2ff2395c75b0e9e163c3a0800f05ca185438e861900aa012400b80150086016c39c814d007e1cac1718749056a29ec3a1873f06063ebc05283fd1051003e00787418eb613343a4400f808601143a0800f22d51d0602b805503121d6c02180450d3604ec802873509ae48bc3a047e98092010c0228ca48fcb17943f247e381e6302c0a647dd8bea437a150c595054115be1be856e8f6f1f5c18f41ef8b0e07bc19047b18692416a2b7c58706410ac60f382d30ade0ac23d5c661259d0dde2c383768f3307cc3cc8652854317940d882a08f3b21ec1f4479981d22f5a3c9c17502de362a10bcc99042d1e1e6cc816b19f91e0e03e80328eff03248d9468f9b9a36140b58cec88af))) (q (q (ReplayFast.packedGroup 6 0x478c71b80511c6605e4092843d199e11fc04086b9029e0534059920f0ef202e4061808f167240fc718823d08b20f2c1d384670ce102ce70980b303a2071c8bb8b3903b237e2086c23f24a1042e0048e348123000c00480911c6902ce0e682891bdd024607384a310b2156c5384009a166000c7ce9191236a46cc43680b901ae032404880290012070c0598d971042118c1f085610b320d2c83482248167038c091810b03a202cc75c817919e9042e67381791d19038e74b817919d902ce01e82a70cea19dc90c86290166456c759817919e502ce67b81791d75024620c8c4518e231dc641803d0246074415386750cf2486435e8c81090210ac6424009800642cc00485eb09b2128c6ca8003001217ac26c84a30bd217148d980d710da3adc04880b30216043451240919d1602440e881c51cc63c6473940b3800600242f584d9094646cc05c886d0f423a2c01e8e950052170c2e282a70cea19dc3bc862906be15b42f88ebc81230664101828b05c62122004c86d236a46443d085b502a2407c1ab84ab050a115410d8ea480070bbc00480910166353401e8003236a46cc4368c4d0172035c0648dc500522fec0ac832f024a0d740718439241e07446e640e385de024400180090166094c0ac91b30192035c5fd832f06ba35340928cbb236a3134014886d1b8a02e401e84d901c637740c785e91e46370c4ea81c50881063e1c58357050e10646df8dcd039a189a0acd1b301923e7427483c481c70d446268029007a04943b8843f0d66483c0e9819b0d2a072c6f3838f10860cf46df831123a5000e00480b31a9a02447ce8fc305de343c071839d019e11b409e8dcd065e000c26c84f702b237743b8843f0d76289433b829b1792370c6df915f031e06cc8ef4159819e0bbc1ce813d0006136427b830b13020b2410d83d717a9038e0048d0f01220eec00b40b381220bbc18340919b5e00260ac8e1305de056400b80e30abe094c859869b18b238d42988051072a265422980291ac200f405981410246116c6f781cd0782189435c86a50012380c64786fb1ac21a6c05b83d9003638bc89887710769002634d83cf17e60a9412883d9001208641fa82cd01222592152c6ff047e0a92298c0c3079e38c222dc0170512157a229c017050a157a1e0cd61078237ba1cac15d18b102ce00b80e302b2157c03290b30d36032c033825302820bbc22983950166113408385e90042234c0dd8e13054b262450140b389b2102420c855f21661a6c0668bf30196019c7098c6b016610a41da89c509021aec33b856d24d22d040de89890549114e2f5844d0cce0e56142830e82b3038c1778159060f04bc2434159802e114c06491b303122d841ca811f1a220f3c343845b007a056461d8c77190a00ac0ad835d0a460c1c63881d1018a14c461a4159807a00a40ae81590186148c69f8d35060e0d746978fe103a214c6088920e88b7341c0ac8c4488a7005c229815d06162602229c9751889038e00b814105de0e7422980e31f863e7406782c3025e04f4001845b059226045378a0302b60444683445b8616038e177839d08a6005c04d869b0f32000c992811b023a387c032801b01c5114e85991b50d350bbe301860105dd106e7e18f9d025e484452343bb989a057c854439582de341c5ba8159073a3112129d0b3006e46cc064813d84a6013e027817302de329a027ccbb02f23532001c04f0a6204f434d8453072a0eec00183a50836217c25f83af1b6205c466840038d36114c22d878f20f2000a09ec017009e14c434d8453072a10e471a83bb00a236bc094847f027a1ad431c86a7083203fa353c3a5097e106c1d78e2c8a63013c00b867b0abe0c24052829088c3118417b82f313d511864d882f91479013e185804f08c20f1426b84ba88c3013c00b8bd1025e033c2308d4113ca1d840b88c5102be344a230c4bb0c02121a027cf9d1f861e3c0278461025e1f8442e8486809f106421c8483065e013c35c86a70bd61fbc18683c708962fec062835d241a000a177c83917110ab639e8382802f22ec00b819d1236247c2c787bd119e2474433888f055a148448b42ad9236247c3de88cf27321c7430c907b1239005e48d891f0b1e1ef4467891d0ae608b43b482ef0f6e23fc7e3871f0cda14c415688bb0f2a005c48c4531923e1ef429847b78f7a233c48f87b7244622ea3dbc7b70f7b247c3e188ff0f7a223c45d891b123a163c544936705ee1c842d885d51eb619841bd8917033a4b3c238862f12311f0e48e87bf074a175c45d891b26ce247a3dfc5eb080e06423ded073123e246c2c788bb0bc60b947b1871d0c3224749c892f28f77457c44147b782762ae441c4017833a3e34391864f0e3e19b439082f30bd204ec21c84d502221edc0558599002e233c17e883921361804118859308960c346b040178bd24aa4447801712351ede088819d05e60612134c26903da161c60282230142069402347598eb210da3abc75712111ece20b80268eaf241424288fe8657422c0d5893f0656171e44f84eb8ad21d5a242c58f120e121444585c10e42198436b84eb11963d6c0ce88b704da17f496786ed0a4a1bbc48144eb85e200fa242c9070b8e19c42c385730f66232c24284eb116e17042cc819d0e421c7448186df0c3249ac7f6915d1202149481088ec8f6715cc26682f1261e) (ReplayFast.packedGroup 6 0x15dc7d7813b2056130419c833d25aa08647c987210e3a1b7c36b867d000e0d5c43d886f104d001e10c85e30b1e088c1838faf0b8a17a444f828d000e3ce408185270a1e49ac395933900260cec0ce83eb072d0cf619c902b098209e41ab85dd0bd20cf449988c5125a175482b828b0d92067219ec6eb0e421c74330861920f6230c495905705ee4b3c0ce433984460c1c30089270ece09e4333835720ae09b445e85c10bd2067439087ab12410bb611382dd059e15dc00b80051f5e04ec81584c10c02088c183827f0b1e04d4378871d05da19f4194905311ae00fc46842ed8cce0a143c7427f9266249c46288d90baa09dc6744227800a24c47d7813b20561304497822726c62352113c00504462b64497857f000a24c448285e12056130420481911eb617cc13682ed124500fe2bd8d20800b24540068911111a088c2c78913002e09fc9b2822711fa055c3df878f090617ac1a488cd209e001401f886f084909fe486888d122617542c787210e3a18647fe82cf0c560b4c43d828b0a4a149c79c8673121d089e26089111f2622e2111c4b9044624541118227055221ec30188990cce242400b88c51eb60b7491e876d04fe067432b85a50db61b842f48f7d0c3a24c44969193259e04ec335427f8446231411386031eb60b7491e876d033a195c2d285e9126224b4935800d124d089e11382231265089e1118899044e22c400b8223001a249c2ea82d306721c2c7d18f0b1155089e0068017044e147c46842278446175438c88d88447005c113833d04fe178c1a584c50446003446885d504562352111c34b04fe005c19e8223001a429c1af81448447003400b833d04fe0d2c2bf835f098a12e43df890104460b3c3b692711eb6457c9c9819d103a19cc7c6892112461eac390435f8baa0bdc37b434b84fe178c19e822709722334446834b0f7e03ea1a5c4b90696183c390871d0dae18647ad907b033a243481086cf12210d2e2c7891084ff12e445c8017067a13141a5835f0c06003445e85d520f63b8c38588b71db6199c7df827f25f222fa1afc22711610d2e1138f5b11610cf611388d71eb6225c25c8913002e0cf43a68721033a165c1a58907163a150c461866106be24ac2f485990a8e24ba1afd2cf125d0d2e11387bf11ad0d162f58190867b0bdc4614227844e230c11382eb002e12e448984c51f9e1c7433e86a30d8a4292113c0170972089c175832d05a622343a6871d0c32003437a432d85d609dc2f18478844f005c25c82b51171088e2f0853e83e7102c2c3906d044607cc32981030e85088e2c3906d0446089c0d2809f01420154196431184f20d5a183c3810b16122c81842ef8e8a005a001c291000508ee7408e8d046233ea0b5c27703d216540d88fed0cfe19bc370816b04750b8623080088433073410c42d98bfe16f2166c5ff0dcd0b26175880683831e6470f41b9838206e2121c3dd04850a9628384e280830b84020428988d21e0a143c4c5093109c601286a884cb02d40c842538ad21d7a128c7dd1c7d09162b18b8a8487032c121423f86c6142211ec0d105b108a67088d5f053637da023c4890916011a10cc8b111860b4c44241cd839a0b549ba41cd92920b5c50440b381da02ca0afc813039902ce1638281148d024604880b302be08566448c3102f23112101c7931ba205ec6a541df828a0b4416b8a8c8383070416a82d1134907064b582d7152d00562c3801481a702345c68bb516b20c140b88bfe811b02341ce80d3038107661c2875b1a4603620e0c08d23a20764887839d0c022e345ff81c10c650766046839d060a2ed2046c08d0efe0234859878083a70f4412241cd9cfe204c6ca829b1d29072e2e18407089907060a1814105ee2802046c63d011a0c2c3b08c0702ba30f2046cd1318a203e4046815f0ec20c2c31e419b8002415a0cbc0c90259015e02b92da82ab09f4145409d842a13f49c94005813a172c2e485bf001a17dc4ee8005065a077c14580d386162ed2002c00d0b7e02742fb89dd230a18042e585c90ad21554301837d01a60c24180830b03960734219912325de0a240cd8643032e0704002860502aa0f2c1e3809a800b155497785c9086618042b4838f08321e848598383079e0f2c0ab8821182e3094606878d224e00120e6c42d0f8209c20e5c9dd0aba19048e892271e360f8c1f2801f09821c1c8fb40d38b961554146828b085a077c9c9819b003a3c6c977409d890602744b6860110422d845dc409d87f618043018483013a038441c87a110422e3a04ec48312d90036810800d066202742e48890813b0274810833101a6003424588410cae17bc8e3830b0b2604e204ec3310b0640848ba809d03370dcc1fd8046813b408429c83310b064bbc77e81a3001a45d48108047013a17d43a4400d8b060cc48ba9021001a0dcc1fd8105008d003619880d308523bf42c1917525de041489181a320420a1c006809d0a26009c1a291d1084612e41be856d0aba13641f2400d8a720032069c583066245d4810837d077a3ecc0698373001a122c0828436831f077c27f9241083d05660128264824b10ac8c8410b9a8a1362059cd431a0e05e464d40919d4e362c0bc8cee8013000c3d080e72166002404880b318b208a471a40b39c6e358462c8179073a333a048c0092166000c07380170052358401e80910216)) (q (ReplayFast.packedGroup 6 0xd0c29289090bee475c28d873f035e0d1c13a827d10de194c1bb88eb1f723fec59840619266149c030859d06d223ac038c7a51eda2cc2030c5270b1a231417189330baa06743698fed0362066436d86e100a60a2c33e861d11b20b9c13a81e90dca3ea43374015926224cc2ea8877126209142f68909068616641c38601118a0b8c49985790baa1394349928309ea0664029828b0526055446c85d122fa0b641ff88fb020a01c422a8061033a0054132902311d501861a18599002e24c403081ed06d2153416183710cbe1ce447542658e261b5c3858599126615e4272822d0b220b3400a85a3072223aa122c8c5002e24cc48a907b0e221c2c3578fa31e160914792819900a6429446c4245922a1494293892d0bd2166486f85f70a36242407d84710676110a106c9fb14be297452d820d0756295a106ca5f041a1ec482d8671067618bc2388a5b14aa163c26481111881083652f817f021629744af8a5f14b6083438e8619222e231a091c27d0d31042e2908b010c8e1252044c4c71631008e8d98f0f085217c439880cf01ae042c0118c6901122082085c123004745f439891b3019e035c7878429076e10842fa85f101aa0c144b6810b04ca03a412284ed054a05342c48289042e008a091c7312366033c06b8f0f08520edc21085f50be2035418580890a2a0aec09142ab85aa25da091cea11da23b3c7568de919223a3c2d082aa80473adc7588d951d163a547338ec1018a00f409185a10045102e8f1840a86e717142f883728a1f054453880e72479142654b827714950ed683d8f5115e105de5fd844b0b420ed40bb8cc502da2bf20bbc17702e2355a1dac44b17f616843c383b48a0f12ec83c84bc89ef4ae472044e396ae1fac65544dd89ba38a2268c6010f661d6a045c1f9011512c65ec86d916c503763008193029a128c06e43d79742026c1ce83d7216e00dc859867b00f238da24dc3fb1c690f5e5d0809b073a00dc859867b00e62ae44854223a03e2f6c8fe822303e2128c3d0856f07ae1364203876a893329ec38886af00dd124e95781d50261034e3d080d289030234803404b92a62574249894f0096254424c849b12b617b44ab821909023efa24dc4cd12b9120633184808933124c4a7804b12a20d162078344809725744ad84990e16012c4a68a7b12b1012e4ad895d09321c2c83d8145098a00344a5804b12b112664ad8fa324ea2212249c43912b625744a78493129a12642ea8145001a252c39489588933256c4ae894f04022562249c70312b5120688a851112b1036e01e812301b511fe2648462877b179c35643a9877a221a0ecc3a917b10076012801d03b107060e09369103d11e61ff85d905b10f6e1c3859d07b50d2626684cb121108d611a834888cf1a0408884cb02821e5a138c5e904e10c1e25c83068027177c009446385d6497c77986e285d33f4417444618cce136222dc5e91259114e0ea8446887b0bec16f805e8427084c24d44378eea1fb211dc579124508be117823a80eb01d409e8741198510ae7018e0d02fa33220b7c16f02e632ba1b2c365156901f68f99101003a3f5c03e442586ba495a205c429016a12c431b43fb897a088c25d43e588d216ec19042b783ce124c15b43c185ee0bc44fd43bd800e22221d4c67b07521f6a060c0c1077708142d443b59bce377c2d08dc4846b27546e0823519710e5e6f28f8f1d4d0e567448dc502ba31c21c1cdc31cf6057463642898b3a0a22131cde3190e05747524211948206d6522858f117a290c3068211140a180c13c83950bae28743338a270706135451b871d0e46186430d81b5222e137c39482dd247a1db4518814508e22844081819f1f3e12e413143959ea21c2c76d8a371eb6435c4d94383944e4d9451b422f8a52338c1178cea86fb056492a4161879e1ea203cc16100f10dce2df8667002108960c882250eb50d8e388871f20c1013e027817b02fa05d464f435f998205e46a9434b8aa235e21a4c9d51b890cf60db8f450d810ce62f48f1885932c6443e879c84c307c46028221255248f47ad82c9216626bc19c895504c217bc2f581c9002212fc20c842d067a275c1ad8b3d06920bd4153867512723eb21a4c35b13ae25541a48fad0c4e19d41538e1686932bb4426433d96ee0bb653980bb258e04c495781d505da00bc95c4261a552039c13c81910072098219cc2790c060c462f8873e85db4b1c09889fd18c50aee15d84d115650b267ad915e84c309840a780812561098620483fd02923c0c25f927d033e009a119d177143d089e56c8010832f38cc9d18e36824b030c6394097a0fa016c6b580e7032e0c346bf8d89060a3654657823310a6311c1858d8f040a03040e88261012e484c6cf40978cca3f743348029195e089c04b86291b3604946d140e381c6361215dc4d50ce109fe4b38ea4844f00f4519403f85760642003c899000a134c0068145112e175444a884504550016002902b09ae001c1118005060e051444a8899002e222c44b85d50401004e2938c66800f001411183071f5e04ec81584c1044e0bb4003803f0026249c46882c9117900fe7d7860104f205240a583110cce17c40088263060a45da009c5770c020ce4333827f0652163c009803f11850ce62bb8275067224cc46c85d519d10ce613a8013056622c2009c58f0bc64ccc01f88d6800f) (ReplayFast.packedGroup 6 0x1c426685eb002a12a413a92fb014d0056038819d03d20bf400b801306661c84330813502a2005412a830d047202ac34d401582a20bf40ce800d0eae005c009807106661c7430c813505c617ac1878fc3036e005411a813d2586051c34e8a7b1172243c3a581b1080e120c36e40159f8617ac8de80c925f2088439a818903561cca009c071118a09dc009819d05ce00c405080150a4a249c0b58505125900c60878932802701c44628277001a1d5c4998573002624b4273858d0bca031436b806111324eb40f382b1268a4454437870b0d1a3c2c48a83fb056e1b542a28491006223ac2a089270c3e23ea030c0170bd6148449382450c02103c1c68060818b1c4c0bf893280270314009417fa0f61444493852125a9031603888c504ee00343ab893310de0314087c2b11131031629089270bda0912009c071118a09dc00687570d1a004c1718ee9048a249a009c93300e20db444c400d8026003403880150142249c29285210a0a0674462807902d624b2050c01525c1004e00680a11186004c4928521160214140bf819c802702844618071125e4e64391864f0e421b5c36f82eb0eaa1d442f0800d03fe15c40da892b002608ec395926b1ee609540e29119018a06740d78351182a07b42ce824d021e02ac26a8184836b028403888c3125e4e6438f866d0e421b5c0068599002e06d40ce83552136244c0d78f27253a20cc47441b5814201c4461892f27321c7c0da88f9002e13242cc85e90a1615c4272800d05c61abc39086d705d609dc3aa87510bc207fc11681e9225a1cb4138823705b613ac12a825904b61a14345809f11d225041bc85250a5e17dc312833f08e2043c223409f8b0e3014836809f00a906d6272847882ff191c49540a1814200340bf88c1036a0bbc45a41b59182277c0da85d50402005a0bfc00d05c602842f088b30afa23042c780791eca1c8438e86d70c32411c45a832b166206d2050c00d00e20bac0e380a1057e05fc0f288e70512244449185d51fc90796038800d05c60bac2f0858f1eca1c8438f871d0dae186419581e520f624320f2c40326f20844471417f8b9e4c542c785d70e964de40f240a1838e01c400682e305d6178405085cf0b1e3d942b987210dae0b64175829f262902860068071038e0bac2f089df014205fc4888923002e17549a040a180e2178417581c71eca1c7430c907b014107ce2c3906d0eba009a050c071001a277c00b82b51219015601381030c95011e2c382e304ce434476f906d0142027c0d2804700aa41e408181050d6e009c1a08268838f01c400682e305d617840e385870576163c7b285730e421c7436b867d05b208ac7d784b902761b940ce826721a23b7c0f980a1034a011a115c22b002d0b660d5893f22e6171a115c4c90bc20a7c11542bb802e01c417585e10992184c38e8619057600320e3c07105d6178400681c70a0a17a400b84c90c261c7430c82d91002248a16cc2eb0bc21324309871d0c321c8436b811520f6238a08ac58f12820fb42928114838f01c4175827705b2067419b8f8d0e421c7c39186d70cda193c0e3879504aa2394494934b002d071e0ce800d05c601c413b843900e60bf40888d7d038e005a16cc00d00e2148417584d521ba0444390871f0e3a1b5c33686af0c32426c00b82bf0bc242d483d85b111c6248449184490a1a250214fc5d50bae23ca108c4e50baa0b62006c0710686079c00b800d04221d443aa8933125e1784264858f26ca1c8438f86610dae19b435788c304ee0bac999870902760abc0ce806f0222426c96188f9053e06bc7d7830711d224ac4a0934b0a1a097c22943078b3617a4427851d124a149431542af8bfa4b3c37685250dde24aa108c0710686003418382d320661c2c76d8017152a4d94460400d8686005c038800d055e0b4c2ea8210855f00340388017126624bc49293650bb21c7447c8f7d0cfa230c85280050e5223a2006c017055e24cc4979365031601c42ff85af0686079c2c787210a9e4d9438f86af0e421b5c34f818b0b1e13243aa875109e216b42d883711f22111422488f90df2176c238847708ea0c54348862f064a24ac00688e912820fbc296862286e34d9439086df09921d44278843906e21be41bb847108ee11d421f862f12564c1c37e8a4904be0fcc2d34377a2ce4d921b8d3650e46186c26490f0855f16cc0388343002e0b4c1b884c908c60abc460437180e20d0c498836d80f20ac21a1c017112e225444c87450e520ea2108c92708fe0842183c71911890b362d7909e847714942938b01124905fe2b9823a80e3005c46c88d511ae01c4468836d02fe177c16688cd06861cbc10642cd859a10643008307118e1ca43ab85eb09e50db603888d10b1e0b3483385e90a66231c86f83ed0eae13242f0811586da1c9a038c8d70baa0454466807102fe17b4100875680e30454466860111ae0b340388527041a001422e819d10ca22c21a1c2cd119a235408a88d1062f0cc4845800c822b235c26285d5022a08aa166c1151192235c2eb88d5099a08aa15dc28920f6248a144c5210a0a2c040ce86471251071e1798111099646fc7dc40db838e036a132c4cd1f2d055613e827b070a0c5c24640718a4e01c200ac931002e09143008387002a018422d40159262091430088c5002e0b8c499838700c224b400a85ed0b32)))) (q (q (q (ReplayFast.packedGroup 6 0x11ea096c01701d60b541748b18821b005c075810d05aa28e4304908c821b0434541887d01d6175c51c8f5b13ce09e49c8868d16162ba42bc82f30bce42d458c410d802e03ac4c990f50e163c2c08689e716323bdc7ad8a82821b03ac00b89930afe1ac40868afb05923d2a086c0eb132615fc00b86b121ea1c2c76d887d14723e8458c40f79dfa068c19885830aca015c2b3827d081a0f7c07b40eb965624bc09e8a97021a2c5c58180eb0286292c17b812c827b2c5c0868b03050e292a096c7630f7e2b6a086cb17021a1334595410d81d6135c08689f5165603ac2078251058a2ae409d87c505ee3c4c58b87230c9e060c055811307d60992086c0eb157204ec595840f04a22c942ef90d90e46193c39086df05f20b143e287e5162e0cec0c180ab07c20fac7cb40eb94962cac0758af5025a04344fa40eb95ea13542f3812d13ea436438e867d05ee2a5c28480eb1eb904b657a8f5b152e1424497814105ee228491d864d0a9249da086c12d05ba0432096cb0315ea24bc0a1922e821b0dac09d805b0bf60ff2075c141125d037e70f8ccd02fa38a2066d23d05f902de8bf92ee808f35cc1188ca680630c2c018812f0312032418280b7008e3afc68081711bd100c6182830b016e00c4066824101d6242a018c30b016e023401840cd801a005c2178817048102de06f85c90b860e2c58f408f81be12ec20b8ca30602047401b4049873a137433d8043a1661dfc047803706060334167808f016e03340478043097a0e1c61040438efe0e74167808f019a102c43590b30086086c613894302ba136c6da83a703a5010e1ce8b6b16ca19641b48c050b0e094c0418043009212ea05bc39d07fa09e425d84bd059610b42ac81d30e79023e06682cf0102039c3ef814d094e12940478b77079627c418e819a811f1dfc047808101ce053416780b7250e494205bc08101ce02940a6408f819a02043ef84a50efe478c073814d011e0b3c859839d031a0b04130810d016e0194083842d007a0b3c4aa828b22be20fc2b681c906b604d400782f5054e19d43bc812c826b212416b8aeb022228ea096cc6318ba136c62f410d859e0204073814d0582415a066c77f059e0e745d4808101ce053c0668a0717990336167822681974a1405b408f8efe42cc1ce8c3f21660e744118d6b23c635a404080e7029e00a40a68d6d12aa032c0668b77079627c40b081f708b22f1c6b2843b1ac60e9c1a9867107121a240478695021a1882065c8231ad635746b68d6723c635a426d835d01ce04b403280cb229e356c20c873a821b0e744118e0f021a18fa02ec05d245a089208ac2f705e6251a07dc69b203e0e8a044c79d01122c1206cc821070e069a062ca3d144628bc3d38a4e815f005406c800c814f09240ce8349045d008e00684d901f607ec19e8249014d005618280af221a045420480c501b2424409b8189019e03247f58023061a11c42fa830b0ce604d480f84350636057c4148219002904d612484c10006137c3658edb026a085c27c4135892a085c2918ddb05aa27e2057d10d022a03144b6813703123f0c1868305081217c42fa8357109606542cc851b036e0d1c057875a822b1364062410f860a17d40bb40c5818a0366011923c818b04dc0c480c91fd6031496085d302a1031688681370312033c0648feb00460c3418280c5104220d46888427097a1f2410b40c595024432053c22f033902860fa81f909a101c62658f9880c338644e38d6a80bf0c642fb400d801a1d5a023c047198205d467c404782fa05cc6f140319a0605bc1af401d9b7233640b98e5a802b005414685cb08ae004c2e283050962109c25f84bb075e037433d4015851a172c22b801304fa09ec14985f5003a0c345b08fc3006203242db8501002a09243e58be103f245e4013401d851a09ec149830f003a1fe2018c30d16c23f0c06492552302005200ec293035206ac14685cb061e007411e859d0425007614685c50026172c258827d0cf605440a684a30102028a00ad15f052e10dc24a89b113721c6c4db4013802a004c498401580e2005400e80310096079c17888c30f8a15cc2c786108063005410c801d802e133403882f1001a1d5c2f585e324c20074390871d03721b5c33e861900620b4c413870f25f6244a018c18b112e457408a83a8803b005c930871d0cfa497c1968896802b005400b892f0f8a4984144871d2652248a00ac017002601c409a84cd06661c8c3278015008e00c400e81090301011e00a8521001a1d5c2f5860109522ae409d801d090e115c96985ed230900760098015008e099c0068757002e01c4199871d0cfa04d417185eb003a103c254827d15724b0432f814d053a088422a8081069606942f68be0803b07b4133822d05c601c40a8801d051a09d415c81eb00c20e7402f845d097a0c14803406183fe301425e8dc918a20ec46e7401d84ce00343ab82e30bd600748da81330396115200ec00d0eae17ac0a882e3003a02841ce80608143054422e84bd200d018613382e30bd6115401980d8808f099c17185550b9618043d090d1051a46d45c080318a42005c03883330e3a18640a392c3121a29ec598874b008e1c0200ac2e30062172c146828b2166067c00a403185c600343ab85eb003a005424390b308ae01b4035824b0bee4be429e4015833a00343ab80170026) (ReplayFast.packedGroup 6 0x1c7e180370b7e172402480e110722d9c5c7817910422d2c4be80c9101501267f58b73020a10cc0248430806f001c034805300ea00dc7f58b73020a0a347a6878900930e8425e403780ea001c1868fc300d2023c04b8053060a013c064877f073a2d8414685c51e9a1e2425e832701ee07cc2db400780d2025c029803701420c0c0248301104a0e7495d8037000e161c5b58b6503a602a2024c82500a616fc2e4804901c20f2c237882117710126047805310722e02003c825073a309c26e8049040a001a054c3b90f5e0c82050c4bd1855023e04781c300d1023e301805300ea3e9c0478303014220941ce804904c20fec61540a180ea3e9c182808f87ae013c023872480eb0c04185803680d3014c01884bb1855014e03480a900a501a61c384b7081e1e6a029c387183a00c441284b7081e12cc300800d011e0122023c0c900ca046c02780d701aa019c02384d90492460402983da809f013c03a405389b212842ba91df08b206ec28c83470141011e06480650236014c185800d009e033c0338217072e136432a806502360324057832f01ae2fec347812b01aa112c0e8830b13020f14029800d06ba033c1c180691f5e02dc10c829b0416011c62240b7a65a20a42c380b680d3033c1c180c913021a3c06a844b01ae12fc04b80690cb205742dc8035004e05dc414834713b901a60e882190536082c8818047808e1102029c30b216d010630182e3008201a402989af061e0bec16091bd02ca0984139810c80a748f413c805280d3099c928405380820b8c841905706060c1481f91bd00d2019c13088ad16ca08840d083d922be00441df90e480830b8c0f88603087a41cc1818305058203e40a4814b272248f4188865900a601049ca85cd2166170c2f781c914e600444aa84a304c24abc098813d043e0a9c4c783e10cea08fc8e284f682cb17c418f40f99eea0b8c83982c1060610f43019391247a4e54073886303e603e45b58b6509b20d3c34e83e31a9e11420b1c82109b245aa0b0c2a31c2501fe7ea807f174505765b5922481d708d40ad80ea82af387c0a7cf591abd037e3d080df26722a441ce80e70439051e2b68100828738d472d814302f62a446b541438f4638d2061c0c322ae38da09ec365249e152a061cd19018605f4650412d898216fc2e4896d113a11ac1ec8706825333641358e3482470e7431e808f0cf5046612b82d10929045620793111dd5043619184d88217045402540ff804a0df207cc2dd04c103ae2618752818705ec8a4409f840e1f1a04bc40d02450226182811880df1a0c22a4035806a027c07c80970e163e8c49881430e2a192430d848f00de2c6404484e11f02125c0b1816509be0d7406183f7080a04a4352863b01fd027e075809f05aa042a04fc09f021703e4498409f813e00d42478088813f042c07582d7059e03e44d381f1006a050c07c848f00de03ac954939120e62b747ba8b210606284c04f8aba821703e454c410989a61b4486b40f9821203e43e2803509a603ac86e871d1ece1864473907b062e248a084c7c50bc60bdc01a84d3216203aa07cc7c50bc60bdc01a84d300de430c075409781d63ff4876806f15ba2aec18b8b20806b1f14037810b006a2b741d292610cc6042201ac10b01f210240c885e9055221f401a87c501d62c4404b8af7120a0bdc6f5871d21fe186457891172722261a04bc10b01f210240c885e916221f147ad876d22be00d491e917d05ba0aa443e8111012e04344fb40978f8a044408580f9081206442f48b11006a48f48be82dd1eb6177413c82a910fa03ac17b83370c2e1c7430c812d033a445c87f8097128a19744f6412d821606442f48f5b01f20aa443e87c502222c443b6915f006a48f48be82dd021b06c46bd85fb012d042e07c80350f8a03ac086887d1532437438e8619001a41ec88b810a821b1f141bf803501d6043457b8b19001a119c9a9410d8f8a00d407586bf001903e657d803515c6132c08680f9160a13643e282f7059e044403990bf00e104363e2870b1db649845824035806a043403787bf0e95043601a8a7d021a03ac16a8910821b00d407c870b1e16244401a8a7d039e03aa01ac7c500de03ac01a83a515ba498438e8619021232cc534410980de03ac47b907b222e0c4c56a40358f8a135c01a837f0bda2c4455c902b0c0217ac1ab84830386055c2fb848704ea0424548833b0a4a1f3c1508113223227da01acab9081e17ac1ab8553006903e6037874b01d63ff48768aff062e2ac2037c06f021a1f640868931021a01bc07585d705aa04b407c8a4d0e3242344d38fcb05c61c5c149860703562c9a096c06f01d60b540b181d70c89043608680eb00de1c6c154801280df1f1409e806f021a02240968b05080203ac2eb84190bf212ec49881471f923d2c0a186c30d8e269c32882df1eb649c44fb82f303024be44cf81bf20ee06c414a8e76825b03ac08685d70bc60bdc840905d0afe15e44c6939115fd01be09e80eb021a175c43e8345028e49842f183630e3a1abc30c806f0259051e08683bd15ed00d614085eb081e135c3c28f030fa600d209ec0eb021a175c54c837f099a178c85a857f0af2042e4b58a8b02161414588412d920a03ac2eb939f130e4e441da410d821a2bec200801715f6050c0968a831eb628e44f382f315f62c6404493210bc6)) (q (ReplayFast.packedGroup 6 0xfd2042c2e30b0e00942518057000a180426b845d010a19ec8de8073019a1a6a042c2e30c0242cc95482fd061e090c34d4025800e021425280251eb618041f580571f2a08b40078301060601f48f1887f01ce25544eb9339255e4ad42d583bb255501f6002805d00f6020460d400f806a1804003800507d6030c1ce933901e6039c2b68165051a0404184829100fa003a045c30100b900960428007094a015c30083eb004a001c00282fd1f2a085c061839d267200d407980e7028d00960428007094a015c00284b907d601040a5814903223e542f885ef079a004c01a923d05ba0c0c8a7928d00da019401291db207e036409892b51ada1dbc09a4085800e129402b80850116001c0a586010bd60892045c439000e18041f58a1f05fa085c2f58225022a01ec04080bf002e2274379830905061a0c0cb8e330a2e10ac10481dd0f6a014449d920e810b001c1f58f5b02264ce4079868c80fb168412a83eb0ede396202bc30500ad01e60038a1f000a021c03d8081009e01e202bc08b004e3f0c057830d097218041f5807d000e4b042529191143e0c2c02e828d0526006c03d92d3083e07cc02b85b680fb022c87e80271f3a3f0c05784b90c020fac2518035008e000c1f991b30312047c1858005004e0c34146829304fa09ec96980850b3a11740c785b700fa015a042c21710a2211c04783dd07b202142c183be811f112c4c0811901d616a2045c3eb09ae12e4041830b000e464407691130519020e18587470106128c5b080c9061a043c01a4083804e04dc25c8f9d0e6e180439f827d16c213a43a380c9019e3f0c186840f000a001c11292c103e616dc2c184690b3a0c1403cc217012101d600293390cbe391495680dc80e30fb42658670804f0c14009c8d300e205240a580131f86180c020830b22ee009c20a827920d248f43b6856d0ab203fc8c840718026234c185850e8027004c052405b879201c2009c8d3061245dc7ad906920e649440fe805b0b9a004c0b1402d805a00146d7813f0d3635841ce842518b218c48e4407180720e9c1f2405585ba0152034d1fd0946118202ac2e511a6003617280551eb6003492880a4801b01547ad82e5001a3f541879073102100367ad800d00aa053c020810b05ae001202acfc3000a3d6c00682e5061645dc469906920e648f4441850f03c6042c8c89213033206b42c0877300a9016e7ea8811061d015649b9380804715b4011405393e6156c72a404f80f6020400b8fc30f9500fe02582f71351008e1e78ba4804315b40564013800a0c244089171262645ec00b89830026041c1b9803e802f001406190b30145004e25188d2801b00844fc82f3149d001601a8013001a09e430180531eb60b74039819d04da1644027832915261c8438f871d0e46196c36b866d0d5e18643278017090a132c91e876d06220664011801104020b342d885b300aa01d409d804101ce04241fd814b094a15b40348139000a01c4088805b06f63ee40c38449060608c41f340718b22014c02588b307261ba2034c4bf079a0a7a02ac053002600347ad819d009e0ca4549871d0c320b7413c86030622008c008907b059a1db40cc923d0ae6457439086d70cc2196c2c8826d0bf2136442c84a3091e06442b692a9059617a40f185590a9e015445a8889259e23d202ac005085a140c0a2839311c5008e009800d1eb61db48af82790c060b74188923d002e01cc186830523663f0c3bf89af014e41a4469823324ce008c0fe822300aa056482a404f80260034462890902223d6c0ce82dd00e6014c00b84990eda23ec8af804f0cae06442f4892d0362182c1828d58809f004c00682790c060b741888f5b04da0674027801111320c3418282571d15004e02985eb002e004c30182791eb60b7491e876d0e9e199c346873f033a09b493881ef0716039c431805f020e470c18184bb00824a34036806509fa382c34b86a104ae221c44c877b1119014e00989331eb6067402980412551014e03487210cc21b5c02940699f1a230a02dc2f7213a01c2029c897033a014c40e88c280a70abc461404f808201d402d84d880630b04258402185f20bdc4db401d82a2001a005c2fb0195001e00e8031009e001c0058069004242cc02980790136020c1808072810712ec25e8407201e0fa4283839f02aa022c17e407980a6007425d84bd00ea002c0348021000e013c859839d19562084203900f07d211941d6815501060f4a00ec075009e001c01090b30c7a0e7400e40758062004a005c0310042023c00e807900ea170c0348021000e42cc02985070015023e00380750062008402790b3073a002c03cc5eb001901d6018802100a60f5c03a807905c6126a03ac04f0042026c1ce80690062001c8598053024618f429b84bd0742138c0014069800e013c22b4031800e42cc91e4021800e0084185830501650086003812f0062013c01085c3080e13ba010c053000e013c018812f08363f0c7ce87e100d20b0c18690b30236045c01080ef214606ec03a8249045e067410b8d1080eb0bfc3a34069a166208422b83e1145610cc08b8413097a006c0aa404f80a617240278069009200c2034cb4f009e0f2c5dc804f07d617242df8053121620842328037006a018c5da840b03b1013e301800700a6038441c897308362e0201bc4bd01a5001e0298069011e) (ReplayFast.packedGroup 6 0x26444d085a10e1900261828008802b003429a81db1e32212c145400d8bee0ce46964009800204cc18690b31f861dfc7f5802700120f1450f825d001a1f2c10b8eb6801b0004099830d1f8646d43bf8feb004e00240068f9d2582287c8c8825d02a21f2c170821707da083400e90550906005200ec3350f223a9416882aa801b42cc8978d81180a093c10b8263143e06dc752815f0431002600081331fd61dfc8598009001a015c25c919117f50036004800102663fac8d9877f236a42cc186850f097605dc0238423085a10442f78567055a1d6a004c027000204cc7f591b30efe0c3425e800d0012001c26b80468013002425f842d1f3a46cc01b84e9097a009c05c81331fd61dfc8da8fc321660c3450f805b0946097407182150f9600a40db8a73003a01c41f6852b045e26b200eceaf166639f475a83590125003625f8103097a42cc148821700920fb45fd8a1f029a128c12e804e800300e400e8001061a3e74013828d05261d1c2e285d1001a07fc0d5802b00764b4c451803115f210cc25c83f9248a0cd43f7801f258247d400184fb008e0624138811f045a00f402483ed17222584060815b189d012610683c1103100f61ca868707e616a2018c027051a17442e2838d04f609f41868601006212fc2c38f2704dd00c625a865f26721f54018403b800200ac00680270e8e00747e18f9d061a00545b987350bea11b406481770faa016c018c2171a8100ae1828000801b000418280390002009c10d801d25aa133410c90dd0e46186c2c78fc30b6e20dc17b84cd051a09ec2e885c50e8e0a4c969862f09fe1aac219815f097e015c7cb40018002003425f803d16c62ad48a380d1252200743008ba5008217bc258400d8072003400e8025006200f425184a5247a00aa018c3a707662eda015c601051a01f402e80f3264a2a14234878507922eda006c01d001a0044207800d002200741c084d7095d00365b1801d0c020e7401e8e45256212ac00e86010be200c400984b0800300f400e86010812003425c8b6315f210d403d832700020592006c03d003a00e4006802b094600ec5db91e9176e01fc4ce403b807200f4006802b0076007425184090c02012418785f102ca064c1608074809300f400e802b0946493c01c800d0076129c3ac8049051a0a4c42b92d2809308845b281ab1ae900ee9b48bb710c203f43ac402b805600f2006c03d001a00ae5b1914701a2007457c84090c0200c4187400d803a102401e8601001a15b42fa875900560c3c16082932582474a015c36f03c20a4c13d84ff013a14f402688a6801b007401e84a300560c0c0e0800d051a1714079807525a500ae01e83eb061e02248a391e90172383c57287b9099e00ac093803b054e19d47d68e3d084e393201ecbd9003a00f425f802503b100f601c8bd90cf6007420483670efa3ebc14685c5052600f407885f70eb213fc42b836f043e083c453853c807b19ec244848b0bea0f54072862c803b00f400e40398072012400ec28d247a172c2e285d1003a0544258867b09b212ec2418506809300e401ec305004e0a342e885c502a2001c3a3827b04fa3f0c26c805900e61e3c0248483238e1fbc25e850701ee0c9c1ec803c80e712ec04b40398c0200e403c80810cf60e7403989348103020c03c80390c0212942518f95256a02041ce853b1abe05ec045881e810701e401c860117b22d8c0088f95073a4ad40ab84ab00632f640b285f1006101e601c802721fa0a3413e83050b8a17441c68079096a4ce413f4079860a009c146827d21fa0c34041814d094601e2041c027051a09d418290fd015e3e7400182030106138422f86cd248a308c30c84b90f3e1e2c27d85230a220a645104083a1fa009c02b83ed041a05041598a171a9500e601c874715b22ae402dc4a3038620fc25f8b73010500e656c8ab9081e17ac30084a3022a00e450f822501be0a3413e808701020bf418180750bee145c2ce824c8073128c300801302920b0420e8039004a016c7114097811a0f1204ac9851c763d02048cbf30122054472784a31ca102460638e30806f180401b408589264b1a01ec64b244a16da012c035004a127c300803d0946015c00284b907d617d42f8816502d202b413d83af2182021418491050525021601e80250946015c300800507d602b4227839d0d3630041808776807b00d4016c025094600f401682dd0602000a016c025007a021424f84a300ae0e3c18080218c02135c18483eb003626f44df895507e20fcc2d0802d012207448db401b800a45f408e93250236006c88e80208123074434d83d9073a2f1c3bc8c4902da30fa016ce331c2638e40e885ef0506164c0168dee811f0c04009403d807a0094042805709ae128c0098303093e0fac048808f16dd024600280950c020fac048839d253616840478634812b00148be811d0236206c33d409198021684601808f8bde064201ec085004a128c2608057000a12e41c7860109ae01cc04783f312aa00f40e692d505ee163c30a87230c36193c26f8091015626ec34d830305fa300411685a905ae0b44535847314e902460c28183022205044b182d714e900f60028935132a38446af83d9073a025417e803d1c42274c62b824703a200a41148124811f001430083eb043624d44ca8955073a025443587fb13a6275c1ae81d10b0a))) (q (q (ReplayFast.packedGroup 5 0xaf4009400980020a1400485eb09520542004c00122fa0c2c180936101f6030a000c017000242cc004800b0022001c240896d09b2007400683d9073a0f3c0138025097e041421680150bde227c1ba801f107616840154015802e002400580010022001c26c90b3090212844b6801d001a0e741e78027004a12fc21683d9020a0064435835d0ff621642d2875b102a02c40198015042e0bf4170899507060fcc06d8822803b17c400e400d800242cc0058009002e00444dd800712da1a6c181802b03a20bf42ce822d09b212044aa8031054e27c41e38675201226144f4802f1f5a02e405d84ad073600341a54011a1661e84073887f267200a400883a31c4e02d42f885f50e6213b4152830300de12740ef402981ce4ce443f90b32262407c4aa92b5255e030c955830305fa16ac11680c0802f0004859800b0012005c0738151267200b4207901f0051005e00b85eb000242cc00480070902216400e83c70ec900b600090b30012002c07381512672135c95840178012002c00b830f05fa08b42f58001216600b4003848110b200744aa876507b200c649a8c011376263c5fe81d10b520a9c0ff82d105ae19d410d87f70fe628d2016c0012166002c00480e702a24ce420784d7005317ac958801d254d005e00090b30012002c181802901ce21fc99c80fb002d00a618185eb2166025c003869b003a21641ec8764803b44c431b860101d1002e00580090c0600048598f5b00260c0c00e82790cce054c226895500da01940168041207e220c91381910f760f0c02f80bb0bee00a493893932562389c27e834f0d2e018404f8e1900c228a404a402d8016007413c81ee803b09e400580090c0600040a98011003a0644014c4231781007600580090002180c0a98011000e21640c8400b8012180c00085c50bd617a42f885ef20ae45f44aa801d00d601940de801300520c0c165800b005607c4837893514e61c144dd80bb10d6007c41183610536027c7f04029801217ac2e290570bd2007403581bd00ca17c4008800122fa17bc3018069008240fc408922714e602ec9558029010900760008009003a453c01685ef0be200342f58011085a45f42e290570c0601a4009830305da010c5bb8b6e805b17ac2f880110b8a180c034804110c640ac948401d801217ac2f88011000245f42e290570bde17a402a8603058e44fc1658007060615642b0856b03fa07c426084d9110600ac00e801f036602640168e52805730041ce89d2803b168400e850313e210b41cc8027970a388a00ec59f0b4206fc0d68991003a019c12b825f1e362cf413287ad0ff60754435401f9b7a278c715401d828a) (ReplayFast.packedGroup 3 0xf3c3e784870d3500360048ab8801700240038001097612f420c830909b210e403191c7080e1ed41d083af00a62d5c7fa855706ba07447d5847c801300041808013143e05443d0800106120024185800b08ae2a147ea8f95152240b43da806b0bd6103c04382830f962cec4ff82171c06333c0288c8f017a37e2005c0010616004c0a887a105c60c2400481210016030c99c80f301ea064c0a1828f0ada003c2f484a71e3202440b381c907960f444178011054e19d40068fad1672011412f804a8023058470d400d869a392c1d0911a8017000418580130612407c1d181510956407c3d0933901e6008a004c0010012)) (q (ReplayFast.packedGroup 2 0xfb4010400f811e0002006c12d000d002e0058009000e127c300800105c60c04469800d001e0094008801b0121004600082cf0012001c260830111a6000c0058601001a003c01284e10d9a1864288867d09720b8c32083cf0abe402c6c3803f02e203149b78a9a801f0024003800300ee157c02483ed16ae) (ReplayFast.packedGroup 1 0x2803500020c2c0018009060204a4004808d000700041858009000e000400590b310b20034171800f0d0617ac26c801d0602000c34d83cf0122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27460 : (runProg 6 (evenMask 217) (s27460,get4 s27460 0) p27460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h16 h46 h64 h78 h79 h90 h91 h96 h103 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u92 := (R u124 (R u96 (R u90 Z1433 90) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s27460 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4478,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1087,(R Z5423 u91 91),Z1087,Z1087⟩,⟨(R u57 Z2089 57),Z6592,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7424 u16 16),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4730 u126 126) u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1280 121),(R Z5567 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2268 u60 60),Z6848,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3595,Z7602,Z3595,Z3595⟩⟩,⟨⟨(R Z466 u26 26),(R Z4870 u78 78),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5828 u120 120),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2605,(R Z7031 u46 46),Z2605,Z2605⟩,Z3847⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R Z5156 u127 127),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨(R u117 Z1905 117),(R Z6236 u16 16),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2763 53),Z7235,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4582 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1123,(R (R Z5471 u91 91) u126 126),Z1123,Z1123⟩,⟨Z2166,(R Z6676 u46 46),Z2166,Z2166⟩,⟨Z3351,(R Z7446 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z270,(R Z4774 u78 78),Z270,Z270⟩,⟨Z1367,(R Z5668 u120 120),Z1367,Z1367⟩,⟨Z2323,(R Z6902 u16 16),Z2323,Z2323⟩,⟨Z3677,(R (R Z7727 u46 46) u92 92),Z3677,Z3677⟩⟩,⟨⟨(R u4 Z548 4),(R Z4889 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1729,(R (R Z5859 u120 120) u127 127),Z1729,Z1729⟩,⟨Z2663,(R (R Z7078 u16 16) u46 46),Z2663,Z2663⟩,Z3884⟩,⟨⟨Z897,(R Z5185 u126 126),Z897,Z897⟩,⟨Z1961,(R Z6316 u16 16),Z1961,Z1961⟩,⟨Z2878,Z7280,Z2878,Z2878⟩,Z4230⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4629,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1163,(R (R Z5495 u91 91) u120 120),Z1163,Z1163⟩,⟨Z2207,Z6750,Z2207,Z2207⟩,⟨Z3422,(R Z7465 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1485,Z5762,Z1485,Z1485⟩,⟨Z2401,(R Z6928 u46 46),Z2401,Z2401⟩,⟨Z3735,(R Z7792 u46 46),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z602 15),(R Z5066 u112 112),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u103 Z1792 103),Z6002,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u53 Z2722 53),(R Z7141 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R Z4016 u78 78)⟩,⟨⟨Z970,Z5227,Z970,Z970⟩,⟨(R u103 Z2004 103),Z6370,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u121 Z2936 121),Z7320,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4349 u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4678 u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1203 u32 32),Z5543,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2233,(R (R Z6789 u16 16) u46 46),Z2233,Z2233⟩,⟨Z3540,Z7492,Z3540,Z3540⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4842 u78 78) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1531 90),(R Z5789 u112 112),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6962,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3792⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z5105,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R u4 Z1838 4),Z6138,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),(R Z7193 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4130 u91 91)⟩,⟨⟨(R u68 Z1015 68),Z5286,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2025 103),Z6482,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z3011 57),Z7365,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4394 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4496,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1101,(R (R Z5429 u91 91) u126 126),Z1101,Z1101⟩,⟨(R u121 Z2115 121),(R Z6614 u46 46),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7429 u16 16),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4758 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u90 Z1331 90),Z5572,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u124 Z2282 124),Z6853,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3613,Z7643,Z3613,Z3613⟩⟩,⟨⟨Z493,(R (R Z4875 u78 78) u127 127),Z493,Z493⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5838 u112 112),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2611 u122 122),Z7047,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3868⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z5164 u127 127),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6260,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R (R Z2805 u120 120) u126 126),(R (R Z7244 u46 46) u92 92),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩,(R Z4186 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4594 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1127,(R Z5476 u91 91),Z1127,Z1127⟩,⟨Z2175,(R Z6694 u46 46),Z2175,Z2175⟩,⟨Z3357,(R Z7450 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R Z280 u78 78),(R Z4778 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1447,Z5674,Z1447,Z1447⟩,⟨Z2332,Z6910,Z2332,Z2332⟩,⟨Z3696,(R Z7750 u46 46),Z3696,Z3696⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4894 u78 78) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1744,(R (R Z5868 u126 126) u127 127),Z1744,Z1744⟩,⟨Z2669,(R Z7091 u46 46),Z2669,Z2669⟩,(R Z3977 u78 78)⟩,⟨⟨(R u90 Z905 90),(R (R Z5192 u126 126) u127 127),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1965,(R Z6324 u16 16),Z1965,Z1965⟩,⟨(R Z2884 u64 64),(R Z7295 u16 16),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4653 u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1176,(R (R Z5502 u91 91) u127 127),Z1176,Z1176⟩,⟨Z2215,(R Z6764 u16 16),Z2215,Z2215⟩,⟨Z3456,(R (R Z7470 u16 16) u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z365 68),(R Z4816 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1497,(R Z5767 u127 127),Z1497,Z1497⟩,⟨Z2407,(R Z6934 u16 16),Z2407,Z2407⟩,⟨Z3756,(R Z7812 u46 46),Z3756,Z3756⟩⟩,⟨⟨Z644,(R Z5088 u91 91),Z644,Z644⟩,⟨(R u103 Z1808 103),Z6020,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2729 53),Z7176,(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R u4 Z980 4),(R Z5231 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2009 103),(R Z6406 u92 92),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2940 121),(R Z7339 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4362 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4690 u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1211,(R Z5547 u120 120),Z1211,Z1211⟩,⟨Z2238,Z6799,Z2238,Z2238⟩,⟨Z3550,(R Z7567 u92 92),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4847 u78 78) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u15 Z1565 15),(R (R Z5798 u112 112) u120 120),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6976,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3803⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z5110,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u68 Z1854 68),(R Z6174 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),(R Z7197 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z4142⟩,⟨⟨(R u53 Z1038 53),(R (R Z5296 u112 112) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2029 103),(R Z6498 u92 92),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7392 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4508 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,(R Z5448 u91 91),Z1113,Z1113⟩,⟨(R u121 Z2123 121),Z6634,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3233 u64 64),(R (R Z7434 u16 16) u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z248,(R Z4762 u78 78),Z248,Z248⟩,⟨(R (R u90 Z1339 90) u122 122),(R Z5577 u120 120),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2310,(R Z6878 u46 46),Z2310,Z2310⟩,⟨Z3637,(R Z7688 u92 92),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4879 u78 78) u120 120),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1659,(R (R Z5843 u112 112) u120 120),Z1659,Z1659⟩,⟨Z2635,Z7062,Z2635,Z2635⟩,Z3876⟩,⟨⟨(R u65 Z843 65),(R Z5173 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,(R Z6294 u16 16),Z1925,Z1925⟩,⟨(R u53 Z2810 53),Z7259,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4200⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4604,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,(R Z5482 u91 91),Z1135,Z1135⟩,⟨(R Z2185 u122 122),Z6722,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3375,(R Z7455 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u103 Z311 103),(R (R Z4799 u78 78) u91 91),(R u103 Z311 103),(R u103 Z311 103)⟩,⟨Z1469,(R Z5683 u120 120),Z1469,Z1469⟩,⟨Z2344,Z6914,Z2344,Z2344⟩,⟨Z3722,(R Z7772 u46 46),Z3722,Z3722⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1755,Z5962,Z1755,Z1755⟩,⟨(R Z2692 u60 60),Z7112,(R Z2692 u60 60),(R Z2692 u60 60)⟩,(R (R Z3989 u78 78) u91 91)⟩,⟨⟨Z935,(R (R Z5215 u91 91) u112 112),Z935,Z935⟩,⟨Z1969,(R Z6332 u16 16),Z1969,Z1969⟩,⟨(R u57 Z2917 57),(R Z7299 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4660 u112 112) u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1180,Z5522,Z1180,Z1180⟩,⟨Z2221,(R Z6775 u46 46),Z2221,Z2221⟩,⟨Z3467,(R Z7476 u16 16),Z3467,Z3467⟩⟩,⟨⟨(R u68 Z372 68),(R Z4820 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1508,(R (R Z5772 u112 112) u126 126),Z1508,Z1508⟩,⟨(R u15 Z2414 15),(R Z6938 u16 16),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3762,(R Z7849 u46 46),Z3762,Z3762⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z5094 u91 91),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u4 Z1825 4),Z6054,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),Z7183,(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R (R Z4041 u78 78) u126 126)⟩,⟨⟨(R u4 Z987 4),Z5249,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2013 103),Z6442,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u121 Z2944 121),Z7353,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4374⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4704 u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1222 96),Z5553,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2242,Z6820,Z2242,Z2242⟩,⟨Z3581,(R Z7578 u92 92),Z3581,Z3581⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4861 u78 78) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u15 Z1569 15),(R Z5803 u120 120),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2560,(R Z6997 u46 46),Z2560,Z2560⟩,Z3827⟩,⟨⟨(R u15 Z719 15),Z5129,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1862 68),Z6194,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2754 53),Z7217,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4161 u112 112)⟩,⟨⟨(R u117 Z1058 117),(R Z5303 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2047,(R Z6524 u92 92),Z2047,Z2047⟩,⟨(R u128 (R u124 Z3084 124) 128),(R (R Z7407 u16 16) u46 46),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩,(R Z4408 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4569,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1117,(R Z5465 u91 91),Z1117,Z1117⟩,⟨Z2136,Z6654,Z2136,Z2136⟩,⟨Z3331,(R (R (R Z7440 u16 16) u46 46) u92 92),Z3331,Z3331⟩⟩,⟨⟨Z254,(R (R Z4767 u78 78) u127 127),Z254,Z254⟩,⟨Z1347,(R (R Z5583 u120 120) u127 127),Z1347,Z1347⟩,⟨(R Z2319 u46 46),Z6889,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3645,(R (R Z7708 u46 46) u92 92),Z3645,Z3645⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4884 u78 78) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1694 65),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,(R Z7072 u16 16),Z2659,Z2659⟩,Z3880⟩,⟨⟨Z864,(R Z5179 u120 120),Z864,Z864⟩,⟨(R Z1949 u46 46),(R (R Z6308 u16 16) u92 92),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7263,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z4218⟩⟩,⟨⟨⟨Z88,(R Z4616 u126 126),Z88,Z88⟩,⟨Z1153,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1153,Z1153⟩,⟨Z2189,(R Z6737 u92 92),Z2189,Z2189⟩,⟨Z3413,(R Z7459 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z334,(R (R Z4805 u78 78) u91 91),Z334,Z334⟩,⟨Z1473,(R Z5698 u120 120),Z1473,Z1473⟩,⟨Z2379,Z6920,Z2379,Z2379⟩,⟨Z3729,Z7784,Z3729,Z3729⟩⟩,⟨⟨(R Z595 u92 92),Z5061,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1763,Z5982,Z1763,Z1763⟩,⟨(R u124 Z2706 124),Z7132,(R u124 Z2706 124),(R u124 Z2706 124)⟩,(R Z3996 u78 78)⟩,⟨⟨Z966,(R (R Z5221 u91 91) u127 127),Z966,Z966⟩,⟨Z1973,(R Z6340 u16 16),Z1973,Z1973⟩,⟨(R u57 Z2926 57),(R (R Z7303 u16 16) u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4670 u112 112) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1189,Z5527,Z1189,Z1189⟩,⟨Z2226,(R Z6784 u16 16),Z2226,Z2226⟩,⟨Z3503,(R Z7481 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4825 u78 78) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z5779 u120 120),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R Z6942 u16 16) u46 46),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3780⟩,⟨⟨Z657,(R (R Z5098 u91 91) u120 120),Z657,Z657⟩,⟨(R u4 Z1833 4),(R Z6088 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R Z7189 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4046 u78 78) u127 127)⟩,⟨⟨(R u68 Z1002 68),Z5269,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2021 103),Z6466,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2954 57),Z7359,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4388⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4714 u120 120) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5559 u112 112),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2263 u60 60),(R (R Z6835 u46 46) u92 92),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3587,(R Z7586 u92 92),Z3587,Z3587⟩⟩,⟨⟨Z440,(R (R Z4866 u78 78) u126 126),Z440,Z440⟩,⟨(R u15 Z1573 15),(R (R Z5816 u126 126) u127 127),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2585,(R Z7005 u46 46),Z2585,Z2585⟩,Z3833⟩,⟨⟨(R u15 Z723 15),Z5149,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u53 Z1877 53),Z6206,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2758 53),(R Z7223 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z4169⟩,⟨⟨(R u117 Z1065 117),(R (R Z5312 u126 126) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2057 103),(R Z6554 u46 46),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7414 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R Z4416 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4480,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1088,(R (R Z5424 u91 91) u112 112),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z6602,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7425 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4751 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u90 Z1319 90),(R (R Z5568 u112 112) u120 120),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u124 Z2271 124),Z6850,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3596,(R Z7619 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R u90 Z476 90),(R Z4871 u78 78),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5833 u120 120) u126 126),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2607 u122 122),(R Z7038 u16 16),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3854⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R Z5158 u112 112),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R u117 Z1907 117),Z6242,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2785 117),(R Z7238 u92 92),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4181 u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4584 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,(R (R Z5472 u91 91) u127 127),Z1124,Z1124⟩,⟨Z2169,Z6678,Z2169,Z2169⟩,⟨Z3352,(R Z7447 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R Z275 u78 78),(R Z4775 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5670 u126 126),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2325,Z6904,Z2325,Z2325⟩,⟨Z3679,Z7735,Z3679,Z3679⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4890 u78 78) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1734,(R (R Z5862 u126 126) u127 127),Z1734,Z1734⟩,⟨Z2665,(R Z7079 u16 16),Z2665,Z2665⟩,Z3885⟩,⟨⟨(R u90 Z899 90),(R Z5186 u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1962,(R Z6318 u16 16),Z1962,Z1962⟩,⟨(R Z2880 u64 64),(R Z7283 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4232⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4634 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1165,(R (R Z5497 u91 91) u126 126),Z1165,Z1165⟩,⟨Z2210,Z6754,Z2210,Z2210⟩,⟨Z3430,(R Z7466 u16 16),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1487,Z5763,Z1487,Z1487⟩,⟨Z2402,Z6929,Z2402,Z2402⟩,⟨Z3737,Z7803,Z3737,Z3737⟩⟩,⟨⟨(R u15 Z603 15),Z5067,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u103 Z1797 103),Z6006,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2724 53),Z7142,(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R Z4020 u78 78)⟩,⟨⟨(R u4 Z973 4),(R Z5228 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2005 103),Z6374,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u121 Z2937 121),Z7323,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4354 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4680 u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1208 u32 32),(R Z5544 u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2235,(R Z6790 u16 16),Z2235,Z2235⟩,⟨Z3543,(R Z7513 u92 92),Z3543,Z3543⟩⟩,⟨⟨(R u1 Z398 1),(R Z4843 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u90 Z1537 90) 96),(R Z5792 u120 120),(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨Z2507,Z6968,Z2507,Z2507⟩,Z3795⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z5106,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u68 Z1848 68),Z6160,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R Z7194 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z4133⟩,⟨⟨Z1023,(R Z5292 u112 112),Z1023,Z1023⟩,⟨(R u103 Z2026 103),Z6484,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z3012 57),(R Z7366 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4396 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4498 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,(R (R Z5430 u91 91) u127 127),Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z6618,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7430 u16 16) u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z225,(R Z4759 u78 78),Z225,Z225⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),(R Z5573 u120 120),(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨(R u124 Z2284 124),Z6857,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3620,(R Z7656 u46 46),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4876 u78 78) u112 112),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5839 u112 112) u120 120),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2613,(R Z7053 u16 16),Z2613,Z2613⟩,Z3873⟩,⟨⟨Z811,Z5166,Z811,Z811⟩,⟨(R u117 Z1914 117),Z6262,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2806,Z7248,Z2806,Z2806⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4596 u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1128,(R (R Z5477 u91 91) u120 120),Z1128,Z1128⟩,⟨Z2177,Z6704,Z2177,Z2177⟩,⟨Z3359,(R Z7451 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z281,(R (R Z4780 u78 78) u120 120),Z281,Z281⟩,⟨Z1450,(R Z5676 u120 120),Z1450,Z1450⟩,⟨Z2334,Z6911,Z2334,Z2334⟩,⟨Z3710,(R Z7759 u46 46),Z3710,Z3710⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4896 u78 78) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1746,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1746,Z1746⟩,⟨Z2672,Z7095,Z2672,Z2672⟩,(R Z3980 u78 78)⟩,⟨⟨(R u90 Z908 90),(R Z5208 u91 91),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1966,(R Z6326 u16 16),Z1966,Z1966⟩,⟨(R Z2885 u64 64),(R (R Z7296 u16 16) u92 92),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4656 u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1177,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1177,Z1177⟩,⟨Z2216,(R Z6768 u92 92),Z2216,Z2216⟩,⟨Z3460,(R Z7472 u16 16),Z3460,Z3460⟩⟩,⟨⟨(R u68 Z366 68),(R Z4817 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1498,(R Z5768 u112 112),Z1498,Z1498⟩,⟨(R u15 Z2408 15),(R (R Z6935 u16 16) u92 92),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3758,(R Z7833 u46 46),Z3758,Z3758⟩⟩,⟨⟨Z645,(R Z5090 u91 91),Z645,Z645⟩,⟨Z1815,Z6040,Z1815,Z1815⟩,⟨(R u53 Z2731 53),Z7178,(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R Z4026 u78 78)⟩,⟨⟨(R u4 Z982 4),(R Z5233 u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2010 103),Z6410,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u121 Z2941 121),(R Z7343 u92 92),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4366 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4692 u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1213 96),(R Z5549 u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2239,Z6806,Z2239,Z2239⟩,⟨Z3551,Z7568,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4848 u78 78) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1566,(R (R Z5800 u112 112) u126 126),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6979,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3806⟩,⟨⟨(R u15 Z716 15),(R Z5111 u120 120),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1857 68),(R Z6176 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),(R (R Z7198 u16 16) u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4150⟩,⟨⟨(R u53 Z1043 53),(R (R Z5297 u112 112) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2030,(R Z6502 u92 92),Z2030,Z2030⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7399 u16 16),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4556,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R (R Z5450 u91 91) u120 120),Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R Z6638 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3234 u64 64),(R (R Z7435 u16 16) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z249,(R Z4763 u78 78),Z249,Z249⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),(R Z5579 u126 126),(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨Z2313,(R Z6879 u46 46),Z2313,Z2313⟩,⟨Z3641,(R Z7699 u92 92),Z3641,Z3641⟩⟩,⟨⟨Z517,(R (R Z4881 u78 78) u126 126),Z517,Z517⟩,⟨(R u1 Z1663 1),(R (R Z5845 u112 112) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,(R Z7064 u46 46),Z2639,Z2639⟩,Z3877⟩,⟨⟨(R u65 Z845 65),(R (R Z5174 u112 112) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,(R Z6298 u16 16),Z1928,Z1928⟩,⟨(R u53 Z2817 53),Z7260,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4206⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4606 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1137,(R (R Z5484 u91 91) u120 120),Z1137,Z1137⟩,⟨(R Z2186 u122 122),(R Z6727 u46 46),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3380,(R Z7456 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4801 u78 78) u91 91),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1470,(R Z5686 u127 127),Z1470,Z1470⟩,⟨Z2345,Z6915,Z2345,Z2345⟩,⟨Z3725,Z7773,Z3725,Z3725⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1760,Z5966,Z1760,Z1760⟩,⟨(R u124 Z2694 124),(R Z7118 u92 92),(R u124 Z2694 124),(R u124 Z2694 124)⟩,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨Z938,(R Z5216 u91 91),Z938,Z938⟩,⟨Z1970,(R (R Z6334 u16 16) u46 46),Z1970,Z1970⟩,⟨(R u57 Z2918 57),(R Z7300 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4665 u112 112) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1181,Z5523,Z1181,Z1181⟩,⟨Z2222,(R Z6781 u16 16),Z2222,Z2222⟩,⟨Z3489,(R Z7477 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z373 68),(R Z4821 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1509,(R (R Z5773 u112 112) u127 127),Z1509,Z1509⟩,⟨(R u15 Z2417 15),(R Z6939 u16 16),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3763⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5095 u91 91) u112 112),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u4 Z1827 4),Z6070,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),(R Z7184 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R (R Z4042 u78 78) u126 126)⟩,⟨⟨(R u4 Z989 4),Z5252,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2016 103),(R Z6450 u92 92),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7356,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩,Z4376⟩⟩,⟨⟨⟨Z175,(R Z4705 u127 127),Z175,Z175⟩,⟨(R Z1231 u120 120),Z5554,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2243,Z6821,Z2243,Z2243⟩,⟨Z3583,(R Z7579 u92 92),Z3583,Z3583⟩⟩,⟨⟨(R u65 Z430 65),(R Z4862 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u15 Z1570 15),(R Z5806 u127 127),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2576,Z7001,Z2576,Z2576⟩,Z3828⟩,⟨⟨(R u15 Z720 15),Z5132,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1863 68),Z6198,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2755 53),Z7218,(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4162 u112 112)⟩,⟨⟨(R u117 Z1059 117),(R Z5306 u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2050,(R Z6526 u92 92),Z2050,Z2050⟩,⟨(R u124 Z3086 124),(R Z7411 u16 16),(R u124 Z3086 124),(R u124 Z3086 124)⟩,(R Z4413 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1118,(R (R Z5466 u91 91) u112 112),Z1118,Z1118⟩,⟨Z2151,(R Z6658 u46 46),Z2151,Z2151⟩,⟨Z3337,(R (R Z7441 u16 16) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z257,(R (R Z4769 u78 78) u91 91),Z257,Z257⟩,⟨Z1349,(R (R Z5586 u126 126) u127 127),Z1349,Z1349⟩,⟨(R Z2320 u46 46),Z6892,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3651,(R (R Z7719 u46 46) u92 92),Z3651,Z3651⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4885 u78 78) u112 112) u120 120),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u65 Z1700 65),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,(R Z7073 u16 16),Z2660,Z2660⟩,Z3881⟩,⟨⟨(R Z885 u26 26),(R Z5181 u126 126),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1950 u46 46),(R Z6310 u16 16),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2845 117),(R Z7268 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4222⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4618 u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1155,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1155,Z1155⟩,⟨Z2194,Z6739,Z2194,Z2194⟩,⟨Z3415,(R Z7461 u16 16),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1475,(R (R Z5704 u120 120) u127 127),Z1475,Z1475⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),Z6923,(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3730,Z7788,Z3730,Z3730⟩⟩,⟨⟨Z599,Z5063,Z599,Z599⟩,⟨Z1765,(R Z5986 u92 92),Z1765,Z1765⟩,⟨(R u124 Z2707 124),(R Z7133 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,(R Z4004 u78 78)⟩,⟨⟨(R Z967 u91 91),Z5223,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1974,(R Z6342 u16 16),Z1974,Z1974⟩,⟨(R u57 Z2928 57),(R Z7304 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4672 u112 112) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1192,(R Z5528 u120 120),Z1192,Z1192⟩,⟨Z2228,(R Z6785 u16 16),Z2228,Z2228⟩,⟨Z3531,(R (R Z7483 u16 16) u46 46),Z3531,Z3531⟩⟩,⟨⟨Z384,(R Z4839 u78 78),Z384,Z384⟩,⟨(R (R Z1526 u26 26) u32 32),(R (R Z5784 u120 120) u126 126),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨Z2459,(R Z6943 u16 16),Z2459,Z2459⟩,Z3786⟩,⟨⟨Z658,(R (R Z5100 u91 91) u126 126),Z658,Z658⟩,⟨(R u4 Z1834 4),Z6092,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),(R Z7190 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R u68 Z1006 68),(R Z5270 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2022 103),Z6470,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2972 u26 26) u60 60),Z7362,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩,Z4389⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4716 u120 120) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5561,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2265 u60 60),Z6839,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3589,Z7588,Z3589,Z3589⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4867 u78 78) u127 127),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u96 Z1581 96),(R (R Z5819 u112 112) u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2598,Z7006,Z2598,Z2598⟩,Z3837⟩,⟨⟨(R u15 Z724 15),(R Z5150 u112 112),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u53 Z1879 53),Z6214,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),Z7224,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z4170⟩,⟨⟨(R u117 Z1067 117),(R Z5419 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2060 103),Z6560,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7419 u16 16) u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4417 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4490,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1090,(R Z5425 u91 91),Z1090,Z1090⟩,⟨(R u57 Z2102 57),Z6606,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7427 u16 16),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4753 u78 78) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u90 Z1320 90),(R (R Z5570 u112 112) u126 126),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u124 Z2276 124),Z6851,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3601,Z7620,Z3601,Z3601⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z4872 u78 78) u120 120),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5834 u120 120) u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2608 u122 122),Z7043,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3861⟩,⟨⟨(R (R u15 Z730 15) u16 16),Z5159,(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6250 u92 92),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2786 117),(R Z7239 u92 92),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4182 u126 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4586 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,(R (R Z5474 u91 91) u112 112),Z1125,Z1125⟩,⟨Z2171,Z6680,Z2171,Z2171⟩,⟨Z3353,(R Z7448 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R Z276 u78 78),(R Z4776 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5671 u127 127),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2328,Z6905,Z2328,Z2328⟩,⟨Z3691,(R Z7737 u46 46),Z3691,Z3691⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4892 u78 78) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1736,(R (R Z5864 u120 120) u126 126),Z1736,Z1736⟩,⟨Z2666,(R Z7080 u16 16),Z2666,Z2666⟩,Z3886⟩,⟨⟨(R u90 Z901 90),(R (R Z5188 u120 120) u126 126),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1963,(R Z6320 u16 16),Z1963,Z1963⟩,⟨(R Z2881 u64 64),(R Z7287 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4233⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4642 u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1169,(R (R Z5498 u91 91) u127 127),Z1169,Z1169⟩,⟨Z2212,Z6755,Z2212,Z2212⟩,⟨Z3451,(R Z7468 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1495,(R Z5764 u120 120),Z1495,Z1495⟩,⟨Z2404,Z6930,Z2404,Z2404⟩,⟨Z3739,Z7806,Z3739,Z3739⟩⟩,⟨⟨Z609,(R Z5069 u120 120),Z609,Z609⟩,⟨(R u103 Z1802 103),Z6010,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2725 53),(R Z7167 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R (R Z4022 u78 78) u112 112)⟩,⟨⟨(R u4 Z976 4),Z5229,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2007 103),(R Z6386 u46 46),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u121 Z2938 121),Z7334,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4356 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4686 u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1209,Z5545,Z1209,Z1209⟩,⟨Z2236,(R Z6791 u16 16),Z2236,Z2236⟩,⟨Z3546,(R Z7527 u46 46),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z415 65),(R Z4844 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,(R Z5795 u127 127),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6972,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3799⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z5108 u112 112),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u68 Z1851 68),Z6170,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),(R Z7195 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4134⟩,⟨⟨(R u53 Z1027 53),(R Z5293 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2027 103),Z6486,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z3014 57),Z7367,(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4500 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,(R Z5444 u91 91),Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z6620,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3183 u46 46),(R Z7431 u16 16),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z228,(R Z4760 u78 78),Z228,Z228⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R Z5575 u126 126),(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨(R Z2290 u112 112),Z6861,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3633,Z7657,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z500 15),(R Z4877 u78 78),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5841 u112 112) u126 126),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2623,(R Z7057 u92 92),Z2623,Z2623⟩,Z3874⟩,⟨⟨(R u1 Z814 1),(R Z5168 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1917 117),(R Z6280 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2807 53),Z7251,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4197⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4600,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1129,(R (R Z5479 u91 91) u126 126),Z1129,Z1129⟩,⟨Z2180,(R Z6716 u16 16),Z2180,Z2180⟩,⟨Z3372,(R Z7453 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4782 u78 78) u126 126),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1453,(R Z5678 u126 126),Z1453,Z1453⟩,⟨Z2336,Z6912,Z2336,Z2336⟩,⟨Z3716,(R Z7763 u46 46),Z3716,Z3716⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4897 u78 78) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1749,Z5954,Z1749,Z1749⟩,⟨Z2673,Z7098,Z2673,Z2673⟩,(R Z3982 u78 78)⟩,⟨⟨Z913,(R Z5210 u91 91),Z913,Z913⟩,⟨Z1967,(R Z6328 u16 16),Z1967,Z1967⟩,⟨(R u57 Z2914 57),(R Z7297 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4249 u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4657 u112 112) u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1178,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1178,Z1178⟩,⟨Z2217,Z6770,Z2217,Z2217⟩,⟨Z3462,(R Z7474 u16 16),Z3462,Z3462⟩⟩,⟨⟨(R u68 Z367 68),(R Z4818 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1499,(R Z5769 u112 112),Z1499,Z1499⟩,⟨(R u15 Z2411 15),(R Z6936 u16 16),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3759,Z7835,Z3759,Z3759⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5092 u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1818,(R Z6042 u16 16),Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z7179,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4029 u78 78)⟩,⟨⟨(R u4 Z984 4),(R Z5234 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2011 103),Z6414,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u121 Z2942 121),(R Z7344 u92 92),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4368 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4693 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1216 96),(R Z5550 u127 127),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2240,Z6809,Z2240,Z2240⟩,⟨Z3575,Z7575,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z424 65),(R Z4859 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u15 Z1567 15),(R (R Z5801 u112 112) u127 127),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6983 u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3823⟩,⟨⟨(R u15 Z717 15),(R Z5114 u127 127),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1859 68),Z6182,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2752 117),(R Z7199 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4154⟩,⟨⟨(R u117 Z1053 117),(R Z5299 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2044,(R Z6506 u92 92),Z2044,Z2044⟩,⟨(R u121 Z3039 121),(R (R Z7400 u16 16) u92 92),(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4562 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1115,(R (R Z5452 u91 91) u126 126),Z1115,Z1115⟩,⟨(R u121 Z2126 121),Z6642,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3235 u64 64),(R (R Z7438 u16 16) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z250,(R (R Z4764 u78 78) u120 120),Z250,Z250⟩,⟨Z1344,(R Z5580 u127 127),Z1344,Z1344⟩,⟨(R Z2316 u46 46),(R Z6886 u16 16),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3642,(R (R Z7701 u46 46) u92 92),Z3642,Z3642⟩⟩,⟨⟨Z523,(R (R Z4882 u78 78) u127 127),Z523,Z523⟩,⟨(R u1 Z1672 1),(R (R Z5846 u112 112) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,(R Z7070 u16 16),Z2645,Z2645⟩,Z3878⟩,⟨⟨(R u65 Z851 65),(R (R Z5176 u112 112) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R Z6302 u16 16),Z1937,Z1937⟩,⟨(R u53 Z2819 53),(R Z7261 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4214⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4608 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1146,(R (R Z5487 u91 91) u127 127),Z1146,Z1146⟩,⟨(R Z2187 u122 122),(R Z6733 u16 16),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3382,(R (R Z7457 u16 16) u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4803 u78 78) u91 91),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1471,(R (R Z5689 u112 112) u120 120),Z1471,Z1471⟩,⟨Z2346,(R Z6917 u16 16),Z2346,Z2346⟩,⟨Z3726,Z7782,Z3726,Z3726⟩⟩,⟨⟨(R u68 Z587 68),(R Z5058 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1761,(R Z5970 u16 16),Z1761,Z1761⟩,⟨(R u124 Z2700 124),(R Z7119 u92 92),(R u124 Z2700 124),(R u124 Z2700 124)⟩,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨Z950,(R (R Z5218 u91 91) u120 120),Z950,Z950⟩,⟨Z1971,(R (R Z6336 u16 16) u46 46),Z1971,Z1971⟩,⟨(R u57 Z2921 57),(R Z7301 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4666 u112 112) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1182,(R Z5525 u112 112),Z1182,Z1182⟩,⟨Z2224,(R (R Z6782 u16 16) u92 92),Z2224,Z2224⟩,⟨Z3491,(R (R Z7479 u16 16) u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4822 u78 78) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1510,(R Z5775 u120 120),Z1510,Z1510⟩,⟨(R u15 Z2420 15),(R Z6940 u16 16),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3776⟩,⟨⟨(R Z650 u78 78),(R Z5096 u91 91),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u4 Z1828 4),Z6078,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z7185,(R u117 Z2739 117),(R u117 Z2739 117)⟩,(R (R Z4043 u78 78) u126 126)⟩,⟨⟨(R u4 Z990 4),(R Z5257 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2018 103),Z6454,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z2951 57),Z7357,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4382⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4708 u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,(R Z5557 u126 126),Z1235,Z1235⟩,⟨Z2247,(R Z6829 u92 92),Z2247,Z2247⟩,⟨Z3585,(R Z7582 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z431 65),(R Z4863 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1571,(R (R Z5812 u120 120) u126 126),Z1571,Z1571⟩,⟨Z2581,Z7003,Z2581,Z2581⟩,Z3829⟩,⟨⟨(R u15 Z721 15),(R Z5134 u120 120),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1865,Z6200,Z1865,Z1865⟩,⟨(R u53 Z2756 53),Z7220,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z4166⟩,⟨⟨(R u117 Z1062 117),(R (R Z5308 u120 120) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2052 u39 39),Z6534,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7412 u16 16) u92 92),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩,(R Z4414 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4574 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,(R Z5467 u91 91),Z1119,Z1119⟩,⟨(R Z2157 u46 46),Z6664,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3339,(R (R Z7442 u16 16) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z258,(R Z4770 u78 78),Z258,Z258⟩,⟨Z1358,Z5666,Z1358,Z1358⟩,⟨Z2321,(R Z6897 u46 46),Z2321,Z2321⟩,⟨Z3671,(R Z7720 u92 92),Z3671,Z3671⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4887 u78 78) u112 112) u126 126),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1706,(R Z5853 u120 120),Z1706,Z1706⟩,⟨Z2661,(R Z7076 u16 16),Z2661,Z2661⟩,Z3882⟩,⟨⟨Z891,(R Z5182 u127 127),Z891,Z891⟩,⟨Z1954,(R Z6312 u16 16),Z1954,Z1954⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7274 u46 46),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4620 u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1158,Z1158⟩,⟨Z2196,(R Z6744 u46 46),Z2196,Z2196⟩,⟨Z3417,(R Z7462 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4807 u78 78) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1476,(R Z5754 u112 112),Z1476,Z1476⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6926,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3732,Z7789,Z3732,Z3732⟩⟩,⟨⟨(R u15 Z600 15),Z5064,(R u15 Z600 15),(R u15 Z600 15)⟩,⟨(R Z1787 u39 39),Z5994,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2715 u120 120),Z7139,(R Z2715 u120 120),(R Z2715 u120 120)⟩,(R Z4010 u78 78)⟩,⟨⟨(R Z968 u91 91),Z5225,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1975,Z6354,Z1975,Z1975⟩,⟨(R u57 Z2929 57),(R Z7305 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4344 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4673,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1195,(R Z5530 u126 126),Z1195,Z1195⟩,⟨Z2230,(R Z6787 u16 16),Z2230,Z2230⟩,⟨Z3533,(R (R Z7484 u16 16) u46 46),Z3533,Z3533⟩⟩,⟨⟨Z387,(R Z4840 u78 78),Z387,Z387⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R Z5785 u120 120) u127 127),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6944 u16 16),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3787⟩,⟨⟨Z660,(R (R Z5101 u91 91) u127 127),Z660,Z660⟩,⟨(R u4 Z1836 4),(R Z6110 u16 16),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),(R (R Z7191 u16 16) u92 92),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z4122⟩,⟨⟨(R u68 Z1008 68),Z5271,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2023 103),Z6474,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2999,Z7363,Z2999,Z2999⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4718 u120 120) u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5562 u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2266 u60 60),Z6843,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3591,Z7599,Z3591,Z3591⟩⟩,⟨⟨Z462,(R Z4868 u78 78),Z462,Z462⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R Z5822 u112 112) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨Z2599,Z7007,Z2599,Z2599⟩,Z3840⟩,⟨⟨(R u15 Z725 15),Z5151,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6222,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2761 53),Z7229,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4173 u120 120)⟩,⟨⟨(R u117 Z1069 117),(R Z5421 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6570,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7421 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R Z4418 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4493,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1099,(R (R Z5427 u91 91) u120 120),Z1099,Z1099⟩,⟨(R u121 Z2112 121),Z6610,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3180 u64 64),(R Z7428 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4756 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u90 Z1322 90),(R (R Z5571 u112 112) u127 127),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u124 Z2278 124),(R Z6852 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3603,(R Z7641 u92 92),Z3603,Z3603⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4874 u78 78) u126 126),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 Z1646 96),(R (R Z5837 u126 126) u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2610 u122 122),Z7044,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3866⟩,⟨⟨(R u15 Z731 15),(R Z5161 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6258,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2789 117),(R Z7242 u92 92),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4185 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4590,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1126,(R Z5475 u91 91),Z1126,Z1126⟩,⟨Z2173,(R Z6692 u46 46),Z2173,Z2173⟩,⟨Z3355,(R (R Z7449 u16 16) u46 46),Z3355,Z3355⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4777 u78 78) u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),(R Z5673 u112 112),(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨Z2330,Z6908,Z2330,Z2330⟩,⟨Z3692,Z7738,Z3692,Z3692⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4893 u78 78) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1743,(R (R Z5865 u120 120) u127 127),Z1743,Z1743⟩,⟨Z2667,Z7087,Z2667,Z2667⟩,(R Z3914 u91 91)⟩,⟨⟨Z903,(R (R Z5189 u120 120) u127 127),Z903,Z903⟩,⟨Z1964,(R Z6322 u16 16),Z1964,Z1964⟩,⟨(R Z2883 u64 64),(R Z7294 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4650 u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1172,(R (R Z5499 u91 91) u120 120),Z1172,Z1172⟩,⟨Z2214,(R Z6760 u46 46),Z2214,Z2214⟩,⟨Z3452,(R Z7469 u16 16),Z3452,Z3452⟩⟩,⟨⟨(R u68 Z361 68),(R Z4814 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1496,(R Z5766 u126 126),Z1496,Z1496⟩,⟨(R u15 Z2405 15),(R Z6933 u16 16),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3741,Z7810,Z3741,Z3741⟩⟩,⟨⟨(R u15 Z615 15),(R Z5072 u127 127),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u103 Z1803 103),Z6018,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2728 53),(R Z7173 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R (R Z4023 u78 78) u112 112)⟩,⟨⟨(R u4 Z978 4),Z5230,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2008 103),Z6402,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u121 Z2939 121),Z7337,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4361 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4688 u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1210 96),Z5546,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2237,Z6798,Z2237,Z2237⟩,⟨Z3547,(R Z7535 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4845 u78 78) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1564,(R Z5796 u112 112),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6973,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3801⟩,⟨⟨(R Z677 u46 46),Z5109,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u68 Z1853 68),Z6172,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),(R Z7196 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z4141⟩,⟨⟨(R u53 Z1032 53),(R (R Z5294 u112 112) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2028 103),(R Z6494 u92 92),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z3015 57),Z7368,(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4505 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R Z5445 u91 91),Z1108,Z1108⟩,⟨(R u121 Z2121 121),Z6622,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3232 u64 64),(R Z7432 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z243,(R (R Z4761 u78 78) u112 112),Z243,Z243⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z5576 u127 127),(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨Z2295,(R Z6865 u46 46),Z2295,Z2295⟩,⟨Z3635,(R Z7682 u46 46),Z3635,Z3635⟩⟩,⟨⟨Z503,(R Z4878 u78 78),Z503,Z503⟩,⟨(R u96 (R Z1653 u92 92) 96),(R (R Z5842 u112 112) u127 127),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨Z2634,Z7059,Z2634,Z2634⟩,Z3875⟩,⟨⟨(R u65 Z840 65),(R Z5172 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z6284,Z1924,Z1924⟩,⟨(R u53 Z2808 53),(R Z7253 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4198⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4602,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1134,(R (R Z5480 u91 91) u127 127),Z1134,Z1134⟩,⟨(R Z2183 u122 122),Z6718,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3373,(R Z7454 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z310,(R (R Z4783 u78 78) u127 127),Z310,Z310⟩,⟨Z1461,(R Z5679 u127 127),Z1461,Z1461⟩,⟨Z2342,(R Z6913 u46 46),Z2342,Z2342⟩,⟨Z3719,Z7770,Z3719,Z3719⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1752,Z5958,Z1752,Z1752⟩,⟨Z2678,Z7109,Z2678,Z2678⟩,(R Z3984 u78 78)⟩,⟨⟨Z917,(R Z5212 u91 91),Z917,Z917⟩,⟨Z1968,(R Z6330 u16 16),Z1968,Z1968⟩,⟨(R u57 Z2916 57),(R Z7298 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4658 u112 112) u120 120),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1179,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1179,Z1179⟩,⟨Z2220,Z6773,Z2220,Z2220⟩,⟨Z3465,(R (R Z7475 u16 16) u46 46),Z3465,Z3465⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4819 u78 78) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1500,(R (R Z5770 u112 112) u120 120),Z1500,Z1500⟩,⟨Z2413,(R Z6937 u16 16),Z2413,Z2413⟩,⟨Z3761,(R Z7837 u46 46),Z3761,Z3761⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5093 u91 91),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u4 Z1822 4),(R Z6044 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z7182,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R (R Z4036 u78 78) u120 120)⟩,⟨⟨(R u4 Z986 4),Z5248,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2012 103),Z6418,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u121 Z2943 121),(R (R Z7349 u46 46) u92 92),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4373⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4701 u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1219 96),(R Z5552 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2241,(R Z6814 u46 46),Z2241,Z2241⟩,⟨Z3579,Z7576,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z427 65),(R Z4860 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1568,Z5802,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6992,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3826⟩,⟨⟨(R u15 Z718 15),Z5128,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1860 68),Z6186,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,(R Z7200 u16 16),Z2753,Z2753⟩,Z4158⟩,⟨⟨(R u117 Z1056 117),(R Z5302 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2046,(R Z6510 u92 92),Z2046,Z2046⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7402 u16 16),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩,(R Z4406 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1116,(R (R Z5453 u91 91) u127 127),Z1116,Z1116⟩,⟨(R u121 Z2128 121),Z6644,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3237,(R (R Z7439 u16 16) u92 92),Z3237,Z3237⟩⟩,⟨⟨Z251,(R (R Z4766 u78 78) u126 126),Z251,Z251⟩,⟨Z1346,(R (R Z5582 u120 120) u126 126),Z1346,Z1346⟩,⟨(R Z2318 u46 46),Z6888,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3644,(R Z7702 u92 92),Z3644,Z3644⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4883 u78 78) u112 112),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u65 Z1689 65),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R (R Z7071 u16 16) u92 92),Z2649,Z2649⟩,Z3879⟩,⟨⟨Z859,Z5178,Z859,Z859⟩,⟨(R Z1946 u46 46),(R (R Z6306 u16 16) u92 92),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2821 53),Z7262,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4216⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4614 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1151,(R (R Z5488 u91 91) u112 112),Z1151,Z1151⟩,⟨(R Z2188 u122 122),Z6734,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3412,(R Z7458 u16 16),Z3412,Z3412⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4804 u78 78) u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1472,(R Z5696 u126 126),Z1472,Z1472⟩,⟨Z2347,Z6919,Z2347,Z2347⟩,⟨Z3727,(R Z7783 u46 46),Z3727,Z3727⟩⟩,⟨⟨(R u68 Z590 68),Z5059,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1762,Z5978,Z1762,Z1762⟩,⟨(R u124 Z2701 124),Z7128,(R u124 Z2701 124),(R u124 Z2701 124)⟩,(R Z3994 u78 78)⟩,⟨⟨(R Z964 u91 91),(R (R Z5220 u91 91) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1972,(R Z6338 u16 16),Z1972,Z1972⟩,⟨(R u57 Z2922 57),(R Z7302 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4668 u112 112) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1186,Z5526,Z1186,Z1186⟩,⟨Z2225,(R Z6783 u16 16),Z2225,Z2225⟩,⟨Z3493,(R Z7480 u16 16),Z3493,Z3493⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4824 u78 78) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1520,(R Z5778 u127 127),Z1520,Z1520⟩,⟨(R u103 Z2438 103),(R Z6941 u16 16),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3778⟩,⟨⟨(R Z651 u79 79),(R Z5097 u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u4 Z1831 4),(R Z6086 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z7186,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R (R Z4044 u78 78) u126 126)⟩,⟨⟨(R u68 Z999 68),Z5268,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2020 103),Z6462,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u57 Z2952 57),(R Z7358 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4384⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4713 u120 120) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1248 57),(R Z5558 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2249,(R Z6830 u92 92),Z2249,Z2249⟩,⟨Z3586,(R (R Z7584 u46 46) u92 92),Z3586,Z3586⟩⟩,⟨⟨Z436,(R (R Z4864 u78 78) u120 120),Z436,Z436⟩,⟨(R u15 Z1572 15),(R (R Z5813 u120 120) u127 127),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2582,Z7004,Z2582,Z2582⟩,Z3830⟩,⟨⟨(R u15 Z722 15),(R Z5136 u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1871,Z6202,Z1871,Z1871⟩,⟨(R u53 Z2757 53),Z7221,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z4168⟩,⟨⟨(R u117 Z1064 117),(R (R Z5309 u120 120) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2053 u39 39),Z6538,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u124 (R (R Z3102 u92 92) u122 122) 124),(R Z7413 u16 16),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,(R Z4415 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4576 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1121,(R (R Z5469 u91 91) u120 120),Z1121,Z1121⟩,⟨Z2163,Z6666,Z2163,Z2163⟩,⟨Z3341,(R Z7444 u16 16),Z3341,Z3341⟩⟩,⟨⟨Z264,(R Z4772 u78 78),Z264,Z264⟩,⟨Z1364,Z5667,Z1364,Z1364⟩,⟨Z2322,Z6901,Z2322,Z2322⟩,⟨Z3675,(R (R Z7723 u46 46) u92 92),Z3675,Z3675⟩⟩,⟨⟨Z546,(R (R (R Z4888 u78 78) u112 112) u127 127),Z546,Z546⟩,⟨Z1712,(R Z5856 u127 127),Z1712,Z1712⟩,⟨Z2662,(R Z7077 u16 16),Z2662,Z2662⟩,Z3883⟩,⟨⟨(R u90 Z895 90),(R Z5183 u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1955,(R Z6314 u16 16),Z1955,Z1955⟩,⟨Z2866,(R Z7279 u46 46),Z2866,Z2866⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4622 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1161,(R Z5494 u91 91),Z1161,Z1161⟩,⟨Z2198,(R Z6749 u16 16),Z2198,Z2198⟩,⟨Z3418,(R (R Z7464 u16 16) u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4808 u78 78) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1479,(R Z5761 u112 112),Z1479,Z1479⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),Z6927,(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3733,(R Z7791 u46 46),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z601 15),Z5065,(R u15 Z601 15),(R u15 Z601 15)⟩,⟨(R Z1788 u39 39),Z5998,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2721 53),Z7140,(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R Z4012 u78 78)⟩,⟨⟨(R Z969 u91 91),Z5226,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1976,(R Z6358 u92 92),Z1976,Z1976⟩,⟨(R u121 Z2935 121),Z7311,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4676,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1198,(R Z5531 u127 127),Z1198,Z1198⟩,⟨Z2232,(R Z6788 u16 16),Z2232,Z2232⟩,⟨Z3534,(R Z7486 u16 16),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z389 1),(R Z4841 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1528 96),(R (R Z5788 u126 126) u127 127),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6961,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3789⟩,⟨⟨Z669,Z5103,Z669,Z669⟩,⟨(R u4 Z1837 4),Z6122,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R Z7192 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4129 u91 91)⟩,⟨⟨(R u68 Z1012 68),Z5277,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2024 103),(R Z6478 u46 46),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z3010 57),Z7364,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4393 u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4720 u120 120) u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),(R Z5565 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2267 u60 60),(R Z6844 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3594,(R Z7601 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4869 u78 78) u112 112),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u96 Z1635 96),(R Z5824 u120 120),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2602,(R Z7023 u46 46),Z2602,Z2602⟩,Z3843⟩,⟨⟨(R (R u15 Z727 15) u16 16),(R Z5153 u120 120),(R (R u15 Z727 15) u16 16),(R (R u15 Z727 15) u16 16)⟩,⟨(R u117 Z1903 117),(R Z6234 u16 16),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),(R Z7234 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4174 u120 120)⟩,⟨⟨Z1076,(R Z5422 u91 91),Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R Z6588 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7423 u16 16) u92 92),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R Z4420 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27460 ok27460)
