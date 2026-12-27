import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s37736 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244301) (lf 107762072190996) (lf 90117)) (node (lf 34636696838159) (lf 139646903238708) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091053) (lf 9150620975343705309214) (lf 16980091053) (lf 16980091053)) (node (lf 123709823844512) (lf 1044959917515800588) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1646737) (lf 3547567) (lf 101166076067876) (lf 1646737)) (node (lf 11745419427) (lf 1117015861816655968) (lf 11745419427) (lf 11745419427)) (node (lf 7047159881) (lf 8265069182209072152622) (lf 7047159881) (lf 7047159881)) (node (lf 9150634525732254580904) (lf 990879885596262432) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9731956877) (lf 3375485) (lf 9731956877) (lf 9731956877)) (node (lf 97318390243469) (lf 1144009971319816220) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069697327304) (lf 9150503897146556252218) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16040911023) (lf 1044959922616074328) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805780629) (lf 1008893184392282119) (lf 10805780629) (lf 10805780629)) (node (lf 31339638579237) (lf 8855211861385427648542) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711885015) (lf 8412724221582542372950) (lf 16711885015) (lf 16711885015)) (node (lf 16712130791) (lf 8559955861018387841038) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335431) (lf 3227927) (lf 101165136543766) (lf 1335431)) (node (lf 53328528777241) (lf 1116994971229945914) (lf 53328528777241) (lf 53328528777241)) (node (lf 12349472928) (lf 1080958476085526572) (lf 12349472928) (lf 12349472928)) (node (lf 128108474179749) (lf 1022399588717477908) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476885643) (lf 3277145) (lf 7231970450385677025328) (lf 11476885643)) (node (lf 11342766245) (lf 1117019160351539302) (lf 11342766245) (lf 11342766245)) (node (lf 614411) (lf 8855473078959908634670) (lf 614411) (lf 614411)) (node (lf 1958115) (lf 1022413883576811558) (lf 1958115) (lf 1958115))) (node (node (lf 10134659219) (lf 139646903238663) (lf 10134659219) (lf 10134659219)) (node (lf 34637904994347) (lf 1116994970222805020) (lf 34637904994347) (lf 34637904994347)) (node (lf 14564352197) (lf 9371954898024021098554) (lf 14564352197) (lf 14564352197)) (node (lf 974965) (lf 78074720927756) (lf 974965) (lf 974965))) (node (node (lf 102815008776331) (lf 94561490010119) (lf 102815008776331) (lf 102815008776331)) (node (lf 101167016493206) (lf 1008893184392462366) (lf 101167016493206) (lf 101167016493206)) (node (lf 680011) (lf 9372081014206750490710) (lf 680011) (lf 680011)) (node (lf 136905775325369) (lf 720654009865863182) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1613957) (lf 3211559) (lf 6936768489915630878746) (lf 1613957)) (node (lf 3422871587) (lf 1144026464464650316) (lf 3422871587) (lf 3422871587)) (node (lf 11953940561512800755716) (lf 8412679162496524402732) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805189808295) (lf 1022405086409916438) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 774698310208405636) (lf 3506533) (lf 1044938474622795836) (lf 774698310208405636)) (node (lf 3959808043) (lf 783713199668314140) (lf 3959808043) (lf 3959808043)) (node (lf 14832738507) (lf 1008919572671742004) (lf 14832738507) (lf 14832738507)) (node (lf 7315693645) (lf 1022435874480783408) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182836931263069331460) (lf 125353251864604) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1450033) (lf 1026938369496236060) (lf 1450033) (lf 1450033)) (node (lf 1098997070428668052) (lf 8412724216084984234060) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2056439) (lf 8559982881516640485388) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569883) (lf 918829990421299246) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622809) (lf 8265060166213724373022) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 9371981942711529554020) (lf 16980353229) (lf 16980353229)) (node (lf 1711436585662906428) (lf 9529966606) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 598033) (lf 3211577) (lf 7969840204539308245024) (lf 598033)) (node (lf 125905692565667) (lf 1035945570965700694) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486189767) (lf 9372062976718496792620) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608659625) (lf 124804905025562) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 96217938911371) (lf 3441009) (lf 127557845188696) (lf 96217938911371)) (node (lf 26941055082509) (lf 963864884028997660) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071970524325265550) (lf 1117018059967332404) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584211047) (lf 15235252284) (lf 7584211047) (lf 7584211047))) (node (node (lf 7895918115861830975622) (lf 139646432673799) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16174686381) (lf 1080990361923141660) (lf 16174686381) (lf 16174686381)) (node (lf 118211661586583) (lf 8486466157483194499150) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 7969840193544191967244) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022454295) (lf 1144009971924451374) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224218816401005428890) (lf 8855401012569777553438) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 647199) (lf 1022398488668962828) (lf 647199) (lf 647199)) (node (lf 140204511772910) (lf 8117288049742616723476) (lf 140204511772910) (lf 140204511772910))))) (node (node (node (node (lf 155659) (lf 3211535) (lf 127553281785876) (lf 155659)) (node (lf 88521357615255) (lf 927843786745823290) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705567) (lf 9298239963929923944478) (lf 69823216705567) (lf 69823216705567)) (node (lf 811043) (lf 1022399588314824718) (lf 811043) (lf 811043))) (node (node (lf 7379454317793767374980) (lf 3342661) (lf 11006361636) (lf 7379454317793767374980)) (node (lf 8486285992611741450374) (lf 1144037459580928096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 8855401021365870575662) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 15235022880) (lf 893003) (lf 893003))) (node (node (lf 10805715085) (lf 3473789) (lf 10805715085) (lf 10805715085)) (node (lf 103915460010125) (lf 123151745187868) (lf 103915460010125) (lf 103915460010125)) (node (lf 1080987069697294480) (lf 8486430117691059191866) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1974385) (lf 14764761180) (lf 1974385) (lf 1974385))) (node (node (lf 14563942553) (lf 1080950780913909790) (lf 14563942553) (lf 14563942553)) (node (lf 31339638464533) (lf 6862972508620426952734) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043033) (lf 9298167937122211463254) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783959) (lf 675618013592076302) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1335443) (lf 3162395) (lf 107762206408726) (lf 1335443)) (node (lf 10625756950164884652056) (lf 1144016568994218042) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 13356277955) (lf 9150422824656682041388) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 1022408384810631188) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 42333143932939) (lf 3391835) (lf 107763951239216) (lf 42333143932939)) (node (lf 11879653541) (lf 1135039056419192944) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 9298276001523035996206) (lf 13893198019) (lf 13893198019)) (node (lf 1859787) (lf 1022424878693253158) (lf 1859787) (lf 1859787))) (node (node (lf 10403111059) (lf 95666437472284) (lf 10403111059) (lf 10403111059)) (node (lf 34637770711055) (lf 1008918473160097820) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832836805) (lf 9372026955618059157562) (lf 14832836805) (lf 14832836805)) (node (lf 974947) (lf 6936642381429482881036) (lf 974947) (lf 974947))) (node (node (lf 102265185853578) (lf 927836090164428844) (lf 102265185853578) (lf 102265185853578)) (node (lf 135252279607446) (lf 1144001175226843166) (lf 135252279607446) (lf 135252279607446)) (node (lf 6510321741) (lf 9371972933313251541088) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933528) (lf 90169483231246) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 319495) (lf 3375405) (lf 7969840201240773361690) (lf 319495)) (node (lf 11476983971) (lf 1026933973664432206) (lf 11476983971) (lf 11476983971)) (node (lf 13758963909) (lf 9298122878036193493036) (lf 13758963909) (lf 13758963909)) (node (lf 9076870067985174806694) (lf 1022413882503069718) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828891648401540) (lf 3424615) (lf 118759872987196) (lf 918828891648401540)) (node (lf 11611234467) (lf 927828389891653660) (lf 11611234467) (lf 11611234467)) (node (lf 13758931085) (lf 1080981565829988404) (lf 13758931085) (lf 13758931085)) (node (lf 7315497005) (lf 15235153968) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256524826167014998022) (lf 126450682527751) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62125695672361) (lf 1135024762163740700) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973401683) (lf 8486529206778466173004) (lf 5973401683) (lf 5973401683)) (node (lf 2056419) (lf 720652910354235404) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477261) (lf 963865986695086126) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638710399027) (lf 9371864810638310735902) (lf 34638710399027) (lf 34638710399027)) (node (lf 1040481) (lf 9372063007504822370404) (lf 1040481) (lf 1040481)) (node (lf 139104127525053) (lf 120955809267726) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 79791760605869320014184452) (lf 3326265) (lf 10737926176) (lf 79791760605869320014184452)) (node (lf 1026913085091496068) (lf 1117010364392734806) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127008023044291) (lf 1008901980485484590) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835915977) (lf 1044959918455324698) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 6420178585566483398790) (lf 3539313) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 59926403915789) (lf 1135001672419213340) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101190345) (lf 1117019159478976564) (lf 15101190345) (lf 15101190345)) (node (lf 8523735143) (lf 127558583386174) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410071) (lf 783713205506916382) (lf 3825410071) (lf 3825410071)) (node (lf 8855234388183685070992) (lf 1117024657037197340) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1108004270019068054) (lf 9371909873022863589454) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2040053) (lf 9395748876) (lf 2040053) (lf 2040053))) (node (node (lf 18144022421519) (lf 117656670355508) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064504349) (lf 8412724190796216795166) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523538463) (lf 1022405085738827788) (lf 8523538463) (lf 8523538463)) (node (lf 3326211) (lf 90169885884436) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548883) (lf 3178773) (lf 8117261029244364079126) (lf 548883)) (node (lf 720663361889681550) (lf 1008908580038639674) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12685090993) (lf 9372080983420424912926) (lf 12685090993) (lf 12685090993)) (node (lf 1859747) (lf 1022413881966198798) (lf 1859747) (lf 1859747))) (node (node (lf 1812062219) (lf 3293511) (lf 120957285662756) (lf 1812062219)) (node (lf 3825541159) (lf 1035953267681312868) (lf 3825541159) (lf 3825541159)) (node (lf 1777865) (lf 8412724199592309817390) (lf 1777865) (lf 1777865)) (node (lf 811051) (lf 1022418281489170468) (lf 811051) (lf 811051))) (node (node (lf 1319057) (lf 3383707) (lf 1319057) (lf 1319057)) (node (lf 6936768500368374268044) (lf 138546787024924) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 680003) (lf 8855401027962940342330) (lf 680003) (lf 680003)) (node (lf 1657386792662171696) (lf 16846225512) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 32437673631771) (lf 1116979577059786759) (lf 32437673631771) (lf 32437673631771)) (node (lf 93091568025198314593337380) (lf 8264925058224903012382) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711885001) (lf 9150621006130030886998) (lf 16711885001) (lf 16711885001)) (node (lf 2023639) (lf 6125012664882062114830) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1089541) (lf 3178785) (lf 720660606935629850) (lf 1089541)) (node (lf 10805829785) (lf 1026932874152804428) (lf 10805829785) (lf 10805829785)) (node (lf 14161600707) (lf 8265060173910305767468) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 124804502372372) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 127555160834096) (lf 80999653353768227677749252)) (node (lf 15637815465) (lf 1144046255808168048) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 1008908577555300404) (lf 42336231399437) (lf 42336231399437)) (node (lf 1663147) (lf 1044959919260631078) (lf 1663147) (lf 1663147))) (node (node (lf 14161240211) (lf 3489890311) (lf 14161240211) (lf 14161240211)) (node (lf 131403519221903) (lf 963883575726948380) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564237461) (lf 9371873843126332932172) (lf 14564237461) (lf 14564237461)) (node (lf 811059) (lf 81373255860236) (lf 811059) (lf 811059))) (node (node (lf 18143888236557) (lf 1035922481221517356) (lf 18143888236557) (lf 18143888236557)) (node (lf 66524279119897) (lf 8412553054010376405022) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241755165) (lf 9371981940512506298464) (lf 6241755165) (lf 6241755165)) (node (lf 1121531562716496056) (lf 8560081961807954444302) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1368199) (lf 3522861) (lf 8560172040397571784730) (lf 1368199)) (node (lf 55528894275619) (lf 1117005966212005966) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412634141899923931268) (lf 9298167914032467279916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 1044959918186889238) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81604190059559036492267526) (lf 3391851) (lf 14764703806) (lf 81604190059559036492267526)) (node (lf 12550791339) (lf 1035914782559158300) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 1026943867054456884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177901) (lf 124806918291512) (lf 16175177901) (lf 16175177901))) (node (node (lf 118207768879251) (lf 131950455947292) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318524526761) (lf 1080987063388209180) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106488855) (lf 8855473095452583051340) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 6936714439023520940044) (lf 1859763) (lf 1859763))) (node (node (lf 51129237020685) (lf 1008901983103090734) (lf 51129237020685) (lf 51129237020685)) (node (lf 11584834534455803985946) (lf 8486430102297896402974) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510272543) (lf 9298276032309361573990) (lf 6510272543) (lf 6510272543)) (node (lf 1139548160517701820) (lf 8117243013746342936596) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1384583) (lf 3473723) (lf 120957017227296) (lf 1384583)) (node (lf 56628003282983) (lf 1144031961552699397) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 7600896323561772761134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388457) (lf 1022408385615937568) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7600842271574514024582) (lf 3252619) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 90673421238057828838834188) (lf 927837185984806940) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16174932113) (lf 1144046255204073524) (lf 16174932113) (lf 16174932113)) (node (lf 8523735087) (lf 15235317828) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972893717) (lf 837756401035460638) (lf 5972893717) (lf 5972893717)) (node (lf 3557187603) (lf 1144050653250650140) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 9298167932724164952142) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 8560280119092047478796) (lf 2023543) (lf 2023543))) (node (node (lf 2214846479) (lf 125351036878855) (lf 2214846479) (lf 2214846479)) (node (lf 68723570860061) (lf 9298167906335885885470) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321697) (lf 1022418279878557708) (lf 6510321697) (lf 6510321697)) (node (lf 3178761) (lf 828743699457835028) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 8117288050842128351254) (lf 1335429)) (node (lf 87971601760398) (lf 1035930177937129530) (lf 87971601760398) (lf 87971601760398)) (node (lf 103366442483872) (lf 9371729710346070769708) (lf 103366442483872) (lf 103366442483872)) (node (lf 107598678076773038304280612) (lf 1022438071222370318) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624254603) (lf 3490125) (lf 103365233573926) (lf 13624254603)) (node (lf 7046766629) (lf 1135032459349426276) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 9298167915131978907694) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 1022438072698765348) (lf 1941731) (lf 1941731))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 8707709974640019669132) (lf 963872580610506780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728659) (lf 8486511182484352008250) (lf 1728659) (lf 1728659)) (node (lf 16175177961) (lf 6493893502061884063756) (lf 16175177961) (lf 16175177961))) (node (node (lf 3959644179) (lf 1144001175697211422) (lf 3959644179) (lf 3959644179)) (node (lf 12416508055) (lf 9297942726354516951070) (lf 12416508055) (lf 12416508055)) (node (lf 9150593986187843141784) (lf 9298239994716249522262) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543863466164280) (lf 8117261024846317568014) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 565253) (lf 3178789) (lf 8117306067439661121562) (lf 565253)) (node (lf 15100813457) (lf 1080976069681348684) (lf 15100813457) (lf 15100813457)) (node (lf 55530505183301) (lf 7896134299634698403884) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777063) (lf 1044959918052671508) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017453136398098436) (lf 3375461) (lf 107764488110136) (lf 81000834017453136398098436)) (node (lf 3154485291) (lf 1144050653854679160) (lf 3154485291) (lf 3154485291)) (node (lf 12249052438445024641036) (lf 963882476215304244) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8389533805) (lf 846773493613166640) (lf 8389533805) (lf 8389533805))) (node (node (lf 29139004497941) (lf 112159112134684) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781442908838841073806) (lf 1117005965339246620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443285653) (lf 8855401037858544992332) (lf 16443285653) (lf 16443285653)) (node (lf 2056437) (lf 5903651734897633214476) (lf 2056437) (lf 2056437))) (node (node (lf 33537051025429) (lf 1144008872278605868) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515689) (lf 9297996769550045495326) (lf 1515689) (lf 1515689)) (node (lf 68725718491165) (lf 9298276029010826690656) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056379) (lf 8560136005003482988558) (lf 2056379) (lf 2056379)))) (node (node (node (lf 335879) (lf 3309873) (lf 127553684439066) (lf 335879)) (node (lf 88255274378863047984037892) (lf 1008923973201428566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 9371981911925203976236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 1022407285701640218) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96216999387275) (lf 3539307) (lf 127556503011396) (lf 96216999387275)) (node (lf 6862972516324592599178) (lf 1144001175226662940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893197967) (lf 1135030259721961524) (lf 13893197967) (lf 13893197967)) (node (lf 16980484301) (lf 1130511271226540092) (lf 16980484301) (lf 16980484301))) (node (node (lf 10671546515) (lf 138547391594524) (lf 10671546515) (lf 10671546515)) (node (lf 11879702673) (lf 1035953265466703900) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748119) (lf 9372062994310682837068) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389599349) (lf 6936768482219049484300) (lf 8389599349) (lf 8389599349))) (node (node (lf 85837127663781805736280076) (lf 1116988374025961518) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399583387) (lf 9371873817837565493278) (lf 103916399583387) (lf 103916399583387)) (node (lf 712783) (lf 9372063014101892137072) (lf 712783) (lf 712783)) (node (lf 1720444884563640382) (lf 8559982885914686996500) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1384581) (lf 3211583) (lf 792723698531827748) (lf 1384581)) (node (lf 10847144907794660253702) (lf 1026943869269082208) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973286983) (lf 9371783754641110941742) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803241) (lf 124805307678752) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288473615) (lf 3449251) (lf 3288473615) (lf 3288473615)) (node (lf 103915460059301) (lf 1035923578652311580) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101173905) (lf 7896125300132025040954) (lf 15101173905) (lf 15101173905)) (node (lf 16175194319) (lf 1044959921408114758) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268893333) (lf 963857190602063902) (lf 10268893333) (lf 10268893333)) (node (lf 1466531) (lf 7600833264370896437278) (lf 1466531) (lf 1466531)) (node (lf 12691900403601495359512) (lf 9298239990318203011150) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800679) (lf 6124985643284297842702) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080595991) (lf 136348368306228) (lf 2080595991) (lf 2080595991)) (node (lf 68723570745373) (lf 9150611968144450551838) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101305049) (lf 1022425976460066828) (lf 15101305049) (lf 15101305049)) (node (lf 3293449) (lf 8560136008302017871892) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 548869) (lf 3260685) (lf 8560181044298291658772) (lf 548869)) (node (lf 2080563215) (lf 139647037456436) (lf 2080563215) (lf 2080563215)) (node (lf 138551150198956) (lf 9298194927933650157598) (lf 138551150198956) (lf 138551150198956)) (node (lf 827491) (lf 15234859020) (lf 827491) (lf 827491))) (node (node (lf 1384601) (lf 3195205) (lf 846766894060372004) (lf 1384601)) (node (lf 127005338427555) (lf 1117015861950873696) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512069) (lf 9371873826633658515502) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579047833768) (lf 1022438072430329888) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10805715087) (lf 3391869) (lf 10805715087) (lf 10805715087)) (node (lf 130304007577765) (lf 102258474123292) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008919579920498832) (lf 9371864826031473524794) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 17114718415) (lf 15235481688) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416393365) (lf 1008893187010068510) (lf 12416393365) (lf 12416393365)) (node (lf 29140480991253) (lf 9150359766565317345310) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384921) (lf 8486511197877514797142) (lf 14564384921) (lf 14564384921)) (node (lf 16712130775) (lf 81373390077966) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1204363) (lf 3277079) (lf 103364159832086) (lf 1204363)) (node (lf 53328528777233) (lf 1135009369605242938) (lf 53328528777233) (lf 53328528777233)) (node (lf 103366442483872) (lf 1135001672419278892) (lf 103366442483872) (lf 103366442483872)) (node (lf 9003074085041039229124) (lf 1022401787740766228) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624369291) (lf 3293529) (lf 8560136023695180660784) (lf 13624369291)) (node (lf 11879653543) (lf 1135033558861054054) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 9298194936729743179822) (lf 13893214411) (lf 13893214411)) (node (lf 2056431) (lf 1022420480646676518) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 86870478536732) (lf 10403094675) (lf 10403094675)) (node (lf 34637904994343) (lf 1135009369000722460) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564352149) (lf 9150611983537613340730) (lf 14564352149) (lf 14564352149)) (node (lf 958563) (lf 5682263784414951669772) (lf 958563) (lf 958563))) (node (node (lf 837756402512576650) (lf 94567060111404) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 135252279705766) (lf 1080950779504132126) (lf 135252279705766) (lf 135252279705766)) (node (lf 614427) (lf 8486529217773582450784) (lf 614427) (lf 614427)) (node (lf 136905641238745) (lf 8117288046444081840142) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1105927) (lf 3227943) (lf 96767358402586) (lf 1105927)) (node (lf 11208532131) (lf 963883578881130574) (lf 11208532131) (lf 11208532131)) (node (lf 13758931139) (lf 8486466138791496826924) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394310) (lf 1022407285433204758) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918813498284261508) (lf 3539301) (lf 12616974396) (lf 918813498284261508)) (node (lf 3959775267) (lf 86864908501020) (lf 3959775267) (lf 3959775267)) (node (lf 13758980237) (lf 1144027563506122804) (lf 13758980237) (lf 13758980237)) (node (lf 7315693613) (lf 1022438073504071728) (lf 7315693613) (lf 7315693613))) (node (node (lf 10268876947) (lf 125351036682247) (lf 10268876947) (lf 10268876947)) (node (lf 62125695688749) (lf 1035945568885194780) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269451923604) (lf 9150593979034708475980) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023651) (lf 84671790792716) (lf 2023651) (lf 2023651))) (node (node (lf 18143888187405) (lf 927837189676056622) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622825) (lf 8855355976573503766558) (lf 16711622825) (lf 16711622825)) (node (lf 138553499295948) (lf 9298240002412830916708) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436585126035516) (lf 107761669537806) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 335897) (lf 3227961) (lf 8117414157129253093408) (lf 335897)) (node (lf 125905692598437) (lf 1035945571099918422) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 9372080991117006307372) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803303) (lf 1022425977399590938) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113810124955787) (lf 3457393) (lf 127558113624156) (lf 113810124955787)) (node (lf 33538393350157) (lf 1008900880973791260) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101190349) (lf 1135032458745249844) (lf 15101190349) (lf 15101190349)) (node (lf 8523751535) (lf 16845865020) (lf 8523751535) (lf 8523751535))) (node (node (lf 1253401) (lf 139647037456412) (lf 1253401) (lf 1253401)) (node (lf 132503030833297) (lf 1117019159478976540) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804116066455) (lf 8855401038958056620110) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564533) (lf 8117414146134136815628) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022454287) (lf 102263507337268) (lf 18144022454287) (lf 18144022454287)) (node (lf 1126002723126591642) (lf 9150548917749667250206) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1040415) (lf 1022399588180606988) (lf 1040415) (lf 1040415)) (node (lf 3162371) (lf 87970862596116) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286731) (lf 3244303) (lf 5903651740395191353366) (lf 286731)) (node (lf 88521357615247) (lf 927843786880041018) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216607263) (lf 9372026940224896368670) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876195) (lf 1022405085873045518) (lf 1876195) (lf 1876195))) (node (node (lf 1138699) (lf 3162439) (lf 107763145932836) (lf 1138699)) (node (lf 1384489) (lf 1144037459110920199) (lf 1384489) (lf 1384489)) (node (lf 1646789) (lf 9150548926545760272430) (lf 1646789) (lf 1646789)) (node (lf 892971) (lf 16845635616) (lf 892971) (lf 892971))) (node (node (lf 11879456909) (lf 3506557) (lf 11879456909) (lf 11879456909)) (node (lf 130304812884133) (lf 125351036878876) (lf 130304812884133) (lf 130304812884133)) (node (lf 1080987069563076752) (lf 9371873833230728282170) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1657386792662171752) (lf 15235514460) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14564139161) (lf 1080950781048127518) (lf 14564139161) (lf 14564139161)) (node (lf 64325255864357) (lf 7527055295275178770462) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101272265) (lf 9371954913417183887446) (lf 15101272265) (lf 15101272265)) (node (lf 2089207) (lf 8117243010447808053262) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597587) (lf 3195163) (lf 120956346138646) (lf 1597587)) (node (lf 10625756950164884652048) (lf 927853682350473292) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624713411) (lf 9297996777246626889772) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 1022413882368851988) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 24740957921293) (lf 3440987) (lf 108863462883376) (lf 24740957921293)) (node (lf 12416524453) (lf 1144046255204073477) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 9372062977818008420398) (lf 13893197963) (lf 13893197963)) (node (lf 1859755) (lf 1022425978204897318) (lf 1859755) (lf 1859755))) (node (node (lf 12013723795) (lf 95666571690012) (lf 12013723795) (lf 12013723795)) (node (lf 91277957943850287122169894) (lf 1117004865827602460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443482329) (lf 9372062984415078187066) (lf 16443482329) (lf 16443482329)) (node (lf 974931) (lf 666609714825691148) (lf 974931) (lf 974931))) (node (node (lf 102264984453258) (lf 963864887183458348) (lf 102264984453258) (lf 102264984453258)) (node (lf 135251876954262) (lf 7600896314765679738910) (lf 135251876954262) (lf 135251876954262)) (node (lf 8389402717) (lf 8855473106447699329120) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933496) (lf 8560036925811680657422) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 581639) (lf 3391789) (lf 8117414153830718210074) (lf 581639)) (node (lf 12013887651) (lf 1035941172919189582) (lf 12013887651) (lf 12013887651)) (node (lf 125907840344261) (lf 9371909854331165917228) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 1022425977131155478) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3457383) (lf 120958896275516) (lf 1171471)) (node (lf 12550774955) (lf 963857187447488540) (lf 12550774955) (lf 12550774955)) (node (lf 15906611405) (lf 1117010363385823284) (lf 15906611405) (lf 15906611405)) (node (lf 16175177957) (lf 16845766704) (lf 16175177957) (lf 16175177957))) (node (node (lf 84023517438318590189256710) (lf 126452897726492) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215841098488869093392) (lf 1144031961552699420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106587207) (lf 8855464088253328293964) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056403) (lf 7969714092754625363980) (lf 2056403) (lf 2056403))) (node (node (lf 51129505521677) (lf 963865983540641799) (lf 51129505521677) (lf 51129505521677)) (node (lf 34638710399003) (lf 7896134291938117009438) (lf 34638710399003) (lf 34638710399003)) (node (lf 794655) (lf 9372081021903331885156) (lf 794655) (lf 794655)) (node (lf 1139548161054703836) (lf 127552879132686) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1106053) (lf 3359035) (lf 107762877497376) (lf 1106053)) (node (lf 1026915284114751620) (lf 1135024762163740677) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023109831) (lf 1135002771930906670) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915945) (lf 15234973722) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7600770206283894702214) (lf 3359091) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 90671650296583557193433100) (lf 1144008871808172060) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16174932169) (lf 1144040757645852724) (lf 16174932169) (lf 16174932169)) (node (lf 7449927759) (lf 811070) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972893719) (lf 783713205641134110) (lf 5972893719) (lf 5972893719)) (node (lf 1466419) (lf 1135039055815114780) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 8412724217184495861838) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549861) (lf 107761535320076) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636831121431) (lf 123154228576308) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570860085) (lf 8486511167091189219358) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523472927) (lf 1022407284762116108) (lf 8523472927) (lf 8523472927)) (node (lf 3416479) (lf 747678906165018644) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 84672461881366) (lf 77978150488493595035746308)) (node (lf 720663361889681550) (lf 1008908580172857402) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12685090977) (lf 783720896652492844) (lf 12685090977) (lf 12685090977)) (node (lf 1876069) (lf 1022418280012775438) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3342663) (lf 127554355527716) (lf 9597722763)) (node (lf 7046766631) (lf 1080989263820882020) (lf 7046766631) (lf 7046766631)) (node (lf 1908937) (lf 8486511175887282241582) (lf 1908937) (lf 1908937)) (node (lf 614443) (lf 1022420480512458788) (lf 614443) (lf 614443))) (node (node (lf 1450129) (lf 3408255) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 139646432870428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 679955) (lf 9150548933142830039098) (lf 679955) (lf 679955)) (node (lf 1657386792662138928) (lf 5460875833932270125068) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2080612379) (lf 1116979578067157022) (lf 2080612379) (lf 2080612379)) (node (lf 93091568025198314593337364) (lf 8486285987109820284958) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711884953) (lf 9298194958719975735382) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 6493947546356924235790) (lf 2039929) (lf 2039929)))) (node (node (node (lf 106501) (lf 3211553) (lf 7969714100451206758426) (lf 106501)) (node (lf 10805829777) (lf 1026932874287022156) (lf 10805829777) (lf 10805829777)) (node (lf 8338874188302428700867) (lf 8855355984270085161004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1022425976996937748) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 846777889176649784) (lf 81000833945388945089052676)) (node (lf 15637881001) (lf 1135043454465704056) (lf 15637881001) (lf 15637881001)) (node (lf 51132458688525) (lf 1080966172666970164) (lf 51132458688525) (lf 51132458688525)) (node (lf 9224444023323630321834) (lf 15235072038) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7748434236364146507923) (lf 9060122652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96218744414351) (lf 1008919572671741980) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443449493) (lf 8265105227498765598796) (lf 16443449493) (lf 16443449493)) (node (lf 679987) (lf 5903633720499123699724) (lf 679987) (lf 679987))) (node (node (lf 33537319477275) (lf 1080958477495304236) (lf 33537319477275) (lf 33537319477275)) (node (lf 1405154423310975000) (lf 8486340030305348829214) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8389369885) (lf 9150666047623862812768) (lf 8389369885) (lf 8389369885)) (node (lf 1121530463204868280) (lf 96766553096206) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1630343) (lf 3457327) (lf 8560262112390119358490) (lf 1630343)) (node (lf 55528894308389) (lf 1135020364721520718) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 9371954890327439704108) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 15234940950) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370651179753903570950) (lf 3441003) (lf 15570108478) (lf 81605370651179753903570950)) (node (lf 11745452171) (lf 1080950779503951900) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 1035951066443415604) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 1022438074040942648) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671562903) (lf 136348368306204) (lf 10671562903) (lf 10671562903)) (node (lf 11879702701) (lf 1117015860944044060) (lf 11879702701) (lf 11879702701)) (node (lf 5839151175) (lf 9150621000632472748108) (lf 5839151175) (lf 5839151175)) (node (lf 1728691) (lf 738667308863750156) (lf 1728691) (lf 1728691))) (node (node (lf 51131384569877) (lf 1026916381478387758) (lf 51131384569877) (lf 51131384569877)) (node (lf 11584825526706189451290) (lf 8855364983772758523934) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8523620431) (lf 9372063008604333998182) (lf 8523620431) (lf 8523620431)) (node (lf 9335178535360133824700) (lf 82473304375316) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1646727) (lf 3506491) (lf 127554087092256) (lf 1646727)) (node (lf 10846892702916925472774) (lf 1144031962022789206) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466157489772093574) (lf 7896044228741662457902) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835899593) (lf 1022413883174158368) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307602444) (lf 963865983540641820) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15101173961) (lf 1135043453861691444) (lf 15101173961) (lf 15101173961)) (node (lf 7449731119) (lf 16845930564) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825475609) (lf 837756401169678366) (lf 3825475609) (lf 3825475609)) (node (lf 3959840803) (lf 1144052852273938460) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348809) (lf 9371954909019137376334) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523817079) (lf 120955675049996) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228128799) (lf 125353386082356) (lf 4228128799) (lf 4228128799)) (node (lf 33538661785629) (lf 9371954882630858309662) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510288929) (lf 1022420478901846028) (lf 6510288929) (lf 6510288929)) (node (lf 3211529) (lf 101165002326036) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 87970996813846) (lf 1597573)) (node (lf 87421510402190) (lf 1080966174076698682) (lf 87421510402190) (lf 87421510402190)) (node (lf 12617973936) (lf 837764092583641132) (lf 12617973936) (lf 12617973936)) (node (lf 107598678058756990325784612) (lf 1044959917650018318) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10403045515) (lf 3178841) (lf 11140579366) (lf 10403045515)) (node (lf 3825606697) (lf 1144039658604183652) (lf 3825606697) (lf 3825606697)) (node (lf 630859) (lf 9371954891426951331886) (lf 630859) (lf 630859)) (node (lf 2056429) (lf 1044959919126413348) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 3539327) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488437388) (lf 1008908577555300380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134467) (lf 8855446063959214129210) (lf 14430134467) (lf 14430134467)) (node (lf 16175177905) (lf 6936615359831718608908) (lf 16175177905) (lf 16175177905))) (node (node (lf 3959644171) (lf 1144001175831429150) (lf 3959644171) (lf 3959644171)) (node (lf 16577405079) (lf 9371729702649489375262) (lf 16577405079) (lf 16577405079)) (node (lf 761883) (lf 9372026971011221946454) (lf 761883) (lf 761883)) (node (lf 13872496543863466033208) (lf 84671925010446) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1155205) (lf 3260709) (lf 8560027925209495666714) (lf 1155205)) (node (lf 1008894837821472912) (lf 1117004866700378188) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11953832472922519257092) (lf 8265069181109560524844) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805324288167) (lf 15234924564) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 95117487743115) (lf 3391845) (lf 8117540271112959230008) (lf 95117487743115)) (node (lf 3020251171) (lf 1144052852743716988) (lf 3020251171) (lf 3020251171)) (node (lf 12249124504285601153036) (lf 1008918473160097844) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584194637) (lf 96763667529776) (lf 7584194637) (lf 7584194637))) (node (node (lf 83417800140907063963435012) (lf 117656670355484) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1071953480082866318) (lf 1135020364117164060) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1098999269854691524) (lf 9150548943038434689100) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007267) (lf 6936669403027247153164) (lf 2007267) (lf 2007267))) (node (node (lf 51129237069845) (lf 95666437521454) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515673) (lf 9371783745845017919518) (lf 1515673) (lf 1515673)) (node (lf 15101305037) (lf 9372063005305799114848) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 103363622961166) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598023) (lf 3375413) (lf 90170691190816) (lf 598023)) (node (lf 88255274414891845003001860) (lf 1008923973335646294) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 9298239971626505338924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 1022408385213284378) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 96217938927759) (lf 3285391) (lf 120959567364166) (lf 96217938927759)) (node (lf 1417261) (lf 94561490010140) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1144037459110920244) (lf 16040714439) (lf 16040714439)) (node (lf 16980484269) (lf 1130522266342981692) (lf 16980484269) (lf 16980484269))) (node (node (lf 118208171532435) (lf 138547525812252) (lf 118208171532435) (lf 118208171532435)) (node (lf 16174686383) (lf 1080989262411497500) (lf 16174686383) (lf 16174686383)) (node (lf 135804250415303) (lf 9372081008709192351820) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131109) (lf 8560081960708442816524) (lf 8121131109) (lf 8121131109))) (node (node (lf 85837127663780156267462668) (lf 1135002772535476270) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1126003273486450858) (lf 8265105202209998159902) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1040471) (lf 9372081028500401651824) (lf 1040471) (lf 1040471)) (node (lf 140204511772910) (lf 84672327663636) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1646725) (lf 3244351) (lf 8560081973902582349860) (lf 1646725)) (node (lf 11342766243) (lf 1026943869403299936) (lf 11342766243) (lf 11342766243)) (node (lf 7047028807) (lf 7896125293534955274286) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063176) (lf 1022424878290599968) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2214731789) (lf 3473785) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 1080959575597105180) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174915729) (lf 8265060181606887161914) (lf 16174915729) (lf 16174915729)) (node (lf 16175194287) (lf 15235334214) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805780631) (lf 963857187447488519) (lf 10805780631) (lf 10805780631)) (node (lf 1466515) (lf 7895981169550786134046) (lf 1466515) (lf 1466515)) (node (lf 12691900407449987383320) (lf 9372026966613175435342) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8523800663) (lf 6936642382528994508814) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636696870927) (lf 136347495333895) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107373) (lf 9298185920734395400222) (lf 12685107373) (lf 12685107373)) (node (lf 123709890961569) (lf 1022435872064864268) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326217) (lf 103364025614356) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 108861583835156) (lf 90119)) (node (lf 4228112407) (lf 918836587491065914) (lf 4228112407) (lf 4228112407)) (node (lf 34638576082975) (lf 9371981904228622581790) (lf 34638576082975) (lf 34638576082975)) (node (lf 843875) (lf 16845471756) (lf 843875) (lf 843875))) (node (node (lf 1646745) (lf 3227973) (lf 103365099356196) (lf 1646745)) (node (lf 15503515811) (lf 1135030260326170720) (lf 15503515811) (lf 15503515811)) (node (lf 1646791) (lf 8265105211006091182126) (lf 1646791) (lf 1646791)) (node (lf 9150666052578913616040) (lf 1044959918857977888) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11879456911) (lf 3416479) (lf 11879456911) (lf 11879456911)) (node (lf 103915728511117) (lf 113254932578332) (lf 103915728511117) (lf 103915728511117)) (node (lf 1080977173958426768) (lf 7896134307331279798330) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 17114718383) (lf 16846094424) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563877013) (lf 1026907585385365534) (lf 14563877013) (lf 14563877013)) (node (lf 33538930286629) (lf 9297933719155262193694) (lf 33538930286629) (lf 33538930286629)) (node (lf 136904298930391) (lf 8855446079352376918102) (lf 136904298930391) (lf 136904298930391)) (node (lf 2040055) (lf 5682272792713718054926) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335435) (lf 3293463) (lf 990874387568115734) (lf 1335435)) (node (lf 10625473221738958618640) (lf 1135009369739460666) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1597507) (lf 1144008871808237612) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 1022405086275698708) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7453250302387237781643) (lf 3342681) (lf 103365904662576) (lf 7453250302387237781643)) (node (lf 12416524455) (lf 1144040758115811430) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 9371981913024715604014) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 1130506871703568422) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 94566925828124) (lf 12013707411) (lf 12013707411)) (node (lf 26941189316623) (lf 1144016568389681180) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832787653) (lf 9371981919621785370682) (lf 14832787653) (lf 14832787653)) (node (lf 958547) (lf 5903624713299868942348) (lf 958547) (lf 958547))) (node (node (lf 86871821664394) (lf 837764097616855084) (lf 86871821664394) (lf 86871821664394)) (node (lf 135252279705750) (lf 1116979577059967006) (lf 135252279705750) (lf 135252279705750)) (node (lf 1558296054108602394) (lf 8855464099248444571744) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 136905641107641) (lf 87970459942926) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 122887) (lf 3260711) (lf 6936804518712649908250) (lf 122887)) (node (lf 11476967587) (lf 963883579015348302) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 8855401020266358947884) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 1022408384944848918) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046280383705464964) (lf 3359079) (lf 107764756545596) (lf 7527046280383705464964)) (node (lf 3959775243) (lf 837756396002066460) (lf 3959775243) (lf 3959775243)) (node (lf 14832738501) (lf 1008923970718318644) (lf 14832738501) (lf 14832738501)) (node (lf 8389501005) (lf 1044959919931719728) (lf 8389501005) (lf 8389501005))) (node (node (lf 83572884127876) (lf 125353386082332) (lf 83572884127876) (lf 83572884127876)) (node (lf 62125695688745) (lf 1080981565829988380) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098999269854576788) (lf 9298167931624653324364) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023635) (lf 6493974566855176880140) (lf 2023635) (lf 2023635))) (node (node (lf 33537319477269) (lf 927837189810274350) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622809) (lf 9150503881753393463326) (lf 16711622809) (lf 16711622809)) (node (lf 794711) (lf 9372026978707803340900) (lf 794711) (lf 794711)) (node (lf 14020088509751603462204) (lf 108861181181966) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 598041) (lf 3277113) (lf 103364830920736) (lf 598041)) (node (lf 774711505958748292) (lf 1080981567239487574) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 118211393151171) (lf 837765192095268910) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789404873) (lf 1022435873004388378) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113811198697611) (lf 3482023) (lf 113811198697611) (lf 113811198697611)) (node (lf 59926672416781) (lf 1080958476085461020) (lf 59926672416781) (lf 59926672416781)) (node (lf 16174932173) (lf 1144039658134208564) (lf 16174932173) (lf 16174932173)) (node (lf 7584211023) (lf 124809065988158) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677910037) (lf 774706006252159006) (lf 1677910037) (lf 1677910037)) (node (lf 16174686377) (lf 1135033558256893980) (lf 16174686377) (lf 16174686377)) (node (lf 1108004270019068102) (lf 9150548944137946316878) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980582645) (lf 103363488743436) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636831121435) (lf 112159112134708) (lf 34636831121435) (lf 34636831121435)) (node (lf 1548349) (lf 9298122870339612098590) (lf 1548349) (lf 1548349)) (node (lf 8523538511) (lf 693631315072991244) (lf 8523538511) (lf 8523538511)) (node (lf 3195139) (lf 738671706910261268) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548875) (lf 3260687) (lf 6936669408524805292054) (lf 548875)) (node (lf 88521357582479) (lf 963872583764852794) (lf 88521357582479) (lf 88521357582479)) (node (lf 1432179320012783646) (lf 9298275992726942973982) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1892579) (lf 1022407284896333838) (lf 1892579) (lf 1892579))) (node (node (lf 1006739467) (lf 3211591) (lf 8560181053094384680996) (lf 1006739467)) (node (lf 2751782949) (lf 1144037459715145824) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 9298122879135705120814) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 1022408385884373028) (lf 909355) (lf 909355))) (node (node (lf 1187981) (lf 3539325) (lf 1187981) (lf 1187981)) (node (lf 130303739076749) (lf 131948911951900) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 8265105217603160948794) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 16846127196) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7969822190145161576596) (lf 1116979577059786757) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661720085) (lf 7600842271570151194654) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950553) (lf 9371972927815693402198) (lf 16711950553) (lf 16711950553)) (node (lf 16577781975) (lf 82472901722126) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597603) (lf 3375389) (lf 127553416003606) (lf 1597603)) (node (lf 10625756950164884619280) (lf 963882479369502796) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161584323) (lf 9371783753541599313964) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1022418280415428628) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 3473755) (lf 118759067680816) (lf 42333143965709)) (node (lf 15637749925) (lf 1144046255673950320) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 9372080992216517935150) (lf 1679437) (lf 1679437)) (node (lf 2056395) (lf 1022435873809694758) (lf 2056395) (lf 2056395))) (node (node (lf 14161207443) (lf 3489890309) (lf 14161207443) (lf 14161207443)) (node (lf 97318524510351) (lf 1135019264605519900) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832836757) (lf 9372080998813587701818) (lf 14832836757) (lf 14832836757)) (node (lf 974899) (lf 7231790286609372577804) (lf 974899) (lf 974899))) (node (node (lf 837756402512576650) (lf 1008900883457245228) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1515577) (lf 7896044219945569435678) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 9150621011627589025888) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521802424) (lf 91268994875406) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1171591) (lf 3440941) (lf 103364428267546) (lf 1171591)) (node (lf 8338730055520019054755) (lf 1080977169192976462) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369576645) (lf 8412724198492798189612) (lf 15369576645) (lf 15369576645)) (node (lf 62129454243941) (lf 1022435872735952918) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 43433863553039) (lf 3342697) (lf 127555966140476) (lf 43433863553039)) (node (lf 11611234443) (lf 1008893184392282140) (lf 11611234443) (lf 11611234443)) (node (lf 14832738445) (lf 1135024762163740724) (lf 14832738445) (lf 14832738445)) (node (lf 16980517101) (lf 1022420481854636088) (lf 16980517101) (lf 16980517101))) (node (node (lf 10256777027746147745798) (lf 131950321729564) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11216124826914795094032) (lf 1026943867054456860) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973401671) (lf 9150611993433217990732) (lf 5973401671) (lf 5973401671)) (node (lf 2056371) (lf 8117288045344570212364) (lf 2056371) (lf 2056371))) (node (node (lf 51131384602653) (lf 963865986829303854) (lf 51131384602653) (lf 51131384602653)) (node (lf 11584834534455804051498) (lf 8265069173412979130398) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510272591) (lf 9298240003512342544486) (lf 6510272591) (lf 6510272591)) (node (lf 1139548161054703804) (lf 5903633724897170210836) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1187975) (lf 3391803) (lf 108862389141536) (lf 1187975)) (node (lf 1026915284316102788) (lf 1135024762768031830) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7896134315035445444742) (lf 1144009971319865390) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803301) (lf 16845586458) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7600842263877932630150) (lf 3424627) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 90673421238059478307651620) (lf 95661001654300) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16175079631) (lf 1117024657037197364) (lf 16175079631) (lf 16175079631)) (node (lf 7449927727) (lf 2056254) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214797333) (lf 86870344499230) (lf 2214797333) (lf 2214797333)) (node (lf 3959857203) (lf 1144046255204073500) (lf 3959857203) (lf 3959857203)) (node (lf 1108004270018969750) (lf 8855446074954330406990) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2072821) (lf 108861046964236) (lf 2072821) (lf 2072821))) (node (node (lf 2214846487) (lf 123154362794036) (lf 2214846487) (lf 2214846487)) (node (lf 33539064438813) (lf 8855446048566051340318) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 1022408384273760268) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 91269397528596) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3227925) (lf 6936696430122569564182) (lf 1138821)) (node (lf 87971601793174) (lf 1026922978548154426) (lf 87971601793174) (lf 87971601793174)) (node (lf 12685025441) (lf 7895990184446622285868) (lf 12685025441) (lf 12685025441)) (node (lf 57731139018789) (lf 1022425976594284558) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403029131) (lf 3391821) (lf 96768163708966) (lf 10403029131)) (node (lf 3288670245) (lf 1117018060839911524) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 8855446057362144362542) (lf 15638143177) (lf 15638143177)) (node (lf 13355938164704931299370) (lf 124805576114212) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 8707655931444491223180) (lf 918836583665713180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1761491) (lf 9298122885732774887482) (lf 1761491) (lf 1761491)) (node (lf 16175194345) (lf 5903597691702104670220) (lf 16175194345) (lf 16175194345))) (node (node (lf 3959660571) (lf 1134993976442454046) (lf 3959660571) (lf 3959660571)) (node (lf 93091568025196665124454420) (lf 8855220868584682405918) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136904298930377) (lf 9371981935014948159574) (lf 136904298930377) (lf 136904298930377)) (node (lf 66527500640313) (lf 6936669404126758780942) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 172037) (lf 3244321) (lf 8117288053041151606810) (lf 172037)) (node (lf 15100813471) (lf 1035940073407561804) (lf 15100813471) (lf 15100813471)) (node (lf 1613893) (lf 9150503889449974857772) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 990873288526495764) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81000834017446539126980612) (lf 3408225) (lf 103366441533496) (lf 81000834017446539126980612)) (node (lf 8560118009301034123428) (lf 1135043454599921784) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132458639373) (lf 1135009369000722484) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 16845684774) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 102263507337244) (lf 1220629) (lf 1220629)) (node (lf 792729753094504590) (lf 1026933971449659420) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14832672917) (lf 8412679180088710447180) (lf 14832672917) (lf 14832672917)) (node (lf 13651122103079349665842) (lf 8117243009348296425484) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 51129505521691) (lf 1116987274514333740) (lf 51129505521691) (lf 51129505521691)) (node (lf 1405189058262794264) (lf 8855274911780210950174) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 68725987057741) (lf 9298240000213807661152) (lf 68725987057741) (lf 68725987057741)) (node (lf 2072827) (lf 8560117990604973473806) (lf 2072827) (lf 2072827)))) (node (node (node (lf 139271) (lf 3178801) (lf 118757591285786) (lf 139271)) (node (lf 55528894341157) (lf 1144027563976278094) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 9371972904725949218860) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642341) (lf 16845553686) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370723237347941498886) (lf 3457387) (lf 108864805060676) (lf 81605370723237347941498886)) (node (lf 12550758563) (lf 1116979577059786780) (lf 12550758563) (lf 12550758563)) (node (lf 5302181903) (lf 1080987063388209204) (lf 5302181903) (lf 5302181903)) (node (lf 15906676941) (lf 1044959920468590648) (lf 15906676941) (lf 15906676941))) (node (node (lf 118208171548823) (lf 136347495137287) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849709) (lf 1135030259721961500) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839052823) (lf 9371981929517390020684) (lf 5839052823) (lf 5839052823)) (node (lf 9224480056518695862450) (lf 90169349013516) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569869) (lf 1035923580733145134) (lf 51131384569869) (lf 51131384569869)) (node (lf 11584834533905444192282) (lf 9150512888952648220702) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510207007) (lf 9372081023002843512934) (lf 6510207007) (lf 6510207007)) (node (lf 2089087) (lf 5903651739295679725588) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1187973) (lf 3522875) (lf 91270471270436) (lf 1187973)) (node (lf 88859811084653856798556166) (lf 1144031961552699399) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 8264979110216524578862) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 1022418281220735008) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1140973581) (lf 3408249) (lf 1140973581) (lf 1140973581)) (node (lf 97318390292645) (lf 1008901980485435420) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174915785) (lf 1144050653250650164) (lf 16174915785) (lf 16174915785)) (node (lf 16175194343) (lf 1022435875957178438) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972959257) (lf 927828393583034398) (lf 5972959257) (lf 5972959257)) (node (lf 3959840787) (lf 774706000816341022) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769431) (lf 9371972923417646891086) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 127552744914956) (lf 8121147495) (lf 8121147495))) (node (node (lf 17044242358287) (lf 126452763508788) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570810925) (lf 8486529181489698734110) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555800609) (lf 1130506869958737932) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227913) (lf 846758097967349780) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 90170020102166) (lf 1138823)) (node (lf 1318945) (lf 1080966174210916410) (lf 1318945) (lf 1318945)) (node (lf 12617973920) (lf 963864884029063212) (lf 12617973920) (lf 12617973920)) (node (lf 107598678076771388835266596) (lf 15234875406) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476787339) (lf 3211609) (lf 127554489745446) (lf 11476787339)) (node (lf 7046832169) (lf 1144039658738401380) (lf 7046832169) (lf 7046832169)) (node (lf 647243) (lf 8486529190285791756334) (lf 647243) (lf 647243)) (node (lf 1941707) (lf 15235055652) (lf 1941707) (lf 1941707))) (node (node (lf 3422740499) (lf 95666437472263) (lf 3422740499) (lf 3422740499)) (node (lf 1433647) (lf 1026922976333217820) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 9150593969139103825978) (lf 14430134419) (lf 14430134419)) (node (lf 16175145137) (lf 639588117061419020) (lf 16175145137) (lf 16175145137))) (node (node (lf 85231410240267290920763402) (lf 783720902088310828) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12013854871) (lf 837756396002246686) (lf 12013854871) (lf 12013854871)) (node (lf 6241804315) (lf 9298276023513268551766) (lf 6241804315) (lf 6241804315)) (node (lf 113643491687329514818043960) (lf 6493974567954688507918) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1220741) (lf 3309861) (lf 90170288537626) (lf 1220741)) (node (lf 2617548835) (lf 1117004866834595916) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 9371873825534146887724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 16845537300) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552835723) (lf 3424613) (lf 120958627840056) (lf 112711552835723)) (node (lf 3959791659) (lf 1144052852877934716) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939107644646129676) (lf 1144026463994478644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194605) (lf 124806381420592) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182728842672787832836) (lf 123154228576284) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1071953480082833550) (lf 1144027563506122780) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 990910679371776148) (lf 9298122895628379537484) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007251) (lf 7969687071156861091852) (lf 2007251) (lf 2007251))) (node (node (lf 33537051025421) (lf 95666571739182) (lf 33537051025421) (lf 33537051025421)) (node (lf 2039993) (lf 7600977379558972555294) (lf 2039993) (lf 2039993)) (node (lf 16980386013) (lf 9372081019704308629600) (lf 16980386013) (lf 16980386013)) (node (lf 1711436585663037532) (lf 990869989521604622) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 204817) (lf 3424565) (lf 96767761055776) (lf 204817)) (node (lf 88255274414894044227608580) (lf 1026938371710943318) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821735768226848774) (lf 9372026947921477763116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789404901) (lf 1022413882771505178) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 113810124972175) (lf 3375473) (lf 127556637229126) (lf 113810124972175)) (node (lf 24741897609229) (lf 837764092583575580) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165199) (lf 1035953265466703924) (lf 13893165199) (lf 13893165199)) (node (lf 15906480301) (lf 1022438074309378108) (lf 15906480301) (lf 15906480301))) (node (node (lf 14429642899) (lf 139646432673797) (lf 14429642899) (lf 14429642899)) (node (lf 11879686313) (lf 1117018059967332380) (lf 11879686313) (lf 11879686313)) (node (lf 119311441649815) (lf 8265105228598277226574) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 96766418878476) (lf 8121131061) (lf 8121131061))) (node (node (lf 85837127663781805736230924) (lf 1135002772669693998) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1126003273486450842) (lf 8412679154799943008286) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 712735) (lf 9372081032898448162936) (lf 712735) (lf 712735)) (node (lf 140204511772910) (lf 6936696429023057936404) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1253521) (lf 3309887) (lf 96768029491236) (lf 1253521)) (node (lf 11745435815) (lf 1035951068523839584) (lf 11745435815) (lf 11745435815)) (node (lf 5973286981) (lf 9371864819434403758126) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579048063144) (lf 1022425977802244128) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3288473613) (lf 3187075) (lf 3288473613) (lf 3288473613)) (node (lf 103915460059277) (lf 1116988373152940060) (lf 103915460059277) (lf 103915460059277)) (node (lf 16175079625) (lf 8412634134196832010298) (lf 16175079625) (lf 16175079625)) (node (lf 17114718439) (lf 16845946950) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393367) (lf 963857190736281630) (lf 12416393367) (lf 12416393367)) (node (lf 12550824099) (lf 8264916051025648255006) (lf 12550824099) (lf 12550824099)) (node (lf 15101272279) (lf 9372062995410194464846) (lf 15101272279) (lf 15101272279)) (node (lf 7986798679) (lf 666610814337318926) (lf 7986798679) (lf 7986798679))) (node (node (lf 2080595983) (lf 138547391594548) (lf 2080595983) (lf 2080595983)) (node (lf 16980091067) (lf 9371972897029367824414) (lf 16980091067) (lf 16980091067)) (node (lf 15101304993) (lf 990868890479984652) (lf 15101304993) (lf 15101304993)) (node (lf 3178765) (lf 990873288056487956) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 548871) (lf 3162383) (lf 120956211920916) (lf 548871)) (node (lf 4228112399) (lf 918836587625283642) (lf 4228112399) (lf 4228112399)) (node (lf 69823216705583) (lf 9150666011339979096094) (lf 69823216705583) (lf 69823216705583)) (node (lf 811075) (lf 1022398488803180558) (lf 811075) (lf 811075))) (node (node (lf 1646761) (lf 3260741) (lf 1044925280483262500) (lf 1646761)) (node (lf 15503581351) (lf 1135030260460388448) (lf 15503581351) (lf 15503581351)) (node (lf 14564270279) (lf 8486466139891008454702) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 10738229280) (lf 909421) (lf 909421))) (node (node (lf 1187983) (lf 3441021) (lf 1187983) (lf 1187983)) (node (lf 130304007577741) (lf 117653515960348) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069697327248) (lf 8265069188806141919290) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16040714415) (lf 1044959922884509788) (lf 16040714415) (lf 16040714415))) (node (node (lf 12416458905) (lf 1035914784640122910) (lf 12416458905) (lf 12416458905)) (node (lf 33538930286613) (lf 9371720695450234617886) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709622509721) (lf 9150593984532266614870) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783975) (lf 5903633721598635327502) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597579) (lf 3326231) (lf 10066837526) (lf 1597579)) (node (lf 87046200935750735069642768) (lf 1144016568860000314) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 8855274919476792344620) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 1022407285298987028) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1155085) (lf 3359067) (lf 11811668016) (lf 1155085)) (node (lf 15637749927) (lf 1144040758250029158) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 9372026949020989390894) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 124805710331942) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 94567060045852) (lf 14161191059) (lf 14161191059)) (node (lf 34637904994319) (lf 963882476215304220) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832787605) (lf 9298239979323086733370) (lf 14832787605) (lf 14832787605)) (node (lf 958515) (lf 6493920523659648335884) (lf 958515) (lf 958515))) (node (node (lf 102265185853586) (lf 918828890909671468) (lf 102265185853586) (lf 102265185853586)) (node (lf 1107986675349635222) (lf 1134993975837884446) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1810525) (lf 9150612004428334268512) (lf 1810525) (lf 1810525)) (node (lf 136904835801273) (lf 8560027918612425900046) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 188423) (lf 3309863) (lf 7231970438291049119770) (lf 188423)) (node (lf 12013838499) (lf 1008919575154917454) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 9150548925446248644652) (lf 15369543875) (lf 15369543875)) (node (lf 9076843046387410583718) (lf 1130494776001740822) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 918828891447050372) (lf 3408231) (lf 108864268189756) (lf 918828891447050372)) (node (lf 11745468587) (lf 918821190502694940) (lf 11745468587) (lf 11745468587)) (node (lf 15906480325) (lf 1035945568885194804) (lf 15906480325) (lf 15906480325)) (node (lf 8389500973) (lf 11811971120) (lf 8389500973) (lf 8389500973))) (node (node (lf 1237015) (lf 126452763508764) (lf 1237015) (lf 1237015)) (node (lf 62125695688721) (lf 1117010363385823260) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 9371954907919625748556) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 6936696424625011425292) (lf 2023603) (lf 2023603))) (node (node (lf 51129505521685) (lf 963865983540641797) (lf 51129505521685) (lf 51129505521685)) (node (lf 1531963) (lf 9298077834343338311710) (lf 1531963) (lf 1531963)) (node (lf 794703) (lf 9298276031209849946212) (lf 794703) (lf 794703)) (node (lf 139104664395965) (lf 118756785979406) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 598057) (lf 3309881) (lf 990879885126254624) (lf 598057)) (node (lf 8412490009117514285188) (lf 1117010364258517078) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486173379) (lf 963865983540690990) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404841) (lf 1022438072027676698) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113811198828687) (lf 3506545) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538124849165) (lf 1116987273641295900) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214353) (lf 1080990361923141684) (lf 13893214353) (lf 13893214353)) (node (lf 7584210991) (lf 124809334456382) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797335) (lf 774706006386376734) (lf 2214797335) (lf 2214797335)) (node (lf 16174686353) (lf 1144040757645852700) (lf 16174686353) (lf 16174686353)) (node (lf 972895731106496662) (lf 9298122896727891165262) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712114405) (lf 990868890009976844) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214846491) (lf 113258623778868) (lf 2214846491) (lf 2214846491)) (node (lf 33539064504365) (lf 9371909846634584522782) (lf 33539064504365) (lf 33539064504365)) (node (lf 5839118367) (lf 1022401787203895308) (lf 5839118367) (lf 5839118367)) (node (lf 3227907) (lf 8560027921910960783380) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286739) (lf 3326223) (lf 693636810148102166) (lf 286739)) (node (lf 87421577519247) (lf 963872583899070522) (lf 87421577519247) (lf 87421577519247)) (node (lf 1432213954964602910) (lf 9372062969021915398174) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1859779) (lf 1022408384407977998) (lf 1859779) (lf 1859779))) (node (node (lf 1812045835) (lf 3260743) (lf 118758262374436) (lf 1812045835)) (node (lf 3288670247) (lf 1035953267547095140) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 9371909855430677545006) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 1022413883442593828) (lf 811083) (lf 811083))) (node (node (lf 11879587985) (lf 3359103) (lf 11879587985) (lf 11879587985)) (node (lf 130304812884109) (lf 136347495333916) (lf 130304812884109) (lf 130304812884109)) (node (lf 712787) (lf 8486466146488078221370) (lf 712787) (lf 712787)) (node (lf 13577312605488510992432) (lf 15571116136) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1269787) (lf 1116979577932939294) (lf 1269787) (lf 1269787)) (node (lf 64325524299797) (lf 7895990176750040891422) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101272217) (lf 8855473100950141190230) (lf 15101272217) (lf 15101272217)) (node (lf 2023655) (lf 5903651735997144842254) (lf 2023655) (lf 2023655)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 6936696432321592819738) (lf 7158066364012550996100)) (node (lf 10625756950164750401552) (lf 1008918475643289676) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13624729795) (lf 7600977387255553949740) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 1022420479438716948) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217805837) (lf 3490139) (lf 120958090969136) (lf 42334217805837)) (node (lf 12416589993) (lf 1144046255204073479) (lf 12416589993) (lf 12416589993)) (node (lf 51132458688581) (lf 963872580610506804) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056363) (lf 1022438072832983078) (lf 2056363) (lf 2056363))) (node (node (lf 12013756563) (lf 8925904924) (lf 12013756563) (lf 12013756563)) (node (lf 97318524477583) (lf 1144026463994478620) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443449541) (lf 7896134317226884448332) (lf 16443449541) (lf 16443449541)) (node (lf 811091) (lf 8117234002149041668108) (lf 811091) (lf 811091))) (node (node (lf 18143888236565) (lf 1026915281966759980) (lf 18143888236565) (lf 18143888236565)) (node (lf 66524279119913) (lf 8264979101420431556638) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369933) (lf 9298194964217533874272) (lf 8389369933) (lf 8389369933)) (node (lf 9187586568371679461560) (lf 792711603903922190) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1237127) (lf 3457325) (lf 10335272986) (lf 1237127)) (node (lf 1351717) (lf 1080977169327194190) (lf 1351717) (lf 1351717)) (node (lf 15369609413) (lf 9150593961442522431532) (lf 15369609413) (lf 15369609413)) (node (lf 66527500755045) (lf 1022438071759241238) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 43433863667727) (lf 3359083) (lf 14496235582) (lf 43433863667727)) (node (lf 11745452195) (lf 1026907583170199580) (lf 11745452195) (lf 11745452195)) (node (lf 15906480269) (lf 1144031961552699444) (lf 15906480269) (lf 15906480269)) (node (lf 16175177933) (lf 1130506872911527992) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777031044749778950) (lf 131948911755271) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 11216124826914660876304) (lf 1035951066443415580) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5973401623) (lf 9371972922318135263308) (lf 5973401623) (lf 5973401623)) (node (lf 1859795) (lf 87970325725196) (lf 1859795) (lf 1859795))) (node (node (lf 33537050976269) (lf 1008901982968873006) (lf 33537050976269) (lf 33537050976269)) (node (lf 11584834534455804051482) (lf 8412643126002923978782) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8523620439) (lf 9372026979807314968678) (lf 8523620439) (lf 8523620439)) (node (lf 1139548161054572732) (lf 675621312126959636) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1253511) (lf 3440955) (lf 118757993938976) (lf 1253511)) (node (lf 1368103) (lf 1135024762163740679) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 7527109347266800336942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 1022407286104293408) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7600842271574581174406) (lf 3473779) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 90673421238059478307651596) (lf 837765192095219740) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101190289) (lf 1135039055815114804) (lf 15101190289) (lf 15101190289)) (node (lf 8523735119) (lf 1022425980218163268) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410069) (lf 86870478716958) (lf 3825410069) (lf 3825410069)) (node (lf 3557187619) (lf 1135043453861691420) (lf 3557187619) (lf 3557187619)) (node (lf 1108003719927611542) (lf 9150593980134220103758) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007269) (lf 118756651761676) (lf 2007269) (lf 2007269))) (node (node (lf 34636831121423) (lf 125353251864628) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860077) (lf 9150593953745941037086) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321753) (lf 1022413881831981068) (lf 6510321753) (lf 6510321753)) (node (lf 3383707) (lf 96766955749396) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 720658407912374294) (lf 1204357)) (node (lf 87971601793166) (lf 1035930177802911802) (lf 87971601793166) (lf 87971601793166)) (node (lf 12416589985) (lf 9150368781461153497132) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280644) (lf 1022435872199081998) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476770955) (lf 3457357) (lf 101166210285606) (lf 11476770955)) (node (lf 3825541157) (lf 1117018059967332359) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 9150593962542034059310) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 1022425978070679588) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486540) (lf 927843783054671900) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728707) (lf 9371909862027747311674) (lf 1728707) (lf 1728707)) (node (lf 16175194289) (lf 6124958620587021942796) (lf 16175194289) (lf 16175194289))) (node (node (lf 3959676955) (lf 1134993976576671774) (lf 3959676955) (lf 3959676955)) (node (lf 12416606359) (lf 9150368773764572102686) (lf 12416606359) (lf 12416606359)) (node (lf 136904298930329) (lf 9150666042126304673878) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466164312) (lf 693632412101591054) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 303109) (lf 3277089) (lf 87971265249306) (lf 303109)) (node (lf 15100813465) (lf 1035940073541779532) (lf 15100813465) (lf 15100813465)) (node (lf 55530505150531) (lf 9371864818334892130348) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777095) (lf 1022438071625023508) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 12348538936) (lf 81000834017453136196747268)) (node (lf 1400875) (lf 1144050653720461432) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153092) (lf 1144016568389681204) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584194661) (lf 1022418282294476848) (lf 7584194661) (lf 7584194661))) (node (node (lf 29139004465171) (lf 102263641554972) (lf 29139004465171) (lf 29139004465171)) (node (lf 1071953480082866342) (lf 1035941170838618140) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16443482261) (lf 8486466156383682871372) (lf 16443482261) (lf 16443482261)) (node (lf 2023669) (lf 82472767504396) (lf 2023669) (lf 2023669))) (node (node (lf 15944730714125) (lf 1135001673023848492) (lf 15944730714125) (lf 15944730714125)) (node (lf 11511308765289616048152) (lf 9150422816960100646942) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725987057693) (lf 9372026976508780085344) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089211) (lf 101164599672846) (lf 2089211) (lf 2089211)))) (node (node (node (lf 204807) (lf 3211569) (lf 120956614574106) (lf 204807)) (node (lf 88253503491431971867082756) (lf 1144027564110495822) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 9150620983040286703660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 1022405086678351898) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81605370723245044522893318) (lf 3506539) (lf 120959433146436) (lf 81605370723245044522893318)) (node (lf 12550758539) (lf 1134993975837704220) (lf 12550758539) (lf 12550758539)) (node (lf 13893198023) (lf 1117015860944044084) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 15235219512) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429659287) (lf 136348502523932) (lf 14429659287) (lf 14429659287)) (node (lf 11879702697) (lf 1144037459110920220) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748167) (lf 9372026965513663807564) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 747674508118507532) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663781805736280084) (lf 1080959577006932014) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399648923) (lf 9298086841542593069086) (lf 103916399648923) (lf 103916399648923)) (node (lf 8523620383) (lf 9298276037806919712880) (lf 8523620383) (lf 8523620383)) (node (lf 8523800639) (lf 6936669407425293664276) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1253509) (lf 3162431) (lf 6936768495413189017636) (lf 1253509)) (node (lf 10847144904496058220550) (lf 1144031962157006934) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4899528773) (lf 9297996778346138517550) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803273) (lf 1130506871300915232) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2214731791) (lf 3424633) (lf 2214731791) (lf 2214731791)) (node (lf 97318390292621) (lf 1026916379263352860) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079629) (lf 1144052852273938484) (lf 16175079629) (lf 16175079629)) (node (lf 17114734831) (lf 1022438074980466758) (lf 17114734831) (lf 17114734831))) (node (node (lf 5973155865) (lf 927828393717252126) (lf 5973155865) (lf 5973155865)) (node (lf 1532083) (lf 6862963501421172195358) (lf 1532083) (lf 1532083)) (node (lf 12691792317210438467608) (lf 9371981930616901648462) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121147479) (lf 5903624714399380570126) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636696870935) (lf 131950321729588) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570810909) (lf 8855464062964560855070) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401323098144) (lf 124803965501452) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260681) (lf 8117414150532183326740) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 96767089967126) (lf 1204359)) (node (lf 53328528793629) (lf 1116994971095728186) (lf 53328528793629) (lf 53328528793629)) (node (lf 12617908384) (lf 1008900880973856812) (lf 12617908384) (lf 12617908384)) (node (lf 130307766132933) (lf 16845488142) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624270987) (lf 3227993) (lf 101166881374256) (lf 13624270987)) (node (lf 7046897705) (lf 1080990363332509798) (lf 7046897705) (lf 7046897705)) (node (lf 614467) (lf 9298185929530488422446) (lf 614467) (lf 614467)) (node (lf 1941675) (lf 16845668388) (lf 1941675) (lf 1941675))) (node (node (lf 5570224147) (lf 138547391594503) (lf 5570224147) (lf 5570224147)) (node (lf 26941189349415) (lf 1080966172666970140) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832836819) (lf 9298167921729048674362) (lf 14832836819) (lf 14832836819)) (node (lf 1085498367919587504) (lf 8117206980551277395980) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 102815008776339) (lf 94566925893676) (lf 102815008776339) (lf 102815008776339)) (node (lf 16577257623) (lf 927828389891833886) (lf 16577257623) (lf 16577257623)) (node (lf 6241738779) (lf 9372062999808240975958) (lf 6241738779) (lf 6241738779)) (node (lf 136905775456473) (lf 6936696425724523053070) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1351813) (lf 3162407) (lf 747682204699901978) (lf 1351813)) (node (lf 2886000675) (lf 1135019265209892940) (lf 2886000675) (lf 2886000675)) (node (lf 11953940559313576148996) (lf 8265105209906579554348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 1022401787874983958) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 3457381) (lf 882808885621538876) (lf 112711552868493)) (node (lf 3020251147) (lf 774706000279355420) (lf 3020251147) (lf 3020251147)) (node (lf 12249124504285601103884) (lf 963883575726948404) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8389501029) (lf 1022425978875985968) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182836929063844724740) (lf 123154362794012) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1071952929991475342) (lf 1008923970718318620) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269854691476) (lf 9371909871923351961676) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007219) (lf 8117261023746805940236) (lf 2007219) (lf 2007219))) (node (node (lf 51129237069837) (lf 837765197128482862) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622825) (lf 7896125284738862252062) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218701) (lf 9298194966416557129828) (lf 139103322218701) (lf 139103322218701)) (node (lf 1711436585663037500) (lf 1044913185855356942) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 335889) (lf 3473717) (lf 101165807632416) (lf 335889)) (node (lf 125905424130211) (lf 1026938371845161046) (lf 125905424130211) (lf 125905424130211)) (node (lf 118211393167559) (lf 9298276000423524368428) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835916005) (lf 1130506870898262042) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 113811198713999) (lf 3408241) (lf 120960775323736) (lf 113811198713999)) (node (lf 33538393350181) (lf 927836086473162780) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714383) (lf 1080989262411497524) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 1044959920737026108) (lf 1957999) (lf 1957999))) (node (node (lf 14429708439) (lf 139646903238684) (lf 14429708439) (lf 14429708439)) (node (lf 11879686289) (lf 1144039658134208540) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 8412679181188222074958) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566565) (lf 101164465455116) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302559) (lf 1144009971790233646) (lf 1302559) (lf 1302559)) (node (lf 1126003273486385306) (lf 8486466131094915432478) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1040463) (lf 1022395190134030348) (lf 1040463) (lf 1040463)) (node (lf 17114808566) (lf 720657308400746516) (lf 17114808566) (lf 17114808566)))) (node (node (node (lf 1384593) (lf 3350935) (lf 828752495550857252) (lf 1384593)) (node (lf 15503532199) (lf 1080987064797626464) (lf 15503532199) (lf 15503532199)) (node (lf 7047028805) (lf 7896134300734210031662) (lf 7047028805) (lf 7047028805)) (node (lf 8855486620552901755048) (lf 1022435873407041568) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511141) (lf 1135002771930857500) (lf 103915728511141) (lf 103915728511141)) (node (lf 16175079569) (lf 8855355991966666555450) (lf 16175079569) (lf 16175079569)) (node (lf 16040911055) (lf 1022438076188426328) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563877015) (lf 1008893186875850782) (lf 14563877015) (lf 14563877015)) (node (lf 12550824083) (lf 8412490003615593103390) (lf 12550824083) (lf 12550824083)) (node (lf 14564384969) (lf 9372081009808703979598) (lf 14564384969) (lf 14564384969)) (node (lf 17114800375) (lf 8117234003248553295886) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228112411) (lf 138547525812276) (lf 4228112411) (lf 4228112411)) (node (lf 139100906021037) (lf 8855473070163815612446) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272225) (lf 1022438071088152588) (lf 15101272225) (lf 15101272225)) (node (lf 3195149) (lf 9932619796) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p37736 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1043db874b0e72497c74f89b90b9226b274fc03b007e3a7a930c8e5117d3a7e7658e9f05c23812517c5c9145d497e2c68540a4bb0114069840b01a9493637486308feb23c43fa8068a46722f447c8906a44b05f4044521d8aba0862898c89b103b23f440e4f058b2e02224e6c1872449227e90f921d113e1d0439c924d0f5a1c7433c89cd22613ad61138821a46620824e6cf051d961d2c3a086af0d46013c026805100a6395470f8eb506723bf42b583250aa2273292dc89d102723fc409489fa43a487c92686630f2601b4079810d022213fc27884fb113d4966612925787d630b244fce8b1c0a227c2e18f0ca4ab48ac3f9489f9e0a05d43a587390b4e17d40e5853b22d63bf423c857b113e23c4928c835045d493692884ff09e2160492652518f4e19e492852538aaa135452252518b260224028804f0e821d341d3524f822e052a926c7b724934924925c5c50b8e17246b45249a49235cc2ec8d8aa493176c923c5df1ab949169148dbca2cb08943ffd1650ffd490e27f8088a4830444210523f809e01441d5523d8ec648ee47c88ed0e6948e6478889ea46f20c4403c8fd100d48d644f923391e220d2918d211245f35fc2ec8da0a423176c908522d877a1eb2915c8ff0ffd48a62ed8d88a44f0624912c10f0111488e0278051074d48861f783eb133d487e39c8741077a1eaa90ec7410e7219dc24887a8a437044404452198b261eb253dc5db0bbe357a53cca7914f6022290bc57b0fef01a43fb88a086c70d8c0444a9d95362a740445215820e0222909c18b011106a62c08568834f06a401181a6a423177c6b3520f86ce0d94044520d86aa1bec19d454587560e8c094817d02c114f629e873d0a89482e21884290a7547a63db87870dfa1f728bac7b522e9464e8f487dc919f1a543859193119d48260898088a26f06542d89136a40f220443a520586a60cda901c8e5119545e634a917910e1243e487886b0e5b1f6439683cca40344a448051ff8e1a0d0419b48b5920a22d28fec10501d547ee16891a0a3f3115431851f785a243ee3dc83fd21f51f3636687cca3eb123c044482991fa20a28f9c83723e31fdc0344863906a23c443151ef855a1a0a433c8b310cd47662be91d8a3db18f434051eb82a602223f7c7ef109147a63a383daa3cf16f43e7c3fd0f9d479646a86948fb71bdc3ed47cf8f721db43e751e38f121f6a3f5c7eb120547861bb9184a3bf1fbc48087bea3bb1ee416883dea3b70b4435951d98a2a15a28ebc73f0ea614fa453c911114d475604080850475474e23590e4a1df1ee487751d185ae06848d051cf8eda14fa874c7b921d1473628b8519005d472e3dc83e2a393057c10a51c78f72305a8e2c7b90f121f7a8e1c7b90fc147063c8815f075515b60af85678ada1d142b351bf895612a401751bd8f7a46ee8c191b98ef21ba43ec46358c0a18d28dbc60d0dfe11ac3c68648a29b128c8a651b5854e0a8431248af8d9a22ba8d9c60d0c220a22457c7b907fa22ba8d8c7ef119e1a528d7c7c5235b1a544808911119d22be3b687cc8fdb1fb445748a9920a22a28d5c2cb21f946a625384a5005d469e01581a4a34b232448a51a38c1e184401751a18f720ddc1f1489791ca225a8cfc5bf0db21f428cec6bd0932466e05784baa3331c348cbc903120a237a8cad0e711b9464e48888dca29b1b748a651918dc61f628c7c6d50d6546368348fff03863da28c5c0e723130b4419d51878c161b5c8a651858f22057c1d25183a2e2243a8c0c3a522ff1d4c2b748c991f22322468c8d10d2945f62009132a2f71a54456917991ca23528bbc361062545d62de876d0f9545ce4539171922224028b7c8e510a545b607880ef004601f40b04865876a01a443287f791b61fda8b5c42908dd45a601f82a1048609a2060c03b060a03028b3c81322cb23fc419516381f608928b0c127024a1d528afc79102c1457601e837b028943963c790e4a2b7121426d8504a2b300f40c18088a2af183431f86b2a2ab090c133515380a20b1c1648288a2a3182c3078450a29f1b54367867ea29b1ee416586b2a2971bfc25186b2a29301441528088a28f048c0a251458246060c0a2514380a612240445141861244fe01d80c0a27b105c8534001801a0014000806908ae1fc4445c8fd111544ee3db877f227113ce2798088a2731c143ee513787a644d639985a4a2671ed4369876b0f990f0e1e19131878a0222897c3bd083944b6249808891af226434a87ed11ad44ae38384e0a2532444435512786f20ee413d83a2a24b09f41ab833ca24708c40a982188a0f083c1d545018a020204283512182be086a88fc465005d44763dc82cb07f60f7a87ac6c921e9446e36d8401062d44662e48dcea22f1db488b461d8c061d8c361861ca22f0ddc3dc83fd0f9a1a7c1ed51158f6a1b6c3b684010f99444e0af8568a223182c311510f904223c4405510d8f221d52885c4990d2944260cb83d4a20f0ddc3aa51058eca440e3da87cea203182c227862aa1ff1d8436383f50f7d43f63dc90fb86ee0f6a87cc7690f5943de489886d920a21b287ac0af05e143ce1b683cca1e31ed43e650ef86ee0b441ed461d84aa1872876c48f0d0543ae3258798a1d30ddc1ee48d1920a2342873c911121d43963068701050e192260bc78b0fc119f616082bd182d19ee33d80870cf9) (ReplayFast.packedGroup 6 0xec06340c38076030a126c611049910ce3078432828b00f40a240ed809a03b2078c04d01e11926306864882c3013c0b040ef809a03ba074c04d01d103ae02680ea818b00ec06240c980760322312c60b0c4918a630586288c8f183432346458c1a1912321c60d0c85099601f826484db00fc1364269807e09a2135c03f04d51146020845087b71ee41ed43dd8f720f721efc7b907bd0f863dc83e08c4f182c313462b8c1618aa3e9c7b50fa51f463da87d08f971ed43e552ab809a4aaa010c03f004146ce02891b2a2a301048a842df85c60b7c7aa47e38fc6004a960c0e9013a4afe04f86b2a57b3f2c0f19058a57711c430784310ea94ae67998fcd036e402a95bc75502664ac295ac6ab05ae0b543aa92b38a36147401752b18d561aa405291a2a55f1ba431952ab820e1364955442f885e11ba956c73b0e861ea2955c09f01d54aa6361825505d94a9e1bb91c0a54b17242f18bf0a547014c2b352198ed2486294dc7790ef6364a94acfc1064a426a2c4c1570b114a1682181b11eb949ee3c185690e7a1eb2935c7830ed2497e2c087ac99471bc43748ca2a2a714542a047b38ed2497a3d8c7b10e6e1eca7fecf671ffa070c833510b8956038c0524fdf890e12342194f058b2a3c127a4c17f02fa1eb22c4c5890acd292e91f802902520a241d549038f0a19e41df87aa804301c40108268917f3d247ef81d120cd21d681a901903ea3e8a3eec01d003e0692311c87511024a12035c06b002a01d403b862306b61f7493d8853877a22fa3eec35b0df60b4419d83770f0a0ef48d083a50842082411d84ed01d5188e44f87dd253601043118a852532214c4dd89ef13c6280435f88ed8ebe235616088b491971e1493748b5880e292a429c89f0fba4a6c54288b510a522fe201841a916b0ef416d84032529214e3b0929925360104311803b007e01e445a89d3142a26bc54d836d06c249ac18a84070de2477c325915321e62a3c438886f0c0a1de447288f9119623b431887350aa629743c283bd10a6057c1d448b58d7e1d8401d803f00f222fc4ce8361062a1e141de91df22a6108449483a3043a1cfc3d685710bfe273c2db87bf0bef17dc45a8902917f4a6494d803b00d6006c01f807900f622fc46a8407080a26e44cc8785077a0d8418a926d23be1a9c3589153046a0ea40af820d08e2138492448d5a53200ec01f8079134a289c1b083150f0a0ef420591df22a610844b883a9046a057c50885cf141922fe35f876125324a6c01d803f117e23543788361062a0adc487836123be1d8494d910b077a214c948c2350841442e50b8a11126a16dc8de4a85807600fc1f28a7d2442278c1fa89a494fb0d8418d4a4b8de2243a435c03d00824a423f7c7ef10d523563b080410c4626744d289af21e61afc55148538ec24a6c0208623007600fc1b0831523be0adc355885313a625a449489bf0d7e175c1b683cd139e21ac27b8911138224042dc87c490a71e14020862311aa214c50a48d58de2180c35f8a85142e261c87985d710e229f447284f709da235451a910b14952a1635f8a84927316bc49c4a858ec22a1245fc0410c462a6c4dc836124d6477c32588bf15494a6e035807900324a6a950c6031172216c30c83910c960eb43d5529f8ebe1afc3df528b8c1a4a2a94ec36105960c5294dc78506ee49bc144866324d14a663bf87daa52f217c427c8e5109d4a5601e803f252742147fd838921694a462c6853ca51f06dc72b50f3858243ca946cfe3036e3d3a945c6630f02499a429c6f10082188c160836d079a21c443a88e51102214c48d91b9151e198c9339289a3be09bc1a0832aa50f3f8c93ecf4f036e40da93bc2552109477e33191718dea1c7a860c25520f9243e3df9171121d42fe8608615217d46ee8bc8f47036e40ba8bcc1af03863cea45fc6bf0c061d8401d8041144e22fc4ef82c106da0f3424b886b122222e448086170f8a169c25784d114812a8e8ef886a950b46ec3df48bf944e277c160836d079a1bb48bc47dda4d2198c551864b0082188c54c87dd0df649ec4db835b22762aec93e89fd0dd21de436186030ec6186445c88bd117e244447c88e510d62314426885f0c6609bc19b82b705a2288c1b683e7250d1f7693b89fd077a1e144ed807900d649a4331801905122a1432580410c462a64301889f0ec60e8c1d4873f06d60ddc3d68a2305821f744db86c307ce186445c88bd117e244447c88e510d6213442f928787a60bc41ca81b712b11f7603b8075007600fc3ee4a858082188c54c807700ea00ec01f889f0f0a0ef41d183a90e7e1eb44fe8255136e1f761b083150d4e1f742ff8abb150a08ec0af85cf14d94a1648d91b8a4ef49dc941c35b24d94a061c8927f917e239442f527d84aa27f293dc03b007e0d541638314a4ef276c93b89fd0082188c54c92690c960ef493687630c060d041b089b70d860ae430c88bd11f2213417683e5083949e645e88f9109949de4fe80410c462a6412a89b706c249b293ac2551d2549ce1468eb0a4ab495403443e3865a0f8a938c06924aa02e2937c3bd074549b61de8420a4d700ec01f871f0d4e0c52934c7691d3d499e37a8644a43f1bec1ad871e9d3f0ef43c287aa8c47182c3b3866d0c45227e44f803b007e487c357871d062a3a7a932c5df13513a7e38e8e9ea4c716042b24e9f807a)) (q (ReplayFast.packedGroup 6 0x2ca28fac04123e9391e02480471c8d4f0e45e8798a783024406953bf8f1e19229dec6f10582243a9ddc23d04ed3ab677a8ead0c5e3c029dcd2b30ad14ede3bc91b9234a23929dac74727671d4c2b451138906444a9d8c8bd12294ebe11e8256a75b0c0413353ab9c720e3474d53a99b1a17246c053a785360d3a9d2c3f927471b1c3e153a18f720ddc886539f85960f7a9cec0af03b9493e927833aa73704240645399820603ba9cbc813103d4e5604a81a4a727026c0d25391820203229c7c1f51f410e4e42e8392a71b0a648f8538b87fa43a29c4c7590f814df61bb937d238d4e1e35387e09007200c40b53858de232529c1c28707554e0636287c2a6ff04a40b04905920a0a2401281a4a6fb1a9c8e5537b8db643c29bcc24f086a18aa9bbc6db26eb1004878537387fa1a7c87e53718dfe1e342358642a6df1254342536d84aa1d8c30c536b87d643ca9aac78526a94cde1fd932291f30ff499b88f921e14da61de87650f594d9e3ba923aa6cb043c11d536386f20a22884c405058244229b0c3bd24d54d7e1638316a6bb0b1c19d535b858e1aca9acc19707a54d5e12a839098671b1461953558ed248b29a9c3d70ea94d468df86b2a69f0fc45b653458ec21b1c9a2534d8efe1f7a9a5c093005d32863788ca0a6930d4c20f53098ec24c229a3c6c707f20bb2619c6c718654d161fa87c4a26f1bcc89b534385ae0f7a9a0c64b0c894cfe1fb933d8ec21f0299dc7fb120147ce8f982249a4f1ac418b4cefa67633bc1f48d26a6770fdc1f88cb2a67301fc041823a91f31a5c34f88f8a66f1cdc39f87e10d4e0f6a62dd33707ee0fcc62d533799de0fe461053358a7e14f43b78450a66714542b253318a2a14fa997c07d0a154cb60c883ce86170c2c359532b90261fc2994c6d70c554c9e1b683d2a64b1c1c359532385960f6a990c2bd07a54c7e35f875f0f7903c604e80f0a63b0b5416b91cca637025c89f5319830e0222968c65f25a14c5e2b88796a307460c3df5315848e0992989c10706754b8e214846c8b7f16fc97153118a2a14ea987c1e1204d036616980d906754c36228853aa61704a48af530987ee1f1243fc43b10fe01a2983c6d30ed61f2a982c75b0c2d23ce44788f288971b542259110a6070b4419f52e78da64b9a980c09b01d14bfe3b2929d092a1eb297ec7690b221eb297dc7eb11e946be24c91aea5f300ac23752f7856619fa97ac2b30d054bce2de853ea5e3060c0a252ef85a20f6a968c6d525a14bb6305844f0a824bae8b08144a0bf41cc837879520bd21663f9885906994ba640e87e8a5cf1dac88852e58b76113c28a857d0ede14ea971c6d90f954b8604d80eaa5bf1dfc3f052dd86b20d5c04452db8e0a478a96cc705182d4b5e1b683d48b6b16d496ac6c50f794b4e36a876f25a3113c88852cf87fa44ca966c6d322e94b2e90083d0a593041c07752c78db243c2962c70323c54b0e36c85c10f954b06088823aa35f0b041f891aea55f3e940f58f8ca5430aa4136529d8eca1eaa938c2b10cfd49be1af835d01110d3e3f98859069d493e0818088a49b1afc3e251f985820f528f2c2b10d05464e3bf91798e061f828b6c10501dd44de15c88d2a22710a42384a7d8fc61fa2525c76325412736019927092230134960490586f6292a47fc49b226d151691f854491fb1df48fc48f98f6e464a47bc605255d23c63c8911287c71ee41f148ef838a45e2475c047249d2396302924c91c71b4453e48db8da24a7246cc2af139923161bb926e9177013c8b646178c06185a09dc035027518c6302863084b300dc12c425b806e096a12bc03704ad10f601c843c887700e421d443f807210fa05ac033016902de01980b6816300cc05840b3806602ca05cc03301710536023814c8297011c0a5414f808e053a0a4c047029104fe01a813e81a3011406840d5808a0352069c04501a5035e02280d684eb012413a4277809209da139c04904e5050601a8140888300e4220425d806e097213cc04904f104f601a813c88b3012c22c445b8096116a22bc04b08ad1176025845c8c671814319484b920a212a44ac905112922de48288ba8ff724443fd488f92222312443c8db110d211646d88449077236c41d480391b6200a406c8db1019221646d888e8fcf23c43f3488191e22212421c8f110852056478881490a322044284899916e2262417c8b7105d234e47291e4919b239447148bd91f223da42ec8f910b9222647c88bc90ff21fc44448b390fe2332452c87f1149224e43f889290fb22cc43e485991662162423c8b3108d20f6459883c8fcb23fc3f2488391fe220a415c8ff10551f8e47e87e290ef23f443b483f91fa20fa39ac8ef0e691fee47587348d2b236434a47f991a61a52034c7fb00d11fce3fc80688fe31fcc03447e98fe201a2009c7e900251f9e3f380128fcb1f9400946198c06186230dc6030c3510be029842e9fbf183c7ef52998f6e4a628fec04d23f9499e3069266913f1ed444f520d858e48323e6c7b50f991f6e3db87daa3c71edc8f1515f809e457a060c10b018146d630591b4a2d7014c8b5518b8e0e462a8cfc7b5233d45561509154a28b00f48a25147807a451a89cc7b722710a26028828888e3014c238446f80a611ba236c05308d911ce02984728fbf1edc3ef47e18f6e1f8260bc7b7182d099e01f8266818f) (q (ReplayFast.packedGroup 6 0x1fd4a6454cfa2d20cdaa66c10d0a05531e2f28bcca86f17ac6ae51ed855609a27e3c16d052650827dbc7d52491387e1aa871e952f0a8c14449fb9cd23c1c0e381cb1c7238044f8c123012a468a459c085010619fa434ce03038638ea3fbc1130a11196e3b587d28c831b8c3b987d88c7f176c2e48d0c8ac712248f64057808e015c7c645618fee15da02dc6970d3e0cea02cc8851141015e02580491f8a3eb42b0863d0c7e19044f880570f5250dc3d540579c3a387c0248fad00963f142b0864113e218f42b180571f8e0e7413f93f9222218a436b94c280af158c30980491f5a0e647db804b1f8a158431e8fcb0c5a015c02d80590f2a196c45988690769158e0248fad07323edc70e8e1f00963f142b0864113e204b431e8fcb22d23ea42b18fc70f2a27eca638389028a3e0a2b1c0491f5a45a47d48e1d1c3e012c7e285610c8227c431e8fcb073a1d549fc85230ac527c60258fc500923eb42b0863d1f96190470f8e1d0e7e1dbc1cc91691f6e3ea4a678fc727f214cc2b1cfc30ac63e0a2b0c0491f5a012c7e2804f1c3e38741cf839d07323edc4f8855d0ac249ac7e3876f22d253447d494cf1f9527c67db80491f5a012c7e291131f862a5c3b4876f22d23ea4a688fcb299e18547e389f10a665332a68c2a729a12a5e0258fc522263edc0248fad1c3e4aec043848709124bf47e38a9722d2530ca69c6d722212a5e7e58fc31f5218a454b54d189121a02a67c76f0ed22a5c3ca8fc313f614e4a66c3891f05532e0908144a3db0a9c8f64a978f2a185454b4887910e22822b1c3890c2a27c22b0c5610ac61d52a64c8350459531e0bc817d298b3e0c1c48fb6a987090c13252c38eda4b0a323c2a30562191aa60c3770f1e0e92a5fc26922d20ab432254bd86fa0b541ed54bb83020512a5cc62b055a4442a5bc6dd063152d60c29146a89f1d6ca2754b382064c02a58c71b0e2e1acaa57c04f009a086aa56c3c3011219e43d854ab8a2a4e82a54d2f10a81529e3c283a4a94b1db43e648fd8c0a23f28e3c6f7238d47160bd8160a2e745cc2d24af1a38a2bcca488b01294a176457854a5a9221e2c58054a38eee16ac2ba94a18f7a4bec3cb549f831e4df2a4ec7890fbd4716a4891c51601526e318879708a615c42b254998e06305a447c88f1201525e48488cd0e152bc657891c38e06470aa4ac70b232e1ef2a48c5c915ea52442ed8af2a92314542be9490a92711ac3c68564a923176c57985e311e22b02928c7f524a1441e3c29106a91f192c385548d8caa1e5aa45c76d21e152262e087d2a90f02541ef514b8c1a452aa42c6631d3d441e3dc9106a907245445e8796a2031dbc880548185960fec87e547f85120e8a47ac8f50c3151f6235856ca8f71e441d2547981fa0d2c0588857a456215aa3bc5c10fa151d63cc88bd11c151ce3c68642a8e31b348ba546f8f161f6a8f1c6f723c551b68d88848a8d7234c39a53b1a7621f62460c617096e22644605469855a09b2a33c53b0a7a1d1428c9445a5e21eb2576d44515ee1d8c57654658e8a145c3d4945f891e1142a22d44515fe1b4ca2f917515e9518e32f87aea8c31454478545f8b922c04a2f934d15f9517e3ae8aeca8bb0af41e6545b8c960d0438654598f1e1d528cac6e30ee619548ca54578eda440a8cad1950fb1514e22184329827304ca29945587ee0fc463254538d72514aa23d447122d304e35c8c1307ca514e2d987c2982716cc35c87c3267e0fe460948b7916e237a9e1d3c31229514628a8598a89f195430b48f5916e23d2a26d0e70fb1304e8d58c12a897214447454498c9a185aa23c8cd0e1951163b08aeca8871d841f587bea883113c2a15195a32a1c2a88cd1191b5550fe33c806b011150f6280850b020e13823d1c5ff04751e7e3d1879f0ea950ee014802302a24ee2a1cc32904e550de3d387a107321912096c12d02561d52a04c093020244fc06193d301d2128c3839408901f224c4075435859e0a0ca19c701066d50c60bf855d02c150be08b813ea85b04ec1d9942b90ce2062a14c62f04e9509e36b8624a84b00140595423903a20fc0a4827303be0c74074461f8c3e131c228542181f600cc02381170fe2204ca0c541f838602e2a0ec4930a16506e38c87150d6550660e1813c80cf04640d7813c80c7220c409806700c604f40a0801104a610faa0bc893104d50560418598a827044c285541180fa1662a07c4cd0a1550360868508a8171cdc3a2853ea8131b749ad540783121662a02c08700fe1422a01c64d087950063d38682a7931ae49e453ff88f61fd29fec78b0fbd45fe3c8815f22fe47021d4c78f0e020a1c32243a187521d1c1d053fb856612543d38684a7f314842978754a7e3059408b8203027a4fc406953f789ba03b29fac12f012a0f5c0d553f3a4061cd29f8c81510154fbe0978754a7db1bfc3c78644a7d7045c09e483d827a4e5c4754805848e09a2032c06500c2019c12b883d103220149f4c13b001202c29f3c39b072e1d529f2c119036e04f29f1c09501854f8613b93df907e20e29eec08d01a602cc404d22b10114f6e1bd802ea7b311ac2728682a7af023406a53d5908e09e29e9c093020203aa396d0e722521cb29e8c7510e860e9a9e7c7d9279b43dc1e6511fa5664ee42b2815b223d4f2e1548268a79346643de53c78f0a0e8a9e2c5af0b66) (ReplayFast.packedGroup 6 0x322b13c76f0c5156a624795a8ac4b024c9e9870701d1588e10792e080b301642bb5621808e05ac3fa561f8526185411e8258aa571d9c31252bf820a03b4a9592be8c431884134561d823205c40dd813cac370a7c2bdc1770fe910ee0bb87950af5001e01c88810fea001c21d561982165752b0bc1052601585635386b109c1584e38e941322021a12b08c38902811ffe3ff822eac1f043426693e2ac1b205c09f4f2383c63c8ab05c6970d4e0c4ab04c10701d944b6158912c8147028c05086b2ac0f044c158871d06d15816088850aac0718dc26d846eab6f0434adb5601820e140aaffc6f9094657f636786b2abf71b1424d85af096d486e0bd921a910f221c21d55f9865a57de0828910abeb126425b55f3a32e1c42af8c7650b7d57be39e87450f5957b6307860d0e9e1d0c2b295eb890a11baaf4d5e917ce17645ec55e98bba17846b45411a28e14f219ec08128210cd619e86a70669579e30286e12361579632f83a88cb71b4c32d55e3858e0d4c02d8316abc30d4c20d55df8cc61ec2ae9c3772ba5512635b9448abbb040c97055db8e7e0e92aecc3e9079d575e08495d5812a44faae9c3bd0749574635c9442ab9f0b340524d53822e354a9f5c16527d557363658624a7ab4f5444855cb88da559c23853ef82624fbaae3c08d2b8d440636a910084f30ca413c55c9824a4612ae3c0f501650bee17d86b2ab8b11fc8f855c3847a09caae0c42708ee10eaadfc491011156f624380889b4b369488c55bb890a137423655b9912601a2adbc4c9018556d60ef823aab6747c441b8226aa2b0434a8a42798c5e09e238cc7190d0954ee27d8450a7e302349f8431b871254ea188c3110d3e0c6aad8c14d2b5f505c22d55ad83125542a2cc02905120deca2c55ab8c720a2437d8682ab53188434055a784165022443c8870aed569613294d304d1568e08480c2ab43042489f559f8992140aacec08f0165560e0b681ed2b053ad60b381e11d6a052aacdc2b3011156660b4829f02920ed4a97c8671049354e0b2952f1aa5565e34e84e0ab2b08249bf5593811a564607a80d2ab1f19b4ac6c6cb0e3d562e096816090c7089443183b4ab13062c8a45587890e11b2ac2c833045d560e08b9528ab03024c08080c2aaff083caad499b884e155422b499993362664044557d892217fc2cc557b80964ffaabcc017003e0222abbc015003a02229f4d22b27d150aea158140aaeb12d40595573808e07848f9442b88561142ab8c009016555be0a2876922c155b6025842710fd55ae1598680aad307b4a784f0589de3c12ab3c6ff0c89019e0b68066aacb04c40d55563812e026435955618c421142aafc32901a1530e15094c2aa3700d4a8d4459884e18bc22c555d8b7a515aaadc17f26fd556656495578bbe2b62aaac101227d554e28a856eaaa300ec0848088aa9f136426f86b2aa9b11dc21384572a9710ec441888c86631d643df432d865a0cc435955498aa2052aaa3c2e101690bce04180850c7a1a0a175c2eb0d160bca91ac227246a15daaa2c7f32a87219c1d95541809211ec31787f32a7f211c13b553d823206ec92dc171027a496c2bb553b852e0ecaa9cc02701d954de144802501d1096e146823d04b554d615982ab0c4954ce28a85810ed21502a98c165022e07e40dd883caa5f4e5c09e4003910a47c40018456a99303fca64552d8a12140c36784d0aa57027419680ecaa53071ca93c22722ce04f2896c1132259549601c847d23e13c8e04880d091df23bc79181b31e512b0656c8ac5080e2b02a91c5511ca1507e07d941eaa4317cc78054d18136468a766d4d116993a4635595209c4f389c7488ecd071a38b29bac6db0e764dd2a90c31919da0c5aa8fc74f0e7610d42a0551d870e05bc09d551382ca354e08b814899c319346a94cdf8c16183466eccdd19c2194466f5273aa2649cc74d551ba3e2205c09e55198202024c07454f5a9ea08929e5c03f00760c62676c60b0c224f2a674cced19d1389ea8c8e2f070a389aa8cc38707123a4aa8bc1070126545626680c2aa270a641498e8ca9e753cc5a953e990264fa2a88c01d00da030aa87c049008a383aa86c09301d9542e39d90f09d433a84762828f1d613a8614e82931d415426411814aaa0f234c43883d2aa0b2d6c7875503864a386a8cac6b723292d6e305860d16b554062fe87caa9ff166c72754fd84120e92898c14b16d344c42bb4b5b96d22d6c5acc6510caa2d62676c64d19d953ee07a91f0a9f3451c03789f0a99705e4a6554f7900e0342a7ac831103a05229e8c61122d209a404194cb27a147b6305861123d953ce305860d169e193c5a64dab9b4a368c32a8daa9b4b193c3288da490b744a442d4e7b8c2a39eaa78c167029553be07f834ea9db012c0238e4aa9d71d0c3a7856896c33c3c78187951dad2d6e305860d16c2193c5ad54e98c1618441568268a2a34b0c8a854e7a45602c2a72c92f12660222a71c92912560222a70c4c529bf122c22852238e861d4491149f1807a27c2a6ec7430ea20e92a6dce9b1c720e2476a4b698c1618345b1cb5d16d219345b154d989160434264850aa9af182c306807300e219fa311c4070c4643ca4fdcf071d0a06d40e389fb1cd238e40379146a9ab53546ff81c31c6d53560e381cb1bc153465a7864d16a127ee78381b513f5503e086940ea993)))) (q (q (ReplayFast.packedGroup 6 0xe52ba3c3e907da307aba2c40928b95d0e1b68773279f101c37882c1279d5d0630c83810f315cfe35e86bb18615a0e1a186e70caa5a0c386573d87a65cee89488b8ae730db466d573784de23cab9ac2d3067d5cce489886d28b95cc632e871eae5f087421056c7893a5b1ab96c361083d5cae1ad8334ae53039c10c57278d4e0c5ab92c6cb22215c8e3688314888b5a242228432ae43193c475571f8da20c5ab56c6052d595c76327936cae371ba431a5125a246449404448b587de0af436388b4ae33176c5ed5717880e5bfab8ad0ef297a0a22965d2cb0f815c4e1b6971185820f4ab87c6551b455c3615b91fea6770db499d9442ae170b1c1a99432ae131adc4695707880a586ab82c10f2e070a8c1b453db86f24f6ab80c56f090e10bab29c3792ccd0dd60bc965286e7039c19a425786ea0dcc3f1883904ad5bfe37887d8a98f439c32052678f1e499aa1bd4370bd2531aa1bd43717b55bf637186b923055136a268900adeb5bd42f185e11ae55bee10c8215013603b2b7ccfbb03e24192b7bc49d226d5bd65f985df1799476e37d91daade7023407a80b4ac931becb2456f18e7a15bab77c605093a5ab2b76d071200e070c7b956eb9f76080c81156e987b21acaa96c07b008200ec03a952ca0cf3ef481281e920cd5b9e0e78f38adcb193c5ff56e38dfa190a9adc6db26ea4d6a46bc8d72be95b86369862aadbf010401f862aadbb040c48856db84860c52b6cc6050dd61274469451d82ba147409956d78cba0ea29b3c60526cd4ad63c892b4adab558c06356d38dfe190ab68c7e30ff9516e141945aad9f1d9cb3356cda4aa571ab65c7810c855b2632586d52a5546be36286f3235d5b1e37988d2ad8b01440298648ad871ac418a484584e6211441156c18dc23732b5fc08705115af624d84baad77090c14456b98dc219443ba8632ad6f48dc113549fa93e1692b5ac6510eea1e62b4ec6052d3909361bc824cad67579c46e56b18eea18c28f5c217042a036c8f556af815e3d8ab56c6eb236151f62b8947cad5700b42229666ad53530c1bc91c0ad4f169434983d0ad4b1b94385565f8752597c872544ba8961c429f7d3ef03555a8e43e8824ad434f5c45bc8b70e155a7e2d2868f24755a763be923aa68345bc466832b0e1a09bc9a047f991121fe2b4dc69d0d620c62b4cc03f00760c42085c0af0d920bba062c10b01893fde7fb8f630386418ab4bc6c911a55a560e781d120c5375e37287109b9b19443864dc39bae370c3278dcc9ba319546e85693919a1c42b48c49b0b495a3eab180c2ad1b0ffc8d5568b821603228d3c43527ad3ff6373870c9e57009c8d348bf9ffa22fc0e381cb1e555a260298469005d5a1e1528288a2f745ec2d25685821a5752b41c8b726d95a0619b83350e0e4b82a19c28728654e0e3c79382acff19446e0567d862e560419a567b862e56049ae5679809e013410c56779afa17646cf56759af617646cd5673815e51b2b38c33723fa0cfab37c37d2c86472ab36c281066959aea5c8683222146d68da8288a1db0a241d048f38eea1b84328863311e61e62312c62521da18aab34c0e7042d599e31594b904c9599616891caacc7126c34a88d3240e22b447f5661812a031ab2fc2b309121a12b2ed08905ce3da2b2dc17d02c15966143878f07520e8c3259657875a1e62a2dc701066e516c32256558c961c32b29c12102c1093616782810499594635f875f0c3113ce27c84f2ac9f19549e1d3c30c81511e37186b70c821954a23564d85724aa2b25c6c10c06095415c83f32362212487a51ff8e020ea4143864b23fd58d6480868d2c694a26944928aac930b1c36886b2ac8f43941d49645891211b2b21c02500520692b20c6970e6e1f82b1fc49b11a61b7c3f051358de20b0420388d310e222b489a83d4a8db0d0c15c946d05dd51d6a3a870cac230f9cb085487815e0fcc7a84097818e025ca43563d87ea0ae41a190ff255258ee428890ca307460c3ec524389fa490ab0dd44324024daa996c36d07d24cb2b09c235083d51761b683e728b958461b682bd079a21c4437884f10ba1d8c12a92a907220d041d6841aaae7059cab9543f8cee50fa976c76f25d955b61589612910f11f4443552782da549aaa0c4772ad954a614995408007012c001546582da54a2290c52128c950b60b7942ca7b312249ec52b58f724ad295dc0532575580e240961a9d6b046c75a4279852609e2a2cd1b328b1560e2f89582a87701dca1d542182ce508221dc481087556ae0b79610a437013c90d554781fa551a22cc47f08b156a615395aaaa9305acaa4541982da50629eec0f527b950a61499428a8030acca0053c58b564f129a4c3fb269155f615695a88c430ab4310461f8926187aab0c4892c0553de0c4957ca89f123cab053af851a4eba9ebc6b7289d3a4634c8e9091fb1bac47e53ad81ea4f5a968c2a9275930ce35c8c3291ef1d9c96848eb8ef223da472c16511d523163bc88e490ab1e14462434d81f20d34a7b885495df2bc4577562582025892aaac0932aa9015e0228056aa1b0404a8654778db251da971c48325c5227e34d889ea2d7120c8b55155807e4552b1cc70701ce0cfab1bd207121a1f02b1ad12907991a1e343868b279d58ce33696318ece3a7a909c2af242558be2288027018958b61548264ac570ac43425629821a) (q (ReplayFast.packedGroup 6 0x4e962f18bef16a6176c6c385df1ade47dc6dc85b321a236e48fb94810b86128c28a98271b5a1ba43bc944d16a64e94627583b9b4e52f48fb9481189e335c13583f504aa420aa4fccd723ee520462786110c1609ac6d382551d2947de66b91f717de527c2f18dbaa93f47dc3c5983b17dd47de5a99481189e47dc6dc86c70b664d144848901114e60fc6dd94992dee35bc24e949eb07f60fcc20c5df1add60fea408c4f268a2424901983502be1e4495385150ade09bcbc684532e3636b2b7bc50f1b0e1cbc96d92c5192e5bdc6b751f795062a041fe88f9297a36ec8fb8c970de2102c5f790fb21d2068434f819f005e335ca3b94811a86126c6278b532c96369c3b584472ccd3d4612a8f50b07b16e43629308a40b1c14902583b8bc245e46b75839812a00bac1bc5b316a560d62ed8d86b06710043e85635849e04d41ca46878d0e5ddcb1a87beb063085404d8218a4034804bda53e1847a4f849d7582f8cf64332c0bc603302d60b60c883d2a9371dd4a4d582b856e4682c14d0a90c2a41f2aeec20b2bb94bee97d8330b04f1bfc235978d041e1382c12c4533047193c4625821880e2e62ba4c6f12e91607e32a870ab03b101ca23581b85e203f41765543aa862092c0cc7570e7e5962c0bc6c3226d60563bd8b46b02710141e8581187e22d4ac07c5df17a9603616096c6a17f42fc841580b8c9a30028d7c5b9235d60260c88b70b00f057cbc6580588ca15bac01d2030c6160063ba86b90ca25282bffc6b92d72223c3de57fd91c22324b5c57fb8ca219346e350f98b1a43e2bfcc48708e15c7e1b0971e90b3216414d829d0f315fde34b87e0ab37200c9f541ad8252026c0d64d258ede113ca5c84f284f709ec6924bb38926566a13dc27b0bc62ecabfac7850f5d09ee13d8d25a7fa349268cc3bd0f0a1eb2687c15307760e92684c0e7225613a4238427b84f6176c6874a1988021f3250bc58126d109ee13d949d1a4909ee2ef8d09293234940af8a17143209ec8bf91c108ca0dec1bc8d1884f75264692815f0f22285c50c97f5054a09ec8c2875306f615bc2328d19805e038c10c82350b923462bfaca19142e23640af87910512009401483792aa61e440af83a51432285c22f97f5043203741dd8088afeb1e440af83a5030e022408181ab043523660af87910e0e039c890821902225fd4140827d2b7e4ee42b685690142117c3a9833b11b20e92adfc1892b7d5fd68bf91c12c72119416993daa8c315f4a3041a98a2a06a2bf9c025005206aabf8c08d01a15fbe1829618afdb1d943e557eb891a010402681052425466e24d86c923355fa60c09146a65705c408c932aafcf008c03e8144a64b0b4499257e5849e589abf1d65124664c7abf0c47d2bf55f7e43897dd912e5f42bedc53d0a2e1142becc1172a355f5e24d88d2afab225cafd571d8d865c72ba9c60b2ea5476e3dc91daad2b070cb4a56ab8daa5aaab37c2d52cdd50ee037943aaa5b13dca96571b8ef25c6a9adc7b526b54db6361936ca8031254a0053698f0a4da2bcfc3532f3d5f4e03f8684afa3126c2d484baa5031b0c9b6825525015f3e32e92d2a34f49848d357cdadf6041410c57cb87d20fb461257c98d961974be3c78d0dea4dc438f864306ce118c28156e38922140a458c7872dc522ae45588b12476481c34883d2af8b070c9ee57c38da65b7abe0c6552d495efe073912a91af126446b4f67815e3d9abdec6e10e155eee32a8b5eaf7310d432592e6af6f300c3288c08af6b0b041e64dd78d76375abc6c78d2f195ece91987bcaf6310a422854d38ede534a70fc6d10df6387a875d0eb26e15ebe35d8710ad2f1b8c38551f381f647ca42bc6ef2d2d0d2e42b834aaf5b4dc45ee53178ede4b4c227864b262e14ea9a8c6f926a144c60b59130993f0d0c64f55d9832a5762310c2430c415eae1378334af531a942685379a6f243d2bd3c2bd0d7a234aa46c75b29195e9607f91f2aeeb1ed4bba57a3891a150ab3dc2c72cf55e86bd08c2107d22b92bd0c3e707da2c32bcfc2c706255e7607383530e0e4d72bcdc2352cd15e661ad9290af2f0b1c37d8355066d5e562b4878d22d55e4e28a857d0ace15a439b878d22d61502995d32b027d5e4628a857d29255e3e0ca96918b625a42b4fc1952d3d5e36235856eaf173fec7f181b303923f6c9f18f30af130fa463557878f1a118c2b242f585ea0c0c3595785837a3d3abc1c6650f1a1bd4bc0c4630c85584e1ad9612aeff1b8c3778bd2888b4acc8d48445005d5d6e03e975aaefb1944462577b87e65de615c834302155dde3439182aeeb1c1c9ad54738e0251cabb9c83104515dc6368871eaedf0f3490087c4ae631bd4b9847d18db61f42b50c6552d4154b6272952caedb5a24324576b8d721ef2bb4c2af22b15d9e03e8368aecb1194219576385c23dcabb0c18704755d7e027804d04215d76020803b09a10e4e1c98906acaf22f4b2b5733ae661902badc15504625bea115c401083d08a6114805d0455516e167945aae631b2cb985759857a5a5e24c969685d3194431842dd85ba0ba446956a98ed618acb549666aeaf028c0d55755a1ee1902ba9c60d0cf63c3aba8c6b706864db493cd27925515b4e3c796d2ab470254ad1574f86825d361d68420ae97101c320527f84aa4db493f8394ae93102c3ec485b86da0af412a83d310b6) (ReplayFast.packedGroup 6 0x4852be7d05b1e9e0b8482e576383a23d3a9d2c51527495d769a292332e3951f62b190ef23c21044a3e56cb9c0638ec0e18e88a8fb057c1bb85632706006c03d918b08de43ae3c89552935300f401d803f1fd23d540e1905a8ac7006495391e1054a0eb48d9828923d252041de85631376277c4ec899d135251344ed49a98ee61d7487f85df120e270c45e90ea8ac747841de948100324a9c152828923d20eb42b189b9124a267c4da875d0ee65b2c4db85b307ee1f0448385df117a26a4a3e879a8ac7478495382a5236601dc03a807b0ac65beca26895907e627f2b7dc3f507f25392b65d1e1254e0a948d9944ca95711fc9744563a3c20ef400c92a7054a0a240af879129561cf43b796cb0ac615bab65c075002a4dc407696fb0826105c8618fbb064e4292529c5df14a552ae95391e1054a46cca555637807600fc8489763215d565e0af83dd082608521c9c3930f8944362c087a8943b4f6c8864a138d8a1d64328949725a9283e33b86790111282e50e96371426014c02685bd0eda283c50587cb14431a5cacb4a1dac6e284c50e84e31416283e3c385d9141d287650e8a292c6e284c2ed96ca943b2894bae806d00e6141437e827b2eba28745038571232616bc51097b58eb26002baed637142613b4505946f145258dc50985e52d9715f450756378bda014c026975d145258dcbda97092d955ed62f697ab80da01cc285575d8f0e173c50747878f221e1ab84c70309461382b1bc06f00e64a64b1b8598ad97171c50556378f121e1e28a8a4e8dfb1bf43c396c4abb32d4cbdf55bd8cc65b2aa77c3f73075527e2ed85c91b09293e02780530add29365278a4d005d512e0578d56a79b1e441bc8754a74b1da49d0537d9b02362c6c48d850d7e1b8cb505327818603243689562a40b014cade51ad8d621a7cbae51a58946110cbb2519b8b92172c6074dd985ae468266bc29b29dd301e66b8c069b2f0db4aec4c07980e17246ec4c079b76365c2f18c06a24b45ac2b34d979b2e168a6ebc6f10e4136ee9fe8dd89b2f335c6ec94610bb6365a6dcc2af06d136ce2d792d499af1f543c58cd69a8703a498093429a3b2404453969099af1f7c6ec4c978d761b9c1a1944b0215313e8dc91a511d52d4e242847095070db43b0976e92330d0419a4727850a4efa2d1c7270b4636ca393c7271b722a0c2008c4f16a61db448c88990d9a4b0c3e58d430b4e466a2d1c7271b722a0c2008c4f16a6335c6dd86e30d7a168c64b4a838e4e36e43b68cd71b7651dc3e68d431b661b8c35d8b530b47126c66b8dbb0b46347448c87ed032a5e3c2d88a830e5e313c15e83ed2cc536b625580e309c1369e1f48195264d361e1a18dd69adf180cb844cd7a93235bc2ec949d1b0d325e9618d4297df180c35f91ad253d1c9ec1b85a31a3a1c9c66b83eb0ec20db45a981952c6e24643f685a31a3a0f4c345869305822a0c2d28c971b76143c96d8d868e4f313c3938b5295472a8c1e9472797de36cc39386c70b4634741f782bd12321fb40ca85b3293235bc24e86e50b4a1cbc399950697df51bc3934a8392321fb42d18d1d0b4a177c39785e31ade44d45f7979d192d12fe1609812897312fc34484b8950318343058680921f1b142d796bc8e4f36ec48786c7189e335c3938c970bc64df2393c5a31a3a0fac1b6890f0d7e369c3628d430e4e36cc6dd93cf0ef25f3c6d6490f8b463474c0887271b6636ec48785a31a3a101c64b86fb08122fbc5418a810bbe35bc07384eb09e24492487cdbb121e1bbc6b786e91b5a1bc464b91d33069243e6dd85a31a3a1c8416082bd192e313c487890121ce46e4b858dac921f168c68e944319ad1c9e6dd93a5240a313a390c90f0e421c9c9e652058b4634741f782bd0dc61ae49028917122621b43f587c30f7e1c8c39397a70b3e0f4a902c5a31a3a0fbc15e86e30d721c842039205192d1c863ec8721121d48162d18d1d07de0af437186b915062a042048bef240a24244809261119a44a4a4f8dad07524394143864b09121c3466b834106da4db419a83d31b4e036c0c78661011208c48f5549fa406168c68e840917de1b8c5418a810c0a5e9c24b85df1ade5efc26e8453090a448cb8d92dd2f5548162d18d1d07de1ae490253a59b761ae42d18d1d19ae57441f587611202235487393a5192d24662d18d1d27fa36ec48c840917de101c64b8a831502176c6c388d9308124665a993fd1b7624648dc8dad19ae527c43985a31a3a0fa4a2e97b5189e5c2c64b583b8d721efac13c72707a54c860ca9320adef16bc3e2549f8b4634741b68cd6a74b5c2c6d691b908124df65f7979d30814816c1b87c2a3ef111c3b782652cce589c34e86cb0d0612242194f67858e48122d1cf670b4643a28e1c2ad04cd3bae1be82d52395168e66b83fd1b72520462790ff1212470c64b8f6723ee413c77585a326fa36ea2d1d481189e0ae436386f10b46234a8e1d1fb1ecf4e946dd818f2902313c3dc88f91b723d9c6a18b530b66609c1eb8cd7293e4d144848901114e470c39b87453075470e47c8db90b66520462786c72dee470c2d2849d1add60ee3c58754b04f23e46dc9827297a5204c1d86d5089e599ac13c76f30753d9e9d28dbb11f236e42d784ad23ee52046278b532cc2170c7b353a595062a042f185db17de361c0cf81a123464e94a26c76d2955))) (q (ReplayFast.packedGroup 6 0x183c01d9838a7d30a8c19791b29343023c07e80b080cb00d417080b127d2268400580650fe10c6e0b7831ab10b0a74abd588385661e9cc1f5881841e4c02c3fc04905261fc2c3ec3092aa961ee07b80ff1c2161e6153983eb0971d0c39d984b0f5561de327864d180d61c6c3881e103c63822c3ac6a10d560134028833eb0e71c348cb983a93f71d0c305860d0e7627ec3d558719c8207d4705586f807a1844307809b024600bac36c197032a2b62c35c831044961a6c338cf7196e0fc45895867b0ce0fdc1f48d2cb0cf2dcc1f58b24b0cb3914728862f1c95618e2c692acb0c3532c8ec585f9b5219346db5177a2ee39f2c2ec4d322d5616e23d84791e015386305860f29c145de738862f1d093bbe8bb8f0e9d2f3bbc30a8e96a2ef3acc3178efa9cf73c3c77886151d392aae73d8e848727067c0d091a2869f1cec1a783930f9a45dc555834f07261cec3e691770d321f2c3a1875129ba5eccc2d983f26d23d242fc8421074604445579274b0b70d3c1c9873b0f9a45dc3a18751054e0e8ac2cc85105e145de35086990e3e45dcbd9584fa6da5ceca2e5259892a4962947d28f29f3070c0d88e22a7570accc1f525985622a02558c60b0c222ac21c9d84f07262aae15983bd307d0e4ec278aab069e0e4c92c917727563b7a92cd84f15560d3c35594f922ee3b7c87e9258a9f3613c1a786ab0d320d848bb8313a3da0c4a92bd22b283d0e4ec27834f072645de350869908221c7a1c9d84f15560d3c35587510c163b7c8f68e9b24ae53e41f0917724b20e4c67b5259b0b249628bbc6ab0d3245dac2cc3f507de32da92bcaab309e47b474d8edf0d561a64700831905ce318c61290fd24ad4eae8f693ab19ed615e305860d0566123c34052fba5f61e62c2ac2a705114a3e9478e24b0a70a8c8d95851810201fc540584f869e5eccc279223069e1d0c3a883a5074605ec350860b0d32183438f849302220a9ca1f8680b09f0d3cbd98420b0930a5c14d8e8eb08f222c22b52a786b64a9ac20ca0f1d3d3aa63a1873b0f590d8e264845084cf182c308803f05520d8c1334e8d8c1a183c2ae847099cb3a3430a8ea895572aac672834f2f671d0c3a8836506b646cc1d1553b954a193c55b4dc98082182c307848b2a760f0a555caab19cb192c34c834f0d421c7a555c3ad2f660d3c305860d06823724208836119ca61045558c5507ea3b82555d8470c9e09ec5558c58b08f31846958aab87ea2aaa6e4c64b1b915ece39d864b0c16372c3068dd50c9e3a7c6ee4e7b9cf639ba557caaf0475542e34c950a8727372c12a8c62869f5ecc1c9834eb08b124c33f57b3869e372639d8e9e869f0d3c6e497528c2f5ecc30b567f8dc21b946bb54d1a99615021c8c36d07d60e42a0cce9d1d920b8470152979d3a3b5c1c48e3aa4eb0a9c8d94dd38ebe4f226e4c60d1b9219543268dd29b93182c306967f1b91493e305861105fe2ac61548266955f1a8435594dd041a0cea555c36d0ec60af412a92a9252e0e4254bc48d0a7d0d760049418869f182c6e2860d1b9e1aac34c861115620d3c87e8d2906ba108c1dc8aab04d2611a1aec35d0d560d3c87e8d290c163714308835706a6099c62e8cf107ce49d21aec6ab069e43f4694860b1b8a18346e787430ea218441ae8c5d15562a5c1d14aab875a0ef46038cf10eb6193c1f3836d25010d7655586ab069e43f4694860b1b8a18346e787430ea24dd41ae8ddb23660e8c1de8cf1180e0fac3278ede95571834305867b15620d3c1de860d0c1619ec3a1873b084627ee3d6849524e11e762e58db6869f1834305834f0cf60e4e1de87430ea2612c1d1434f87ca2ac43058dc515562abc556860d1b9e1d4492783ad077a61242088c0723da33c43ba875b0c9e3a6c1298ec504aa03fc62e933726ea34a45b68ddb06da27ec35f85a70f8a0e4c48489070272498445e834f0c2e11f43ce534f82525342927c60b1b8a18346e787430e761eac6038ee98c9e3c3a558c60b1b8a2ac4556860d1b9e1d0c35587510e760874c24934f082a0e941d1817b30961eac603864f16c23ba4248924f00fe09f46539845041a4c0460591cb080a34a2927c6a10d56493c8d9584d82060ceac25c7430c16183439d867b054e1eb424a867ea69f0874c2486ab21fa4d3c6948c07309661343a186ab0c161a6430694e906264bf4938584d8c96182c6e2861118ba470c3618cf10ec6389c1b683e7026a49fac25c21d30924d3c60387430e761eaa9a7c6ab21fa34a43058dc50c1a373c34c873b0f26193c33d8edf21e24d3c6ed58498c1637143068dcf0d561a641de867b180e47b4678864f1d363a1412a8413082e611e1898c5cb08b386c77483271d89540ea818eb0b087124428453a18c164e82ba8c2b92ea15e063329780b0830ee41de86990d561a8487e84110e3e60fe2498a80a5e714542be876d25e5339667a8ce50c9e33aac1bcb7116be193c5b358358d3e1a9c38f581396ce2dc43288b6cab2f03ec0b681c304494a9e37d9188a3c347441bb91e1254e565ac08d811206e06fc7a75811836a072c7a152a7a8fa4a9cc0882850f220ddc91f92b302be067cb44856eaec75d8c7f181cb1e615d8e0e39762a74314543b793a08adb117c2bf856cb0234a9c8f082a52e2a0ddca3e8791247e057c28a85690316104c90a8218b00314542b552158922) (q (ReplayFast.packedGroup 6 0x9e473a40659c0e377c7098e111c1a05bcad5838901fa200c03242798082134c24594e106c614c408885ff0a120f6c0c481df04f2283c027804d1c12354c70342798c1a134c8b587430e9e53dc13c8e1c87b71a8434c871f0312268c907841511da0f6a13cc20d0add0356778874901aa1f4c13c48ed8e861a843f047d39de238c43e943db87b60d3a3e9c74f29c21cec29f8ed1091604447db80510e861d441d543dbb0ea01c435587510c161a64308873b0fa60f6c50582691d22389c47649a38d421a64c4184170e3d23b64de89a313fe27cc36183ef11d93ede3a7873b0a7e06240208fb701110d36046834c9f6f0ee4a6e4ed18916044426985ff0a1206241b194e131323b42772c4d31dc93b4602780cb00824ac4768815b1ce93b962e996f49da3013c0c4873b3082166273cc4d31f6d38c677883630c1a134c8b580cb008238c402781212b6a4ac2718cef10a621834269916b0e9e1d0c2b5860b0c1e122c22886a10d321cecc508e312a0213dc71298630fc20d3c3778e789d7b3bbc5314e7996822d245a28b470d7e5a82718d8a10e9e1d0c2b585c7167d09e630684d322d6135473e40d58e923bc406a82790c16183c73e848308a212b41b18de927ba081c73c42799de2182c306860f09165384088836308a212b413c8df927ba077c73a84e309ee389459b8b3530c661dc77c42798c16183c24584510c1a45ac27284e3222612b41b1811129c2032c73a911f03be08249ee94eb0b0219ec5ad8e0081ab1d2477880d524e2182c307848b08a212b493a95c727ba20043fe8815100e4eb49748279256e3b9475e8e311da233b4ad58e94a56f1d0c35092b684f349d4305860f0916114425695c70ffa201c9d693dd0e861a8413c92b78816625213cd2e904f23b44772c4171d7909e629892750c16183c2458451095a571c9ee81df100203d40198453008209e490d92b684f3011414582791dc94ba693a860b0c1e122c22884ad2b8e1ff440393ad063a200440a93dd03be48ac07a8033008a032c3068611064e0c94974950305120a94150828b1daa3a6c13c95ab1e0214c471c52e982225384229874f0e7611ec14e87f125d204d429f85ff1ce94ba61b1804125d2588402792b1024238c2b10d7d90a624ade24594eb0c16183c228811129c239d427192b6a5d3182c307848b08a20444a7096212fb214c473a84e325d15f6630686111c52388414482a502d238b2b10ce312b6b56543a1874f0a621592a1dc1652fb149c6305860f091e1144256927103be4f7493ac3631c0549c6307860b091e1144a7081111c4a39d6c4b823a9c4b1d0c305860d0e7613dc2ff867b25ee1eb22bdc60b0c1a389213cc4790af50356305860d0c1e122c1b184511bd212b4019808d01ea02cc40087fd100e035418e827924ea39c41928e731c4b1c749384279902a0114742847b04f239fc2988e2527d63904a1d8e7502de0a7c3fa543b873239c41948e7884f311ec42180452c0639d48f68e6f0532588472083991cf209e473852e98e861d3c2b29595256f62845984ee79dfe15447274e6587de1f1254bc74f0c16183c39d8a9708a11d267788ee70e920d8c72b8de9251e06fc29a8e828e933b9caf88ef129c2122cc4b943b019601043a181111cca14c42ff850904761f6c3a4921b31491d2608887430e9e1d443a4873b00e24ac495b815b29ee0f0c33c87aa9ccb0444c4b860d287645ac3a780450196010439d853f313e01c414592b1022a04849748e651bce398c71f8479006603d40b585510fd2158440e85ed2b6a5522974d2e9037e380a974c0451dee37fc77f8e4f006603d423c81f502d64ba4aa4589f8c16183c22881110891625e305860f010a020c03e818908921142a1dc6a90d42032c270911f8d561aa405280410e861d3c3a887490c161834308860f0e76014c24191132562114427184e7287608ec0ad911f0a624adaa1dc189287557c61b18ef088931d3c39d84490a7e0604abc814486c7182c307848b06c53b9e77895f1313e625c77358a39dee1554727525d880e0d3a773c0cb1de21d0c35086a90e9e183439d98a30a7e17fc0c48111047662640ef87e1069e629426984e12226151c7738e3b03a2380a773ce371dce37fc72788e5011a03d4411880d24b962963a1874f0c1a45ac2b79248b147538477846178ebe1afc30b58a1b14215342a78e4ab1433bd42aa8e4cab2b05ecaca589fabe23bc4712860b0c1e122ca7084511d0613240e88de8b13b0444c4dc189047557c677885352be23c2ac4bc0952b6d57c677885310c161834307848b08a2625c27184f722d657b4c4d8e7f1cfa13542a68d5f1ac2358c2d986b70dc2359cb5095f11ac9626eaf687430d421a6439d95010fc20d3c2d99210b12f14c4c4b853101961d0c35086a90e9e18342709113299615a2c4cc2090475625eaf687430d423edcc4ac7e1069d202640480b0b127121c74658918e861d3c02780530ad5623e072833aa69701349a5588d88263aa2c45c185278b12442cc4dab8c1618346d54d458242468a596d3c51a8a2cb2c43c699310d35162d685b11a892cb69e28b550b522cb2c44c4cd2c51621e39d87cab0df1d3c39d853ab09b0134c374b538c1a183c5a954fd987e02bc6994aaf8e861d4455794fd26712abe35086ab236661343a18751155e05ec1d258398c22) (ReplayFast.packedGroup 6 0x44c27d84f91d8a3b0c2fa8ecc8c373bc4020848b0c16183c228823f0ffa03640328f0302ea57c430682a515ee00cc41b8449129e252430d9254906f0194af8860b0c1e3bc424584511e0608fc02080d9054a2bdc01987fd02ea389467389430fea20044a440d9847e013c00f806f244620dc8f680d8929308fc0328f0302ea182c3078ef10916114425695f1008218341528af7129202cc889808b29d605748d147fd8c1618443fe4949806602ccae3800b1c36383ca948e14928708fc0328f0302ea182c3078ef109161144256874f0e7614fcaf880410c22013408382a515ee03ec4a187fd851609a493942a58e861cec4a44241847e019478181750c16183c778848b08a212b43a7873b0a7e57c402087430c1a03fc3fe8241009a041c2248e25054a339c4a18af712930f0c3d74943b09a00cc3fa87e9100202cc04580090016023c6748e5b284638fa152c23f0c1a3bc412084491c4a1d3c39d848b0a7e61343fe806501fe3c0c0ba860b0c1e114425695f100820a9457b89cd0096250c4a489550c9e3be24e6c0330c1627343fa82db05c220048aa959d1cb10906778848b047e1ff403280ff1e0605d4305860f08a212b4af880410482253c1528af70c3627ca57bce011bfe0f062fa8b5b09ee53ca152c7430e761ebc1e082a495eb182c30684e509c63b324a7c60b0c1e122c228860d009601144a189491c2a386c326916b09ca253a30dc4810c36386a4f9c0330c161fd44e6880105b60b84ae391551c191ff614e829505363a6c8f68ed48c37182c3078ef10916114425680650c1a38948b584d31b55090603280ff068208fc78181750c16183c778848b08a212b4af88ea12a1e0904019861b1d62383c24096cc8c370194af8860b0c1e3bc424584511e0608fc12080332a1e0d0475080ff02ea12b430d8e1b1c3212042fa92508c3700cc30695c7064a20043fe87f5100e3894c2e93ac84831aac35083410672182c3068e011bfe377c6f685f5064a2bdc57c8af50c9a13dc57d423f80ca3c0c3a7873b1de2122c29f95f10e861a8435587510af638c41ea89f3067208fc6f68ddf1bde0c94495861a847f3bc4245857b00ca05d4305860f08a212b411f8ec304823842576c1f1044d27ce1ea87430ea2013430dc9f307450f560288dc8847f01940ba860b0c1e3bc42458451095a08fc7578e0f048317d43ff95c6847f1aac3508ef1091615ec19c864b0c16183c22884ad00ca0a3c71195c7064a20043fe8af715de2bb4421880704e65fc4791823d047e09040f783d52e76186a711c60b0c1e3bc4245845100ca1d0c3a88e190bea388c4f994cb074d388ea6b84f7127d37ee15991f49b9361e44f98ea89b5707c49ee42a58d421aac3068611054a0a248a48113262535166a28e67035e38da6a2c1b5038e388a674c04f1a89282e3b1927e93e7123c305860d25ee3724c2b40d980ca03dc3068ef129d6444c7128dab29da0d8c50580d91c0237ec6ff8de31bf237ac2fa85510532158206ccef106c6282c03280f70c16183c2458451095a010435086112b8e20043fa828b24e627cc028802f0112044c06c48378c1a3bc424594eb22263894a76860b0c1e1144256874f0e7614fc1b18065008218448f68a0b19d20134083984d005e4564045828b055e20dc718c0ff01f637ba41bcdab106e1fc491580b31c4f37ec2fa8dfe9c4b616c77a84811df136ae0ba81671c9920de8f887f1106e48ac11380b31bc607846f34ce9941653b470d8e171c3238346ef8e091c2a12040ba85f5053203ec2a8856099cf012c0248eaa99bf3b9c77b4a0b806e00cc6f549f3851646cc93949bd9e02548c77c47d39ca211ec72543db8c1a337c3e998770caa339a06ac11b2261019606a80651d1109e6159915880cb3bc43a7806504f21ceca70853f06c63874c268f0b1c0606fc735427980821d0c35086ab0a6214a408883630bfe0f6c73a804d041a082c13c87e1314a442c8d143db9c0e38640e88dde80cb3bc402083db091a019408889bd0e861cec3d583c3009a38724dec5ff02220624a7b823b1c3a1d0c3a7860d041a15bc224c4dd22d509e63a78751041a082c0994065891a45442948531152e062413c86ab0c161a64306811106c615ec71298831cea27cc2c08449222619fc14582ad062a019410689bc93e7182c306867b2afa139494b8b04937b394c3558699062a3beca0c92970aaa3072224c699244650fa1edcef104f20f6c307860b0e76538424784510af60d8c08887430d561a6430684490f5a19ecabe84e5062a506456f44498c16183c2478451056611223e9c60d19d2337a3a4cdab0b450f6e9568ef104f21d3c305860d0c1e1cec24594e108a214fc1ed84e322d657b470e87493142357c6b08ee91ac90f6e778848b02221d0c3a783db0a12387426e85650c1a3bc4889848b022214243a7873b29c214fc8a892ad0d421aa427087491e1662843e985a30b5636723e9c7430d421f84778848b22a2182c9be85ef1e051d26106837487b7122c3a7873b29c214fc0c080410d421a6438f8e1d009a483a13cc0410d421d3c30586990c1e1cec269848b29c2044422882790a7e06041ed8e1d009a1d24284920f0e3d1d2695684f72a090f6e70e81110916134c305860f08a23894284874307b608343ed98a487b71d0c3ed8ee5069d09e608894e10bfe))))) (q (q (q (ReplayFast.packedGroup 6 0xe34a6d84111dbd054630880650c164b4426984dd06a2079c0a84351a7d200143a186a10d561d443068e5b1cb2398c22c823d0c5e22443f091cb1cc209ec423834f080e50a20a8c61100ca182c96880930182134c26e874327d2017c0798005086a1a841ea87e107820d3c074831d02a2339474b84590c5e4f520a8c4dd009a00ec04991a30e861d3c30585db0b922f745f4856502a2138c90a835127210f56a8a94fe8783024c026803b234608740ac821486c7001401c823d03361f92117c4930af503060f680650126013401d91a30c22182c96881152a2a08bc07980c101da134c26e836280d301a40a54363822a01740a4806110462074442883106c606d42f8822886c700144cd8e628697109c22b40c18c22019430592d10126013401d91a327d2017c18e834b104a03044238e5b2b8639621a5c11500ba0522060c065063a024c06093e90c22182c968805f104a21f4423836306963a54ae18ea686c73a8cae18e9286970f2c206422f80ca4fa402e805f01e63a647578e67047a078411780ed063a21140a4422f828e0174030800509a61374c518ef70296109c034c823110a115a032c0ff30f638c404980652a2a3b0a032c0ff1c6261ec02685a7000a10d43a7873b0a8627c42cd8e5c800b001477880690a523c2a002c0650be200120a0c29d053e0a641a58eb6800b01941ea816d006a001477880690a5214c454b84ad06c638c4a6a8141078208bc4198835048237bcc428df8845f019477880690a6214a41b194d5000a38c41ea816d045d0f060a08ef100d214a42988a970c1a45ac88984e509c616043a4414180ca3bc403485310a520d8ca6a80051c620f540b68449078256140328ef100d214c429494d5000a38c41ea816d152e12b44098241028237c41c494e91bd50f060328ef100d214c4294836329aa001471883d502da2a5c25683c08893019477880690a6214a41b194d5000a38c41ea816d152e12b4c4183c19c025614120d22b10260902021c0ff045d001677880690a62123402081130af6001471c83c11c66010c14f82931c5a562471443c1abe23bc40348531000a37842948a97078212b4032860d22d611243e984d31c0e07a49ee404380ca001477880690a62010c71681732be2378407d8033091a15ec71c861b0782012c23d925080870194af88ef100d214c40028de101f600cc2468529152e15ec71c8113078212b402097eb2426381c027804300a6571c7108e331002059c9ff40058c363bc4034848d0a5214c454b95f10af60194306800501f603dc7008ddf08924fa4bf58df91bda33b46f8862f1bd60e2466984f70b1a0f6a002c3c1000a01940b6861b0ffd1f4e30d8ef100d212342948531152e15ec306916b22263a3427284e30b021d2472840058c363bc403485290a622a5caf883c10c1a25244a180051bf22bd48b540059292250c41b806502da200c7788069091a14a42988a970af60f0425680410ffa571c059808b000a0024a8d95830fa6013c74691a30252398a3e9c60d0fa61124704494990063bc4034848d0a5214c454b95f10af60f042568065008238043fe95c71cd2386c026934f2b0639424a1c04b00ca05b401a8ef100d214a42988a972be2044c1e084ad091a010423d883728761fc4a8d8813001202cc6f18ced009e37ac90995ab1be120de77880692be2044c2468041053e0a6414988371be256246f648379de201a424685290a622a5c2bd83c1095a0194ae3941f05b62ac493993e91c19200e7788069091a14a42988a972be215ec1e084ad00ca38dc6ff8f07128605b407d8ef7009611ec40195c70166507c70c800905b64fa4a8d8ab124e5200e77880690a5214c4af880651bfe03ec71b816d0c360f043ff461babe23bc403485290a622a5c256806507aa200c6ff80fb12863bdc41b861b1ccd250e77880690a5257c46ff8531152e0f04256848d0c1a45ac2248e8d09a63864727820327b920de0328ef100d214a4af888031bfe03ec2468531152e15ec78383d502da00d41e084ad08f620dc70c95c7100248ac40a957b30fe4fac14f8eaf1c9e0e6476948379de201a4294848d2be215ec4018f071bfe0f540328041009a4fa49a78eaf1f8e393a401c5f100c91ff607d861b80ce200c11043d59de201a42988e3a87833bc403485290a620194a6a83c12fde0f5471b81cd1c5d0f5677880690a5201940e381c51db90f0677880690a5214c46a2806480d33bc4a70806886bb182c3088ea125a249ca1a5d1ed1d1d0a96887951284830d74059423f8fe248ac110c1b12b39036608c951a80d301943a7873b2be214fc06c823f1c4e072c0d88e67228a090406c8065047e0884111821f0e9e1cec778853f0c1a00cc0e581b11dfe3c1c7698e6709021e5414f984d1c320114046960300d2202c45295910af2134c8b594cb19bd08fe06c874f0e7614fc032823f006603ec0e581b11dfe399c0ba984d228a3864769804504823c1c2408795053e485a120c06501b2072c3a7873b1de2122c29f81b11cce613470c808d228a3b4c07d860b0c1e1144256857b07aa53a47618eaf30923a6419282e10696551a11fd5f11c050366781874f0e763bc4245853f0c16183c22895f100ca01043a18751047e090406c87fd054a2bdc07d861b07820a8c8ac808902f20e921e0cec507823b0a3fec60b0c1a) (q (ReplayFast.packedGroup 6 0x2bc4af40a98d4a022401e803b006200fc02092d92aee55e43ff88210bc6172c2f08921151229548e995330afa14544a185410b761dbc52081a512be28043408a9b032654ec8288f411fb240ec8298437087202b40548171026e094c1288a7c9043211496c86a5011255e4abb87ff133217242ef897f12ea22444108970928700f4020857d0a7922468e98987132a1e4401e80412a6615f428a898f0a8215943b7845312da2614c1183eb111e4a7a43ec6b92379211696c86a501121ffc43e89990b9221144bf487da5b21a9404487ff0bc6172c4228a888fff1ffc2f185dd14e521163528089007a4bca420c76b2f8520860d291fa8f0f10241b683eb2eed1a9696c804d00a61e1c4108a570d4a44aa410d2d90f0e0144026804f0bc221044cc46a580a2013435886a5067d1e1e028804d009e20843c3883710830cd41d08417043120de41b897d0bca25da41bc5e90bd62912410c05300a201343839615067d200e2ed897c8fff26642ed89788fa70414b814523820e148a30dc4832f61027e0768027004a027404f91572d7e11ba2bdc19f06fe5992291c48509ba141222cc107090a1374a9c846e87ab00cc02294fa86c70a8c1d0431383c2059ca7a415190420892060c5230a661d5202ec05d163603042e48b2482770e247fc40cda6e209ea060d46f163e017458d87570ede1da43b68b1d16422c8c35f86550b56528c98f8b1912122334be092c5162d017639b805d0fbe2c9202ec05d00d3176c58c405da8c2178c56240139ca6004ca6e4059899a170a009c05900261aac34c8413082e0c4a02cc013030e01640798005086a1d3c39d913f2c52008c26681450a85015606080048027019409d8e57023601a40328e5700b200ec079860b0c22017470580f9012239cc968822f1cde0154009805316a612141b194ea80ab184430592d1000a10d41178aab1cae0174c38985323f608445d88195159d004e00280651cfa109c742805500be00e47389177047a004c3f28893108211640668274827701640328005086a182c3068611027660e402e805100a6382c07c8e7325a208bc5559177152104ee00280592c1e048c060c4350e7604ea034c059004654540328e830b36395a02ec03b0c22183c9a540599c0603f402c80c129d62d4c02e8ebf1c9203f47608551000a109c07a8e1100ca39cc07987430d420f04c2681811cba08ec08d81df07aa01a202ed4dd1c0603d4032805d27d2105c705405da9ba08bc06094eb16a6019402e806100be00140a884171cfe39c48bb8e7d084e154422d95b11122003ca9f4151a9ba019420b8e408183016407984910af6030428489a329b9030600280c11c0603f407a8e1102a23afc2138e4900c2134c2aa84572a9a223425a80ad10263b0c9f5852d1c550306060857b80ca3a2202cce0301fa03d40328005086a1aa434c860d00b215ec2ff8b530bf239047058e731cfa3a0c11793e90aaa12d48bb84d11a6d15ee3a1874f0bfe382c0a8856e80b31d0c3a785691c0603f407a8065000a10d43a7873b16a6186c3e980590af639023e9c0050c1a39fc70b8ec10bfa08bc9f498a11dfe3ab425a8d368c37001421a86a90d3213442fe8e8880b317b407e80f500ca017403080050c36382c7398e7d045e4fa4213855122ee016422d461b800a10d43a7873b0af717f429d4449800a10d4c3743e38a9e046c0fc913087c3060411d43d58fc239e41a743c1aa3e0012060c41729b90196030800501f603dc03280c11bbe08bc9f48e011bda05446fc84270c5e0f046f183d51bce046c0f083e108b6505ca7843e182a215546fc43d5800a05446fc8427309a37840f685552b5e23921e0c0fb018201941178e0101ee377c9f48ded02a237e431783d5009a4d3c1e043d5800a182c306803f07aa2a3a1e0c0c101f6019407b8ddf27d237b41178e0102a237e431786ab0ea218346f383c11be60f8413d83cb1bed0f5630a8dea87830f0401e8ce9018203ec03280f71bbe4fa46f6822f1c0205446fc862f000a493c6f586151bce1d0c35086ab0ea2182c3068df72396079413d8bf501c21f8492e8c9c878303ec0608de700ca03dc6ef93e91bda08bc70081511bf218bc02680050c1618341e0924f1bd618541ea8a8f234637dc0f2815917e90f5606080fb00ca03dc6ef93e91bda37ac11e8005045e38046f0811902a237e4317842700aa018401c808b0026224c22c85d908b50f066f38de1035e4fa46f6822f1c021aac3a88df307c20f046fb860d0796079413d8ac50c5e038c1a88df887834fa46f6822f1c0201343068df70796079449a827b158a468c317815b16a637e2034c05d00c201a2060c0f7018238721b1d21329b9054626e83508183030439d960f000a10d402689f102771d3c2a140c1809a00ec04991a300ca4fa411786110c164b4402a80f30ea203040a891fd01da0c741f1813b06a2056408a80050c1a38fc7218e451c96619411e8427285209ec1b1884086a3183430795ea8277019404980f302a203b418e80c1009a00ec8d1811527d208bc308860b25a2017402f8e511d6239a474d8ce91c7206bc1a8813b102220fcae141518182013401d809323460454032822f00ba018400287430d42134c26e81511df23944734842719d238e43f081af069e0d4409d88111116176c22b43519c72184430592d11d36) (ReplayFast.packedGroup 6 0x54cc9b889d92e3a275221cca511bc610e443289af133e2be494f890121ce273453e803d008254cc2b189b512ca22d63b9974890cb29446f18439007a01044328dff21fe240487388b50ee61dec54a953314b922d6ba4898528fa2652432c07700ea01e403d96fb11220ae43788a48887322443628439116a26944328a14916b488446a48658c061bc436282b915ee22d448489e324c2213c46983f504aa187442cc4b105e110e644886c514fa00c448e89bb133a274c4df8a7907ea43fc12a82bd06da24244839261109e217445e861d26da0bb4c0d8391072a10e414f816f10b22192528c6d111221b145288a611bc6299c1e38a852779299e01d803f14ce0f944714a679bc629843788a510da2224436287bb23061dcc3bd8df100d6299a6f8c03d007600fc02088db2a66287a6f1c75f0ec237fa530ca5114c2224253cca7d007a01043b9877b13b254cc4e44a6194fa26ec3b086d10d8a00ec01f88db06c22a144df831506da0adc49485b92edd294636888910d8a29f401d803f14a2101c4dd83eb28860d844808315114e44a415b88ff1251294653e803b007e294446d89be94a3291c52886d1007600fc3788a6106c22a1418a82b71493126c5f7489194fa00ec01f88911be229244e089e5134e378c2038a789bc7291c51886bf14fa270401d803f2c3629e646d8a049493139493284e5149229e42038a611bc529e653e8df894c300ec01f88da94a329f401d803f13a6101c5304a4994a21afc272807700ea01e403d8a4709ee29242e98a7894c3236c50a4a5189ca253c01d803f0ec229446fb89130fd61ef43df85a707ca5a6ca964a518082139401e87730ef61de45289533003601ec2368a610dea56f26f8c891147227dc4d9803f22022a4c35f86031be1380616593ca9baf0b046eb4df98bbe270a6f7c3ef0e41378e2ef8a0894a328ec2728a509123378c6fc8a7d1122275c6f78c07116a24043b98a1b21ce5d244c48a2da8fa28b2448ca47112213dc51d8a31145615f44734891912228ba6fcc7590ec227e26f1cdf90ebe1d846f18dff948e27ba6fcc03d008237e4a998785077a299487c85cf14fd37e63dd8a7d003201e403586cf13821da445a9485140a0a2442a4df794fa5bfc3ec89c10dde13944e14df3880e4daa6f8ca7d13ae1bc401d804129021b7450d82c1080e4dac1f58a8310e2169c469849709a137be87f89f69bdb12c44694deb877a1ec26f1ca9314721d9c6e44ddf82be0e826e6c9b7108226ba6e4c03f00821b543154dab8dc61c326a2c2d12865211601f8041108933969a292330c39337e1d482870f4e4f1a64ec5bd10d52f76137928a9763011ca1d4afb8bb6172452c4af987ee249257bd0ff0f7e0fbc4f14a35807a010428a857d0a8128b62ed8a6484a31f541284a2b8eb600f4020853d0b4e16f451f85db0d7e1ef451685df1212145451592030a825e4439b8a35304a159257ac2552fc525d6a3e89748a8b0b448fd837723a60a1c3c796390a892ac6555864b007e44043ea84e50bb62ac452e8a9326e22ade3288a8e9563192c32a864f14ca4dc488c4a518bbe2942448c4e511212aae2e485a2954b1d641c6838925f52a5e03b803d008201ec29e94510a8529f603b807500f201ec0544a47807e01043b786cb0c55290e301923c93eb0954a4349eb80ee00f4020807b0e6e27aa4f9c6b90f8527ae3a287890b3215024f3c1f91f0d26b63a9854292f300f402089778e6e1d142a149558ea6150249cd031271e405a422c7672651208605781951e8520267948fdd03623f5a352c0e72c2a58e2238c2e7133d10de50a884114450bae04680f510125fc2054d5772af21a9404480a912ee039c1758955003623a41a092d914e6039c2e28a8909c613b421b8a41155a2a6c49c86bb108a11c4552867f2c2a1b844d696390e1e2adc13797fc85d71a940448979015225dc4108437132a5e7417589cd8bb626aa4d6c785128f16343b487a89273039c1d482870d0a58e443582d10bfa06ac10b4437807e01043b784370c560a1c34f963891d3039c383833b066a1ac414395d885d71a9404480a912ee25e441084ed0c261a9404480a912ee25e441082eb0f1e0ea434283bd21f10bae054897701ce1a940448979104208d410c979b0d86138c4738707003611c4aec9615092e58e419d826f073e0e641a090f905d6214447485db14ca298453386e31b99239e2ed8a2c85d755dcabc81ab23ce43f41f282eb0b6224e44ac42eb8d86251c057810b05d612ec3468255113227dc4fa89f911ce37324a3d4e5129a254c4a389590ec65ffa410c0e70e0e006c410828708e25764b0a84a306760d6c285499b8c0646c442492a89043039c00d803f25b258e419a82b70d620b1c16883412bb218fc1d4956d0c9657944a489950ffe20844d549958bb629724bcc0a912ee039c35280892aee55e44aac955224125de05486a5011200f44bb897902be5e4c44849798d4a022496c825092ef1a9404492d904a21a9404492d914aa02a4a3085c715112556a3e81aa929f177c4f34949940217244f54253807e010436a825292430ea414387a7074122462e485df148d2116556864d154920864dc85cf13591ffe9b683e724f1094612885db0bb22952128c25114e510de00d803f00825764276869d04a75b7c31387670d0509462ef8a42815b))) (q (ReplayFast.packedGroup 6 0x9440188aa910d61bc453e80750076010403c82db05721af412a8369153242a47ae8ec70ece0b946e488df147e12c4468406b84a200c4554886b0de200f401f804115661dcc49a8fef109201ac4db89fd0eba0e2412a94751532192cb13406b84a22accb4c88d500d524d61288031155221ac53e807500f20da449a8929153124d603a803114fa01e41b4877304a22aa4435803f00821b5c315862713fa1d5c32594811446101c24b8385278524a61289447123f101c48ed481144523c61a189b72d320f941fd89fd11cf288c46a849715661deca998a6c909309440188aa90d761af451f89b72d321a5446a8a2285cb00fc02096df0c521ad4b2a406b87f6288a018c25100d600c44fe82e5006209444ac806b007600fc7aa80af147e139452942e584aa2122018c03100d621ac128803b05b20b941708f6507fa23c412a88e7086d23c6435803b13c6239e2038f6885cb01ac01882d910d60ae401d803f1eaa421417283fd109a278c2039088909b00fc84283fd108221ac37888db128224d4426840706da1cb424b87650ee2292a46dc3fd007600fc7aa803d1fd2005c00a81b7035640f2426c86b126a5d0c4a942d9807600fc16f403180d600c416c83e707e624d4035803105b20fcc1f2886b14fa01d401d8015007e21343d990e92cba102c46d838d20fa3d5420b905b02da458c418881d2a2640741cc907506523ea410780e891b700f401d803f1fd20b9c798484d807a00fc1c283871fd11ece01e803f21020e347f942d9806201ac16c89e310d600ec01f965d081625b4a3e87b285b300c4035807700ea01e403d83ed29c900c612882d9006221265238a98892f0db49e7403184a20b644fe891f10d601ac15c803d007600c401f825525522134444861d26da11fc24b907d1fd23d542088415210242244d4905b02de0a7c20591f2892f00fc84242d9a94a21ac378806b0572210412883fd05b227bc21b840728ba0db443893cf22de1dcc3bc832b152a2f7454742d990d61bc403582b907fa00ec01f80410d860b6446d810b04aa266c7aa84b12115042e43582b90de224bc4f1884902150b6653e8019002a01ac16d886b0de20ae41fe82d90f6a13944a786c3007e09544cd907d1d3a125ca5848db90d60ae437889e5140a4aa4424c4070e5a2122035c25100d6529401d803f11c626da45ac6cd0eca43c2035c251116a26dc36888db00d62aca46dc251007600fc46a88db144523563b983e510d609449e7836d13f922d620086cd07ca21ac378899f07fa269420382c106da43cc9e788710ee61de48b789b5251226c2435ca7d10d6275c12889db294a29f44dd825113b621044e988b5133a095403b8075007600fc03c807b1eaa4b0ca7180af138122d653e82510802276a435ca7d137609444ed884113a601dc03a807900f61b8c35b886b04aa267436d94e3116a100453e807500f601e403b94e30db621044e9860328ee4f2c4e082b70596598c4df48b594fa0f941f493cb059626fa435c25114fa276c3b6870900ea01e4435937706d121ae53e825113b621ac4ce889188025a62435ca7d007600fc43594771382521c494486b94fa01dc03a8017002a00fc03c807b07fa26fca7181ab032a40f209dc385027521963b2937690b30fac21c4695807600fc16583fb296d12ce87f963b2ef510e62038dd686430fec1884251864224048738251087229f401e80410b92273c2ed85e314b225fca99947d0b465d2c5084321808200f434a84390642169c98f976b0eb212cc01f8a3b22022a5234ac25108721c2403a807b0d290c8612884390e1201d403d83210d2b12b428544b384a254cc57d432184a228bc12884390dc61c243ea8075007a00fc020807900f644042848afb2a662a5c342875712922ac435c803d007e1c2c804909311be0e343f5983a84a30c842598a3504a112ce19087690ede12cc2dd852b147628ac51844b38642250c128c8e709c60942190c32109661d5c6d944b38642176c51a8db30ec227a2190c909119a10e435c86e3007e010419096270ede5b7c3258a350dae1c3434a834313990c8619084b3146a1ece2ed89e88d2b29f42ed89c88967242446684390d721b8c3b489ef303e27e2190c4b30d2a1dbc24d87b31202439c48488cd08721ae43718a7d00ee01d403c807b29c625044a98d6f0caa1904190870c8f67176c34a873d14fa178c3d989c912d215f447847b3887224042f185db0bbe1a543b7873f0e7a1cdc25991291212480c4278df32ef61ecc2be885911e225c242cc57d12ea5e442b2845328fa263c4c29823130d1ece506933713551a5648091291212213c21c8a7d146a176c4e48df3141a520449d977b135512ce01e80412a661ecc435850d0b4e24044538909109e10e453e849b0bb616944e4893b031e0654bbd8a0d223a26aa21cc43913ee1d8453e89d7112212cc53f85b51202439c8948df314361a542e78a648d2b29f44eb803d008254cc8f08c07116a2622259c43913ee1d8453e89d70de2224436285db14ca28d43b78a93129a0fdc24d88d52c96286ca4089b2895f0fd4362860304aa12cc30e84af268a2424427885911a512be25784b530b21a52259c3f50d8a22e446188892362214448382f109664d1221cca4714a229f401e8041087226ec4ce89d321fe2424930936d0c96177c2ed89c31392) (q (ReplayFast.packedGroup 6 0x10dc056876d25861f349bb89e50ac65e8221bc0ad0082431401f908505b201ac420807900f627bc30a946f0d0a433216cc0ad00d6210453e8075002a006401f804100f201ec21b82d9210a43143c5946f0d0a47a486187e1219a0a243818615213203b44e983291f750b664248437015a01ac4208a7d00ea00ec00a8019007e01e403d838d1eaa1e2ca3781cf0d0a47a43f0908921260a2434b86a70e0641d49e580ed05260da47d4907d064e023416c9478909310dc056806b108200f401d803f008201e403d90011fd23cc47fd82e70f1651bc34287e120121a5c3538615279626ba410c0ad007600fc3d9d0a51eba0b9c83e472d82762ada389c76326ad02b6056843780d61d94420807900f64a648f4867f1d3d02b620083e50159094632a9750815b01ac47c807700ea00ec00b801500f201ec96181ab015a53944f1899f10422792056c01700d623e400a81ab04a227ac96180ad0e2601ac3dd8a7d137e10dc50289a50936592c379917914111c4e035884100760db439687b3146226bc36480af032a379438947b380d61cb41b6803f032a1ecc4d3825520791ece30186c10e251cb653e82c1057a2672389c19507a658fc43840ad80d6094449e85c5293a24ea035c03100d64b0c520406b806228044208a9b007600fc2b18aad00d626e412a80ad1ea9158e256825100ea01ec384850a89630ae412a83f321e9094664e947110820944018807900ee01d403d8a9d12824b0c518868515262a5453e89d3007612c41b489af23d20d0c0578a8f0ca23d6a258c03100f201dc03a807b10822a7436d937708021cdc9c393ca84a3210453e807700ea01e403d825113b2538ca38868509624b0c4e044b194fa51c44eb8655007616c48ba85bd0db63dc4057899c84a351c412880310c0636ec35b86e712a64b0c8ba955d14761b6c1f2849b2ce626d2128c03128e20944556876d2aba19549bb83e514025d444dc44718db645d2128d1750b7a25e4bfb413b8caa193c54f410b8d86266a035c361112100c6035810b10ca04ec4fc84010db64f2c1658a1f00620fa44a9403190d601ac08588650276100436d93cb0596287c2038841152a00c460386b70d4e0adcb4c834113f21bc424b90f30ee21de443893411541042e09d806b006221ac378825108e226cc4da86b70eca042c25883fd134a101c160872d11ba3a7c325969689631d9403a807b21e21b6464e850a821712c409d8471136a21ac018810b05c60e143d944b188e200f401d803f1fd23d542589085039e2492258c06b08e2236c492447190d600c408582e300d6094415c86c304aa0b6442642e393ee0d0c4cf410b806201ac03a8a7d00f20da401e803b007e0b8c4cf907d1fde3d7417390a507fa24bc08581d113ca1704b1b42e380ea00c453e807906d204ec01e803f05c626d483e8fef07120ef484f42e390d600c4035825100ea29f403c8369007e4302128c07514fa01e41b48841007a00ec01f8a93135e27bc1a1907d1fde3d742588389214a427c20989410386417209dc06b02760ff412886db1c010946128806b02760ff403c803100f621043c986850ee621ac3788a7d00ea00fc1b482e308e226bc4f7856320ee0fcc4a04563827601ac43586f10ee601e4018807b10821e4c34283fd04a201d453e836905c611c44f789af214a12c601e803b05ce0e347934471807600fc3ad86b70caa41eca3a8f5b21460e1423842e380ea00c453e807906d201ac420886b007e2a4c4fb89b304aa12c483c840b13110946035813b07fa01e4018807b10821e4c342886b007600fc02083411122094454989f7136609542588989081642fc1718f52896300c4516425180d60d04448813b07fa01e4018807b10821e4c342886b04a229f41a18dcd133e12c420589650ac62732258c6550eb61dcc01f80412c9e42fc1c29086827701e4018807b00d621043c986850ee621ac128803d007e12c409d8341068622446e689a5133e1d6c32a8407092e4f0c1c283871fcd12c63b9803110d6286c4fb849707d2253209dc06b10821dcc43582510962100409d843713de125c1f48940827701e4018807b00d621043c986850ee621ac378803d0eb61adc32a94470e1a51d420388e113c6222409d8618896300c4435825114fa01d403c836909623734c0e89a4896301e4018807b00d621043c9868510d60944258843713de101cb9944b1807e1954a23907b080e09544f1406b84a227f4258806b006229f403a803f00f21c4c1b4907c8e2709444248ab3096200c4554886b0de200fc02088e71252190454c89170dae2334313864b0e252126035803d007e212446a8fe8909321ac03a803114fa01e4424836911ce0944554884515321adc25886f12902288c160872d11ba1c42473c251123d23561c387b3877a1eca424c4b100d600fc83e44b184a200c4554886b007a01041a08343136e5a641f283fb11cd01ae1288031155221ac01e804100d60d0447842e5836e410a035c25113fa094443582e5136e01ac160891c80d709440188aa900d60b944db884515321adc01e80410962212446e8dab0c2a40041c68389218a104485c484990d61bc412883bd2902288c203872d070a1eca258c25100622aa403582e5136e211454c86b710d61bc401e803f00823fbcb4c9829071a0fec3868a2311ba101c39642e580d6) (ReplayFast.packedGroup 6 0xe4e00a8392941f00545074a2b802a481250ec0151439289e00a8d2494470054adf4a1f802a4d42222c0150889286e00a976c942b00549ed4a11802a4ad2506c0152d11282e00a91ea89e700542794a09802a490a502c0152435280600a921293fb005478249f9802a44b24fbc015295927be00a931c93d700549dc49e9802a4aca4f2c01525b9278e00a92b093bf005493749db802a483a4ecc015237d275e00a91a893ab00548e649d3802a45224e7c015228500be00a802e8113005404443c3802a0f0a4e6c7b9034d27267b282e12109270e3af924c91b3005446c49c1802a124490449bfa55e08040f7901a84af05a40a44037806e095a4bfc6e712fd24963638924848303ec120431382360c4a4ddc3eb150526e635b97c0936f1b0c50549b58f724c923ffc2bd0ffd0e463b0839093671044bd949b182f662624d7c6c71cc926ae30893cc93531d84a7749a7851a4f824d2c7592ffd216e1f3885a92e31d6c4b8486b820e21aa1a5c47706951f4e19787d2933f0a34ae1499d8dea5e0228dc51b2ec9266e28d91a4932b03d4bf8451d86f614724c7c20b296526261ab827d0669095e1b68256930f1b4cb544985858e59f24bfc6bd28d925e63b1928090b71d8c42d49758ee64f0a4b8c7732c9d25b601c95408a431cf429049698d7657d24b2c015092a0ac4913495f8406059408b855511b654224acc95920d2081c7d2495983e607c47e0495387f20fd4589494f87e24b2a4a6c7eb10da0db4a21868b0799252600a844f0a3247348d480bd09a1250e3c5815f035112fe0c884be92834574060493d83c63e2a49dc5150b0218a249ad6b30e1524be2dc92d4925305d40b9879a8d03123c2278680924b0af41f798270f7d247e333917081d74aac07780eb0a12140c04e86fb2bf9247626985c72de923f600a8bb291e3155475a423f806608fa473cf5f1eea1e547b748db901a2214069800d08ad23562138477087d224601980f50fd12226adb95150a7921ae26e80ea909b0524b51840c90931e3c3c887450e6e444c23984870a75211628a878324c52106040807f0d051ea600a87450f5257bc159931890430e849b183a48fdb039c38393028e5b0054383878d08d61924bdf8dad050646fc959815b0add18a63b4853e844303ec110461d806a00cc7924455876a54bc0a743838f061da488642ed8d7a0ae41a182ec81b30f9c15e836d04aa1d8c3618909120e2404930884f10ba44a430e82ed30360bc41c8839507a611fc14d81b702de0362171cffb03863d92129c027005606aa09dc10727ed035e0b58169217502b636e82cd017a0c5203dc1c52a3901e601b938c803306c400c407782d6052a03ac873240e1fb448685a50d121f0a035c6fb00830b4419b403f8db60c4418b824504d100ee00a803a807b0054089803ba25a484c3d540318d9619b4a95400b865250e400580d6803700540279224803300cc07d9572802f00ec7e5401580620b8c0358a7d007a00fc00b91e900ea006400d801513b6275435c825313b21dd48048aa52125006601f80410c525904313401580ea006403c8a7d006247a4144803b002901d601891e9015a0064020807900f619fc341882125be1a5cb67403ba1a60ca484e401b806247a400b80ad0e5a094c550864d1529005600a807514fa00ec0768fbf003201e453e803123d20a2400a8075007603b4171803d007e3eac7d38f8106460e341c48fb11f7210447da4017815a005c03b8a93006247a409d934d180d005e056806b155201dc54986030032005400b803b00362934018807900f647a4237867f153e094c6038383293a29921c1c77505c61d8401e803f11fa11549019003211a0e0c287873484a74d34018407780ee02b451c803100f201ec8f48252904300fc020807900f6211436b86830c4d01de03a807b015a00ec2568504806300ec056807500f61424018803b00ee295234ac3432c9901de018807700ea01e403d85d90bc229cca3089988ac71d84bb5403b806229f4a4c89df0076289c160806b15760b8c1f5836d015a2ab435c895f0643158ca21403b806202b4a4c8aad00d62aec35c82e30ec229f44ef86e7064200ec544882113721a5452095f30b692086035803115761ae453e89df0dce12ceaf990fe864300c453e89df06820d0c19089b8807700c4a4c803b09c6290201dc031015a526455682e30966520401880ad155a01ac55d86b914fa277c37382e300ea00ec020807906d226e41fa82b921fe3ae48508f591bda2422259c06b00622aec53e89df07f626e4259895e864300ec01f8320886f1ae4b8342e385c600c43ef8a0085c700c43c58a0085b3143c2d240ad85b210dc1fd80ad07ca01ac018807700ea01e403d946f05c62aec4dc895f0572291c54e825510422904c1e963b21e910de018843728de291c54d4437a8de0b8c05682d900d600c451384370805208601884f709ca2a242e38a54886f0b041b6806b00622aec35f876307ca00ec01f86d106c2257c18a84370f8a158e4809129032a0f4a21bc06b00622aec2d385b9235a2902171c03114fa51bc4ef42d9815a51bc018807700ea01e403d82d9148e2a7216cc03b007e238c01889b900d62aec1fa9276815b00c4a378a0080d701d4056806b116a29f403c876521e21b6c1b482d91376267c171882080d70b6403588f913c6)))) (q (q (ReplayFast.packedGroup 6 0xe247fa4aa9a7fa2aa462a49f78bfe08e411b84fd13ed2aa62f185c90bb62aa45bf43d18582101c1e84aa9989a51846204aa187ca557245ccda90c9609444328d2118a60af41b683e70d8609549b689b71172230c894885107a60bc40db8b56929f19349b6454b8eee232445e93670c62152c3cb48f987e630b2128c8f904a20d3c1fe955d289a1f3e66d85c5199d1b060e28f4e86ff0dfc0cf83dc84a34b3c1fe8aa104a10b564a7841a84a3520447c834f07fa0944aae944d1b5217146c642518f9e17041fe90ef0d8223e416a876d0f9a094216ac6c104aa43ec16a826b07fa43bc36088f9012e1db4a4387cd15511b063e788f918aa180c2d383fd21f64e2c87782b7031e306455685c1186e1b0424d917b0dce529462e4aad869e143ca268c4a95532bac5af8b6d16e22bc4361968284a32cbc6a78d571ab231f41f98250954f0ae464b4aa587fa2a863b2937321e12a7eb498916953b0f0c9354a9b8e020b4414391fb0a8a59c404d833e9533021499746b1abb21ac44ec82812c712a5e1b68a428e4f1c9c93642cf850e0b3a54ad7a30a7d2a4e37486e319412a3e04781bd03392a0e0d8831294eb0abc155831094e700cc07e91f0929b0fac4a64a718c161d9c3aa48958ef229c48f087730ef622541de87790ee2172487c8bea94e31dcc3bd8779112a1dc41de85c921f2360a532c6d72a55270e07a96b713290b3e37f93bf08ce039c19f82d3059e28540178159270526763c0865f0ece1eaa4b2c48509ba58024a7c765253a1eb44b2841c8cc722d43668662879f1ccc1e746638f02198c8ef84112539225660091e11b2105de0bb95448e3306542d9894e8adb126c6d985af22e5037628a8a7881774ff42e385cb0b92171453280bb1b2a2a9c6028d7702be037438c83b9077615b40444719863a478413d82c10e323704675836d02be1e44553918510420e843a982a30ade119450a80e33062086c10e818f014202545b385ad07d20f4c4388873240e213c417890d03b2270c6ea911b18b24aa405783431aaa13946e7471982be03743c88aa70bda14543b7856f0ad2117c2c180890772449c1d091b50daa1b2c28540dd81ba08cc10c441985425aea05dca65017617242e385ed2492172c5ec815f14ae1e3c18e975b083235ec4ce8667011208cc292c107043110668f08d0b0a4a0b0420c8d31112a1c6435c86bd1afe30f4454c40128ed225666183e916791c668f08d0b19860db41e99207121a510c9618d7e8a4b065459e44198bda1c24256850081771e3c532831d0b920d3c2e585c50bda1bfc2c48be70e3211842338a831b361b9c5478d3f0b521aec5398c4b2902345c16085251b4202ec322864b199e1c2c8cb94428177520468b878f0dfe5b1454289df1a7e0a1413f808901ba08cc10c8159073200bc20c80bb07ca2d2ca6585c32cc63a046fe81c31c6914962e285c91896520468b878f0dfe5b142e58be708ce2a1423089df1a7e1aec24d85a914e229d41a785ed0f6a10044328d9f1526225446f870b0c96195432293a904fe1dac973865b01120374119852504324f9c20c4895893616a4454889511a25f4439786070c121694bc7808f13420664b684a938e22237c45488d10e5e3aec75c83cb0b4929ce2e485ed069e0c742c486e706861aec2e285c90e22237c44a8a732fa12a3e53285ed0b920d3c18e85890b8a172c5418d9b17ce1c6423384610dfe139c3c796c5150a02241dc827f0c8a0e8c32582b1055a19846678a1506ee02b46c68d1718962a261a187fe950b343c89180e314292a0e33385ed069e0c742c48be70e32119c230878f0dfe5b14278808902a6343c1188a7fb0622852539c0af1695230688795928ccf09fc33392668e4f343c4ed47198bda0d3c18e85890f1e1bfcb6296d3277e0a9c38c87270cc619743328d9f1b1a139469f85a90936230426c84f122460222460c4e51a7e1b043ad864b1b5a138406e8089118210d42198a7294db1db42a04727ada61bfc9df82a71b5a1e3cb62872709ce124c04481531a1e08c450a837704a60852393c5ed069e0c742c48d9b0dce1c64b6986ff277e0a9c32587270f1e5b1469f85a90d7629b453e86ad28b2276253ec493287929b66cd87570eda52546d047198dfe36b4393878f2d8a27522c4c78f0dfe5b148db846b26e20a141538a6d14f21d2c4f484ab09c2124c083809d01122444a0e85890daa1c6253cd371236e0a9c142846b0f1e1bfcb6285652f1a05740bf89d9145e1382536c15f14f929962e385cb0b921714532878f14da1bfcb628a79191e2e6c8db846b02be0a1453ecdad13d215ba53cc78f0dfe5b141d490e5050e474c2338be711d258e416989f914e728546874a6d8b8e172c2e485ed24922f6452b8c8314cf057c87282870e024e0c2348a1501c25cd2532cca51b2a2a9c60288d91aed12e60578897109e4de425c4a59815e1b246c58d17032a0db415e8a5894c308cc118808894bb1b24057819514b35f7c1e94a5586863ff2529c14500520992528c9d5086529362d79380897b1b1425e4a4984c2252429d477f8ed216343bf87ac948f04342824a418916141251fc4ef09d20f0a51dc785077a1eb439f87b1046a49b468789f894731e0c3b3922c897b00cc01c849b0b5e12f251ac58d26a928c61de841a802b00546744a2f802a4852516c015269d) (q (ReplayFast.packedGroup 6 0x7840f181ef03d63e1272bc9d92255393e7278f9d01ea3d12099c9d50a8604cc6f64d238ca25c3a492c6b90e22237c43687eb253e60ec5548759124a348a727c0fb01ee3c62726c4950b31392e35c875930e527267a78fe31392406a1dbc29b076d392638096c4876f05bca1583b69c8b1324a274e4380a6120c0444e4182da089262bc6550c9a315a05cc2e1017138fe07c80fd1e2938e608b814c9c6f4b8c2368e358862150a719d02d03d23f2a718c0d3100e61aa717d0091c4a40b2716c323064e3de2715c32701a138a6086850a9c4f503ca6c84910a8130b636b876722211f3e61687ce9c4b16642a38e2391ca38869cb93ea9c33121c2ae8e1782fe1662708c74d0e820e92707c5812fe938361dc8a2a9c173d2c0de9032818b0c04062428fa12e0a3c84f4e09870e0e3483f40d1844a48dc0684e0782ca550ca894e01a68600ba508d0fb06ee28426ffcad5015e2e0a477c809039223ba2b5c78d0ad537f632a984e9bf34394b2392e3005a599a3ffc36d07ce1ffcba78978927306e40de8f24901346ec40441e3a01e40c40f48f9683c307840fd81e503ee3e1a0f0c93903c607847c44df7836206bc798495f89aa257a4f3cdf703fa279a6fbcf8f0406402a4e4d59b01611ece3d982df85be2722172c2e51eb937c64ec97749bdf10d4afa4ded888600ba290c5950a41379649b83ef12b5378e83881d51e9d375e83881bb1fc53736328949a896f1aec4668897096e5ee43854dc98c0237060c3811111f936ee1638dad8c161b5c3594ce9ae0227aa66fc2bd1bdd0366484926101b24db2650c5150afe1502517c04d145d04fe0b48117070e04fa5d9c24504c929f6011815901d1028604d80a10675158624081750be6158252cc10d0916567a50bc175246925fe083804d031623f245cc1130e3a124c28248658252596a428c1172ad118a604197668a43165c4f29290848f4b0c12392cd0b7a16345d98a7d0a421ec431492f10056537a3cfc14710ea07840f48f988cff06545da4663b0da2eea123c247142e0ac69fe8a06848f198c43287650f6a4da43c283bd1d3e32742c9859114fa091c650885110ca0ac49618785077a1d9474f82470c964da42c88593193a0ff433187b50f92147c45c836b269a19fc1d0879f13ca49b410683348f3f285c15883e50cc621944bf879f185925fe6ab8c7d186e32f4ba88d4e8cff0dec3a882a7073a19fc31c9757192d22e61de8785117121461de878526d2198c3b287b519be147c42888b99196612c3aa485185621e143b28e9f19d221941de8247142e0ff41f2934d117221443e78d250b8a2962428c86505624b0c3c283bd0eca3a7c123934d06d633a432583fd0cc625fc5758b6d164a2d7c364885092ff21941588785077a091c50b83fd0cc62b6c4bf85c5160d337e3c287651d3e29f443283bd048e4da42c88593193a198c3da8ca18f961a64ab785430ea6232c153867f0112337c6504ce9877a1e1450b8865048e33a46c8c7d51a4a30c2674c7d50eca3a7c3258785142e198c3648d91185a527c67485db2751364650b82b107fa18fa54ac085028a2a526acc5db167d34d62ed8c849a4b17242e28c4a99f717146cd497f997625fc66a48b99172336a5d9c7650b7a1634a334a7da586198c3b28cfb28be148401583bd14fa16f42c690f90a7e1e04459814494fb4b0c67d848f0856186c3318a7d0d2e2eccbf6418d8462063267fc10501112a0e7f18fdb1e622a0c7e94cfdb06206aa5eecbdd159a06545d74bdd832e064c58d4a07940e2f745f985dd1b1533ee5d9930699d30db44284ca1ac0e490264ec04f00a20e8264bd4af043608540818088915b22b4637c8970975319602882a7011131562969444989b172460f497f8936334466d8b091962180c89d80af07da25fc6344c41820a107a618c5db187d30be27784e9011130b62e48c198bb633125eec5e32e312dfe2f19558962b176c518c5df16610b9e3748a0e85631d941588e9e85ab0b9c30a8aa8856328c43b290f10d2e44cc33182b105aa19fc3c096c518310b5651888650cc60b5457bc081010e0da20d4c78303512a965bb819315b9292e0d594ae941f0fb45074a078b961724490c5c517cd230e0ff8861840a404a175c2e705d50b5689986630eca4da43c283bd1d3e4bfc16a804f12411e7e3cf8b7f0cc621943b28785077a3a7c325824726c2218436186bd1a95218643085db1a71218642885db15ed214615e83e70f2609543ff8a4b26da26dc4bc83492252230c0b783d310a20ed4178886110264f923cfcb7f0cc621943b28b15140e0f941fe8cff0f0a0ef474f864b2ea21e7a503caa5140e1e1460c4b15962a2a946374b1597ba2c5260cc3bd05a92f761fe85c919f52c565bf88650eca43c489986970d3e2f745528cfd04aa42141f98b1497bb530c1368357066d1e7e67e82478c164c1c36987650f6a1eb494e851f0a521e7cb6782470c552ece294936896ff2194618886516fe171c6174b7f8b92464c61b4afba86e175c2e985cf17952be6abb957903552bde9358d34956f02bc36497d0941f0af436496628cc7198c3b293690f0a0ef474f8903092a2adc410804f1e92283c4ed9240957731942058b9c956f12541de9283022228140c483a100a2283a559c3e9092d24861d08921054e19fa558c2310466283a556d0832166) (ReplayFast.packedGroup 6 0x4b0c356c401019104ce09988c10e121244478960511de140403681070426157c090855d13c614cc74286a38d461ab427048f182661c2428a85330a623ac415a8245009a3fdc4cd80e31439131e83988f10be2438a15ac69b0d5a1342099c8c10e1210841198132848b057c460821a826701542c0857f0b061454807850b1f8e52bc044912109ba083407195532f1a1cdc3a0874712ee19ec09984c72a9e092412282b4a0230c2c717500f8922044428448c19182082c210500b8e6e5bc27fccc65066d230646093f52309230646087b50eda4b0c98387cb0d2e1a6434e900b09c23fe2805c5150ab6186c74285429ff3230496187090a0123062c191470b023fe4269857f0b0614540ef87090a8e400c104978d11822cb47e3867b1d7240247ba81d11c5d400e0af82189ffb094c2374ff98afe1c2421082330a1123067b990071f9240ac46088e481a341c406890ae9fef041cc214ff587f606aa7f9c73f23093f363dc93529e673ccc0e88fcc9eef1ee41eb83930ea93c5678a81d11eed39d636e8e7509a13f867f088e49fcf239440e88311c813f8640f882324562034b79834313293f767ee85c70b922cf2715c08d1c553f765ab85df1665218e07f88629fb34f747e548638536218a7abc3251ead3f5e3b487aa9fab401c8388dd71ce6415a7e8c7430e823c0489f4e9fa2ba3a7c63293c69f3b0e846328e9e9b23314c1a18c9a916f0154a6c8f9d0a861d2c7804619916e1862692cd911a4a314a7e3c76f28812c5658a8b4b0bb22cf2670d3a90bb617146d44b5996b233827dfd3d32a325604aaa84a32ee93ee6b3b85df0bb635927dbcd470bb634ca7dac6970d3e0cda131c26306193ec67d48b571f5717145a54fa98b9235627d3d11d2636472a78dc0f701f63c6a7cec055099e132489f85430e96558a532c26314c93e3e35b86bd15513e268ae83a49f0f0dfc0a24f1f9efe3c7c0db8f989f0b041c9804f81b02241c47b981b120ad23c683990b1205a416486e80ff11e133866708d4c9ef3048c0d54f71892a59ac33d4f63892a4792761cec320b93c9e39f83a69e4b3c947938fe29e4b071c792462b84c218aa7afc52b27dd3d6e68f83e919b13d669f182129ea71a849fc852b1dbd3d3607d80b29e975d8cb764f499f66081c8534c5798ae2aa2171c2e320c93d169438ee59bee3b947ed4e4f9e6e070c7e94e3f9c7e393a7a0c1c9038a3cc279fc5f90a010346068902a9e7705b40b38fd29e7311fc23d90d49e6b415c80381b71ee53cbe12385c29e5b2ecc3594f29843e3ca47ba4e339c6641ca794c1c320113c9e0e68ffa9e4b074c8324f2181ee03ec7904e978dae3a5a791c1c31eb93c6604a83d703453bc64d690e320b206d48394dd79de2375c80381b51fb53c160d781c520993c0636e82fd0d653bfe5d38b7507de2e7277acf0b1d1206d47354e3f81fe38fa3d9c7b3157d3bc66eb81af038e415a6ebcdd7206d2a0e5418ee724f93ba60db81b91ec93ae675c830a9dcf2a0c0d78ee583863d0a3fecf75201241cc3fe90589dbf1a5cbd44615877a185275dc5b11d753a8e7538ea320c53b5676a9037203607dc8344edd8a663a1230ad2d90c293b5676a904f03d6404a76ac1e5261d3b4e039806f0b313b4656685a9158d03460b38f7301a23f22762c2f9262924f64ef8402860b0c14b4548bba5b222ea477c4910a1521d615693148f3f23bc3cf893d10e93b0e7f781af20853b0632a8ad49d5740641008fa29d4f3a9c7558f630362412a75fc1c103aa3ce2753c1b3039a3a9a75dc5b3178d3ae669185b71b7d3ade0d388089d033a047bf4eb18d321aa42684ded93ae37b45284e01a97a0dfc7004939a9864c541d148ef8f3e4042404c8ef101224e4b738fd49d5b021ca0a4de982e625b22fbcdbf1a461ae42fb87c29bcf4a3c6f48de1a9f237840d78de6843f087c4d64eab839606d479d4ea783923cfa751cf4d037a40d2750cf3503863f4274dcb0916aa0fac58d4e9996de2c841f58b0e9d2f009413443198d321aac18c4e959cb60e82749c6990d560c5a693c69d1a4d352634b972696c73a4c5b18d491e4a07547f04e939d2607240e281cd1e5d3a4e7fb81c703963ca26a4c1d32d2a3d325b1cf472d2a3f725acc6550ca23522185c70916b22d8a17cc2f90615087e10f8d229d1f12342284e8d835e39ca742c18525d53a0e04a95649d03070c0e38f1e9cff0af4a8348f58d6e1d6c47a948c9cfb1b8cb3f4e79874a2854221887e861b1dbca1342fb861a0bea73ac69d2d852dde5bb83eb17092946528802e9ce73904738d16700cd39be0b7951a993f327c5544dd18d72525c7334dbfaff637446df4e678ec260ea431c17310c53986043826c9cbb12548f74bf9806a00e40198f2c97eb56944028e5c800f12d400349e7848220ca4d6c9ad17f219445fa41e183c2279a4d6c655301521fe39f89ac8c2b1e2c41044418d0619ec15696e0817311fc30a84410171001e0038e6110fd034604681e922c60344419834329cd3996022889090ff00e43fa8801096a55d4006887e9123023401987f5112220041a180b09cc32004a124e5d8c221d52448c891100e4eb272dc05105460222220c441100122064df8fc120d207a4813444191021102691cd230b4539662bf808899ff3b2c764875493933e947a7808d1391078e0268cfe83c3))) (q (ReplayFast.packedGroup 6 0x274c21e4275895a077c248852d0e12503c2d385710a8e134c9b887f31c7e278c4f385f70002157413a47f3895a077c248852d0e12503c26e87f31162083c4e9d01104eb393c03cc27500f122c63fe8ee50615136600c858109221c24a0784d911de1404079810709a64dc43118959003214a42c1852d135a151c839829d1e52157471746238a524b9c2e144d9803214a428a852b0b0212442968709281e169c25692d30b82274c5fc84d90e5a1e242af88811239136600c85a70b021c24248940f0a5a14ac28a84ad25a6170429489d317f20f942a386231c32256496984ad0ae2087c26c88b11dca3c02311c709092200642c0940f0a5a12b42e0852913a638fc2a381e10c45087e10f87fc8c4710f45d8862297f30f942b884d326e2087c4f387fd1c66157c396421f843e0c2a4e9d2d3095a1c242a38ff709ba4dc43f98f2913a510f621e901a97633b9421e92b893cf1fc4839485190a22074418959691e314ac7e68f5e91b75edc606489191ca236c411480f88261eaa26cd06d1f4a135426c47f38e123fdc26984d88693070cacb97a510660d2492b4001853a00047ae90ab2152203c7d9429d9eea437486c880f1f9500065fc8f39053a1fcc000816d1e6240047c1880f8696023440780d28003015c3fa80010fd2202c44580d306963f0a3f9c057200a3db430e8fc502da22423f8cf7520125f147e540439e720a7407f804b17f255ec3f487f1106a200444588830fe63dac80081c3008602cc2ea80008fe7109ca01845a8c3b40140e18f6c887b18740238f4f1fc641cc82e906b02ca239414e80fd295501e60b380471fde3d7485890a911ca03ec0e1847f104601e45d8907d052645a484a427581fe059c2568709281e09d47ba90090386279a13ac0ff02ce011c384940f098a2fe4256829d11e236bc798900108fe1fcc3f887e9108e48ac441881d029600240078011016a551c21e82db06863fa4326915504ea3fb26d7c167008e23940e188232b8a3daa478c0ff02ce1c24a0784ad098a23c44f38f3091e30a7407f816711ca2ec440e847f1062458c7b546238c4623c40b389e7844a25fe4188833103a48acab8814a91e3404c79d88f08c473cdc3118f4291e34594110462382ce046c099c151029503466de8d1f19b2188c6d740198032001421a81330e1212442c080d111e23ac4b0240d18e123c2c74497530be21d2200cc133313a034400c84950b021c2408694d9281a38a4267905112ef12542c1876f20a50ad628a82b508421e34a0042b58e5a10843b793fa81a300642c081330e12414428a876f01a2157c39694cb260e3f1c4778b2d01e6279c7ea40d18e1204cc2c080190b061454828930701a2451c7c08ed515ae2b342d58f0d056a25fa263d03b12fd03469838fc701a100660998019098e23c6084989a898f16044bb8019026638642bf87090a8e23c4a6c940d1c52134c9b884ad25a6136483184c71c56279ca048eb9257925de00c85150afe160409987090ae223c4086940d1c5225dc9b892d31da25a1478c9337034d3b460f08ef11da13b767868eb91e213b0673681ff1dd9131e4d690590b36438a00cc0190b0604cc26392c129963d2a263c58302664b042c080191c3204cc3848a21098e274e38485711fee4b149b8903b1da1131e09993fd12b225fa15ac7891db9006600c858302664b0200cc5830afe1604099870911e200640d383d90842451c7a580d125a63b044ac81072602274cb4040198e1223c42c0813320ea14c415a90d721c641c481590af1ee6415c23f829d00310ad62988581165a4b4c15a8edd0ab61e3475c8f81098d41d62c1857f1bae3b5406892d31d8123c628a930725861db4510861b0ab623c42a1506382524e52510d2c30eda140451088eea0b74fac4088e39903a38e2829cf7118ca46da760cacf1d8238ba068c4910e1238a44778f4b020e2cb406850518cf64dbca0282a7236d28863e58107144140f650a83a4a077172c2f18b569da32b5456b8ed12075087e10f85f6a0775ed4568491d923a5bd42e48bd89da32b3476885ab25862b5a576c0f715d9295635e8a54a0671ae4b5242418386090280bc3b906c50a3614693ba835b083c0d64ff582ca50ba78cc12f1e3138e60b28e3894cb0aac1324a2d8cea299228dc04d145912a6254851a807b124401e4fd98a2e47da7e8c035265508fe07d823e8f0f1d843c34a138dc2284a50dc78d14353c0656c8ac90ba62b32715ce8b03ce39b24f3d07103ce415a4bfcad90b922b3245bc1f11f311cb67e681a6848b172cb7a41338266091420994cb228a0852122c1330826091226cd06d2a9a41aa122c133048a1c2402a85810a2a077c4bf8ff709b2041c26f88ef26e212b47e3869d2aaa22dc39c8f008d3b3d2c1858f7520e640244f39596848b04cc209870902661a74122821704325a1404a81291fe91a7602a85810afe145497a93fb1f8e142c280806d0e5a1622122c7090d3a3d2c0ef8e2b165a0912715c5150b023d2c0ef84ad1f8e278ca4e8fdc93c7134c9b8830b1fb23dd234ec51525864c1c3b687cb0a02150c34b869d0c3613824cdc2192cf204a401742459c7e43447b9900720e242bc1228fc881a338fc068424582da38aa099c709026614542bf8421021209141068977ab02024c261940d09be13747e8856e91e31ed4c438e849183) (q (ReplayFast.packedGroup 6 0x32dec338cb707e233da677ccef161a2dac1f58b1e9c5f04349f1408181025f4a716cc2707ea32ca702c7851041378614383a09b5f1a7cb334c7781ee38c2577c40908162bba62bd8671625306e38e842297f30eec1dc808897eb0fe460d4bb187de0fd45814aff95fe2ee42058c7695ff1024c104a918886451429e4a838eb61e624fdcaff2f1231da4e4c9c913f529fe27d84f501112886164802e93f741c42f990de93cf433c2fa906893c73494b1496af1f61274e2729248939317bc2f8906e92ff16cc5ab463f8c7e34824bbc6ab0ea20e4c8e54925815a37b2478c4e50b8522c6750901890d302f46f6480f9d023e8a3efc3610bee1f7a3fec5b11a8d1fce6a380af18a51fc636687ca864b0c943f88323064e3c5a3f8cf571e390c963f881b7064a0c8c1938f90864b3e5c192903e8fe338b47f583251ef903ae08380ea8fbf0b1c70f86fb1ff11cb636382bd154507ae39681eb03d23ef2396d02503de3e2a36fc6f909c11a760af868584fa0e82323c3b908410a16142802e8c4f32744ed462394fe0e9230ec5cb0b8e2f4a2fbc6fb01b64d72285c4f101110d36193834c887b034464c40b9a7363dca021ceef1521000600080430c16183438483e5082210544fd97530172621c75c8f0a8173169c384860d13f63d8c2b88491281e504c29692c30c16183421e886901711406160966288831b8c0d643498d7210e2172c57f0b0655da125c6b9233227ca0d6c6b92be627ca021c58300021244021841102263a52021c0010e121244a0992c3000205fc02789c10abe157432389f90922156402197ef0e121fdc9628415282612b40d6824b1e9616047e3903b0d3906b6000817f009e2704154855f0aba191c4fc849113be010c2ac97ef031e1c243fb84152826128c26984ad02260d041f285710b4e132c262852d0c4e0b9405c852b1f9a1cb40d681df09c21fc436f89251b7d0b960bf8e5b009e157c208803b04471cfc1d140438446010c384800109221fdc20a8349030a0b921a4c0010922088c0898e5b000210441d042e5a58a375c10a84c68447010c384855d1442088a125c55f0a663a142c092d31db9088e000817f009e12444ef80430e121fdca0981130806088c1bb8fa684471ee42af822306ee4fe2111c4a309a21a7c8d0421fa32e399a021c70900021244a0985c10e1200042489413098a132ca0785a70fee1054256811307ca15c429585810a2a160c2968e5b20a61ff48db92d30bee348c10f830b0446085c073975f1dce11643f9855f02b6092c3aa401983fa3e82000c00100864dd438482e509220064a07860b0c1a1844123826b1e1e506462b4043803200043a182e5092214b4384940f000a182c306873b0b4e0f942b8844100863c3c701814108fe0d242fb880f1d110d2672994211c75010e3848491281e001401c85290d421aa42a398930a3650f427084ad201e3b247878e031d1238ec77d805708fe05b4021834888831c2400084910032503c305860d0b4e0f942b885810a5a10f46f085f72ea510f6305860d0e120c2cba942e58e12006400085290e761a6430685811ee101e61c4907c800301e4c4e8001092a01e40c4823318ca104c6ef42b5a52a0c8c1938fac853b08141038f8c84eb427c80f8e071fdd07d67ff8f69036e413a05ac2e51fdd022e04580b503ee07ec7c640b59f360804809408b9f82409c0fa904e80f30064384800100f21254a07407984ea000438482b500f2000424a80190b0214a42958709011611042e1408b80f2006428a858100021c243c6815f0b8614a429584950c461a149fd827f074101e6384800104ea006429482b50b0214ac285878d02be14547e682530b82077c31684ad0b061254296854720a2140414e86131c7e610c036921d08060b6c21e80791e76187472780b5011600240068a1d2b6211dc77940b58c3a393c0a7881f2456220c05a88d51ed510f64e48f3b087909d63848001092a0064a0782748a1719ec36a8f7084eb09d438485810002414400c85290a2a14ac24a87df0a1621043c686230b851f7e82885290b0614ac24a852d0daa14047b8829d1c7e47a45418fdc84eb1c242c080010a2a00648e4849504ea142c79f8a79108109d62af87df0e12414429485830daa140413a84e712ed1fce7028e6d1d1638ac71e80fb036e39ca311c7b50f921004b2987548a4b062c21045018a5614a482884cb297228ba219c10711dd092e26084c51fee553c21980e3049600ba21ec43d044913667918fee887b20c4419881d245610f4ae3897f1f1910f679888e51e6d0a768db84e718c909d64ac891c80f341747f18f4f20363f847d240018032169c38483e50ae2151c2c084910a2a160c2948001043a403cb0292c109a64dc425684cb25a617042fb8f1121b2553486e855d0ab6136c26e821b014623c2000c0190b02136403c87090c46170c3e487b50a024dc426988ef020e03cc03f81df0a52145429584910a5a503c2a382750abe38645fa961500020a74be7831518ad09d626c80790e12149447740b98bee41ca03cc4d903be006429485830a2a14ac2c084910a5a1c24a0783e50a8e12b496985c104ea1424a0280f30fe61e340af843d00f23cdc816901f2052395472780b917ea407203cc7090922503c03c47f3803216042c1852909b24b4c0ef854702be12442968709281e) (ReplayFast.packedGroup 6 0xb6c32f8a8b1b7a36a44bf86b90ebe2fbcbf193c91546127c25080368cbf1dec2a146238f021d9ca314037852a00da2ccc6b908725ce455145258f0200ec1de87690f5e19a432f866b193a49241298a850112139c2e1845128210e4e3718dd080831c14020403ba7fa3ec401d8623072614942cc817f04291496311803b0a492d8e3b98eb88b333b4c75689c087270e4c5b194a50b312d8e1c986231d5a00ec2cc87b50eda1fc436688af0a3e149492486f908220d6c4d99757025251641d046ad8eb2143c2b645998c460cf42cc95d50d5a00ec7b548c18a1e4cea356c39313a6170a2ccc623072600ec1b08525892214942cc4543892e1f3a1c9c3931ab22d5a1c9c543222e0e4a2a1c62307260cf401d854307ca51dc4608b630d5a3a8c7538ebe96c70e4c311854307ca2304a3b876d067a00ec296880926f60322460c6230726150c1f29477067a00ec9f188c1296a2d8a460c623067a0e4c2a183e528ee4f8c01d852d1de1150e31183930eda0cf401d854325863384481852d1e8a0cf446046ad8d5a39ca670cf810f961b6c0644543afe60e4c311833d1d5a00ec96193e30eda4ddc9618fb71a4a02bc7b294b504ca1f3c7a58f550a521f2412a966719c10e4e7d8854307263b9c88e86de9dcf0e4c01d86231da60cf42a181a1033e0f9477394bd083a107c0e6802f13aa28042e184a51fbd37de6fb928c87270e4c01d86231d5a085410b817f145d0e4e2a186231da60e4c01d85a3067a3c4492287593076241c45e8ee71e723daec458f4a9e7315c42e1852b0a3e14b41718fcd0ee21e5ca46864b25a63382773d4812ba9150e74d862300763ce42a1988b1bad150e01d86231e72622c2488f4b038a16642a193f51dcd3ce601d86232492169c248859902fe062cb9492451e223b443738421068206b2792c39906693bc6bc586c1839e1b02764c34123163642741cffb20ca06bc8264e2f8ef61de46c14deda50a41726d2c6e32709346e7b28ec9219532561de8c9c924b5bfc87b83d0838b3c940e290ca920741348328f05036a3fec29690ca8a8738bc26694d91d06150a311c59324d200ec311967913f11a8e2c9859113c9188e1de803b084104b6b3c862281a336146db91191a36325466a877d092d00eea7b83bd29ee12443b4811103123dac01d94f709221da40888189295e240c044403ba9ee12443b48247269a04440c496050a12034420a8e5b1b4a04b41bf94bd0fda0684351805313f2277c01d92d30f021b7c49246a39bda1a8c52d4da59b4a292e00e801f149536964fc926881a30344683c12d1a0e53da492cf111da234943e78ce12ea21a546d2884f12123bc2351c5db151904b6a7b94af12ee3ce2068c491022253dc3b481891ed61244088960529ee06247b684910a12128ca578089043626241ce934d1f623c44768812d0f0a1da412384911fae3d7c33588cb0e9a0342096c6a30f0a106c3b482471fae04b41569127124a100a7b6c49103120444a7b87691ed90e763508b5309c10c9613f956681a31b9c88992bb22ba0e7443f8e9b01a2169ca07832503593db61068f9c9ed756547ce4d6d9ada17646c24d07ab2a3a82640c5e51a0e10e46404a5193b229426d2d85f1b61348e2d18d231b493d8e0ca8d209c6b5fe48898e349ebf4bf46328fd69eb740bc0fc90149eaf327481e4f4785220a6c84a4f3b86c25dc279cc769220e27be1bb89ee85e712241798c6493df27bc8e54f29afb6473a793c2ab0741390e30d82631c853c8e042807d0a1136ee3da8d271a924dd49ad89108ce336ec16394ce8cdf19c433780889e334aac38d87172bf13c5e2f990369dff46d48b44e558cb63bfa66cc53d09164cd2164cd492b1e0b22628c4e50df25634a6f4b778f0a3c9c3d6448f891e3192548c16b02e23f3a4fac86b004e56ea4f1c35b2c2d07ee81b8fa503f641a232dcb7707ce0fd45dc434993920d2432d8ce128ee1f447db8d251f6258a44f194bd04d627d43e749e39f6251dc3e8962916c604d47db8d25015e196c670863f07da278c7a381b510b61f3a1a4c349139243a47d892451522520469283f921952a461a48a07165a068472a8a910839307e2d98bf08dbf314460f8cd88daf0b2cb8f442b88561b7a1a4c9c91e2e281c31f92451f620fc410b8349032a412a1a4c63f1f6249141f883490dad3c5e3e789c90c7e3ec492283f1031e0db43b08f170e5a349278bc9c90c7e3ec492283f1034e0d248654f11a93e36da768cd3519350d26924979d0c7e3ec492283f112fe3b4469a8349293d3c0604a8f789de343fc9144eef877a577a773c7371a1d3b9608b913095f72bec6c58bf30bce35ca755d2372781307e62883f707f2307a0f5c1eb1d56419a74dce9b1eb63a6c1f883f719611b5eaaa8ea70dad3b761f8834892ff25fc6de4ed189ca2cb236bcf47037e40ba315c6d70c553b260e590649d731ddc6c54cd996120fd45714c5198a22d541f98cd89d431e14ae94e958ec23a061b68aa29ce751dc3e880c8885b10b4a6f4e55a97a0dfc0174e4fa9862eccb1c450b89d6142a6f1c7450a75238e20391f885930d8436888e3062e29d416482688dbf186c36f4ae996462c441f38ae8839b378c0e481cd1ee507167929071038a401a71fd7a1163d32ce39b95da984f5e8461383f3196538ce35c86bd15d138c65b9895315d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43e4015843125c652a2474ccf51cce301a460c64b29a521be48088a7120e143c2d9969e8ccb199490887c98bb235fa3d7c6dd12911c9e45e875d0d6e1954ba08a428dbf17646bd46658bb61994343c5d91a1519962ed8a35046a1b7c3b786650d0d1b7e33b868787e2143c2d981950bb201d4661971319051996b23970b004e00ac12996ab0806031c33288088cef591c1d4970b2cbe378401382530102100ca65913f101119d620e893d084100de9fe80368ccb532c9788de08c7f1dbcb9243cf879e5a9a312c65107f20eae1a18e4a85cf1b541d540d1934a0c8cb60403b880e249201bcfb1007600dc128803b05ce18946c5803719b617646b9863f3056034231fc97f1b7a314c36393091202229c2ec8d73031e0b6434980d181a213946db40d19b7a314c363897f2612242442783f91d924aa49a380d11b51189601d803704a218922a4c6d1059644741b083fb0a920c5a1ffc3ff21f900ee01d8037115e00ec4e986248757113c1d5462585ce34942e18b2d1f6e179605796291ee515262e195112b460d221d5c76f2ccd025eb4383aa8077176c01b803b2d1a331461f83f307fa4b3ca5e9477012e360413594fd1ea1150e1f997508a4b19549b6403b85ce1b7c01b803b0bb636146c48cc5187e1ae487f85df1212357442788cd0a4a32142a2867526aa168a292d63d2ef60bb46c080d11a650f46864854f20450b9ea408037806e18fa068c24f220100de01b803b0a92168c5b183d10a92168c06880370eda1fc42e08a192e8e2d8c2a18d350a4a176c6c18d3305ce30fa292c35b21ca0a1c4b2833488db0db43ae88aa81a315242d18b63006e00ec06883d19b163d8c2878cdb07d20db43ae88ab2f1e351ca3b85c10802314c15e83d310de21745218da9089e4404b1a853c81a315242d1803701a20f44c1992c32e8e30c415e846d19aa32ec66986e32e7e1814b31446d86da2304b9f819507a61ebc43843d1806e1db401d83d10f1e43941d48e49059e1224905846c81a3152401b876d0b82179429297470b4600dc3da8c3101a2492407387071312393c33286251831199636987c91a4660ba312c6251a4619ecba990932daa09547ba80af1a8114963c783d11c9214921e8c68707a1179688a803681a3034469a8195139d1666287978e87a315242d18b631e220f443e74549848e00da173c60505cd0f468c8891310da365a1b9c785077a1eb43d88c9d0e7e19dc5588726806f18fc01b83731b120f446de8a870bca142c6b843d19b7a3a6c64c84070ef65bfc489886d032a0f421b9c37319b627b41b985491b620db42d18d8b07e216644bf93888b331d64483850f26cd15261b98d8b006e00ec77785a30eb23d8c287856d249213947db450b81ce2624891850a86e716641b986c70bb630fcbce924686e7166401b835b07e2282c2d18b630cca152492480e72f3a0dcc474898905023f622a4c5a30eb21efc48388bd1212480c5b18a8b06da3314669854919a12a2e1ad85a30eb21efc4849261120e2d8c54586032476143c6c18cc52e3a4924bce8c3e9517242490189071b4636049b385e50aa635acb8d826f06e519963ac803b0f1e5b5c1d490e5050e39243329797059e4b8c2368431151a241c45e8a8a951b4a7c3df86c715512a2e1d4864b30321e642a083ad29963782505c599006e00ec1de9283193a2ac43d845998b32282a2a4c64f0a92608a505ce2f07e2306424b8d3493db00ec9aa4599806e00ec77785a316c61664343c4071a6916662d1875907e21a1c1b68c18888f19447254037806e168c2238d211b7a36dc3ac86b907e21efc48488cd0b3236c432897bc8b3316642239249151a0b3a2ccc4471b7a00dc2d187591a420fc46db8c9b05821662223c4471183176c6c24447888e00dc2d18b631182343468f827b1d36188e3ac983b1212241c90188bd0c4523064609228939f101cbaa83d09183111c01b85a30eb21ae41f887bf12121ebe46685db0ceb360c32896968c47194446285498a9a1e5a223c4471e2114961679248888f18fc91480370b460fc435c84390dc6111c6428cc50752192c6e844478d7217943c784390a92149422386ff2d8a0b3c76844478d721b8c3c787593076241c45e8909119a2d8c64096473032516cb8591ff088e36ba2a4cc6913da0b3c66045258f1e1d64c1d8907117a1ae421c8b630a4a1bfcb6282cf192252342a48a968a4b1ae42f28759307624249308c811ad65c2c32a936d187510f63b0933a806f0ef474d843d006e3c4464e803b0a4a36246f58dbd0bca35c4bce80e70806448c4c498450ce6273a292c6b90a4a362c6908cdb1b621d84302877d11811496311864b193a149433986750f5e1d8466285e519825e7407384032246273e4f280890466107a3d7c6b90cd1149632586b90a4a19a6c1d865f92122334b4b4623807637aa21ec0370076034421e86231a42326c66d82c10ec216667b185988c4703446d28deb0c96188c6e88cb08c4738bc35c8439190a324c6348c130c0a1d8499d89090aa6600a292c7610ebe334201bc3bd193a149401b8de1075243940a986690cd6273c1198a0a806f00dc6c28d891b16343476e8c84806f00ec1de86230f021da43d7864b1d363c4476880370dce3e3c545865f0c7d2a2e6c88dbd1b5225fc6e9465f8872491201bcf111da218fc0ca82c10dce) (ReplayFast.packedGroup 6 0x36546c685a50dea1b2cb98818f257e085a116c22d0bb2330a116c5d9187a13dc2d993451212225c4748d3083b708d42d981db199e35a46478d9b07ee1d8424e86b90f8a2424480884f114e52044e582ef226e1cbc74381b10b49076e2d9850f0bb208d46618c831af61ae49848909120e498442788cd146a35f43bb87271aea076c2dd92d3045a192c52a8c3c83b734c40ed977b1879213603a80370bb6177c426493d8d8e44da426c235197e21346b18521187224f427b8d2e927b16cc9a28909112e23a6057890e909b32fc1fb8c7f0d7226a4484884f119a520461c88e9127a58f41768a551abe1b0612796c88a430fecb96422d87f6447420e91450389076e1fd911d083e10740d0914506be030c3604139877a148451d4137878e077c8e891fb018e063c7a78f6903b6103409c813710ee21344188f37045a083c790450787ca43f217fc7690b1a16ec880844f14910936126828105fe141c19a49cb8bbe176462549c78c9629524a4ccf707e6318a49ec5b313e6242446686b91ad23594371870b0c9619549698d5e924b33341f98c4891eb359c1fc8c388f931c0419d46698bbe19a43e448e98b661f0c484884f11d2323c69f9779189523a62ef893d1a5e5de461c48398eb233d43b08ddc80eb01d441c8036915b229c89488fe91571af42cc85b1093602bc456487d8936283c1f68594859f190c16748398b7a4b0c8ba86db2c5208d43008f4b296a3e02177c6bd06860ae417747e38caa23d23efc195093616c42ca91348e47176c4a445958e461ca2161c6550ffd01d62ca949900ea0b0c69685db1a290b0e2ca949905851df68328f6503624132360d78b0d820b8a3a2cf732196073c80347319ed243440e88ffe858700dc2ca807505851c666ee8dd50ca2376a358cdbf1b8519ae1f483ed18450c963c0866b06491a963a28540859f039cb3c82170d620862161c2c3046a5e6cb9496792fe6094c09489d9059e3422161c4e3146a0b0c65685db19190b0e16186a508db06546d08d5b19ee1ddc287859930ce11b2352c7731566191e2ed8ccc858736742ed8ddc80eb1654a4c859500ea13b401b407580ea165401b8a35058634a469580371a2e143c11a87590d7216cc3de8901114e138c6819691031e085c10a95810723532c7a242c385860e42321c78f0c8d0e462ed8d1085871b8c161827b1156176c6398d130eb219442d9887d14164f22161c6b90bb632bc1fb8e6712122334492969684b31b8432896b90c6209bc22986a480eb165403a897f0e3101d601b85950f1e191c4bf823504b20b0c32583f100ea367c6cd8c8f199e1d6435c82c585820654740407587e20b146538cf10b66143c0ca836d00ea5c42162c3f10fbe0fc437388e90eb21ddc725983b0682241cb2b842085871e3c37f96c50ef9096601b82350f1e191c2ed87310f1e191c1f886b90872322c4e389cb1826319c3b98909120e24041b68195119a217489483d30d220af416282c3087a305428885130fc620e4b4b878f0dfe5b1432586550cb2190c12c846708c20e4454289df2e9924963c786ff2d8a192c3bed5670c8609fc2338a85185d1c6601b83f1115624943be8d9f1b36365464787590dc2194416085b31c961c64505c32313491df63be8c070eb2143c0ca856d10df138c6ab477d87e221bc6528cab0dc21df432887590b6660ecbda89090a9a600a4f6c4e31aa921be37386b907e223a43ac877730762424466886f06da33ac4e9c6510e1523a61f888e919ea24041b6819522525c42492c5db124a32244e98c06924b0fc435c84391916321c60986510cbd22ae11a96792f365ca4358c25302521ac23efccab18da1d643bb836d10de399a398cc89180e3324344c7731565199613f8c2e8c8f392416745958cca51bc33280370b2a5e641ad96130c8e0eec03986878fbe100a2cad231006e19942ca86890e621a1c68b47318bb62492344c3f113da16cc0ca8689191e35a46cf849d0eb21ca48d784f71a7d1ca639787290e6222ac2d246898bb2143c0ca85b307e235f43bb875914161f1434482d908da330a505c50f032a2404453969109ee34c24f6c5df0bb6359463f89d38eb225a616084070e31189e880931704c21eba2cac0370cca08d41b983bd24da165c2ca86268e4b0c542014647846a191c1dd8a088dbf1dccb7f46778112276c48f4665a7fa00dc33286df0cee366c6d08d171ad2365473e83f1139e367c2d981950ed2163435c849d0c0a27cc484890124c2225c46697a7114e312c2d2850d0e4a25a469f85bb0a7610d422794491b1925a64b4870b086a192c32694d31b19273e35c89ce8cef484436f8665006e19dc49287c912920fc42ef86698d7235943ac86510cd119de492894907e21ae421c867712791f262ef8d608dbf176c3e485db0cca00dc36f868707e228d42ec86b91cfa35dc6be89cf8eb21944a4b87be92ff28d401b4677846a44bc93683530805199601b86650cee366c6d08d171ad21ae437283f10b66065424e8a351b3e4e244848901119a229c2d2872f301a234cb868c8e8cef484433b89498bbe358a33bc677124b177c6824677924a177c35c83f1087224f41d4864b050e1b8c6b287730eb2392c3df8341120e08d4b858fb5117a19dcc0c8df8924b1ae41f88439124a24f62ef8c7e8ccb199401b49258b1a1da43c0964721ca)) (q (ReplayFast.packedGroup 6 0x5f2c47c422d88c208b416282cb8eda2862162c22d02a6139409b85ed069e0b2c65b979d075636846678d3f1a2e323c39786c505890b2e37c87b9059645342a483fb2e3e0cf4993422d88c208b44548320845b04dc2e48153026e08b41ff84012f3a11b42e28d9f199e366c69f8d17191e1d741f4836d032a126c35d82c10dce1ca4a83446d8b4e1f421ffc22d02a604dc2f68cb72f3a16b42e18f0907fe17146cd8d3f1a2e323c35c86e70a010ffe696846d1bb908b616583ff026e17b42d685c307f608b48654647a91e4b4a30cd45513f5150e290866b196914861f983e907ee30aa0a9c15308c3172409b415382a6091c23084e5026e16b41d58da1199e312c69f86f50d8e126c0578c6f1211141e2f687ce88c3054c12383c5026e16b423085070b8a36846678c4b1b364d144848901109e23348948521191e43bc68b836d2641141e12383c5026e16b420183ab1b42333c6258d9b268a242442788cd0a42141c6474521ac7a0bb452a86c11b19141e8c587ed00a21a8c9aa4461826e054c12383ab089716b46d08ccf1896366c69f86b90dea02bcbee8908878b25244a983f718490b263b386730895054e1239481069e5e7419086f90da213941b08f3b09e213ac44f91df0cf24c9c164878502a50b261b083c505920f0c57c84132ebd0c86a408cb72f3a0eac68b8da1199e323c6cd82c10d720db419043ab8b8a04da03cc079213d054e64e882114c2054c33a4357810632741d08f89054202b473c431f835e3dfa177c6b70c310a0e1298c9d0356056481e422d8596141a064d68b1e89031e06397e7019104de01b813723ce01d209bc0ab293204da0cfc4e52c51034630286ed2fad02ae09b8075006e039c01b813700ea03441ab84ed063e00dc09b807501a252041ab822d015613b41168377046a59e43c78d0f033e0bbc141831f8bb63662141d481063e33346798c6b1846338c3bd875b05050c7ea408f8f0dc608d4b3c83770f1e343c0cf864b063e1dcc1d588fb24c2233438685db193e1494624431f9952317c2a18dc685df08d4b3c831e8157191c651929b09a6176c5378a6b1b3a32344928c491b261d7435e82b9068618143288dab28ea238446f83af0762232445e884b11a223143cb82ef093e11e422b80ab2b710eae3ae846086af039c2768ddb2902318c35e8949045a33dc65686e706860d5c38c84e30e1e356c46f884b2ef50d5ea408c6306ee08d4b3c878f1a1e067c32597511b960c7e3308c2e85070ddc11a96790f1e118468788fb033e23344e3422d846a59e451d926d10aa0a8c4fe40d1806e01d409b84ed03be08b4a408a350506301c62d87590ee61e6448388bd08c2039c2ed80d119910a0e01b8075026e28d4a4084ed045a077c141872f0a4260ec48488cd063e039c0688ccb183a319c663865114a90c7ea4085210e5e60ec48388bd12122334321872b0cd10a0e01b813709da176c11640e7846a59e4073422d92fe01d401b8137046a59e41bb94810506190c3c78d0f033e192c1168c8f1b36367c2908c4b0dce0eaa116c075290200dc09b822d180e316c3ac87770cca1e62141c075006e08d4b3c831f01cf039c8c58357224630ba116c13700ea00dc141822c8c4b3474c1e40d18b662a4c1fb933f0bb624048739481112a1f640688c89190e213464540d18b664cfc48480d11b1e311430286c705725f5c2718d3881a316cc99f8909119a1ae431280d1267e24244278c432ef6138c69b46258b664cfc484884f188e5dec2718d3a863f00dc03a9481063e31b467a8ceb19e230943768624863f0fdc18f8cab194e3294370884d8ca2374218fc5b3267e2424427884d11d2138c376860518660c7c6ab8c5d05725f5a18fc6ed0c0a233490196b92d820c7c1a197d7186d23a637685b3267e24244668c0718c21ae4465c3430e2121361fb8dcf18b25de44f647998b664e22397c7590ec2332a395c283046a59e41bb878f08c2343c3b9819f191e271c62546698a42367c6458c470dc616cc0ed4283846a59e42bd80e70fda59a414181a11336119c72b422d806e1ae409b8075290208b43ac87770b661ef4332c907117a118611a967906ee1e3c687819f0c961e641d686650745067e3c791d12da6559c142846104fe067c0ac8c96850b1e3cb69956708ce0a12116c22d0bb632aa116c5b30bb61b9c67a8c6107ee076e1a181ac82731b944e94137a7fa04dc9179211026f01d40ed8037026e16cc11686690bb2333c62593451212225c09c8d9f0e56366c27b88e91a7d1cae2d98ccf18964d1448088a7120e22f4484889724c21d8411a919d0a4a34fc6c6872f0a1a1cac2dd93168e5f12742d2818f042e0854aaa94cb1bed1bd69a2983d186d19a6116823505a216cc6618d69187a143c9a28901114e04e433486fb09ee0d6cbcc8d31066e5a441cc818f042919a66be85b3198630f49a28907117a242446687611af61ddc61e86c706ee59646bb8e7d13a504de2ef81368a430fdc1fc8c1c826f00dc0ed852100ea176c47a81391aca1dcc2d98cbf0a4230e49a2890b105e241c45e8761006e08d403a831d06ee59643348d6309ee34bc057813682730ddc09c80511195148603a8037045b08d49a441db80ea00dc426834f0b661ee411a81db0a4208b46678d69191e312c24e86c7268a0ae448489012d8e5b64c0b88a70e5e) (q (ReplayFast.packedGroup 6 0x37fc5e2467387e60fa4614466f810a294a334c7370d4916b60d38f448aaf27540764521a672108a16bc26b05ad140e084976089133a44188867101d23a5c48841619766463c136412b82c200a4095947e842316b460f41a183520e0c42284890035027e1088233013d054e70081a1005d027e04f818702a6057c3c883b909071454aa98a2b0ad111863b993b10f3510beac08f588423054c0af82190422027c0c583b9145d08460a9842f0422026c1ed442f885e3d14a658214885f054c334809507b7057c3c891e107b50846108815287b75fcc31e4211a3c2056c108403fa26600fa1abc035007240021a6c34d2f0a40da1a6c1b303923d0a179c791207907563a2835703aa074c79841c185e60d340e081d31fb50d5e7b281d11ff50bce8268ffb0376432a172d4cb0f224762171d60f04e90b5eba9929707b50a0e78281b9206d09d61718f411e9e073c7f1412d8a2a121424585650e6e328204fc09f02a604b4118823302be1e441d086730afe396a116c1b31fb503b6227876f0a8102b61c4901c813f03b404f92c3084208d416b823311dd027e0a9926b015a108404f8209046a03b40a9841b04ea1b0400082830416106c11a81df03420fecad0822d0b5a16cc6da428382a6106c21080ad04ea03b4119823105e6100a056c6870836100c210809f041208cc11a81530b861e4414183a10ce602b415082e4813f054c8f0842101da054c20d8275046608c4201809f05e7057c3c891850ce60e843c8955310fe28ac1798356813f52bc21082330462054c04f87910ce61a7472c409f82a6057c0a98421046a106c20194af04ea08cc10d85c30dba1e448c28e11074214741bc9553013e038c35b434da00e415c0dc90ca84eb054c3878420845b0d34857829b2179071e7f7905d038e42ba0c6ce3d1cda06bc74540ed82a6057c0a9818d045a0d941b380ed046210543e685431456402a076c0ed0a42054a116c18d02a64a442108231046603b420d83fd04165fa428a92c304ea19bc28182a71bbd0636076815305ae52d42308053090e08b40c689da845b03b421082d708c2054c2ad855708364a44029848714c208b4ad1828b04161c240ef85c3165a0d368578fc91ee60d34868422d80a6121c53086cf09ca247c237842f045a009c30786f50f720f5c1fd8f772b423d4a230d0eb02a510ae15a90a7212a0ca47d942d78d46054a13ac56700a6150c28a93310a8215a421484830f1a276c16b827508c210aa337c18d0afe2be2230c66f18a10eae2c0927a85af145439586c0845b13947fe40ed82a608b41b2835b06c20d9c230804d2aaa19a420a8231041a298416b80ed294a0eaa076c1450afe008c2b3845f01d919a68e48152891f06c482f4461845a0d9c1ad836502a6123c118846102be396cbc1871887570c841d5448f8422054a116c153045a1ca43348153084208b420d8235046608c43e3851508c21c3c2818c65091e3282281c6cd0e3e1be4b718503091629b2394cff30fe119a6961822c88c3377c0a9422d884208c411a81530e52106c39788410fa2560433487fd0da24474124822d230a118439f97c923691f4620d86690d9e1394026823304624474116950d104209248c2873f0fa108b6116921e90831084397820d0741208636783151cea123cc1a422d892608b23fed5c902891cbe89081528e53054c8f08421046a054c11985c30d9e13940af87910d4638441d0821b2aa61244116809e84eb14542b4878d0a861394394854109ea1cba03cc27500f23fba3f6d05503623dba063d2c3018d152628a85488a434784290435786ae390a124c2492db504b60a991e10f22057c10a825302591f4677f82a12f0629823a3c5ad0ff9116e21384772a96116a360c5432661072e0e581c71e2506362c1818c88ab1e5422a43dfa99606a216bc3dd0e8e0f7c16b91dd295e086c36080ec8f331e54acc4753a8c2170a397d4cb0a5a52ec97c85668e571ca42a185408e5314a489247198f222082387d5c9297508460af82108deb1ee4b7443d987b2100a361c2fd061e1aca360d4bd06fe1ade01789e9300918f62b3805313d511868c287530f22057c230856e8a871cdc39e85688a03041c280452184a6057c3c8812c82b759e40af879102b50bce179863d1081056ec18815a8643150c29083208cd7418433590488d471e44339450189ba1402343d1e102a5056ebf989eb02b606aa2c4c60d0b1119d66268c248ce7057c9d991848cd706c47b04669a3c2100a332ce091fca0e147f84661855a09922a4d4cb0a5a15a2283cf7b035e3e52280c4850a1111b6a99916b1089118630d887e87570eac82643ffa8d20ab436a8f2c87573ba47fd42f184aa1b0c17842c5857a5ab20a9d3fd026e054c925425f8ca25dac8cb9032845b0d6c210841b04621a1a0a9d499045a054c1d583ff04be141c09b425f84be0b149618137115e17241f98d3f1a2e0db415e8a5c889717246cf42c588c2312a12fc1370bda1f3c23081371896367c1288d9b058a345c1b682bd032a0f4c4389261112e233455b852504be34fa1ffc13702a608b41d585c9026e368466785b7267e24241ff84e5112e04dc6d08c4b0d8e34fc05797d087ff04dc6d085b7199e4cfc48488cd24c2367c6258d9b0896149412fcd8d18964b4c17391010c96097c52a8e4f191d0c861f88bf4858b) (ReplayFast.packedGroup 6 0x1a843a187e1069e001421a860b1cf629ea117c22f000a10d40098eb100aa27c42cd8e6a845f1aa424880050afa08bc25a8e03148e56041ce422f876e08bcba942d79d120edc306860b0cf601142768351307e0a2c350988300b21d0c3f0834f0afa0a6490885b916290a6603280051df637a476b422f876e18343058b591a9661dc6a841e9822e07a4a93405980263c2a022c44900270edc3a1874f002601cc02c80450bf6293ca034059802601640a04045802662441db853700a60144027860d0089070e028860b0c224b440214141876e14dc0298051009e1d0c3a7860b0c1a293c76998a114d2296c52f8a630c9e54848bb4059876e004c29b805300a2013c3a1874f0c1a293c2fc8045b1423af2009c1c300260edc0a0822f008a105c4768b6115560d3a022c2d7045e050400983b70d321cec8788059008a0a6216bc1c3082a070c208822f0282004c1db829996c21adc2d141c383864dd4c44822f0c161eaa0a0c52d028108be0a08743076e1834305867b0fb6004c2a48fb10282004c3a1854910fd070e0a08013045e06040e192c1013e0a62117c1c30282004c1db86a10d321c7c744852d1e1e3c0c2f98748838705041db860d0c1619ec00987430d421f8429688f12bda49220a0c22f0d321cec8788141082a070a117c22f00b2070c0a08ced082a0c62117c67502830504a85822e84d71f3433d422f82821aac34c8059062e08bc13586a10d321c7c1f9422f8282182c1db860d0cf61f1c20d4141876e1a8430586990c2205049ba822f062a1c7c46282d6862b004c0a0822f26ea0edc305860d0c2219ec8e187c7062908be9ba98888283070c0098059045e0edc00280390e861a843a787510d321cec3f082990e3e23141a78cff1c763c3c7018ed708fe05043a480fd036e05bc2eb85d30b9e39ac5578eb300921fd48f8880b1046564c4728e1d0a36394a117c1c300b2004c1db983f055a4ce44bb822e83870eec35281c30cea33b418c41c3877619d44d981c28d6f3a242f98f028d4b62249ba80588ceb0edc3524561876e53ca217c3b730a10eee00986a10e9e1a6439d83bb085e1c7c1f9826b1c4e3a4a217c3b70c16183433d93ab18350eee1dd8013109a5b2c14c43bb876e0eea02cc01300b10c563558699062a1a843a187e1252e506433a43f39e1e0edc00284350c16183473d88d119b90f060898491140109ae305861104d50a661db86a10d321c7ca82422f8d561a643924045a3da0c62009c42f0bfa10741e083f3022608bc2fc85fd000a00e48f69769090a3a7402294cb002662847448f031e1e0a642b0442f8b7a0fcc11785f9076e10445b083e506821a843a187e10b4e10bc27695ed1f7110be1a783b70c16183460386e31e1e06b435843f3876e17f41e083f30bf217f41db860b0c1a19ec21786b7118a108a35bc5bd0bf217f421786b70fda0edc306860b0cf61eae30887aa8fdb1aac305869927a20c5235bc6ab0ea21a6435b442faa2a024c011960f021a13341db860d0c1619ec3a192f116c2301ca658549085e07845a989ad137a2f8a1e0c5f90781070e1db81c32a091eae13587ec8d6f47b48a2831510810ede1db9223076e01bc00f88a90d6e104c8f68933028a23421dbc8a911d206243d583b70e861cec01e841a91d33aa43d5c8a902221eac24883c28f5722a40c3811111fa4ab21dbc8a90e7623d40c48491022223a41db8e9f00a90ede47488f5092222a40c4811101121d0c39d84150f560ab429683b691eb623445448e9882622a2021c005086a182c3068e7b00850c6618c80050c163b847878e0305aa3a72468cee11c760e3474e48c5a3da1fb2454c7430e760ef4936822f0f550ede35b87930e861d3c3a8873b19fe38ec76b9297076d1fb63558699062a001421a860b0fd92136350874f0e76389c2669889060a5dc2022c04527d2339a022c04b008a3852420d1cb08051ade42688410d6e21a60c4809f25811ade42086b7296a21a243fc09f140d21a635b88410a5a3bd235bc0550d6e379c306860f108221342c097f90e861a8435487510c224b7c9248a0709c25efc10780968d6f18343078841109a1604bfc86112a2a622400e802326ea1ada426c58d1081212e2ef8bca90831d0c39d922c9043043426693268c5f18bc53147ed9cf6506455447c78d421a649d5871e8a6f01cc0388a8083873a2471d81af038639acbf78e0287e71a8434c871f07774eac21042e19ed2422417090a686c74e5c7fa425f8eb2097a147c7ed20dd07ee7a3828e83df0fcc5d341e583f607bc0f28f9a83933d14a658eeb223a1ee48fd91a10d3e072421083630fa10726c088f811e8a027c1dd853725d614d43c796670f8e19ec0e44369821e0da2407cd490622349c8c38268812f025c1d247fd87ee0fe45ba47d18742530414441cd839a346a3e3cc0717ee5b945d18bf717022bd460441cb901e072c78a479b804a007401182cd143d1df62428744839326b40e446c1a5861b02141c9ad21c108b67418283045a3f8a283c5071f3d186665b840b0c311ca665b87290c311d1626694cc8e5f0fdc1f88b9c8e5700941324729880e2bfc1fb8aba8e1f1b0c20143a7ab520e9a37ac813027d1b063b6930726191ade43485c28cd706545db41c99eea41cc0d89058836719ac70581c903663cf2352d25907810d361a6877c8d0f)))) (q (q (ReplayFast.packedGroup 6 0x25023f0c0051e311f6e002958a8f8f0014b4747c3800a3b1217dc00505f50be600282f88f57001474247a9800a569a3bdc00513690bd600282f481d700140754755800a4f9a060c00501811d4600293268e9f0014afc4725800a2872387c00528991b0e0028a1e8d6700148a64667800a476a051c005014518be00295f68c4b0014b244611800a57fa305c0052a9d0cb6002832c8adb0014a584505800a5022270c0051221135e0029160897f00143594441800a1d52211c065182207946968d5b0b4e13a427684ef1bb628d46ee86110a2a5e446ea86e10d4a318c3c88bf923b215940ab845309ba30bc4ef82e91312108c4638cad07ca21b425f41e580ca027c0f2844108df178c35b444189d213bc39d809f079f178c1ae41e580ca30440f283918bc235fa0f2c06509d213bc39d86a1182101962dd806483931ae4b4b418d800a4e92032c5ed085e019451a818d0392178cc0787730bb6212c0f281950c5d079600285150f22159424281a71cda177c5d5872f0a9200ec8268f45171a100c4448099148e1bec36141c983921454032818d034e1e448ec856502ae12140f28a090cce11bc0139515072107965238390839357a40c6c005146a01940d385a709da07240f285150f22159426b84db0a920634116870f1e8907962f181e50c161b8c28285db177e2eb450983f1032a00ec3528bdf171e5c2c5bd41c989da069c0e48515292611043c8856509ba00620e4c449034e15b465b87251202229c89485dd1a2e0f3c0f9903680cb169c0e48a350e9201942f184e10c4a177c5de46258bbe2f545cf8bd307ee60f437181ad121237441a088970c961954210966f083e57ec5e783fb14ca10d4b1344e189fe13f439d40658b4e01945e486c509362ea4c1e8909112e12ec057862480cb1d242d3874f09c21b1424d85e119864c2448488970976029c057806518791d3e2d387251212225c2f08d311afa35ec362849b0976284c05380af1aee30f43c683fb0a9209d23a4d5e90bc6177c3a1c5db1795072627484ef03921cee1bb8bf90f2210841d183a502ae396a220cbc9181e302c1ceca131809072600284ef09da13a42d38a3529022fe4c448c33083a10841f283410f86242444b873b0392063c1ce84410c151cee61985dd0bc6312c69f80af2d791c9e21a97d48e4b20e4bb58d57307a33c238fc2c125ad1b5e575934516251ade2ef8bd68cf7057431e415b82b64722125c6e30495182e2ed8be0859f0c5435580690dc62c5433d860b0776183c3ac92d51202439c3ec8407059d1ac62f1851b8a362b4a356cb4b16e62cbc3568b708d57176c5a246a98bc62b4229bc53716e10fce1f983b68a372b5c28d8ad48d4b065443e41ef8d4a07bc5c246a5813e1ff2350c5e30c21141e40495810a0d1a66374864f29350b3e2ed82ce8cf7178c2ed8aca8ceb2ec456e83eb15b5198e58c83eb160d054ea5e81528c5f177c5d54625a9022e1a2b6cbe71822303c5e4850f0eb211242b646118bba36821cecbe71822143c1ce42ed8eb25dac484849b1202229c466884f24c2241c30885db14262c1c5a1854529022bc4570963d07ea29541768b410c965f92308cb4b1626143c3bb82d90e4e063c5af821513de1dbca68460f965e176c593460d96e2182e2ed8b468bef06541e745618bc62b5a28dc7592ed6241c45e890924062b641db86e30bbe145456494930a362b4229bc5e30bc22cf4a498a1316cd0ba63ba82e88a3719443c8949a8a0b303c2ed8be286bb0d7460844e18bc234c2224c1930cc50b3e1678af2885f1d4c0554183800a060c97543f38bc617745a543bb8bb62d221dbcacb0bb62b621cecbc90c4a2ea21aec5db17c90ba637082e8849309241444351941a51ca1a7cf5b03ce07b480643199642101c57e43158ee660520f2c7730ef62f8a00cc1e5062a0064818431583ce07c47cb42ff8dfe1062179c005220d0b5e183968a834306849354299993a0bca133c3eb1d2908be36e82fe838748647af412d892204b20a0c3550bed01961fd86d680b3293c674405591322ada022c73d0f51010e36a8a26802b3ed44c240138d8e337a002c013008a00140c4801525821d441db805529ed004e00998870086016400a83b70c1618347878b5b0e9216dc358405593464612021c015008a00140c483b70ea2182c306842f092a3934c4d956b2309005600285ff008900160028043028100167448013000a10d40e18eb1021a0114248805900860edc1178055030a622c4f88089051617c42a38065000a10d40098eb1095a0edc3a1874f0c1a183c3a4856109ca06d4af58e630ade55344b68015024213540b9809325e2384a117c013000a10d40e18eb100b201544f8822f0b3639a2117c3b70086070c022988b0c161834307867b09ca57ac3a1874f299615ba02ac01300a9070e009804300b2621c596404380260edc0028435045e01440298537038612b47588e8906ba0a648f68042838708bc18a82d7000a099c25a8e03045e0edc29b86990d4201b402986a9009a1384039850503861c7a18ac6a100a61aa402684e10e9e1d0c52783b70a6e013c7288e1b24a63be216bc74f0e86293c1db853700a6014402780130c1a3c1c7578ef7314618ba133c3b70c16183451e8a370c9e28ca117c013310e0b5c02c86a1008a124434c822f09da1c7c2be858f04ce) (q (ReplayFast.packedGroup 6 0x42bc2b8825b2c3a410c21d80d5203e08240948819272a3d7240cc4b501aa407c1049595215e074479593fd1032138caee8f492ab1206609a88178a2a336221dc4b50ae2180212dc571096a180484f88191eba17b440d88a5087642c440b883b01aa407c0bd810911a2124c5028c6505160ab484a907d00920e2412d9525275e184c85482db099258ba468c0d5203e17b440d88a500c215dc2a39595110f410c112c4b5044920662f6881b114a10ec40988331032219c06a901f110e018407d80f50aee41747d98547041a27d42a690aa910f42c425a90af03a2035480f85ed11a2221c82e48d1918a089a443c493140a0ab418d907c896b12d42fc90ac8a6f234421044b581aa407c02785710bfa01920a3c129272503560a380d520ba239446285f9215a153c032804d0f3608644be40d58bda17fc2fe90ad215e05ac2a780d5215211f447a83e31fde410c47c91310022221c25684b52b463d7206ac5ff215a153c2fe90af0bda3b2c06a842912223fbca9888f52086120447e90b11eba187cab081d1014614dc0ef820310d63eca488c5fd215e5fa4487c59b208523f626495a281ab17fc856854f02d617f485785ed215611e447a8fef11f2035447e8fb3226215dc26a8011308e226a06ac5ed0bfe42b42fe90af215611e447a8fef11f2153c06a904291fb048c105939291f307e4bf4904291eb153c76581172a7a3b9492d9043040607447d987a91eb9239682e88cf8102231e82182258b3642ba0bed04301035cbc0e390af118a08748a28fef02da089485685f5045220cc41a881324724fac80f804f02fa233c2a3893b0a7a4cc43b78577090211e485890ab1bf6020430d42259d96089407d80f71eba3ecc282820f118d089647a85472e5e45147f7816d038e23141128831103a239480f972f073242bc2f881c7118a0e5c8e0857d159923d6b9781c711a2231e463901e91db03dc474ca2f1f6523461cc957f214e42547d9833506521ab2467c8650c0200da463d72f228a3fbc46295131fde38840e3d0af043a071c0da9043228a1082407d0a5071a203c532907c918b07cc85348a99d9605d40b9816702da42b484f901f1fde22661ba839b072e14cc2ac84408e8b14147d9472b9d9604342648750800b5454c44940f0e8a1b44002413f827e42948a083090e5504be0d281a7025e4c8a43fc1570f22160c2b44245848a247243ecf4f0be63dba426c239046e0222420c9f70b1a0ef4027805116ed0a9610082a52abd13ee19084fa907b163c2c589da8fc7019430047bda4324bf44ed44d789ae31521b1c36311c91e6e02792a28eef532c49d9533098a532c797893a858b1bac302849d0d8e0af473f82c528d624042ce89ae850b5b4c02982848ec71ef43b182d10eee43ec69e4763964e33e49fe8d3f0ec617b403a8bbf08121e6c69d87771a7a32e4996920712361904a388d388f7b31ec65c87771a7a1d8c1238d3b0f7a479c67c47bda7fa34fc3b98ab3164d1dde3bb93fd1a7d1e6e51a87628eef1ddc2f18bbe8ccf4a9c95586668eef1eec3b185ed27fa02ac59347639a6617242e38d3f293234ba3a9c36d057a60b239dc7830ed214542204727880a102c59246b587ce5d0a358c6030caa233a356c6ad29222c02356d49d15e6176c9fe8b008d2f3da40de904e8cff1b1c3df46758afa16f4961876d0f961b6c33a91e70bda01d40d396290bfe3e0233ac5bd0eda1f2c34b8c170b7a1db43e586750db61ad496192cd28e216342be857123ce08d433f8b7116da2bac5af8b2505862c4a33fc6230cfe1aac2ed8ae1160e2d0412a87e28cff301c5a38ae716562d745908b0f0dc6180c287849b057a0db43b1946a8ceb15f41f9466b96da178c5694623862a2d2c3bb8b708c1f43fc91985248c1b1ce43a5853e8c131dd431146078bba323a2b0c2cd144113ee33a8ae8810313ec040453782d6045c41e451b8eb25282224d86d08922c9227fc5f900c906660cc8ed4885f41a40f6902687771894955920c870705b4ad942ed8c962f3cbd689ac83b71b9c0ed42e38c8637e2066c64b0ca20332167c247170501962de80648567064c33f424b832619aa115c2e3045907961a9822a8343026cb044065a7fa01920cdd4c711b90666980888082b70e0c93582b3034101962dd806502b62dcc1dd87530ac1056e2dd81e50496056c12581e500ca169c0cc83cf14760b3a0ccc3cf165e126c3628b2512c225745b68a3b16e21d6458a86ad0f7a063c0cc819b12125e6c44b88cd1602243c37382c10e22234c1a189a10c0e1824b68424b80ca169c1f9824b05da13b45bf42ed946a1ac2125cad9049613b41c8424b95b22cbc28a8b6d146a14da0f2c0650b4e07948f083cf085e092c355860d162a0bb4307424b849628fc58a424b8f621074210864b07ca0d0412586aa885f0f3c5978b6d162a28ec5b882ed8eb24b54484872705d9079603285a703ca13fc27e873b079f13b458a41e583ca2c540c6851b0d620e462f08b3c83cb13a4277873b07e501962dd85ed085e0e440f28065079e11ba211c193032a2ee21e7c4e909da13bc1e78515153a5e443c891d90aca055c22984dd185e262457f85e31806236c9db43918bda10bc0328c1108460e42002c0050f352086002882090730014a0d4161800a05823fec0052db90ffe00283fe8feb001497547ed800a) (ReplayFast.packedGroup 6 0x407c08b8555026501ae003807b2086023c7d9809b01aa004485684ad0866041c0748491025205fc054827d00d6068a047c0811eba020c03d9043002242b400388a9118a0234047901f025250c485584d518ed023e0408f5d011a004485688cf0a5a3fbc07d8083118a07a49f58e231022201c2e680d2810301ec821808100f6583c821408380f6410c00882dd215901ee0038ecb010603ec07b807a8107001c46280d50106071c56680830be242ba041c011215a14b47f788c51d1901ee3a28f5c80f30c443d94011843a001c00885470a9e407c1ba80791d8621942104079800e17cc46280d5159900462f98571000e22a446280d517b60044855856708f201ec50b857701f603dc44d8f5d1f66222c04793d32152134c1a540118be60354462800708a62b3406a88c50be6001c5ed857111523b1c0e3807b203e01e40d485a30a4e14d42b490a90ee21e243c6847d17e62fac2bb9131113a004408e811f110610fcc11875b27e501e60e3821d00f101ee0e3821d299601e616a8ec2800f035476581df00f241740588fb3016e407c0238167000e42b403d8f5d006603ec0659043013602042f9854f029e2594280813b0996130426286fb215212fc23e8333142e15dc04188a103f647c20a7c007215a02dc03c905d0be603542b38036819702c47d9807920ba01ec7ae80fb019648ac00390ad016e407c0b381df01aa046c0d88221095a259485581512a9101ee03d8007215a02dc2a7901e80f702c47d9958100f6209c4528007215a01e482e80b7203e059c04784cd215242bc23e85f50aed032e40f807b800e42b403c905d016e407c0b381df0a9e053a003c07920ba02dc80f80b11f66001c0ef8a2f030a062c7f7909f022e544c412881f103a219c4098831063601ecacb907d214a61f47ae40b781623ecc00380b71fde05e451790ad00f241742f980d504e502de0588fb300f2417409a80b701f63d74049888900f24174003817f11d902de05b80b11f66083c821807920ba06bc06540b780f241740588fb3041e39c482140b18652151c03c905d016e410c05880810a5a3fbc04f80f703be0e047f3901e8703057c194c0b1013e02dc8218079065214dc80f4329816e410c03c905d010202c42968fef013e02ce0ef8d52816301e482e809f215a05d42f98aed106a48e4419922b1062201c05b90430102169c07b81df01aa3b1cb078f5d011a02cc05889c32b261b2415c86f311ae11f42bb8547006d0b760e3852d05ab583c26c427382be00da10dcb69029d032e0ef8e40816f01e40c780cb042d01e600380b7215a06244748079044a032c10d40b7844a407c2a7816b000e077c06a80792086046c03b881f104e20ac4528231022209cc05b90a70436104c2f790a5215e0f2c54795171eb909ce84f8225203e01e411881df2086046c0038c970f32124c85840b78ae200dc2bb879b08ea022203cc225203e077c139400780f2001c05b428d9c52533426d8750816f01e41d6972f20b902d6025803908ee56ca047c0d514b2536437c872a8107417426c91451bd901e61dc909e800f0a2c11283ad000e3d7416a81df0106575c20d830907f63c0403c4083810e001c7ae8ecb01aa001446340078106035496080070066089480f81690516020c0438111008e035476381df016a42c41568c6520fa425411e83292086046c0478149104a207c423886724561f944cf828d07660ed418d84250dda0e041c587751fde187c04f85350a721f2c857859f0b3a2cb439a84ad05ba02da194c1df075a0894bf48078816b077c112901f016a410c139d7e91fde027c6a940b583be029c112901f0236063c3cc8257215a207c29888131fde02d49f54007a15209cc85882d5013e077c23f8225203e0a2c00383291aa60454a5d8fee8653407c3cc8d53215a14b47f74007844a407c0b490af000e03d47d9820b121d0b5604182ab81aa4b02139c08301aa4b04112901f04e6046c08b90432fd23fba139c1df044a407c04180870222319484a82ad20fa08f40198169008e0524412881f108e219c4cf831b063a3fbcbf481452086008c04790a70fca0ca42138fb3027642aa112c0d51d96013c0bd81211fde04444d892c12086077c106811900ae3ecc8538091044a02241458273096a19c485780051eba03d429490a90556427c0b78e6f027a11fc21d8810855705ec090811101aa26c4960820d00ae3ecc0278fef208604641128089051612d433890af0a5242a476580051eba104c6e082ab14ea4294858907d2c4e0b52338c11101aa26c448744b59fde410c08c8225214e231c8568273208602447f7811903be035476580051eba03d40b8813d2a362044240843b900e42c4aaf8c65212909ce8218fef01aa3b2c0dd80b5000a42ba112cfef08ea12442458485215a42a48558171084e13542a68457111a074e409809f027905f61888d491a4e19c2090c12129750356443817d01aa407ca658fef02e242b42be80d5203e12d4aca808120b905f625a81d320ba08940be425b81ee3aac57641d383a617fc85641d381aa407c0e994cb1fdd074e2b884b50c02096c25a90af0ae2035480f804f0bda372485884810876151ca9e85772086228c44e82090826211c4098399214e429484a81d3052604f4007827328720c747c28fb2887712d485780d5203e5654487425b896a))) (q (ReplayFast.packedGroup 6 0x840d18a2513ba51bc4ff8ab5157a1dcc55980168557027c00b41a38042005c00f801d013e068ca3782ab12e6178c51442ab802e027c155896b13c2175c2f589d109da2712155c017013e0aac50185e312dd0aae00b809f05562ae42f189928557005c04f806f00da01c403982ab0d122662155c017013e01bc036804d009e51c411d81e084e72a7c32040d1857203420d5c377247d0086028804d2e55005e00f801d04e6005c0d5804d009e0784baf8922802f01b4039806f00e209cc00b895b27fa091c64e94e5075a255c4b189370f6a0144026841708260cd489986ad128a0084203961112e2249c4a89833007e582c4104273802e256c139892305560942139c04d009e077c15a827303c10ad600b895b00de01b48f3823a802f0ad449180170bc6258a15ac01712c60aaeb3c82350b9224fa153c011066a0ad435642a58afa1e6a139c1df0fb909b60ef87dd04b3013402781e0802f005ca378950802f09644ab86fd12961b843dd8051009a005c4958f670e0a0cd419f892706820b446f28446802f01c437e870900e60964341895712961944028804d002d096637e804f00e21852121c6c708721ab2120d40b266214f42b2876f0c3508963b994830c81088683481e7209d08469b891b7054e1e3437f96c5011e161c61741fb99fa08520f4c5150a5215a20e3c04d00a65c24bd541b18dc2194412c88c9035f238438541a987f2076a0a8c15127fa33d20a8cb0f013e178c5d2414f8ace150c28a9795262104fe383918882770a6c14f870c8267040c1f040d581aa047e01b811da7fa131a06ac24727fa2d5c3878b090eda2c6c9bb8ae30b4624fc2638fdd11b21ad435640b78f6a1b343614083869e40bca6581f10a0d010690087be806301045d78acd016e2fc41f880310d72020c5c8843917e603548f48bea81ab00c40418b910dce2b3405b8bf100822ebc1f886b908722fcc9a680cb939e168a041c0b717e201045d780310d72020c5be82bd17422f741334083810602dc5f88ba10ec22b340208baf07e200c435c8bdd04221f1448489012406229c8948da70d260b642d28bdb0a1a1e4400092d92e1615942b48bf317d6114c3bb977d0b45020e56680b717e201045d783f1010627345ee8e5e81070d4c20f817d0a06106a020d481016e2fc40188acd16fa0fe40418bf3269a47a42d18beb04221b8422389a506820d0c13780411721020e06585a30bb6020c5ed40cb806202dc5f88acd16fa0fe435c87590f7e08444849261174214945f480cb178202bcb1485c31ee5032eb3782e6816f260c3b693fd17e602dc2ed8a1117b502de12385a327fa2fcc3b9876d0f6a2b344c18baf016e60cc0d385db17b61e4428a854913562e8428e8ab3172237c4b7a40b7975e00c412385a327fa2fcc3718acd16fa1af415e80b71742369c4389261119a14943238be8816f2ebc5be803127fa2fcc3718acd178202c62d886a481071ddc0d4403197da00c4a378bf280632fb401880830da20d848ef80b1016e0f7c23640b7930613c42758a9c81631f54503408380622fb41659481175e2b345f883f10106168c5f88759159a08443e040839742240489489092406241c1b085a317e21d64a408baf0ee6260c1b68df317220b1c37d970b066e4d745f5826f04fa1ba49b3972111d618d42868be90c96154c31f8bdb089a041c43f808880632fb45be8031175e02c42d180b717e2032c5f4808317222b341fc87590cfe24249308a9b17d65c745d0408397d22df456683f90eb219fc48486f101062e82065c7d500622ebc9d08a06816f00c44578bae81632fb40188baf031a5c62041c2b90d8e2b341fc84af01062f02018c0b701620f1c2018031077a58cc950852104d900c65d080b1016e2df45f886c7130200c45f480d9288502de5be80b117e22b341f682bd0b461d6433f8901114e44a405b88ff178102de3ea84e52de902c69618b7d17821b2456683ed0faa16c435287df0dde1ba45c88bcd17d6474c503408fa3a61622046c79123fe0a1c872870128b60b4c2348a1b142a05749c140838c060ae442796c70d2a2f342728bec810300dc566407d836a3ad203dc7371bc501e6a6c86f9299901ae5bf83912ab10046003801120ba089480f8205214d001e008905d000e03540358fef03024b02035c01120ba03540039339044a407c03590a500f63d740e7807915860e1c84f9761227a03cc0818fb3011a0a9484a82432986203c6a495e3182e2b0203dc06b214a001c008905d01aa089480f8503213e045c12b86f5103d01ae008905d044a407c08b800701aa4ce4209909f04ae209440f886710260c6c83e807b00fa04fc008905d0826089403590ad203e045c84f87992162095c411882510ce0c6c83e807b110a3d7404180811f65020e008905d044a407c08b909f214e095c411880d01aa023407a82a52b26265484a84d3063a090c79184190e2a18ecb9894be8103001c008905d01aa104c11291d5267201ac856901f1d9603ac26f92ab09ba134c2b382f92156153c98a847908ba2b2c5bd834b0c5a02bca5390a90d021d8a03dc00700220aac82e406b802241740c480070555004600890ad00d6233c2968fef01023d7407d8083118a3904120883280d70044856807b2086233c2968fef01023d7407d8083000e22a4462808f1f66026c43590ab00d6) (q (ReplayFast.packedGroup 6 0x1b141718b18892f06c45a284970de21ba435696d71685125e36281b1168a2c6424b864b0cda19745a38315168613cc17186ac89e71b14302832915c25e5c583826f2886223c31943298eb213c41f7867f04ce2424bac83291661125e36582e3243e1ab2171c859160d06c62798b3f160e2c640d886ad05c62d245508497048e0c52171c1b10d5a2c6435c8663087106c60d884ff168d07963258dea83631b8c3b9851d1632141c583875d0362099c20487872e6625d45a48ae1075a1004af041b18a3a2c1c2798b3f0a0e2c643b982350a422d240f28ae10d7a1ffc5a0876b0da60b8c5a181b11461148658386e30cc6374228ec51d29022b8228ecb070a3a2d2437183f50a0e374228ec4f323ce2cfa177c75d05dd142ea388fa88a134ff45a5415386fe054a283c64b0ca20ea45a144ff89e628d459f44f38faa17b47d844f18812004a275c515029e532c12044e18bfa019226cc355058e5c8a25bc09f16e112d698583a2895f128c3bd447f8b92178c0184225844a281a238c4a3229e12fa236c5af1425119e2338c730bb617642368c7888cf119c9fe8c7888cf11c4a30846688e3172463a446da93231c2233c5e31711113610381ca888b1e44999408f811e281a21fc6db1f7e36ea21dc70706a659ea1a3c2cd095612fa199c6e705821ac2150c2a11e4d09c62f6949f19f5089604f8fb082ef1de420396ff122e233490186b910b21d6432882e92d725b04112897504e20d1c23c817680ff13f4199807f0355109e2d4849b096d0ede9fe8b2e85471a9c34f810709c1070e7508855077a1e141bb94810f72070c21082a305be1ec4af7960701121c7453882871165070e1de87850222070a16fc17f0549099e9fe8ad908762b5c1338909119a111455f86c7084e2b4c37182df11961ab216fc2df0c9610fa16fc3b715a2109c569843b15ae111455f82671212233452a86ad07524ff456c843b15ae099c48488cd084e2b4c2228abf0d8e36ac1a08a550d5a1b8c1db8ad10f1e0a1c54d833528b65554201866105bd10fe21f83b7a7fa2b642138ad30dc610ec56b8445157e1b1c1338909119a0edc4e98ad4876f0edc2c083b708762b5c2138ad304ce111455f890924c22b0c4a78a39159d0ede9fe83b6888f1e044a34445888a2b4c213c427023911169fe8ad90dc610ec56b86b9088a1ab41638267121223348ff8ad1088e2b3c226864b0ca258c456a444d88762b5c13393fd15b21ae432f444788762b5c1338909119a4ff456c86e3088a1ab416386b923fe2b44326865e888b4ff456c843b15ae099c4809481158a44a46f98ac2887710ec08e443f87522b420e2d0e52cb2119c0e243398db64d7c7df8338887716f4123843b28e22b4a21dcad508764c1c567443ba7fa2b643718ac30eba11c455f82ef8caa0954177426784ce00c49fe85c915b1109e9fe8ad90bbe13b45644267946a2b543ac82671b662b242718ac684cf4ff4aab41838f061da49358183127502361608266802f005c04643f9802e1ef21f8c01710790f7e00b87e28797005c31343c3802e21321e0c01714cd02de00b80b68767005c2b04391802e13fa032c01700c9054e00b81528717005c1e04381802e37021a4c0170aad0cfe00b8a60845f005c1174333802e19da198c01714a10ca600b850a8637005c1a44311802e29fa16ec01717f10b6600b8dc885ab005c61742cb802e2ac2155c0170f5d011600b8044854b005c4e04279802e56b201ec017007909b600b82788457005c3924043802e010a109c01711b1078600b8a22838f005c22241c5802e28520d6c01709e506ae00b8a088153005c50040a3802e5542044c01713f101ce00b89e880e3005c4f2406f802e277a036c01713b5014e00b89d680a3005c8ac402f802e00ba010c0170111007e00b83c2803b028c0d2401780a20b2c00b801d00a25eac36c801f0eda0084b3c879b13160004a444051854a007e010806f00e201b403993fd0556200c4cc4017803e0084037807100da01cc9fe8999002e176c152897c809b525c198401f802e08d4b3c401780420074037806d00e201cc00f801713162be4a574017803e292c00e806d00e6142400f80530042005c0378051009a01c44cb899912e6084c35c86e307e210e40d6891912d5014e00e81c6803f007403680730a1252640368073003a142400f83e5003a008400b806f00da0134038807307f6027c4c58031132e26644b386e30b6e06a40d6896b068204fa00fc2cb002e013c037801f0289013e11581c4804302a4a4c8053009e00842b385dd0bc629da054c053009e00842b385dd0bc22912010c1df00de01b43d1826c803b078451a80a9003a00840f084ed106d02a600e806d00de00840f0946f00e201cc53b899909da179c52b401d8042007c00e804d009e0694045802101521e440d5402183c217b4a3780210f76005c029805122fe02aa0f0c1e10597005c037806d04b3027c11d41e1803a007c0f096790349084e2d9801683c30134027821304b20ddca37806f00da0134027807100e6078491f89990f2225f42e7883709da00c212cc259192a02a6a37802100de01b40388073133225cc4c98759059602a44b542cb92d2005a15ac0370061068e37b84be804300840d183fd0f9a1cdc39f923e8043008412381a3802e51bc0d1809f132d068e2f18abc8043) (ReplayFast.packedGroup 6 0x2054421813d001e09da048d595209a02440cec5fd065102461839595209a07841068fbb02420d5404f8ffb023243240b8809103be04f44088829033a0f1c17b43a99016171cac943558bfa0d4682683298b36432a0f0c5ff03c2057c183c17b25810786aca817b03c23fec77182690fd907869fe8135060e04240f08ead0f0a0efc3e78fd7055a4a4a183d04d21d23ba417bc041053f17140e24297890e1e9c3d083990eaa10c4ae5423da16a0a5c14f908482033fec2f685fd03aa496a062c16302d200841dc90b481274e4416d809302023b8c06282f7060e4214305950d11720c741aa832f219a29042919099218a431c11e961f27be50a218acee301fe03dc85282c59f765604aaa86dd09860bdc305832d2a190a7e85a8291053e426431090cc858711e423e90c708524312140c09f1d6d014627292d300a21dbc22782810e96150424a86d529721a0c2c981788503090c04280510daa1dbc22794b909c64b4c8808bb30502184434195330449090e36a876f089e52e40bc92d2847f1b5c5b941798926139c010405189ca090c29685c10daa1dbc22794b925a64404256849309ce133434180510042058c0bc818105ce530c16187b91c8e100cbf984fb1db639dc7678ea51db2397c6fa829108fa08fa161d10125a60a0443a84e30e760892140c4a30f6e1c0c1ff42438daa1dbc22794b925a6128c26884e5021a44fc24980252d9e1a0a120c8392b99087e28a824080f3043424584c900f2536430687508217079c13340d58916044c00d40cb8bf6626a040d4cb018215a2020c21f16360c540a08b510d72035474d810b0d5a010421c8b568083087c58d810b0d5a2c241b683150ec2035474d814116a21ae412180810f12032c0204243843e2c6c08582c30d59042e584831502822d4410f80d51d360a047338909119a480c121868d02162b8c16386b922763d9c2d1826f2d7247fc5a7428184861a44346810b15c60c545848761043e035474d8b1b02822d4435c8b571cce2424483970b240622f45a787790f0e10f401880810a1a5e740af87911b9a15bc32f85a322d6192c6168ecc8487042c57183151612087c06a8e9b163605045a886b904862d5c3718e670e422424204970b006202045a796d90651090e10f8b1b16120db406a8e9b062a05045a88e67120244a414083cc8217090c5ab810b25b21ab2085c10b04ce087c58d82c396120c540a0843716a1042e1218b570f6e0b0c2d3821f16360af406a8e9b161205045a8803729321e2496d801516661ab459486e50686127428a810b169a3f1c227876f0f5614ea121c21f16360af418a8b0901aa3a6c0a08b510d721b8c87f84f104862404018808107820ca4b778b4e8587087c58d82bd16120c5406a8e9b02822d4435c89bb05022d5c2048243006213640404281843e035474d878b0197087c58d814116a20c5489c86ad080a1b9c018808123d2250c0658b4e843f05045a8831529022b8c14086ad043e2c24b1e8b4d2742177459f4281a5b213cc7d84141828251bc5ab414182821f5481d421f806247840404141810200c48f08031043e1ab458d946f16ae020406a83150f22057c1e08329169e2c2474d87790ec20db41628ae32f2e050428a887f04fa120a10fc21f0b460204018858106e5087ea378b571636101c18a86df122625345844015802a087c9fe82c307521c2437286bb092e2dc43ac85af1b662424466870b05021ab46c3835115d5125e2ef80148753177c5b943518eb21b9435d976b1212225c46695f513721c2c21a88c116bd0bbe2be83de858728d42904273a32e26e210fd3fd03cb0794aae8fdc83cb14840f2821f00ca4ff428e421fa7fa15f458a41e587ca091c00a84990dca4ff41fe84010a424c1c07081e515ba2c0c1778b1c83cb126437286bb043e17ac0f28266843f2bac5898b5f057a180c3fc852483cb08d42ef8aeb16260b0c5af40e196422b9c0a88b7116ba0af41b68d6f0216217c43883410e265d141d6929104cd00560708b3b0a0e038459d93fd167a0ea458b81e515be00543568407232a45f459a401583ca2b7c9fe8b3d01c22cec35d84ad043e5a5c47088c908020d4cb858351002907969fe83a9162e2cf40f286bb057a09cc356821f2d2e237424d95e7166e01ac1e08b1484e7101c1a182728753038488b8b3a86a309bcb5c8b3683cb1b8c27f40e183ca2ce49fe8b3d0d76038458b83510d5a087cb4b88df0fd6574458243518d762164582421f8c9619441d48b3681c3079459c93fd167a1dcca408adf06a21ab487780e107ca087c58243518dc61aec1a1871111ba125c873974904cd03861688b3d0dc6079459c86bb03921c44325865106822cdca1a87c900d62c542bd80e106a107969fe8b3d0a4214dc2c2850b121223340f281c88a6f4ff459e85db166114869fe8fdc8a3b08d4035450b960a1d846d94507848e2ce227fd3fd167913ce26384d984263f7224bd1e116290ca61098b32862b03545aa42e38dc251d2140c64b0752604a134c55f0f0a4f120e2c509036306c45a2850b03622d140e284f71f5107165a481b1168a2c643b184971682180c3af82e30d5a09a4570835b10a60d6c15e83ef0cfe242442b8b31120e22f45a3831506521ba45a1943305a60712134c1b1168a1d8c17186ad092e5e5c906827d0502560413484d885c7))))) (q (q (q (ReplayFast.packedGroup 6 0x45c2fc946521950126024803d8bfe003e248800f007a000c81180091ff6019c8328189022202cc11d4067801e4134248803d0006408c18a8312807b41340048ffb1dc608240e0400f801200f400740638006408c10290c28097000c811800920b63fea007c04b0222003c2a380091ff6000c811989b03be388a025c00f0a8e00247fd80032046388c024c1e120c9003e004803d001e012419e92c3294a23ba024c009007a003c02490651ff6000c8118765220a22d4963960f1e7e10cc7b284d31f763c6c9f840498922091ca03403d90d2013a007c0091ff6000c811800f007a044405980ca807b003c08f960f1eca17148328003204607b400488511ff5003e00190232196003c8638555023e16ac5a4400fa196002400790650be2047a007c4910312501c08880210ed238dc1928e348013002400597e92099002e001902303f2000c811811b00120444005800f092203140a4400f8006408c86483d100ed002e4128867001e4324004811103021244010828b0006408c062800b29ee1e4c00f83b52169003e0018009001606042b8859b219600341e88f87013e0712005c0092fd2002a006c5fd2581002e00690c50016432423e8003204641341f18547001643240019023209a046c0fc80771046159c00690c508fa05ac0048181008e3b8c2f685ef21964b04242833f000a0a2c7b28a7307aa42947dd806d0a01002e007800b2099003e29690cb0006408c0fc811b0a66440c2bf857d001a43142a3800903023b8c59684ad022203140a5881f11065704863855b0fd9003629a90cb0016166c826400bafd2002683280910012002ca5a890280170104004857d20ca0024001902303da059c005800d0056048cadd9587209a240c7dd84d304b5003600481850289002e004852d2196419409080032046431c2aa807d296a4132004c3df00060f44864902320ca07b40b38031006e150c0048535218a11f410d4009a0ca010486581cd036a413404a95b72621000e007800300c60024005817106e9002e007804f0012003c1ef80630006047a004c04b00c60034001810b001e419401e84911c2e0484024839f0736430c84c90b5052205cc11488310012201c41f8ffb001614c42968fbb218a02d486384dd109101260079065000600f42488e17024205fc0258063001a3b8c04982270092002641988131062201c0258063001a000c085800f20ca549c0338009209a034cabf8fba812705fc00790651dc605b4024c7ed1ff500f62c887850096018c0068003001e4194771803d07320e5c3d3801f0f4a426486680f3052e03040248293218e3fec23d8035070500f63c28793009600340079065216a218c852876902fe00f2031c003001e419477185ed0be217cc86590c9092205fc70b87690a3e14b402782690eaa08b485a404b8006003c83281df03ce556c826400d8006003c481809f2ab5000e031819d0006431c7718485021a0a34031804b001a1334a65853c80c7003c832804b219217cc0ce81750a8e0034862847d0aee226c4038003218e042c7b2806309ba041c59996230699018e085800f1f765be4ac9400d801e419402590c90be6067400684c9098a0734020400d8006431c0ce8965033a003c832804b219217cc0314003801e419402590c902ea17cc0ce85470216114c23c857711362274445922b0696115c862800d0126000c42285a28127419425684c9098a3d940e68f4c8007151c02590c908f2042c007906502ea17cc2bb889b1116115c212834b218a117445080d5000603fc07d80f7214a3d940498fba81ab0a2c329823d01aa4334008944f052a4212031d6f902be00c2025c00f20ca3b8c031804b01fe03ec07b90a5058a3d92031c55d218e151c085800f20ca3b8c0b9816d216a3fec29688990a62432c0ef90c50be20d2c04f888b2ee5012e194855d218e012c2ac855f0a8e042c00790651dc609dc2f890cb0a5a14a42958ffb009e43141ab84410696223444588830fd2235414580630c2620148424277833a057c007827720c90ca62ae90c7033a003c8328477218a14c4294804f219617c4020431581f60c547b2422d8f2605fc0079065007a004486181f310c5067600782ee824303fc07d80f7024242947b28fbb09c6024a085c10b033a057c116419d801e0f7c0ce422da996003c027810b09a6157486384d51f764b2496d806a8217067400783df2996003c027822d20ca556c085904c845b003ca6584d3045a083c7dd84d5218e013c242847323d22c52116c1df033a17b4007906529963fec269904d045a04640909526833b06741948037033a532c00785cd0ba6013c2844329833a532c269800f0652175402782668653003c0188afb11765be20cec00f20ca057c0ce90c90be609de01881e183e6430a0cec15f09a63b8c2ae90c709aa3eec24880ea82e30f7c01b41219dc603fc07d80f7214a3d947dd95812a1a130c267832c812317c42f990cb0a5a4322007c12101220674826800f03c243247718ffb025a05c408c8351041204f4020881504ed0bde26e90c684ef003c0bd8ee3258200140ef820d1eca0ea47dd4209800a3ba20cec00f022226c2007c09103c205ec2fe819d209a0824a65812926164e547b281d5219217f47fd81710a7a087c28a8443095a06b427185652bd60a2caee862d04fe3eec84c95c71002) (q (ReplayFast.packedGroup 6 0x100c07a403581fe17b400486d123be00d207fc1c3048e01fe201807e806b49b43688009077a03dc356809f006903ee44f8e1f25060b2c1dd4077877a002418e86d123be03dc07d8841006a0dcc248833e806b38140bd8785025608ec01a8109049201da07dc00924d903de1de87850cf23f5a07ac3bd0121023e047824481e70f1471840ef800e3c7a075c09f03dd03561f3875281a71a3c2ca40c1894a514a05ac6af054502ce28a887e812717e427040918836000c20e40679a4e1222031c3790499018607c8e6480b301cc02c405f8e9a1f0a016c5910b260082004c3bd0f0a0fe2001d3fd082a000c004810f082e0d0405a802d00be405c6598e11074202ccc4d82671a32018c045832f01de54dc07480670d5a1bfc255809d09f61c9c17a8dad06c201840484063882e105401680b5202e02cc0d34061a16e0e14844405f805a043c00483e131364ce48ea80b5082a000c20b8cb3074202cc68c8061226643c496387cd26f6019c04982d700be1f4c0278de111ce018c0e78f8320123f4c10089ac80c30024087802d082e02d420a83e1267202cc001832106a6069c019402d813e077c05a84150006105c80b8cb3074202cc0169133048e43c496387cd26f6019c8b482d70fa638fc18e8de100c20c2c8498fcb05d63dd2059d4bd21de1f42016c0b5202e0cfc20b83a10012010420a800301a6315c01682890b9e02cc0e2402d805a009414c80c081a71054001835309f503062e781c4816b002405a80c102be3ec2065cbbb07d63042062d7bb16e103060bd800926c902d60bd8009021e0962059c5150afe118c2b54093882a44cc123962a80fb2edc1238bb880cf10549bb87cd06d10186899826a80971cfc4aa4009801202d420a955d27fa019c0258235034e0014019c72900f9002605a84152aba4ff451a8067009608d420b82670d5a1c9c04982a900c20f0c49c847506c20c0418180331dda263c9cc862f05fe0022049d3fd00ce012c356823504ce1c9c05a8415082e024c05940b5809608dc20b94cb028a405c6598e110742049ca2c40b3a7fa019c02586ad046a099c39384152aba28d41a0892d02a22c444988b0316261b7c16086f1122e000c844801322de13ec1958361134e05dc58640938cca2ab2048cb0d02a22c4ca238b0a80ff13ec002407da09e06e47ff40778e6e088a033c04b046e08d420a841723560ddc1ee806706d25c1425a901680cf105487e869f06ee0f74a5e804b046e08d420b836500fe019cb8a83a280cf4c2c3c790ec80c73da40e78ffe8067099c3568727000642dc7b48fff1f82015c74c8cef18ae00cc1c3816f01ea19043738b112a8a245c35c88cd027501860258237046a105408784170e6e1e443c7878b08320e8498591c521d200a453e962d26f60c04030400984ce1ab43938003216e426c8278f691ffe0a441c3800880c3018413386ad0e4e413c0fe8fc080c301840fa8619040e07fc7ca4061800607d465b872f15fd012e20a955d0095017e6138e3e809f19cc0a8404b86a6105402590ef09f5012e20a8004800f027c0038f0d0a0901262be814e800f001c82b403d8afa1d22003c00721a1002e0ca8aa4800f3cd47c08f73037a002c01981810206027ca65814507c240ac0118115082a104c02381f701d2001c85e829b01fa05a412b882323e211d434283c2806b1e0c92f400fa2ba51ea004c119036e50b2002c00500060c548324003800a00d47dd80f9214a03d47b28061001e4324001902300123fec08b816507a25bac03b8827114a00f486598890602105c9498362807b17bc2bb4035801e4324001902300123fec08b8ee3006a1ea42829581209a077c1e88077103e204cb0e84cd219500d60078003204600247fd83d1006a077c105904d1dd2388a01ac0051eca03f48528061001e4324004800320463fec08b8ee307a2040420b90b500be05948ea87e101d64aac280960509be430ca4c85670e9e081422a8be717c21b64703839317c9001601a8fbb007a17b400790c90006408c0048ffb022e05940028049218e0f44b7585f30bde01dc83290cb103e208c41381110efa204c4528e2306c63d94027857907aa0ebc04f97612169012601a8fbb001e4324001902300123fec23c895e800b00d4001800f2192408c00290c70aa2134c7dd80091ff60124b758890800b134c01a8fbb007a17b400790c90006408c0048ffb022e3b8c24283d12dd617bc03b90cb10462034ac980051ec9012601a803d001e43240048ffb0006408c2b980492dd6388a01ac03d0bda003c8648ee300ce00d423a847905ee03aa01ac00f219200f403381070be6419400183d1204600247fd811702ca00d4023807d09a6137486380910696431402587e9103a018a048c00f00060f44864902300123fec08b8893104e018e031807680fb00247fd8003204657749e9904d1dd207e47114067801e432400183d1204600247fd811702ca077c03b81d3103d012e245804a809f000c81180091ff6045c0b280490279012e145823d030e008201ec00f00060f4401e8049001e4324001902300123fec0b285771c72226a024c00f2192000c81180091ff6045c0b2847d09020b0c86290cd009e0e040a6881f102601249498ff48093513c72284c503a900f6025800f00060f42007c049001e00f483281210bda000c81180091ff6) (ReplayFast.packedGroup 6 0x2dc4371849b01c1021e1239833001630d2007c00f012208c404a8087019e08cc3c88482812b08cc16e400f8826033c1d58235013e151c00182310466077c00886a31bbe003c08f8095090e28ac150869d04fe1ab40928327029e388c0569020829f11647c14125a04e38947ff40d3a102423c3ca9092819f08d40af8067a7fa0892030c0030021016e3aa8218807f026c4358566803b049407d823504ce08e42098003000a3bb400e814f007e61a402d94cb25e25fa404580230a0a05f4074405b882603ec00e8005077a000c11c82350772053c01f8e991dda004416e847504ce0eb47ff838f01a605f402d8f691a921ab4677806708561bc41a28fc1073211840678a9100c1034e11a8267000614140d380d2807f0ee4133919f087e00fc9f180d2829f557403f401d800a0ee4a4090fd003a2ecc0a6cfff071a4222092c23504ce104c0018187000a0494a4090ef222e2bbc0794125800a03ec1dc83bd04ce0eb439386ad0356557427d8cef30d23a64092970b058e10243ae814d2e6e09ea069c08b07320a9a01dc14b0076027c2de800b25862f1201dc09f02a2052c069803b00fd034e88b8c0d007616cc2ef933f0bb62e0c5ea8909120e24045f188a721ce034c5cb86f12f22300430282b90b664cfc48486c72fae2f1427b81a9180d034e3638761078e26344c8831d23f615140c78c01112a181437491b9081a21ec43c80d3247616941b783710942127c3f240d38a2614442d088d3057e0aec3f3403ba90230342d983f7267e24044539129029e1d842ed8be30bbe2f541258bb700760db40698da7172e1fec15b870706a614343c8833b066e15f4059856501be09f422f8020829f1f5ca4085f7176d052e04f847e825f16cc133400d830e003204ac09f01f500ce0df81bb1e61003604f841300660034aeb8095025d003601997e90826027c00681d4806700cc1dc8413013e052c281414d866a589419b414b8212027c00681ad0186008c0a281c08067104c019800480b7104c6a483812ee100ce20990e90066016c1dc809f0006052c6a4803f182e1ca434b414b882643a404f84fb2aba4b0202dc003024a016ca4584fa8067104c874809f0006040c11d814b00660494aae84fa8067027c081823b029a052c20980e900460514874809f2aba00ca0a6d2d90f1645e49cc414b88260012092c2c7062e1a6c0be40b79102099a04ec42d0a7900768a292f1024a0f7200dc217003200c2004c01b06ca007404e800900063d2a04ec36100065864aaa821706ce0d8498d968b227e129c367809d033e13dc122409d8f6e068a00ec1850549006e004800328de0d6c1b389c90c02027c01881992996281c12284e5043d002600e946f013a17b400488f101924922004c01d013a17b42e1946f09ca4924004801d013a17b42e184c50cd213d426080b706ca0d9c28a91530ad21ce400d814c813b02740a5814e81eb0b7c10a40c98b0615fc03640b7816e00240018f44816f027c1b08003033e51bc1c88244803b51bc1b0809f0192007404f80b707fa002400185ac819302dc04f800900060d8427b80f5019102de004800306c202dc88b919f2d160a0205bc00900060d8405b961904e902de04f8009000651bc1b08809003b067c1224009800651bc04e809f0a5a01941b08031003a0d6cc449607016e0274001800906c221f4147834d0d0e3c5c208848e803b007404f89cc829f027c018401d8e361c5c091809f003905361b0809107b215b204ec1df013a052c0d39117238e170c05bc4e50489027600180190296077c1ad836701d245b40128023013a02dc478414b80060fc403241498b8e17146b1413b8d420d72095c09f0a7a062496085ff0a79049e00c821704cd048601180290f2219ea08fc7912301046e2de800a822b04542f185dd189504565c385db16f5031ea6180c6821f4ff49b08a351f61036608785bb00824ff47d5810f27fa169c2dd804101b2045407d8aeb12a6170411f811b16e2241c42e87610f721cec1b5837d05ce2d7c6728255086a0e5409a95328237242493085c516964e845af971d0175045e9d08b5e822b043c2e093fd16e503662dd804101b20a7a088d8170d5903662e080d9021e2dcc08892c51675036606c810f0b7601049fe85c7167904462dd85c70081036606c810f29322c9206cc5a70b76043c06c811100820fbca4c8b71271217144848b4b24c2145453c8051306e2d7c9b680fa8223526457540d9821e03648c98aea81b3043c06c9193164903662d3810f020e04443af89af2932258406c80fa822352645af410f8b76042a07dd3fd162603ec2ef8b0482171724020410791ee0142080c46b0422159a07dc0fb00824ff458985db0bc62c1c133857d09d213bc16e86a281ff084c13340fba7fa172458940f78082272418885c2818f1924b228644801760cc256800b043a031c005821d01ee3e0203bc76d0f6a1fd403b848b00f5031eb3080c71bad002e2d8800a81730af406a87ef05e1002e05c80f7015e027c82b9117001503de04f945701eb0ff40d340b9895a02e48384077828a00ac28c86c080eb17b40d3825300ea537c9884035a6aa03d401a800928de0ef43c280ff0da201dc8ef86ad013e03dc2c080fb0b2e04ac70240fb813e00c464d85e9190903d60e183bd048e03ec2018090806b091c0e1803500ee))) (q (ReplayFast.packedGroup 6 0x6c20aed79d0bbe06420a4c651078e1b8c0d786510ee61b8c46488bd2d725ac43cb826f08a645fc2a681c482130f1c3b986b90eb204240a496fd0872102435682670bbe2cdc10980f882930fac07d41098ca2042447081c88213194435c80b10eb222f4b5a83ad11925ae41378651078e1b8c20483a104ce057c0e2854b0792182207cc5db0389004ea4093fd002631840848ae6802703e404f803b00260d0c09541378b6605c2095c0110006048c08cd61712b1042604f810881f3004c0cf81510dce0d0c35e84b280271ab49fe801308ce32ac07c81098bc600ea07cd1e101f1004e9fe8cab0dc605cc1e384f1002600ec04f831881f302ac2e78b4701f204dc22594990b8e359207cc0f927fa367a07cc5e317c5030e2d78bc28147190c3568b6d0dce2424466817d0d7e184c2e280410e162d7c051864d16cd028e32584470189026698f861712125534c01402b8056008c0ae8f5680f34ff47d84057829235b2022c5b30275009e0e08dd700660c149cd81092b02004416d8309061e0bf40618057004e026409580451e1a415c8038fc921221f1c08c80f9052a01e40dd81891d1e14bc24680a30c2654d412e90bd107605bcb0641bba00e3c3486f8fd108ea11e499a845121b61cf4120915a808b00cc0dd81ed008901e61c4800d217901160198dd70212030c013939b025601142468e8f04f228b4a7b40459bae04ac01980790066375c08481c127360c3c30687c72816475c09580c3004600940138309013e336424594df238a011418682d9074d07b6086857d043d043608680c3004607b42c7814483db04340618023297618020f5d4cb006700cc79a40f1801a007204ac2d101e1002e00580948277002c09d407f801601fa075c00b01d503de00580f683d3002c21141e7801613ea079c00b01e5079600598688157002c05541e1801639520e9c00b15fd07460058cee839f002c71941cd8016236a0e5c00b1d7506fe005865a8377002c59641b98016619a0dac00b18b506ae00592a48353002c5eb41a380162e620cfc00b16dd06760058c0c8337002c5a4419980162c8a0cac00b16c906460058b3a830f002c5b5417f801630420bec00b16e505de0058bb882eb002c6014173801632a20b8c00b1bb905b60058c0882d7002c6564169801636620b3c00b1af105960058dda829f002c201414b80162e9a0a0c00b178d04f60058b84824b002c5fd40cb8016032c5d44123844207cc0ff9036823f002c2e1857d00c9046e00585c281ff026c070c123034903662c7858b00dd02b606c81eb299602b206ccfa30f3e3e64a65831e815b418c0e5403380663f6c0e88f4280eb1dbc056400b80ea002a068c6c901a10356b2181a5025218f2067d44b18b902e60bf80b8818f433c2f99068815b4404b5580c6813b1dd405640758eda16fc04992cd0cea01d404e853e81731e143ed40b18dc6066c38540ad8ca20b8a04ac0950bc211bc6bf40958d6e304201dc26727fa00ec6074087840a07cc80d4083840a22c203ec36d0eba48ea026c6b9009901de00388b7206901d633a85bd0c02060403b404f801603642e1400b8016052c005810b001616f433a85e304ce08d4300400b801609449fe808300fa079402786d322ea010403a80410b8a172c07f81c480eb002c9fe807515d6020c35683430dce03ec1288b2507ce0af41b6807d2f5e237c436945d07a61c9c0c7826700aa3eaa03ac04f0da6094400593fd164a03ec1b6808300fa079435d8709048e1004aae8041093617140e2851500ea1ab437382c1084e21c48848267300e604c49a8b6680eb1004005808327fa01f40f284ad0875013e128800b27fa2c9402780fb010601f40f286bb048e2d7c03a8aeb08021b6c24d83330d5a0b1cbcf83532f3a1c1c8b4833880eb2d7c062836d07ce37f403a8a89136e25e408c83b1027a204443b8197081d020e0058251010651c40a085c5038a091c128807d27fa002c366947101f61db450c8aeb02821fc42e58267010e057c4c3879103d1021e5928141095a2d7c2e281c5001e1ffc32597c7306d020e00593fd16d9002e03e811b010e4ff403e84ad04a234843b6809f00621d1c0058db70d9a286466d97cb18a61fcc05c80d5057a36a425c88708017021c9fe82511a4201f40058c53016222ac37086e51b1636c406e8d728017094404f8087034e4ff422480311a42002c03e84ad0802020c1f48cda8017087404a807d0016169c04393fd095a0944690876d26ee3d8c62987f3057a0fb40ec88ad1059025608d807c810f021c9fe876d26ee172c04f8b86810f01f400593fd04a20b6c057809f0892069cc448f4280fb4ff403e92c31a9e4b349618d472586021c1db407d84a201f49fe92c31a0501f69fe92c300fa51c41db8d47010f027c2e58bc880fb013c96183b71aae32f404f8bc9032201d488a8c3680eb0db429282bd07ce5cf2027d2c3009d015600791c8809f091c02793fd16e201d4555404fa22e091c03a85a30eda4ddc3dd808702a2027c027824b23364b6402a85cb00f90156123836d0cfa0f4c43980550b960b3a043c24700ea168c04f85cb178901d63b69377048e479caae85bd0cea4b340a883e5012a027c005808700ea092c6808d4d178a216c12a80b9026a074481c8e611e510256aae83e5048e51c460392cd23ce1db49bb93fd1656) (q (ReplayFast.packedGroup 6 0x12c0548091000600541778041000a016c868838b13cd012e05480910006012c00a82ef000a016c046818b0afe01bc027408d80060bbc063804080b7013406486ac8097000c3dc81530a2e012c082835f009e0194295805a8097054c28b82af001236e499b939f228a023408d80c10886012c0c58a2a811b000c04640a98122000c1ac835301e604ac02780650b1602a2095c15306fe4bbc28b92f10e7e475c54a80a881e7079c00240c9880e0792004c0030012006c1f883de8013000c064800906c243a4002812303c103260048003042a057c0954009828e000c20e8155001204ac8f1835b0d5a03ec0648361228a001403f80f3297a58b40a6840b04ce054c02784290a79055609580c900060f7a0a3c12b01921112095c00906ce000c00a91c70256051c18d809109fa0b720a3c3610012000c032804e8257000c1c5841c8203003c00a40f7940e040412240dd90c2413a04bc37b00521e4406e809681eb040c1068dd901d102de107814680db2eec5d48b870ec2063a00dd3fd044a000c03681910036048c018401b88221a8c001806d0322006c08284110afe160c72d81231bbe00c2036c06d016e03d4000817e81eb02dc00189c901ee0d4c07a8a991e46132c257814e81eb03dc07a807081ef02dc2088003016602243d88113139201b41a0811f25a603dc57b812b1cb61fdc01d91b720be05fc2f9828281ef01bc07ac195299604b205bc00300120d84064804f139101b605b809f00062724000806d0b922db2036c36500da03d205bc0b70b0615fc037809f009d02de20886a280db1044001800900da03dc4f180b681ef0d6c1b280032f9a040438c406d86ca0024001819902aa01b42bf80f683330d9c1ad98810012000c4ac82668323000c0cc81910062051c4ac41998006021c0c88030832b12142b34191813e010205cc5ff0172003cc4e417f88fe1e7460540b982fe00543dc94f703221da405c419182fe341c00a417f813e05fa05cc0b91d4105fe2ff82b0826f081c7cd410da7fa05fa06bc4b7181e602425b83c716e2069c049813720ad00f606b860109da00f206bc4f701ae4ff45e480fd8bbe064206bc0fd0bfe035a07ec5af095a099c07e81d52b46070207ec4ad01fa04347b940fd800a06f4bf4905681af16bc86f80030022087438483e5270224244858897105e12f4bf08195026a099ca65902b001a4e740ee804701ae42f407e93a6832b16bc9c08909112e57ec21a853c832313b406c418f87de1cb20c4c09101e2107a0a6c14d000905ce1ac80df027d05c69fe93550b0204ea0adc1e904cd05669fe81490bbe302a0a4d3fd02b2056c26980930291056e3ab87690ede00ec2ef8bc917fa16bc13992d482b3134c00541498afa4cc4a658048803f04bc2be85150f06159422f801e825f1e0c87c401f89de007a093c12f263d038e06c85d901c504264d48ba881c7212c5f340d9a7fa2f6406c85c90061036606c93fd17b103663a180d92efe099c0d48bd30d7215f41ef823902b62f545cf80e313520fdc2d385bb12122ef4930884f119a284c5e88127002e2eac21c8b8c81c7099c024857d01b22f4c0d48b9f09d6532c4d492e50a7a24248d38bce81b303642be80e31795036606c84f7177903660d4803517aa1d640718bcb0a2a478c5ec87731b662424483890124c2213c90188bd21ce1e440938bab2e2e2e341ad86fb01b22f440848564824f52049d08b9f16f22f3cb8e8bd11536099c2588b8c8213114c3b9851503521d6431686e90d3218c48b58bcf0c9618fa071c54728de1d2206cd4352cb250cc143837b05a6286a066c5c517c1021e043842e818b02ac2ed8ae0814747840554055815600560e2801500a9023606c8064802b02340498014811b4ff42a383cf00a900562ed93fd16da028c07d81490c96604c06280cd27fa176c0be804d2ba2241c45e86b901462dc43ac85470c4601fc21b808d04ce063c11a80e3002a0422071c127042a038c0ac828482934ff42ed817d01f6079406686e71ba104261e58b2e819b176c9fe81e502fa028c5b8807f0d5a5c2c0b88b668147176c9fe803516da28d4020817d009a033407d95d1120e1d841b683bd0b9a143c59e969d16ce26740518b5e819b28d402085d104cd01a62e5804080bb05240cf40558b8a0102026c109008201342c6804d00ba3462026c1090082066459093fd164a05cc2768b1f0dc6015402680cd00d105ce58b93fd0bbe2c9209cc3b31b5904262e493fd1649015602a80fa81f3525c2da409d82122d9a02ac05507d6027413d91e9037204e458b85c900825e4407c413980aa0fac04e827b23d2177c0dc405583320db404e819503ce4ff40be970b0d5a5d2c489886d11c605cc0c78055027105ce9fe816f02f904e60cb826681631dbc227862b055614ea04ec62d013a05249fe81b8813b4ff41f586b903ce1d740dc80b102e623cc04e832306821ab4163813882e70f941d6809081631ae432880b0827323ccb5a826f11f60cdc466870702722c5a0b8c6510dc201320a4c19502e205242f18266829305240cc85db23c2066a0b8c75d01f505be2ed819a82bb6004a6580ec829319440ae814904ce1024058415d8ee61a2c07d815d04ce10248c8891310da065c96b415d839e03ec1b68651078e1b8c0ae86ad2e96101c48a8975189e152c1d6826f1bbe) (ReplayFast.packedGroup 6 0x1f6403b81d30afa4ff4005851500431c1c09087910aca15a422f846502ae01c4010802f05a6623a010c0712cda449c06f802080ef06ac0864075821a06ac03a93fd0086002a03ac07502ee245c93080c102e20674a40813d029614949d0812480eb244c436810d078e02cc03a81a303a61c7c0a5407580ea245445e8917119a480c06380c10f2204340b8819d0ee601dc0ba808d0c0a052c3ae807d0a1a526a03bc0c701825c2c00b86bd027901d605983c7122621b4086807700ea074c96b814a80eb01dc05983c7122621b403a80c3029501d648b920300ea043203bc9172406043416082bd034604f403ad70b00ea05d413788eb0c9601da063c0c1021a1bc437786e9034603648e9817481870db40df83d281834ff409d40b3878e056a01ec6c52ded00e63848038800b00f400240b181fa001201ac035000902b6b9180048157199c002400980120012054c63f000902969538004811b1c240e640858e1218a2040c70915ed01de70f800480eb5e5c002406fa8de0012032d7310009017e312800480b71bec00240578d96001202ac4f70009011e2728004808713b4002403f8eb21d840a84039800a00e401f85e30bbe11fc06c81a309c65e445c5801f172616bc509803a807f00e49fe800502d62e6c01f8cab0086178464184e32f2231f42368ca48087172c64d403f831a00e69fe80390c0e2e6a01cc5db0bc62e3a007c00f200500ae3c8802a806f1b5c0be402d81661454786802d043d001601b800503be4ff40238b6d032617746cd80570afa016c2568039043a07c40328077015a087ca65803e8073016c256803727fa00e4021800516da064c023890b105e01540ec9481019d016e9fe8037000a17846bd886f00af4ff400281df02fd011e01b93fd008d01569fe800503be01540d3819300de16cc01c8037008634a4480890b114e44a441785f70b9636dc0f9820703ae076409a80a7012603ba02ac00503be19ac029d49d002901462d585b3008100e69fe8039006e2db201cc1d1290206d201bc5e3000b00e49fe8005006e17b402880a316d9014601c800523c21aac01c93fd000a00dc2f680a2807300dc002946127fa001401b85ed00a900169fe800501b200dc2718051176a302c00280d9006e01bc06181c32902301c5c08ba30eb2176c1fa93a317c2242448385152f221e449d09203117a00e45ff4051800a036401b84e3078e302c03780c31786001406c8037146a301c3ac85db25aa2f8448489070a2a15f4bc88791240622f42b283df17fe114c22f86e92d621a641e1807f0c96098c5fb4005800a00dc028823527fa17b417780ab002a2b941fd804b083d01462ef93fd1815010e037929f149a010a023c06f0b662db2002c005006e176402885df008d01469fe85ed28c202ac5a24047972a4b646054005800a134c9fe80c0800b127401b806f008e05640028bf7302e24240934047a8c200de023949d006d011e023809f16da027c0854047806200dc0bf92c50c3900de02b805b04e200da021cd57000a371201cc69917ed00b63c8915d010100a611a802585de0052002c02522024b4c156844f000a16ec29e858f0359001605284a322024b4c156800500a21bfc03a400580a600a427184a3004a440496982ad0daa1dbc1308243010a1a0c37f86b303a2005401c8005013e0acc01682fb068e0be41a49407050100b63a5874d008500a6251802500a6440496982ad089e23dc164810704c205e42c980ed06921d2c28c82cd017a11c4023948100710096012805f020e440496982ad09ce00b4058852700a61dbc01482f30073005404f81a68053009402f810722024b4c15684e7005a02c426680290042050c0c0816304da0984a6584a300a6113c3b780470d66074400a809f056600e417c87410f59011e26d84df2b9e0cc201cc2db0366411c817900d208a397c01c847d008e0bd466b904080bf00949699101055a00a434186ff00a6128c03a86b303a2005404f8005034e017a002c74105f2001203ac06f02c21ee4054808c80bf532c01292d322020ab401486830dfe014c27184a30ede139c359802103a200540c28181013e02c415985270086017c1a78057819a0ad2021ce6d088100a624992d2804b44040128261089e1dbc05285bb055614ec0c28042804b014c02b910125a60ab401480530cde16ec88092d3055a113c341802500f6061452940258b76440496982ad04ca009422780751dbe13e489f40c18e4659d2014c05322024b4c156872300ae08bc132802925e21dfcb3a40bf920e4cf2054ce2d07d60fbc61040a580ae014e9d08052811b053c002405380a61edc972854722024b4c156844f095a02342c08e5d0c5a3bcc05c845b1dfa4f647fb8e19200603da046c7910a2a113c3b793110a921502029c791089e1dbc046805309ae54ca029d10125a60ab43b787910a2a110498a837b1356014c22780a50a824bb4a65808530021a0c2348637027102963c892e522024b4c156876f0a2a110498a837b1356014c36a857f0b06397401081c7017e044c16684bf22963fdc31c80a5034e027c153408d8a2a113c3b78fc70f564c42037c06f02da027c0c3406f80de17842f18167258a0592037c06f27fa0592037c5db02d1016ea4c8056809f4ff4025c0910716013c02580a9012200240898db9266e4e7c8a291d6809f)))) (q (q (ReplayFast.packedGroup 6 0x1c01b8909005a010c59e85d9093a2d2c49e86ad28c202aa016c027006e24240038011001200b435684c723163f72016c04115d6004406885c7165e011c59e4027a902001a008c011005a01e2008c033005a00549fe9481006a00440428081004e024402582af000a078c4ac4027805a0054a4080330d5a00c49fe83e509c6009c0be8aeb165e16bc0ed402780661ab4018802d002a00bca408011010a02041f28341039e1b9c38884ef0112237c72d87eb27da009c02e4011806600b400a94810bda4ff400883f2806b00b49fe823507e500ce018802d002a4ff407383f2806300b49fe8b14805f00b40e1801480231ab401693fd00220d0c0628aea805b001c0e1802f000a178c003948127fa2bac01680fb16e2183c08b402fa3c2001a016d49d02fa001c015c5e323c20012013c03f0f7d008e0028019853a3f041019026802f001401681f903fa009c7c680230032005c01385ff000e4ff402180950e924ed48e54027803200b400281ff03fa001c0158fc08047001c00c8003002e08e4016800503fe07f49fe911d004e008c04594cb23423df4168931b00723c741a181b70bc62baa016c00501ba00b40028137209d00b600c8007005747ec07a40198246001200bc007002e00140138018802f0c1c00387b9000a46848fd869f0d4e005c3fe808a804f0ddc8e582d1016900868a297e90841007e1fd8006802f3b5410a8004801f113445f4007801e069c0038017001e001400f8e2b0a09005e00b80071e8a003c00394cb1daa0012003c007003f003c002801f0041008e7d781ff1f25008600780051f3607fc7e0401f83fa081c8274007801e00140038ec10a09001e0818017001e0014003823b026605ec46181f4800f17f400b800f003e040c00394cb02f608ec2ff860d0a0a07aa003c01f0206005c0078007313604cc30685050065001e00b801f000e040c00785ff0042138c26e8567046e009c0a2802301d24b640224021801e01249cc800f25b21d2200fc0b90042007c00b807f03d6009c05e88888043003c0458004803f003c00294cb0115005e007800500d2013407d801f07d61d84029801706da003c002819700421ab4393802b23f1008600a800f0afa014c28a802100d500ae903890d007a178c012c055165d007e029800f000a178c0be4017801e001400b801d8bc64ff40be4017801e001403480fb003a01341f58e671202439c48488cd001e001421b86ad0d7200549fe801f08121b8c8dc80170d51007e3c883eb1cce241c4809129117a24244669203086e1ab435c876106da035c9ac82b70d1a14548ff8dcd013900760128015003e4ff400e812e804b009400fc11d001f027c00a801f029e04040af821530620f6c2be80010056003c04b81fa801f057c10a81a1001d00ae007879102be084c1e080db00c60164248805f05ba384200fc09f0202013c20f400b87420cbc4404005a7fa00ac005801f0126001200fc267001600bc0168bc902122404453801f17ce16645dd94810016099c017802d179216e401885e5170d00c6049802a803f002c133802f005a2f242dc802b0292036400f9791073a00ea016c02b005a138c071402d805a00ac2dd8267005e002c9728bfd00e204244849261006210d49eb8183181d00c62be807b30c214f2017c02f0bbe0362017c02b09c600ac049802f0062176c3b14031805615f410f82e5005500be015802f146a00ea017c267039600bc005875904ce24bc48388bd1212233444b87930056134c37186b90bb6126c25e80310bfe08dc16a84bb0e1657ec057864b0caa0bb421a82630ede4c4408a40318ee6002c3ac802f0dc61ae401585ed05de41c4385897b1252196432b94c90e2100be058802a805b0154015c47f27fa00ac0478c0480574ff423f8ba90062002c2d58073006a303c03a850f17ce00aca4093a1170e5d745fe402ba7fa11fc005802d17921b14015402d8062002c23f93fd0b562ea4039803501964cf403a850f17ce14346078761005a00bc325864f25a62ff2016c073008d00ae039806d0062002c23f93fd0b562ea401a80cb267a241c45e8909112e498403a850f17ce1434607877500121d845e4802d17fa193c9829651150610d412783ad005600bc25483b3015a029cbe8402f920e22f448492030f220364375949a805b4ff423f8bc9006a303c018800b0b5600b4325802f015237bc06c402d88fe4ff401a8c0f0062002c2d5851b0ae2046c016406d801611fc9fe8bbb00ea1cccc36806c80eb11fc9fe8073006a303c3ba8031001616ac3028ba900ea2eec065807d017d01d69fe847f00e600d46078ba90062002ca408b8721fe2424930971d17fa4e8449040738062171423f93fd0062002c2d58073181e0ef45f380750c9619345fe87671c1d01d69fe847f175200c400586e10d7216aca4b856280e700c400593fd08fe2ea42b1890924061b8435c87610eea097cbda865105d215c42ba80f908a62f9c5e480990a2a1e440ae8bfc805f192c0059371180a193cafd802f17f901c62d98f0c805f10d4054400ba7fa002c03881a3005e520413380eb027a01dc2718141154e010a038c02f01821e4403b986104ce47ec0b9966f1e5601c407280b700e603542b782990b0e3832038d48102e647ecaea87072312138c001811f1e9500be060810d018e05c40ce877300ea) (q (ReplayFast.packedGroup 4 0x9fc1e185152f0d006e1a180388017001408c84208003000400d800b0f2200041689861002a47ec00182392d0209f409683c28017000400a91fb000a4ff4005823901e256543428019078613a4970401b872200448fd9481002a001400e801b001e532c012401b8022001405b8026800300548fd8f2b21de52049fe87b90036000402d80a5014202dc0d28131140e00443c88299045615a4006852b005100068fd90ef002a006c9fe80670f22000406a809b027e0912014c011000a2204aaa8027804e03fc0414027800a220404d801101c207cc1028f32802b027c008400ba3f643bc008809f000a002c00a8027016e3c92013c011013e021c0024025813e26fc002401d8022027c002955520c6220200ad1fb21de004404f80050842002e208800b016e2562008c011000a005400e4011800e0054012801102fa51840b74025802a01048f085c503350046008806e802b009400a8fa90022005401285df004e010c59840278bb60052012c00700560056008806f005a005405d8040802b0094008802d16ce002402a8065165e2d7c24d802715d6005401b890900862cf46a28110802b00b45b3801500525e44035402580220092016c011005a009602885af004900b6087862d004e2bac0168b5f306e2bd407d402d804e2bac302801100ae) (ReplayFast.packedGroup 3 0x615403080130036034c1038039298a102c6124023803e00740008017131e008a010c0030049007e00e800f802e00040028f8512b1002600e80010012005c013801f004200a421080552d0a3e140074029803a005c0028001046e263c014937f003100a62ff8009003a005c0108f2b00aa024c40b4027801200969fe8188803b17b49fe80a30021002e00a801d001600040128d4304723102012c02527fa03c2012c9590009007600584130022027c002801712b2001420980b7010d003e00280111102003c08f88648017004404f8017000a0004005898f00320244008809f002e000400585ff046e0f5caca930b0746))) (q (ReplayFast.packedGroup 2 0x5fa4008830701261cc2004c1df20c6532c008918d0003000400a800e8003000400680108003000400a8017000a263c00c8091002a005c1eb800100124ce49fe817b0252457c1d1808f1209002600093fd001600740028009003e08dc2ff80172cde263ca40802107ae104c8a380230252457c0e183a30832) (q (ReplayFast.packedGroup 1 0x241bb94810002004400580032bae5fa400683a507421e44a6180b905c2409c7ff9089216e433c1c4854f1839002e043800983be520400080092bae) (ReplayFast.packedGroup 0 0x11000e027c00281df002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37736 : (runProg 6 (evenMask 217) (s37736,get4 s37736 0) p37736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h45 h47 h64 h78 h90 h91 h95 h96 h104 h106 h109 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s37736 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R (R Z7151 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z722,(R Z4310 u90 90),Z722,Z722⟩,⟨(R u96 Z1541 96),Z5048,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6022,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z170 68),Z3620,(R (R Z7521 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u91 Z954 91),Z4662,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1838 4),Z5261,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2716,Z6333,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z361 68),Z3873,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1114,(R Z4783 u78 78),Z1114,Z1114⟩,⟨(R u104 Z2077 104),Z5529,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u117 Z2845 117),Z6682,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4095,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1290,Z4917,Z1290,Z1290⟩,⟨(R u106 Z2271 106),Z5796,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3027 121),Z6899,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3425,(R (R Z7247 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z771,Z4412,Z771,Z771⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5084 u90 90),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2602,Z6102,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z218 65),Z3729,Z7644,(R u65 Z218 65)⟩,⟨(R u68 Z999 68),Z4698,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5303,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u117 Z2742 117),Z6402,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3971,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1131,(R Z4823 u78 78),Z1131,Z1131⟩,⟨(R u106 Z2164 106),Z5571,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2914 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z639,(R Z4127 u90 90),Z639,Z639⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z4945 u90 90),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u47 (R u45 Z2306 45) 47),Z5816,(R u47 (R u45 Z2306 45) 47),(R u47 (R u45 Z2306 45) 47)⟩,⟨Z3088,(R Z6937 u95 95),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3500,Z7333,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u1 Z825 1),Z4510,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1738 u42 42),Z5159,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2659,Z6174,Z2659,Z2659⟩⟩,⟨⟨(R Z275 u78 78),Z3782,(R Z7739 u95 95),(R Z275 u78 78)⟩,⟨(R u53 Z1038 53),(R Z4734 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 Z1952 104),(R Z5366 u90 90),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u53 Z2759 53),Z6474,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4026 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1182,(R Z4870 u78 78),Z1182,Z1182⟩,⟨(R u106 Z2186 106),Z5687,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2935 121),Z6777,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z662,Z4206,Z662,Z662⟩,⟨(R u91 Z1430 91),Z4995,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u106 Z2391 106),Z5856,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z7008 u64 64) u95 95) u128 128),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3582,Z7448,(R u4 Z154 4)⟩,⟨Z897,Z4602,Z897,Z897⟩,⟨Z1797,Z5191,Z1797,Z1797⟩,⟨Z2696,(R Z6258 u95 95),Z2696,Z2696⟩⟩,⟨⟨Z321,Z3828,(R (R Z7848 u64 64) u128 128),Z321⟩,⟨Z1088,(R Z4759 u78 78),Z1088,Z1088⟩,⟨(R Z2029 u111 111),(R Z5405 u90 90),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2807 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z541,(R Z4047 u78 78),Z541,Z541⟩,⟨(R u96 Z1223 96),(R Z4894 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2230,Z5720,Z2230,Z2230⟩,⟨(R u57 Z2953 57),Z6843,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z706,Z4252,Z706,Z706⟩,⟨Z1498,Z5025,Z1498,Z1498⟩,⟨(R u47 (R u45 Z2416 45) 47),Z5958,(R u47 (R u45 Z2416 45) 47),(R u47 (R u45 Z2416 45) 47)⟩,⟨(R (R Z3263 u95 95) u111 111),Z7078,(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3384,(R (R Z7172 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z732,Z4378,Z732,Z732⟩,⟨Z1569,Z5052,Z1569,Z1569⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6034,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3641,(R (R (R Z7538 u64 64) u95 95) u128 128),(R u68 Z174 68)⟩,⟨Z966,Z4670,Z966,Z966⟩,⟨(R u68 Z1854 68),Z5281,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3877,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1119,(R (R Z4792 u78 78) u90 90),Z1119,Z1119⟩,⟨(R u104 Z2081 104),Z5537,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2859,(R (R Z6697 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z590 68),Z4106,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1302,Z4923,Z1302,Z1302⟩,⟨Z2278,Z5800,Z2278,Z2278⟩,⟨(R u121 Z3037 121),(R Z6908 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3441,(R (R Z7271 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z781 u32 32),Z4420,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u65 Z1689 65),Z5112,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,Z6118,Z2610,Z2610⟩⟩,⟨⟨Z237,Z3735,(R (R Z7666 u64 64) u128 128),Z237⟩,⟨(R u68 Z1008 68),Z4714,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),Z5310,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2747 117),Z6418,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3982 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1146,(R Z4842 u78 78),Z1146,Z1146⟩,⟨(R u106 Z2173 106),Z5583,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2920 57),Z6738,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4146,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z4951 u90 90),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u45 Z2350 45),Z5842,(R u45 Z2350 45),(R u45 Z2350 45)⟩,⟨(R Z3099 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3527,Z7357,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u65 Z849 65),Z4530,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1749 106),Z5163,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2665,Z6186,Z2665,Z2665⟩⟩,⟨⟨(R Z280 u78 78),Z3787,(R (R Z7762 u64 64) u128 128),(R Z280 u78 78)⟩,⟨(R u117 Z1056 117),(R Z4740 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z1963 104),(R Z5386 u90 90),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2763 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4031 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1195,(R Z4874 u78 78),Z1195,Z1195⟩,⟨(R u47 Z2190 47),Z5693,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u121 Z2939 121),(R Z6784 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z666,Z4218,Z666,Z666⟩,⟨Z1448,Z5001,Z1448,Z1448⟩,⟨(R u47 (R u45 Z2404 45) 47),Z5861,(R u47 (R u45 Z2404 45) 47),(R u47 (R u45 Z2404 45) 47)⟩,⟨Z3204,(R (R Z7033 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3587,(R (R (R Z7460 u64 64) u95 95) u128 128),(R u4 Z158 4)⟩,⟨(R Z914 u90 90),Z4612,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1805,(R Z5201 u90 90),Z1805,Z1805⟩,⟨Z2700,Z6286,Z2700,Z2700⟩⟩,⟨⟨Z328,Z3832,Z328,Z328⟩,⟨Z1095,(R Z4766 u78 78),Z1095,Z1095⟩,⟨(R u104 Z2061 104),(R Z5409 u90 90),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u53 Z2817 53),(R Z6594 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4054,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1231,(R Z4898 u78 78),Z1231,Z1231⟩,⟨(R Z2238 u111 111),Z5724,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z710,(R Z4278 u90 90),Z710,Z710⟩,⟨Z1506,Z5036,Z1506,Z1506⟩,⟨(R u47 Z2420 47),Z5970,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3327,(R (R Z7094 u64 64) u128 128),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3412,Z7184,(R u1 Z16 1)⟩,⟨(R Z752 u95 95),Z4394,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u96 Z1643 96),Z5056,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6054,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3649,(R (R Z7563 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u4 Z978 4),Z4676,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5292,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2732 53),Z6358,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3881,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1123,(R (R Z4797 u78 78) u90 90),Z1123,Z1123⟩,⟨(R u57 (R u45 Z2100 45) 57),Z5555,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R (R Z2883 u40 40) u64 64),(R (R Z6712 u64 64) u128 128),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z602,Z4111,Z602,Z602⟩,⟨Z1310,Z4930,Z1310,Z1310⟩,⟨(R u106 Z2282 106),Z5808,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6919,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3469,(R Z7298 u95 95),Z35⟩,⟨(R u96 Z790 96),Z4490,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1700 65),Z5131,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R Z6134 u95 95),Z2634,Z2634⟩⟩,⟨⟨Z249,Z3741,(R (R Z7687 u64 64) u128 128),Z249⟩,⟨(R u68 Z1015 68),Z4720,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1931,(R Z5333 u90 90),Z1931,Z1931⟩,⟨(R u117 Z2751 117),Z6442,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3987 u78 78) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1165,(R Z4850 u78 78),Z1165,Z1165⟩,⟨(R u106 Z2177 106),Z5662,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2927 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z654,Z4170,Z654,Z654⟩,⟨Z1410,Z4973,Z1410,Z1410⟩,⟨(R u45 Z2357 45),Z5846,(R u45 Z2357 45),(R u45 Z2357 45)⟩,⟨(R Z3103 u128 128),Z6980,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3534,Z7375,(R u68 (R u65 Z117 65) 68)⟩,⟨Z873,Z4542,Z873,Z873⟩,⟨Z1761,Z5176,Z1761,Z1761⟩,⟨Z2671,Z6226,Z2671,Z2671⟩⟩,⟨⟨Z302,Z3803,(R (R (R Z7793 u64 64) u95 95) u128 128),Z302⟩,⟨(R u117 Z1064 117),(R Z4746 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,(R Z5397 u90 90),Z1975,Z1975⟩,⟨(R u117 Z2783 117),(R Z6498 u95 95),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z523,(R Z4036 u78 78),Z523,Z523⟩,⟨Z1209,(R Z4885 u78 78),Z1209,Z1209⟩,⟨Z2198,Z5698,Z2198,Z2198⟩,⟨(R u121 Z2943 121),Z6796,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z670,Z4228,Z670,Z670⟩,⟨(R Z1471 u61 61),Z5007,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u47 Z2408 47),Z5866,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R Z3208 u128 128),Z7049,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3594,(R (R Z7485 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z924,Z4617,Z924,Z924⟩,⟨Z1815,Z5224,Z1815,Z1815⟩,⟨Z2705,Z6298,Z2705,Z2705⟩⟩,⟨⟨Z333,Z3854,Z333,Z333⟩,⟨Z1101,(R Z4773 u78 78),Z1101,Z1101⟩,⟨(R u104 Z2066 104),(R Z5414 u90 90),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u53 Z2821 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4066,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u57 Z1245 57),(R Z4902 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,Z5736,Z2242,Z2242⟩,⟨Z2999,Z6879,Z2999,Z2999⟩⟩,⟨⟨(R u47 Z714 47),(R Z4291 u90 90),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1510,Z5040,Z1510,Z1510⟩,⟨(R u47 Z2458 47),Z5986,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3351,(R Z7119 u95 95),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,Z7198,(R u65 Z22 65)⟩,⟨(R (R Z756 u95 95) u111 111),Z4404,(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5072,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2582,Z6086,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z208 65),Z3677,(R (R Z7596 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u4 Z986 4),Z4686,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),Z5296,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),Z6386,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1127,(R Z4817 u78 78),Z1127,Z1127⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5567,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u104 Z2897 104),Z6719,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u45 Z618 45),Z4118,(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u91 Z1375 91),Z4935,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2293,Z5812,Z2293,Z2293⟩,⟨(R Z3074 u64 64),Z6928,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3488,Z7316,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z804 96),Z4498,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1724,Z5139,Z1724,Z1724⟩,⟨Z2646,Z6162,Z2646,Z2646⟩⟩,⟨⟨Z254,Z3775,(R (R Z7711 u64 64) u128 128),Z254⟩,⟨(R u53 Z1027 53),Z4728,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1946 u40 40),(R Z5354 u90 90),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u53 Z2755 53),Z6453,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z452,(R Z4002 u78 78),Z452,Z452⟩,⟨Z1178,(R Z4856 u78 78),Z1178,Z1178⟩,⟨(R u106 Z2182 106),Z5676,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2931 121),Z6764,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z658,Z4186,Z658,Z658⟩,⟨(R u96 (R u91 Z1425 91) 96),Z4977,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2368,Z5850,Z2368,Z2368⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6999,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3550,(R (R Z7397 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z887,Z4594,Z887,Z887⟩,⟨Z1788,Z5186,Z1788,Z1788⟩,⟨Z2684,Z6238,Z2684,Z2684⟩⟩,⟨⟨Z310,Z3809,(R (R Z7817 u64 64) u128 128),Z310⟩,⟨Z1070,(R Z4750 u78 78),Z1070,Z1070⟩,⟨(R u104 Z2007 104),(R Z5401 u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2787 117),Z6540,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4042 u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u96 Z1216 96),(R Z4889 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2219,Z5706,Z2219,Z2219⟩,⟨(R u57 Z2947 57),Z6819,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z676,Z4242,Z676,Z676⟩,⟨Z1481,Z5011,Z1481,Z1481⟩,⟨(R u47 (R u45 Z2412 45) 47),Z5870,(R u47 (R u45 Z2412 45) 47),(R u47 (R u45 Z2412 45) 47)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7066,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3608,(R Z7503 u95 95),(R u68 Z166 68)⟩,⟨(R Z942 u27 27),Z4650,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1827 4),Z5234,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2710,(R Z6314 u95 95),Z2710,Z2710⟩⟩,⟨⟨(R u4 Z340 4),Z3861,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1107,(R Z4779 u78 78),Z1107,Z1107⟩,⟨(R u104 Z2071 104),Z5523,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u117 Z2835 117),Z6646,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4086,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4910,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2266 u42 42),Z5748,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3010 57),Z6888,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4302 u90 90),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1520,Z5044,Z1520,Z1520⟩,⟨(R u104 Z2491 104),Z6002,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3357,Z7135,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3376,Z7156,(R u1 Z7 1)⟩,⟨(R u47 Z723 47),(R Z4312 u90 90),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R (R Z1551 u78 78) u90 90),Z5049,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6026 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3633,(R Z7522 u95 95),(R u68 Z171 68)⟩,⟨Z956,Z4664,Z956,Z956⟩,⟨(R u68 Z1848 68),Z5267,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2717,Z6334,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z365 68),Z3874,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1115,(R (R Z4785 u78 78) u90 90),Z1115,Z1115⟩,⟨(R u104 Z2078 104),Z5531,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u117 Z2846 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4096,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1296,Z4918,Z1296,Z1296⟩,⟨(R u106 Z2272 106),Z5797,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3028 121),(R (R Z6900 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3427,(R (R Z7256 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z773,Z4414,Z773,Z773⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5086 u90 90),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2607,Z6106,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z219 65),Z3730,Z7650,(R u65 Z219 65)⟩,⟨(R u68 Z1002 68),Z4702,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),Z5305,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2743 117),Z6410,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3976 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1134,(R Z4824 u78 78),Z1134,Z1134⟩,⟨(R u106 Z2166 106),Z5574,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2916 57),Z6732,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4128 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z4948 u90 90),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u47 (R u45 Z2310 45) 47),Z5838,(R u47 (R u45 Z2310 45) 47),(R u47 (R u45 Z2310 45) 47)⟩,⟨Z3092,Z6942,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z88,Z3501,(R (R Z7342 u64 64) u128 128),Z88⟩,⟨(R u65 Z840 65),Z4518,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1743 106),Z5160,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2660,Z6178,Z2660,Z2660⟩⟩,⟨⟨(R Z276 u78 78),Z3783,(R (R (R Z7740 u64 64) u95 95) u128 128),(R Z276 u78 78)⟩,⟨(R u53 Z1041 53),(R (R Z4735 u78 78) u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u104 Z1954 104),(R Z5372 u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2760 53),Z6478,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4027 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1186,(R Z4871 u78 78),Z1186,Z1186⟩,⟨(R u106 Z2187 106),Z5690,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2936 121),(R (R Z6778 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z663,Z4210,Z663,Z663⟩,⟨(R u96 Z1438 96),Z4998,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5858,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7015 u64 64) u128 128),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3583,Z7449,(R u4 Z155 4)⟩,⟨Z903,Z4604,Z903,Z903⟩,⟨Z1799,Z5192,Z1799,Z1799⟩,⟨Z2697,Z6266,Z2697,Z2697⟩⟩,⟨⟨Z322,Z3829,(R (R Z7851 u64 64) u128 128),Z322⟩,⟨Z1090,(R Z4761 u78 78),Z1090,Z1090⟩,⟨(R u104 Z2058 104),(R Z5406 u90 90),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u53 Z2808 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z546,(R Z4048 u78 78),Z546,Z546⟩,⟨Z1224,(R Z4895 u78 78),Z1224,Z1224⟩,⟨Z2235,Z5721,Z2235,Z2235⟩,⟨(R u57 Z2955 57),Z6844,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z707,(R Z4258 u90 90),Z707,Z707⟩,⟨(R Z1499 u95 95),Z5026,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u47 (R u45 Z2417 45) 47),Z5962,(R u47 (R u45 Z2417 45) 47),(R u47 (R u45 Z2417 45) 47)⟩,⟨Z3317,(R (R Z7081 u64 64) u128 128),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3385,Z7173,(R u1 Z13 1)⟩,⟨Z733,Z4380,Z733,Z733⟩,⟨Z1573,Z5053,Z1573,Z1573⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6042,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z175,Z3642,(R (R Z7545 u64 64) u128 128),Z175⟩,⟨Z970,Z4671,Z970,Z970⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5282,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2725 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3878,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1120,(R (R Z4793 u78 78) u90 90),Z1120,Z1120⟩,⟨(R u104 Z2082 104),Z5541,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z6698 u64 64) u128 128),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4108,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1303,Z4925,Z1303,Z1303⟩,⟨(R u106 Z2279 106),Z5801,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6913,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3443,(R (R Z7289 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z782 u32 32),Z4470,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1692 65),Z5113,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z6122,Z2611,Z2611⟩⟩,⟨⟨Z242,Z3737,(R (R Z7672 u64 64) u128 128),Z242⟩,⟨(R u68 Z1010 68),Z4717,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),Z5311,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2748 117),Z6422,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3984 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1151,(R Z4846 u78 78),Z1151,Z1151⟩,⟨(R u106 Z2174 106),Z5585,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2921 57),(R Z6739 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4154,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u91 Z1393 91) u95 95),Z4968,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u45 Z2351 45),Z5843,(R u45 Z2351 45),(R u45 Z2351 45)⟩,⟨(R Z3100 u128 128),Z6969,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3528,Z7358,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u65 Z854 65),Z4534,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1750,Z5164,Z1750,Z1750⟩,⟨Z2666,Z6206,Z2666,Z2666⟩⟩,⟨⟨Z281,Z3789,(R (R Z7765 u64 64) u128 128),Z281⟩,⟨(R u117 Z1058 117),(R Z4742 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z1964 104),(R Z5387 u90 90),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2780 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z515,(R Z4032 u78 78),Z515,Z515⟩,⟨(R Z1203 u32 32),(R Z4875 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2191,Z5694,Z2191,Z2191⟩,⟨(R u121 Z2940 121),Z6788,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z667,Z4219,Z667,Z667⟩,⟨Z1450,Z5003,Z1450,Z1450⟩,⟨(R u47 (R u45 Z2405 45) 47),Z5862,(R u47 (R u45 Z2405 45) 47),(R u47 (R u45 Z2405 45) 47)⟩,⟨(R Z3205 u128 128),(R (R Z7036 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3589,(R (R Z7467 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R Z915 u90 90),Z4613,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1808,(R Z5206 u90 90),Z1808,Z1808⟩,⟨Z2701,(R (R Z6290 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z329,Z3833,Z329,Z329⟩,⟨Z1097,(R Z4767 u78 78),Z1097,Z1097⟩,⟨(R u104 Z2062 104),(R Z5411 u90 90),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u53 Z2818 53),(R (R (R Z6597 u64 64) u95 95) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4056,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1235,(R Z4899 u78 78),Z1235,Z1235⟩,⟨Z2239,Z5732,Z2239,Z2239⟩,⟨(R u121 Z2977 121),(R (R Z6862 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z711,(R Z4286 u90 90),Z711,Z711⟩,⟨Z1507,Z5037,Z1507,Z1507⟩,⟨(R u47 Z2421 47),Z5974,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3331,(R Z7098 u95 95),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R (R Z7187 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z753 u111 111),Z4396,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u96 Z1644 96),(R Z5057 u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2560,Z6058,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z202 65),Z3651,(R (R Z7566 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u4 Z980 4),Z4678,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5293,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2735 53),Z6362,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3882,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1124,(R (R Z4798 u78 78) u90 90),Z1124,Z1124⟩,⟨(R u57 (R u45 Z2102 45) 57),Z5556,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R (R Z2884 u40 40) u64 64),Z6713,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u45 Z603 45),Z4112,(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1311,Z4932,Z1311,Z1311⟩,⟨(R u106 Z2284 106),Z5809,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3052,Z6920,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3470,Z7302,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 Z792 96),Z4492,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1706,Z5134,Z1706,Z1706⟩,⟨Z2635,Z6142,Z2635,Z2635⟩⟩,⟨⟨Z250,Z3756,(R Z7688 u95 95),Z250⟩,⟨(R u68 Z1016 68),Z4722,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1933,(R Z5336 u90 90),Z1933,Z1933⟩,⟨(R u117 Z2752 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z436,(R (R Z3988 u78 78) u90 90),Z436,Z436⟩,⟨Z1167,(R Z4852 u78 78),Z1167,Z1167⟩,⟨(R u106 Z2178 106),Z5673,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2928 57),Z6749,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z655,Z4174,Z655,Z655⟩,⟨(R (R Z1415 u27 27) u32 32),Z4974,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u45 Z2358 45),Z5847,(R u45 Z2358 45),(R u45 Z2358 45)⟩,⟨(R Z3104 u128 128),(R (R Z6981 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3540,Z7390,(R u68 (R u65 Z118 65) 68)⟩,⟨Z879,Z4546,Z879,Z879⟩,⟨Z1765,Z5177,Z1765,Z1765⟩,⟨Z2675,(R (R Z6230 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z303,Z3805,(R (R (R Z7796 u64 64) u95 95) u128 128),Z303⟩,⟨(R u117 Z1065 117),(R Z4747 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,(R Z5398 u90 90),Z1977,Z1977⟩,⟨(R u117 Z2784 117),Z6518,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4038 u78 78),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u96 Z1210 96),(R Z4886 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u47 Z2200 47),Z5699,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u121 Z2944 121),(R Z6797 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z671,Z4230,Z671,Z671⟩,⟨(R Z1472 u61 61),Z5008,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u47 Z2409 47),Z5867,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3209,(R (R Z7052 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3595,(R (R Z7488 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R Z938 u27 27),Z4618,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1816,Z5226,Z1816,Z1816⟩,⟨Z2706,Z6302,Z2706,Z2706⟩⟩,⟨⟨Z334,Z3858,Z334,Z334⟩,⟨Z1102,(R Z4775 u78 78),Z1102,Z1102⟩,⟨(R u104 Z2067 104),(R Z5415 u90 90),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u53 Z2822 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4068,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u57 Z1253 57),(R Z4903 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2247,Z5737,Z2247,Z2247⟩,⟨(R u57 Z3000 57),(R (R Z6880 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u47 Z715 47),(R Z4292 u90 90),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1517,Z5041,Z1517,Z1517⟩,⟨(R u47 Z2461 47),Z5990,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3352,(R (R Z7127 u64 64) u128 128),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,(R (R Z7201 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R (R Z757 u95 95) u111 111),Z4406,(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5074 u90 90),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2584,Z6094,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z212 65),Z3725,(R (R (R Z7604 u64 64) u95 95) u128 128),(R u65 Z212 65)⟩,⟨(R u4 Z987 4),Z4690,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5297,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2739 117),Z6394,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3886,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1128,(R Z4819 u78 78),Z1128,Z1128⟩,⟨(R u121 Z2123 121),Z5568,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2901 104),Z6721,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u45 Z619 45),Z4120,(R u45 Z619 45),(R u45 Z619 45)⟩,⟨(R u91 Z1377 91),Z4936,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u47 (R u45 Z2299 45) 47),Z5813,(R u47 (R u45 Z2299 45) 47),(R u47 (R u45 Z2299 45) 47)⟩,⟨(R Z3075 u64 64),(R (R Z6931 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3493,Z7318,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z806 u78 78),Z4502,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1734 u42 42),Z5141,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2648,(R (R Z6166 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨Z257,Z3776,Z7723,Z257⟩,⟨(R u53 Z1030 53),Z4730,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1948 u40 40),(R Z5356 u90 90),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2756 53),(R Z6457 u95 95),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z461,(R Z4014 u78 78),Z461,Z461⟩,⟨(R Z1179 u95 95),(R Z4857 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2183 106),Z5677,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2932 121),Z6769,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z659,(R Z4190 u90 90),Z659,Z659⟩,⟨(R u96 (R u91 Z1426 91) 96),Z4978,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u106 Z2385 106),Z5851,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3158,(R (R Z7000 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3563,(R (R Z7410 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z888,Z4596,Z888,Z888⟩,⟨Z1789,Z5188,Z1789,Z1789⟩,⟨Z2690,Z6242,Z2690,Z2690⟩⟩,⟨⟨Z315,Z3823,(R (R Z7829 u64 64) u128 128),Z315⟩,⟨Z1076,(R (R Z4752 u78 78) u90 90),Z1076,Z1076⟩,⟨(R u104 Z2009 104),(R Z5402 u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2788 117),Z6552,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z532,(R Z4044 u78 78),Z532,Z532⟩,⟨(R u96 Z1217 96),(R Z4890 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2223,Z5707,Z2223,Z2223⟩,⟨(R u57 Z2948 57),Z6827,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z677,Z4246,Z677,Z677⟩,⟨(R Z1495 u95 95),Z5022,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u47 (R u45 Z2413 45) 47),Z5871,(R u47 (R u45 Z2413 45) 47),(R u47 (R u45 Z2413 45) 47)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7067 u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3609,Z7510,(R u68 Z167 68)⟩,⟨(R u91 Z945 91),Z4652,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1828 4),Z5249,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2713,Z6318,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z345 4),Z3862,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1108,(R Z4780 u78 78),Z1108,Z1108⟩,⟨(R u104 Z2072 104),Z5525,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u117 Z2836 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4087,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4912,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2268 u42 42),Z5749,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3011 57),Z6891,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z719,(R Z4303 u90 90),Z719,Z719⟩,⟨(R u96 Z1528 96),Z5045,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2493,Z6010,Z2493,Z2493⟩,⟨Z3359,(R (R Z7136 u64 64) u128 128),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R (R Z7157 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u47 Z724 47),Z4374,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1567,Z5050,Z1567,Z1567⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6028 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3635,(R (R Z7530 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u91 Z958 91),Z4666,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5278,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2718,Z6342,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z366 68),Z3875,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1116,(R (R Z4788 u78 78) u90 90),Z1116,Z1116⟩,⟨(R u104 Z2079 104),Z5533,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u117 Z2847 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4098,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1299,Z4919,Z1299,Z1299⟩,⟨Z2274,Z5798,Z2274,Z2274⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6901,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3428,(R Z7261 u95 95),(R u65 Z29 65)⟩,⟨(R Z779 u32 32),Z4416,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1659,(R Z5087 u90 90),Z1659,Z1659⟩,⟨Z2608,Z6110,Z2608,Z2608⟩⟩,⟨⟨Z225,Z3732,(R (R Z7651 u64 64) u128 128),Z225⟩,⟨(R u68 Z1004 68),Z4706,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),Z5306,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),Z6412,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3978 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1135,(R Z4825 u78 78),Z1135,Z1135⟩,⟨(R u106 Z2167 106),Z5580,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2917 57),Z6733,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4134,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z4949 u90 90),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R (R u45 Z2320 45) u61 61),Z5839,(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,⟨Z3094,(R (R Z6945 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3503,Z7343,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z843 65),Z4520,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,Z5161,Z1744,Z1744⟩,⟨Z2661,Z6182,Z2661,Z2661⟩⟩,⟨⟨Z277,Z3784,(R (R Z7747 u64 64) u128 128),Z277⟩,⟨(R u53 Z1043 53),(R Z4737 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u104 Z1961 104),(R Z5383 u90 90),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2761 53),Z6486,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4028 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1189,(R Z4872 u78 78),Z1189,Z1189⟩,⟨(R u106 Z2188 106),Z5691,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2937 121),Z6781,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z664,Z4212,Z664,Z664⟩,⟨(R u96 Z1439 96),Z4999,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u47 (R u45 Z2402 45) 47),Z5859,(R u47 (R u45 Z2402 45) 47),(R u47 (R u45 Z2402 45) 47)⟩,⟨(R Z3183 u61 61),(R (R Z7021 u64 64) u128 128),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3585,(R (R Z7452 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R Z911 u90 90),Z4606,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1802,(R Z5194 u90 90),Z1802,Z1802⟩,⟨Z2698,Z6274,Z2698,Z2698⟩⟩,⟨⟨Z323,Z3830,Z323,Z323⟩,⟨Z1092,(R Z4764 u78 78),Z1092,Z1092⟩,⟨(R u104 Z2059 104),(R Z5407 u90 90),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u53 Z2809 53),(R Z6582 u95 95),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4050,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1226 96),(R Z4896 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2236 u111 111),Z5722,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2973 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z708,(R Z4266 u90 90),Z708,Z708⟩,⟨Z1500,Z5027,Z1500,Z1500⟩,⟨(R u47 Z2418 47),Z5965,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3319,(R Z7086 u95 95),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3386,Z7178,(R u1 Z14 1)⟩,⟨Z736,Z4386,Z736,Z736⟩,⟨(R (R Z1574 u27 27) u32 32),Z5054,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6046,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3644,Z7550,(R u1 Z176 1)⟩,⟨(R u4 Z973 4),Z4672,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z5283,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z6350,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3879,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1121,(R (R Z4795 u78 78) u90 90),Z1121,Z1121⟩,⟨Z2083,Z5552,Z2083,Z2083⟩,⟨(R Z2881 u64 64),(R (R Z6700 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z595,Z4109,Z595,Z595⟩,⟨Z1305,Z4926,Z1305,Z1305⟩,⟨(R u106 Z2280 106),Z5806,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z3039 121),(R (R Z6916 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3451,(R (R Z7292 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R Z783 u32 32),Z4478,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1694 65),Z5114,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z6126,Z2613,Z2613⟩⟩,⟨⟨Z243,Z3738,(R (R Z7681 u64 64) u128 128),Z243⟩,⟨(R u68 Z1012 68),Z4718,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z5312,Z1924,Z1924⟩,⟨(R u117 Z2749 117),Z6430,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3985 u78 78) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1158,(R Z4847 u78 78),Z1158,Z1158⟩,⟨(R u106 Z2175 106),Z5586,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2922 57),Z6740,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4162,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1394,Z4970,Z1394,Z1394⟩,⟨(R u45 Z2352 45),Z5844,(R u45 Z2352 45),(R u45 Z2352 45)⟩,⟨(R Z3101 u128 128),(R (R Z6970 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3530,(R (R Z7361 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z859,Z4538,Z859,Z859⟩,⟨(R u106 Z1752 106),Z5172,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2667,Z6214,Z2667,Z2667⟩⟩,⟨⟨Z291,Z3800,(R (R Z7768 u64 64) u128 128),Z291⟩,⟨(R u117 Z1059 117),(R Z4744 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 Z1965 104),(R Z5388 u90 90),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2781 117),Z6494,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4034 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1207 u32 32),(R Z4883 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u47 Z2194 47),Z5695,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2941 121),Z6789,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z668,Z4220,Z668,Z668⟩,⟨(R Z1469 u61 61),Z5005,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u47 Z2406 47),Z5864,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3206 u128 128),Z7038,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3591,(R (R Z7473 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R Z916 u90 90),Z4614,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1813,(R Z5207 u90 90),Z1813,Z1813⟩,⟨Z2703,(R (R Z6292 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨Z330,Z3837,Z330,Z330⟩,⟨Z1098,(R (R Z4768 u78 78) u90 90),Z1098,Z1098⟩,⟨(R u104 Z2064 104),(R Z5412 u90 90),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u53 Z2819 53),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4058 u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u57 Z1242 57),(R Z4900 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2240 u111 111),Z5734,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z6868 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u47 Z712 47),(R Z4288 u90 90),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1508,Z5038,Z1508,Z1508⟩,⟨Z2454,Z5978,Z2454,Z2454⟩,⟨Z3337,(R (R Z7106 u64 64) u128 128),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3415,Z7192,(R u65 Z20 65)⟩,⟨(R (R Z754 u95 95) u111 111),Z4398,(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨(R u96 Z1646 96),Z5064,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2576,Z6074,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z206 65),Z3672,(R (R Z7577 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u4 Z982 4),Z4682,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z5294,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6366 u95 95),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z387,Z3883,Z387,Z387⟩,⟨Z1125,(R Z4814 u78 78),Z1125,Z1125⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5557,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u104 Z2891 104),Z6716,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u45 Z609 45),Z4114,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1313,Z4933,Z1313,Z1313⟩,⟨Z2285,Z5810,Z2285,Z2285⟩,⟨Z3072,Z6922,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3471,Z7303,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 Z794 96),Z4494,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1712,Z5135,Z1712,Z1712⟩,⟨Z2639,Z6153,Z2639,Z2639⟩⟩,⟨⟨Z251,Z3759,(R (R Z7696 u64 64) u128 128),Z251⟩,⟨Z1018,Z4724,Z1018,Z1018⟩,⟨Z1942,(R Z5338 u90 90),Z1942,Z1942⟩,⟨Z2753,(R (R Z6448 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z440,(R Z3994 u78 78),Z440,Z440⟩,⟨(R Z1176 u95 95),(R Z4853 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2180 106),Z5674,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6760,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z656,Z4178,Z656,Z656⟩,⟨(R (R Z1419 u27 27) u32 32),Z4975,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2362,Z5848,Z2362,Z2362⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6990,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3545,(R (R Z7391 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z882,Z4550,Z882,Z882⟩,⟨Z1782,Z5182,Z1782,Z1782⟩,⟨Z2677,(R (R Z6232 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z304,Z3806,(R (R Z7802 u64 64) u128 128),Z304⟩,⟨(R u117 Z1067 117),(R Z4748 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u47 Z1995 47),(R Z5399 u90 90),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2785 117),Z6526,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z526,(R Z4039 u78 78),Z526,Z526⟩,⟨Z1212,(R Z4887 u78 78),Z1212,Z1212⟩,⟨(R u47 Z2207 47),Z5701,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2945 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z672,Z4234,Z672,Z672⟩,⟨(R Z1473 u61 61),Z5009,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u47 Z2410 47),Z5868,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3211,Z7053,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3596,(R (R Z7500 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z940,Z4619,Z940,Z940⟩,⟨Z1818,Z5228,Z1818,Z1818⟩,⟨Z2707,Z6306,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z335 4),Z3859,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1103,(R Z4777 u78 78),Z1103,Z1103⟩,⟨(R u104 Z2068 104),(R Z5416 u90 90),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u117 Z2833 117),Z6634,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4078,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u57 Z1254 57),(R Z4905 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2248,Z5742,Z2248,Z2248⟩,⟨(R u57 Z3001 57),(R (R Z6883 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z716,(R Z4294 u90 90),Z716,Z716⟩,⟨Z1518,Z5042,Z1518,Z1518⟩,⟨Z2467,Z5992,Z2467,Z2467⟩,⟨Z3353,(R Z7128 u95 95),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,(R (R Z7214 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z758,Z4408,Z758,Z758⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5079 u90 90),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2585,(R (R Z6098 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z213 65),Z3726,(R (R Z7632 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u4 Z989 4),Z4692,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5298,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2740 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3907,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1129,(R Z4820 u78 78),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z5569,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2904 104),(R Z6722 u95 95),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z620,Z4122,Z620,Z620⟩,⟨(R u91 Z1381 91),(R Z4938 u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u45 Z2302 45),Z5814,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3076,Z6934,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3495,(R (R Z7319 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u1 Z814 1),Z4504,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,Z5147,Z1735,Z1735⟩,⟨Z2649,(R (R Z6168 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z264,Z3778,(R (R Z7729 u64 64) u128 128),Z264⟩,⟨(R u53 Z1032 53),Z4732,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1949,(R Z5362 u90 90),Z1949,Z1949⟩,⟨(R u53 Z2757 53),(R Z6458 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4022 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1180 u95 95),(R Z4858 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2184 106),Z5678,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2933 121),Z6774,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z660,(R Z4192 u90 90),Z660,Z660⟩,⟨(R u96 (R u91 Z1427 91) 96),Z4991,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u106 Z2386 106),Z5852,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7005 u95 95),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3566,(R (R Z7433 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z890,Z4598,Z890,Z890⟩,⟨Z1790,Z5189,Z1790,Z1790⟩,⟨Z2693,Z6246,Z2693,Z2693⟩⟩,⟨⟨Z316,Z3826,(R (R Z7832 u64 64) u128 128),Z316⟩,⟨Z1082,(R Z4754 u78 78),Z1082,Z1082⟩,⟨(R u104 Z2010 104),(R Z5403 u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2789 117),Z6554,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4045 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1219 96),(R Z4891 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2224,Z5718,Z2224,Z2224⟩,⟨(R u57 Z2950 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z678,Z4248,Z678,Z678⟩,⟨(R Z1496 u95 95),Z5023,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u47 (R u45 Z2414 45) 47),Z5872,(R u47 (R u45 Z2414 45) 47),(R u47 (R u45 Z2414 45) 47)⟩,⟨(R (R Z3259 u95 95) u128 128),Z7072,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3611,(R (R Z7511 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u91 Z948 91),Z4654,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1833 4),Z5257,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2714,Z6322,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z346 4),Z3866,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1110,(R Z4781 u78 78),Z1110,Z1110⟩,⟨(R u104 Z2073 104),Z5526,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u117 Z2843 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4088,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 Z1279 121),Z4914,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2269 106),Z5751,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3013 57),(R Z6892 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u47 Z720 47),(R Z4306 u90 90),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u96 Z1530 96),Z5046,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u104 Z2495 104),Z6013,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3372,(R Z7141 u95 95),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3382,(R (R Z7169 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u47 Z725 47),Z4376,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1568,Z5051,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6030,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3637,(R Z7537 u95 95),(R u68 Z173 68)⟩,⟨(R u91 Z961 91),Z4668,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1853 68),Z5280,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),(R (R Z6345 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3876,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1118,(R (R Z4790 u78 78) u90 90),Z1118,Z1118⟩,⟨(R u104 Z2080 104),Z5535,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u117 Z2848 117),Z6694,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4102,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1300,Z4920,Z1300,Z1300⟩,⟨Z2275,Z5799,Z2275,Z2275⟩,⟨(R u121 Z3036 121),Z6902,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3430,(R (R (R Z7264 u64 64) u95 95) u128 128),(R u65 Z30 65)⟩,⟨Z780,Z4418,Z780,Z780⟩,⟨(R u1 Z1663 1),Z5111,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,Z6114,Z2609,Z2609⟩⟩,⟨⟨Z228,Z3733,(R (R (R Z7659 u64 64) u95 95) u128 128),Z228⟩,⟨(R u68 Z1006 68),Z4708,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),Z5309,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),(R Z6414 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3980 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1137,(R Z4840 u78 78),Z1137,Z1137⟩,⟨(R u106 Z2169 106),Z5582,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2918 57),Z6736,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4142,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u91 Z1391 91),(R Z4950 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2348,Z5840,Z2348,Z2348⟩,⟨Z3098,Z6957,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3505,Z7354,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z845 65),Z4526,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1746 106),Z5162,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2663,Z6184,Z2663,Z2663⟩⟩,⟨⟨(R Z279 u78 78),Z3786,(R (R Z7753 u64 64) u128 128),(R Z279 u78 78)⟩,⟨(R u117 Z1053 117),(R Z4739 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 Z1962 104),(R Z5385 u90 90),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2762 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z493,(R Z4030 u78 78),Z493,Z493⟩,⟨Z1192,(R Z4873 u78 78),Z1192,Z1192⟩,⟨Z2189,Z5692,Z2189,Z2189⟩,⟨(R u121 Z2938 121),Z6783,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z665,Z4217,Z665,Z665⟩,⟨Z1447,Z5000,Z1447,Z1447⟩,⟨(R u47 (R u45 Z2403 45) 47),Z5860,(R u47 (R u45 Z2403 45) 47),(R u47 (R u45 Z2403 45) 47)⟩,⟨Z3203,(R (R Z7030 u64 64) u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3586,(R Z7457 u95 95),(R u4 Z157 4)⟩,⟨Z913,Z4610,Z913,Z913⟩,⟨Z1803,(R Z5199 u90 90),Z1803,Z1803⟩,⟨Z2699,Z6278,Z2699,Z2699⟩⟩,⟨⟨Z327,Z3831,Z327,Z327⟩,⟨Z1093,(R Z4765 u78 78),Z1093,Z1093⟩,⟨(R u104 Z2060 104),(R Z5408 u90 90),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u53 Z2810 53),(R Z6586 u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4052,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1228 96),(R Z4897 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2237 u111 111),Z5723,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2974 121),(R Z6852 u95 95),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u47 Z709 47),(R Z4270 u90 90),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1505,Z5028,Z1505,Z1505⟩,⟨(R u47 Z2419 47),Z5966,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3321,Z7093,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R Z7179 u95 95),(R u1 Z15 1)⟩,⟨Z742,Z4388,Z742,Z742⟩,⟨(R (R Z1578 u27 27) u32 32),Z5055,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6050,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3647,(R (R Z7560 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u4 Z976 4),Z4674,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z5284,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),Z6354,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3880,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1122,(R (R Z4796 u78 78) u90 90),Z1122,Z1122⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5554,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R Z2882 u40 40),(R (R Z6710 u64 64) u128 128),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z599,Z4110,Z599,Z599⟩,⟨Z1307,Z4928,Z1307,Z1307⟩,⟨(R u106 Z2281 106),Z5807,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6917,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,Z7297,(R u65 Z34 65)⟩,⟨(R Z784 u32 32),Z4486,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1698 65),Z5127,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z6130,Z2623,Z2623⟩⟩,⟨⟨Z248,Z3739,(R (R Z7684 u64 64) u128 128),Z248⟩,⟨(R u68 Z1013 68),Z4719,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1929,(R Z5331 u90 90),Z1929,Z1929⟩,⟨(R u117 Z2750 117),Z6434,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3986 u78 78) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1161,(R Z4848 u78 78),Z1161,Z1161⟩,⟨(R u106 Z2176 106),Z5654,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2926 57),Z6744,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z653,Z4166,Z653,Z653⟩,⟨Z1409,Z4972,Z1409,Z1409⟩,⟨(R u45 Z2356 45),Z5845,(R u45 Z2356 45),(R u45 Z2356 45)⟩,⟨Z3102,(R Z6973 u95 95),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3531,(R (R (R Z7369 u64 64) u95 95) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z864,Z4540,Z864,Z864⟩,⟨(R u106 Z1755 106),Z5175,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2668,Z6218,Z2668,Z2668⟩⟩,⟨⟨Z301,Z3801,(R (R (R Z7790 u64 64) u95 95) u128 128),Z301⟩,⟨(R u117 Z1062 117),(R Z4745 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z1966 104),(R Z5389 u90 90),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2782 117),Z6496,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4035 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1208 u32 32),(R Z4884 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u47 Z2196 47),Z5697,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2942 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z669,Z4226,Z669,Z669⟩,⟨(R Z1470 u61 61),Z5006,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u47 Z2407 47),Z5865,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R Z3207 u128 128),(R Z7044 u95 95),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3593,(R (R Z7482 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z917,Z4615,Z917,Z917⟩,⟨Z1814,Z5223,Z1814,Z1814⟩,⟨Z2704,Z6294,Z2704,Z2704⟩⟩,⟨⟨Z332,Z3839,Z332,Z332⟩,⟨Z1100,(R Z4770 u78 78),Z1100,Z1100⟩,⟨(R u104 Z2065 104),(R Z5413 u90 90),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u53 Z2820 53),Z6602,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4060 u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u57 Z1244 57),(R Z4901 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2241 u111 111),Z5735,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z6877 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z713,(R Z4290 u90 90),Z713,Z713⟩,⟨Z1509,Z5039,Z1509,Z1509⟩,⟨(R u47 Z2455 47),Z5982,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3341,(R (R Z7117 u64 64) u128 128),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R Z7193 u95 95),(R u65 Z21 65)⟩,⟨(R (R Z755 u95 95) u111 111),Z4402,(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨(R u96 Z1649 96),Z5070,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2581,Z6082,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z207 65),Z3675,(R (R Z7587 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u4 Z984 4),Z4683,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,Z5295,Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z6374,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1126,(R Z4815 u78 78),Z1126,Z1126⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5558,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u104 Z2895 104),Z6718,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u45 Z615 45),Z4116,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u91 Z1370 91),Z4934,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2287,Z5811,Z2287,Z2287⟩,⟨(R Z3073 u64 64),(R Z6923 u95 95),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3472,(R (R Z7306 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 Z803 96),Z4496,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1718,Z5137,Z1718,Z1718⟩,⟨Z2645,Z6154,Z2645,Z2645⟩⟩,⟨⟨Z253,Z3763,(R (R (R Z7704 u64 64) u95 95) u128 128),Z253⟩,⟨Z1023,Z4726,Z1023,Z1023⟩,⟨(R Z1945 u40 40),(R Z5339 u90 90),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2754 53),Z6450,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z446,(R Z3996 u78 78),Z446,Z446⟩,⟨(R Z1177 u95 95),(R Z4854 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2181 106),Z5675,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2930 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z657,Z4182,Z657,Z657⟩,⟨(R Z1420 u32 32),Z4976,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2364,Z5849,Z2364,Z2364⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6991 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3546,(R (R Z7394 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z885,Z4552,Z885,Z885⟩,⟨Z1787,Z5184,Z1787,Z1787⟩,⟨Z2683,Z6234,Z2683,Z2683⟩⟩,⟨⟨Z307,Z3808,(R (R Z7814 u64 64) u128 128),Z307⟩,⟨(R u117 Z1069 117),(R Z4749 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2004 104),(R Z5400 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2786 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4040 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1213 96),(R Z4888 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2217,Z5704,Z2217,Z2217⟩,⟨Z2946,(R Z6809 u95 95),Z2946,Z2946⟩⟩,⟨⟨Z675,Z4238,Z675,Z675⟩,⟨Z1479,Z5010,Z1479,Z1479⟩,⟨(R u47 Z2411 47),Z5869,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨(R u47 Z3230 47),Z7058,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3606,Z7502,(R u68 Z165 68)⟩,⟨(R Z941 u27 27),Z4620,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1822 4),Z5233,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2709,Z6312,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z339 4),Z3860,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1105,(R Z4778 u78 78),Z1105,Z1105⟩,⟨(R u104 Z2070 104),(R Z5417 u90 90),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u117 Z2834 117),Z6638,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4080,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4907,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2264 u42 42),Z5746,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3002 57),Z6886,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z717,(R Z4298 u90 90),Z717,Z717⟩,⟨Z1519,Z5043,Z1519,Z1519⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z5994 u95 95),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3355,Z7133,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,(R (R Z7237 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z762,Z4410,Z762,Z762⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5081 u90 90),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2598,(R (R Z6100 u64 64) u128 128),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z214 65),Z3727,(R (R Z7642 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u4 Z990 4),Z4694,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5301,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u117 Z2741 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3967,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1130,(R Z4822 u78 78),Z1130,Z1130⟩,⟨(R u106 Z2163 106),Z5570,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2907 u128 128),Z6727,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z637,(R Z4126 u90 90),Z637,Z637⟩,⟨(R u91 Z1387 91),(R Z4941 u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u45 Z2304 45),Z5815,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3086,Z6936,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3498,(R Z7323 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u1 Z823 1),Z4506,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1736 u42 42),Z5158,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2658,Z6170,Z2658,Z2658⟩⟩,⟨⟨Z270,Z3780,(R Z7733 u95 95),Z270⟩,⟨(R u53 Z1033 53),(R Z4733 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1950 u40 40),(R Z5364 u90 90),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u53 Z2758 53),Z6466,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4024 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1181 u95 95),(R Z4869 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2185 106),Z5679,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2934 121),Z6775,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z661,Z4198,Z661,Z661⟩,⟨(R u91 Z1429 91),Z4993,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,Z5855,Z2388,Z2388⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7007 u95 95),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3568,(R (R Z7443 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z894,Z4600,Z894,Z894⟩,⟨Z1796,Z5190,Z1796,Z1796⟩,⟨Z2694,Z6256,Z2694,Z2694⟩⟩,⟨⟨Z317,Z3827,(R (R Z7845 u64 64) u128 128),Z317⟩,⟨Z1087,(R Z4757 u78 78),Z1087,Z1087⟩,⟨(R u104 Z2013 104),(R Z5404 u90 90),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2806,Z6562,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z538 91),(R Z4046 u78 78),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u96 Z1222 96),(R Z4893 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2225,Z5719,Z2225,Z2225⟩,⟨(R u57 Z2951 57),(R (R Z6838 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z705,Z4250,Z705,Z705⟩,⟨(R Z1497 u95 95),Z5024,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u47 (R u45 Z2415 45) 47),Z5954,(R u47 (R u45 Z2415 45) 47),(R u47 (R u45 Z2415 45) 47)⟩,⟨(R (R (R Z3260 u95 95) u111 111) u128 128),(R Z7073 u95 95),(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R (R Z3260 u95 95) u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3613,(R Z7513 u95 95),(R u68 Z169 68)⟩,⟨(R u91 Z952 91),Z4658,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1834 4),Z5259,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2715,Z6330,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z351 4),Z3868,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1113,(R Z4782 u78 78),Z1113,Z1113⟩,⟨(R u104 Z2076 104),Z5528,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u117 Z2844 117),Z6674,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4094,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 Z1280 121),Z4915,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2270 106),Z5752,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3026 121),Z6897,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u47 Z721 47),(R Z4308 u90 90),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1535,Z5047,Z1535,Z1535⟩,⟨(R u104 Z2498 104),Z6014,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3373,(R (R (R Z7144 u64 64) u95 95) u128 128),Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37736 ok37736)
