import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s29064 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 94566925828126) (lf 286725) (lf 286725)) (node (lf 11611234467) (lf 918829986595848222) (lf 11611234467) (lf 11611234467)) (node (lf 8117504253868195217548) (lf 9372062984415078187066) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859763) (lf 990895281510252556) (lf 1859763) (lf 1859763))) (node (node (lf 11476770955) (lf 1135006071070359604) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 9150368781461153497132) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419007622332438) (lf 9372081021903331885156) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1148555360443678942) (lf 936833394820726804) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12147957909) (lf 126452763590758) (lf 12147957909) (lf 12147957909)) (node (lf 12416639157) (lf 7527109347266800336942) (lf 12416639157) (lf 12416639157)) (node (lf 1876195) (lf 124809469149206) (lf 1876195) (lf 1876195)) (node (lf 3457327) (lf 936852086652895254) (lf 3457327) (lf 3457327))) (node (node (lf 11208532131) (lf 918834384642424860) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 1035926877858742324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859787) (lf 124809335308356) (lf 1859787) (lf 1859787)) (node (lf 3539301) (lf 6789194543922755797030) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597579) (lf 7516438535) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 918834384642424862) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609439694991) (lf 9371927886321861476428) (lf 122609439694991) (lf 122609439694991)) (node (lf 7986798679) (lf 7305586271203111387150) (lf 7986798679) (lf 7986798679))) (node (node (lf 918813498284261508) (lf 1144014369970962486) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 9371765739143089799212) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 1022413881831981068) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3383707) (lf 990893083023835156) (lf 3383707) (lf 3383707))) (node (node (lf 3825410071) (lf 1144052852877934716) (lf 3825410071) (lf 3825410071)) (node (lf 11585104749883086422042) (lf 8412697177994545545262) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 108203214782563847118798918) (lf 1022408385884373028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506487) (lf 6936714446720102334490) (lf 3506487) (lf 3506487))) (node (node (lf 125906229502117) (lf 1117004865827602460) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 7896125297933001785398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315497005) (lf 5682236762817187397644) (lf 7315497005) (lf 7315497005)) (node (lf 3539313) (lf 936856486444302384) (lf 3539313) (lf 3539313)))) (node (node (node (lf 319495) (lf 1026915279751708679) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 113257214492702) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912791167120) (lf 1135020364117442638) (lf 114912791167120) (lf 114912791167120)) (node (lf 136905775456441) (lf 6789149494732342476814) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3288473615) (lf 1144016568389681157) (lf 3288473615) (lf 3288473615)) (node (lf 846777897163571348) (lf 927836088755142700) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12765696388194831515674) (lf 1022418280012775438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227925) (lf 122060555845652) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 783720896249823260) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570810909) (lf 9150404814656219037748) (lf 68723570810909) (lf 68723570810909)) (node (lf 108807751456828358694338600) (lf 1044959919260631078) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195205) (lf 990895282449776666) (lf 3195205) (lf 3195205))) (node (node (lf 8486285992611741450374) (lf 1135026961187029020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 9150611981338590085174) (lf 15638077641) (lf 15638077641)) (node (lf 8523735119) (lf 5682272791614206427148) (lf 8523735119) (lf 8523735119)) (node (lf 3383707) (lf 118761216049220) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253509) (lf 95666438012974) (lf 1253509) (lf 1253509)) (node (lf 11745452175) (lf 1135033558256893982) (lf 11745452175) (lf 11745452175)) (node (lf 14832787605) (lf 9371972930014716657754) (lf 14832787605) (lf 14832787605)) (node (lf 2072701) (lf 122060287361038) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 1144031962022789206) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 1144008871808729132) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353229) (lf 846758100450377748) (lf 16980353229) (lf 16980353229)) (node (lf 3195173) (lf 990882088041611286) (lf 3195173) (lf 3195173))) (node (node (lf 1946329101) (lf 95665028186140) (lf 1946329101) (lf 1946329101)) (node (lf 2089143) (lf 9150503893848021368884) (lf 2089143) (lf 2089143)) (node (lf 892971) (lf 882808887701962812) (lf 892971) (lf 892971)) (node (lf 3424599) (lf 6789194542823244169252) (lf 3424599) (lf 3424599))) (node (node (lf 11879653543) (lf 1144052852273938460) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 963872582355566650) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 8559982881516640485388) (lf 958547) (lf 958547)) (lf 112159112134684)))) (node (node (node (node (lf 286739) (lf 98965106622494) (lf 286739) (lf 286739)) (node (lf 12550758563) (lf 1035923578652311582) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898083468) (lf 927853680941187148) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121131109) (lf 1044949472155336716) (lf 8121131109) (lf 8121131109))) (node (node (lf 13624270987) (lf 918834388467810358) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 7527082324569524437036) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 9372063008604333998182) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523817073) (lf 8559982885914686996500) (lf 8523817073) (lf 8523817073))) (node (node (lf 84022336846697872777953286) (lf 1135033558861054054) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136901614297257) (lf 9297996778346138517550) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876069) (lf 1022408385213284378) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 936856484699471894) (lf 3211569) (lf 3211569))) (node (node (lf 12013854883) (lf 1135007169977434140) (lf 12013854883) (lf 12013854883)) (node (lf 11953940559313576148996) (lf 1116991671688364084) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1663147) (lf 124809335324742) (lf 1663147) (lf 1663147)) (node (lf 3506535) (lf 936849888703348774) (lf 3506535) (lf 3506535)))) (node (node (node (lf 7158066364012550996100) (lf 138547525812254) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 918836583665713182) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297862) (lf 9371972922318135263308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130791) (lf 8559964868217642598414) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171471) (lf 963872583764852794) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 8043618180232095678508) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384969) (lf 1022424876948422668) (lf 14564384969) (lf 14564384969)) (node (lf 3260681) (lf 990895282047123476) (lf 3260681) (lf 3260681))) (node (node (lf 10268893333) (lf 100059182252060) (lf 10268893333) (lf 10268893333)) (node (lf 12550824091) (lf 1026916380069101614) (lf 12550824091) (lf 12550824091)) (node (lf 131407143297191) (lf 1022420480512458788) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227961) (lf 936839992293244954) (lf 3227961) (lf 3227961))) (node (node (lf 8412526040113556504708) (lf 1035941170838618140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 918834387058524214) (lf 1646665) (lf 1646665)) (node (lf 16980484301) (lf 5682263784414951669772) (lf 16980484301) (lf 16980484301)) (node (lf 3506547) (lf 7305757431078695960632) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1368199) (lf 1116987274648551468) (lf 1368199) (lf 1368199)) (node (lf 26941189349391) (lf 1135024762163740702) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761491) (lf 9150566962934502342742) (lf 1761491) (lf 1761491)) (node (lf 136905708339384) (lf 999895883829346318) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 9731956877) (lf 1026932874152804428) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 9298122878036193493036) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 1022425976594284558) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162391) (lf 6789095455934860443670) (lf 3162391) (lf 3162391))) (node (node (lf 120409073868939) (lf 918828887084204060) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091067) (lf 7896044232040197341236) (lf 16980091067) (lf 16980091067)) (node (lf 136904835915945) (lf 124808529838128) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211591) (lf 936857584479551514) (lf 3211591) (lf 3211591))) (node (node (lf 1384489) (lf 1117018059967332380) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 1144014369366868022) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 990874390789013516) (lf 16040911055) (lf 16040911055)) (node (lf 3506559) (lf 14899937488) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1384593) (lf 1135002772535476270) (lf 1384593) (lf 1384593)) (node (lf 62125695688749) (lf 139646433361950) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564237461) (lf 1117012562409291866) (lf 14564237461) (lf 14564237461)) (node (lf 139104127525053) (lf 6051207677487115059220) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10403111059) (lf 1117012563281772634) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 6862999539014284247086) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202699612367) (lf 124809334915092) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211559) (lf 990883187553255446) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 819754091852234780) (lf 2080595991) (lf 2080595991)) (node (lf 139650460467374) (lf 8486430114392524308532) (lf 139650460467374) (lf 139650460467374)) (node (lf 811051) (lf 114361826566204) (lf 811051) (lf 811051)) (node (lf 3391835) (lf 999895885305741348) (lf 3391835) (lf 3391835))) (node (node (lf 12416524453) (lf 837764092583575582) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 9150566947541339553850) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 999889286625263628) (lf 974899) (lf 974899)) (lf 125353251864604)))) (node (node (node (node (lf 1204357) (lf 113258757996574) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 1144009971319816222) (lf 33538393350181) (lf 33538393350181)) (node (lf 1504262753983447054) (lf 963882477960216652) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7852564533) (lf 5682263785514463297550) (lf 7852564533) (lf 7852564533))) (node (node (lf 42334217805837) (lf 1026920779659116598) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388643) (lf 810742498443296812) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 1144052852273938544) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024121) (lf 972867689397911572) (lf 1024121) (lf 1024121))) (node (node (lf 819738705199775878) (lf 138547391594608) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16711622825) (lf 8412634127599762243630) (lf 16711622825) (lf 16711622825)) (node (lf 130307766132933) (lf 1022420479841370138) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375413) (lf 118761215672342) (lf 3375413) (lf 3375413))) (node (node (lf 55528894275619) (lf 981886979388424220) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 9372062981116543303732) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 15235530960) (lf 8389533805) (lf 8389533805)) (node (lf 3391851) (lf 936857585284857894) (lf 3391851) (lf 3391851)))) (node (node (node (lf 565253) (lf 810742499852582956) (lf 565253) (lf 565253)) (node (lf 130304007577741) (lf 1116994970222805022) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125265038) (lf 1117004865827897420) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114783959) (lf 7231817309306648477710) (lf 17114783959) (lf 17114783959))) (node (node (lf 783705509597364358) (lf 1026922978548154426) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103915996995749) (lf 9371783753541599313964) (lf 103915996995749) (lf 103915996995749)) (node (lf 136903762043033) (lf 124809469067276) (lf 136903762043033) (lf 136903762043033)) (node (lf 3244301) (lf 8560172037099036901396) (lf 3244301) (lf 3244301))) (node (node (lf 14563877013) (lf 117653515780124) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504365) (lf 1135002771931398190) (lf 33539064504365) (lf 33539064504365)) (node (lf 1908841) (lf 1022418281623388198) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 990888685379911706) (lf 3391803) (lf 3391803))) (node (node (lf 30239724199971) (lf 981902372551442460) (lf 30239724199971) (lf 30239724199971)) (node (lf 13490512069) (lf 9298086854736732602422) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 6936642381429482881036) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 122059750834232) (lf 3219847) (lf 3219847)))) (node (node (node (lf 598041) (lf 810743599364210734) (lf 598041) (lf 598041)) (node (lf 11142328842871013457934) (lf 1144034160575987742) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14698602707) (lf 1117010363386036310) (lf 14698602707) (lf 14698602707)) (node (lf 1024123) (lf 8560117990604973473806) (lf 1024123) (lf 1024123))) (node (node (lf 14026940557) (lf 1135019265209892940) (lf 14026940557) (lf 14026940557)) (node (lf 11437512781245968597014) (lf 9298140892434703007788) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9224371956933029675210) (lf 124809469083662) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293463) (lf 936833394954944534) (lf 3293463) (lf 3293463))) (node (node (lf 119859250946186) (lf 1116987273641295900) (lf 119859250946186) (lf 119859250946186)) (node (lf 16980091061) (lf 9150422829054728552500) (lf 16980091061) (lf 16980091061)) (node (lf 1117020816129425576) (lf 1044959919931719728) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490125) (lf 1044949473094860826) (lf 3490125) (lf 3490125))) (node (node (lf 7046766631) (lf 1117019159478976540) (lf 7046766631) (lf 7046766631)) (node (lf 14698520779) (lf 7600977394952135344186) (lf 14698520779) (lf 14698520779)) (node (lf 16040714415) (lf 6789095450437302304780) (lf 16040714415) (lf 16040714415)) (node (lf 94566925828124) (lf 127558248693864) (lf 94566925828124) (lf 94566925828124)))) (node (node (node (lf 1646761) (lf 837768495663366196) (lf 1646761) (lf 1646761)) (node (lf 11216124826914660876304) (lf 6641611587432091074604) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 118761350267028) (lf 9372063002007264231514) (lf 118761350267028) (lf 118761350267028)) (node (lf 1139548160517701820) (lf 990874391325884436) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14161240211) (lf 1035953267681312868) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 810743597954924590) (lf 135801968320663) (lf 135801968320663)) (node (lf 139652943790294) (lf 1022408384944848918) (lf 139652943790294) (lf 139652943790294)) (node (lf 3244331) (lf 936845489583030294) (lf 3244331) (lf 3244331))) (node (node (lf 1288046537603203086) (lf 981883680853491740) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12685090993) (lf 8486484157588052852788) (lf 12685090993) (lf 12685090993)) (node (lf 1941731) (lf 120958896332860) (lf 1941731) (lf 1941731)) (node (lf 3539291) (lf 990893084097576996) (lf 3539291) (lf 3539291))) (node (node (lf 15637881001) (lf 981879282806915102) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 9150611983537613340730) (lf 114912724033677) (lf 114912724033677)) (node (lf 111830139851395718072385586) (lf 936845488911941644) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 8926396444)))) (node (node (node (node (lf 1204359) (lf 125353386082334) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 98963563118622) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858267791) (lf 8412697194487219961932) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147447) (lf 6124994650483552600078) (lf 8121147447) (lf 8121147447))) (node (node (lf 112709673787531) (lf 1116992772072472630) (lf 112709673787531) (lf 112709673787531)) (node (lf 6863008549520194945170) (lf 7527091331768779194412) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976533143) (lf 1022398488668962828) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227907) (lf 990888684977258516) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 1135043454465704056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11585104750433446281258) (lf 9371864819434403758126) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1044961022799544484) (lf 124809066528794) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522869) (lf 120960775798806) (lf 3522869) (lf 3522869))) (node (node (lf 88255274414891845003001860) (lf 1116994970222805020) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 9150422830154240180278) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693645) (lf 127558584303720) (lf 7315693645) (lf 7315693645)) (node (lf 3285391) (lf 990893084902883376) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1613957) (lf 918828890909671468) (lf 1613957) (lf 1613957)) (node (lf 130304812884109) (lf 1035940071326973982) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912791199944) (lf 963883577471844430) (lf 114912791199944) (lf 114912791199944)) (node (lf 16577650871) (lf 8559982882616152113166) (lf 16577650871) (lf 16577650871))) (node (node (lf 927837190347636870) (lf 1116994971095728186) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103916265447573) (lf 9298077842039919706156) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 1022401787338113038) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 120960238911508) (lf 3211535) (lf 3211535))) (node (node (lf 17044376608787) (lf 7516438556) (lf 17044376608787) (lf 17044376608787)) (node (lf 68723570860077) (lf 9372080992216517935150) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642343) (lf 1022425978204897318) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522875) (lf 936849887898042394) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120682653817520134) (lf 1144031961552699420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 9298140897932261146678) (lf 14027399365) (lf 14027399365)) (node (lf 7584210991) (lf 972858892767887372) (lf 7584210991) (lf 7584210991)) (node (lf 3473789) (lf 120960239239228) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1253511) (lf 927837189810274350) (lf 1253511) (lf 1253511)) (node (lf 11879702695) (lf 1135032458745249822) (lf 11879702695) (lf 11879702695)) (node (lf 14832836819) (lf 9372081014206750490710) (lf 14832836819) (lf 14832836819)) (node (lf 2072827) (lf 8560136005003482988558) (lf 2072827) (lf 2072827))) (node (node (lf 1543675923) (lf 1135020364721520718) (lf 1543675923) (lf 1543675923)) (node (lf 12416639143) (lf 9150611975841031946284) (lf 12416639143) (lf 12416639143)) (node (lf 9224371956382669815962) (lf 1022407285298987028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178785) (lf 6493992586751244533782) (lf 3178785) (lf 3178785))) (node (node (lf 1946378253) (lf 837765192095219740) (lf 1946378253) (lf 1946378253)) (node (lf 1532087) (lf 8043699249423435006004) (lf 1532087) (lf 1532087)) (node (lf 1117020815994978472) (lf 124808529903672) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3440975) (lf 1044957169676255258) (lf 3440975) (lf 3440975))) (node (node (lf 3825606697) (lf 138546787516444) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 918836586081779770) (lf 13893197963) (lf 13893197963)) (node (lf 7584161841) (lf 936833394283855884) (lf 7584161841) (lf 7584161841)) (lf 98964972404764))) (node (node (node (lf 1812045835) (lf 98964972896308) (lf 1812045835) (lf 1812045835)) (node (lf 11879686313) (lf 7600842279266732589100) (lf 11879686313) (lf 11879686313)) (node (lf 47834326425623) (lf 1135032458745348196) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884832141422) (lf 6789095454835348815892) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10182728842672787832836) (lf 1117018060974129252) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136309) (lf 7527091332868290822190) (lf 66524279136309) (lf 66524279136309)) (node (lf 827491) (lf 1022425977131155478) (lf 827491) (lf 827491)) (node (lf 3506477) (lf 936849887629606934) (lf 3506477) (lf 3506477))) (node (node (lf 237593) (lf 1116991671687872540) (lf 237593) (lf 237593)) (node (lf 13356277955) (lf 8486529193584326639668) (lf 13356277955) (lf 13356277955)) (node (lf 1958115) (lf 1044959920737026108) (lf 1958115) (lf 1958115)) (node (lf 3391845) (lf 8560136017098110894116) (lf 3391845) (lf 3391845))) (node (node (lf 3959791659) (lf 1116987273641295902) (lf 3959791659) (lf 3959791659)) (node (lf 121509793800333) (lf 1116994970223247418) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 936849886958518284) (lf 2023603) (lf 2023603)) (lf 138547391594524))))) (node (node (node (node (node (lf 155655) (lf 94567060045854) (lf 155655) (lf 155655)) (node (lf 12550774955) (lf 927837185984806942) (lf 12550774955) (lf 12550774955)) (node (lf 8707800064226900869260) (lf 9372080998813587701818) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1728691) (lf 999902480764993548) (lf 1728691) (lf 1728691))) (node (node (lf 13624254603) (lf 1144013270325116980) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 9371729710346070769708) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 1135033558256975974) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523849849) (lf 972862191839690772) (lf 8523849849) (lf 8523849849))) (node (node (lf 810731505810817156) (lf 126452897808486) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136901614297269) (lf 8412553062806469427246) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892579) (lf 138003608682518) (lf 1892579) (lf 1892579)) (node (lf 3506479) (lf 990895282181341206) (lf 3506479) (lf 3506479))) (node (node (lf 11476967587) (lf 927841584031383580) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 9150620987438333214772) (lf 1613893) (lf 1613893)) (node (lf 1859755) (lf 124809469526084) (lf 1859755) (lf 1859755)) (node (lf 3408231) (lf 936845490656772134) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1335443) (lf 9060614174) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 100063074762782) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609439662223) (lf 8486529206778466173004) (lf 122609439662223) (lf 122609439662223)) (node (lf 7986798647) (lf 936831195394785294) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046280383705464964) (lf 918836587491065914) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538661720085) (lf 7527109346167288709164) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076770979996205891734) (lf 1022418279878557708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 999900282278576148) (lf 3178761) (lf 3178761))) (node (node (lf 204821) (lf 94560953024540) (lf 204821) (lf 204821)) (node (lf 12685107379) (lf 981880383795314734) (lf 12685107379) (lf 12685107379)) (node (lf 108203214782563847118798886) (lf 1022413883442593828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522871) (lf 972867689800564762) (lf 3522871) (lf 3522871))) (node (node (lf 6641602578041397330052) (lf 1135019264605519900) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 8043699250522946633782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484325) (lf 6493893502061884063756) (lf 16980484325) (lf 16980484325)) (node (lf 3359091) (lf 120960239140912) (lf 3359091) (lf 3359091)))) (node (node (node (lf 581639) (lf 1035922481221517356) (lf 581639) (lf 581639)) (node (lf 8707709974640019669132) (lf 1135020364117164062) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912656949392) (lf 1144027563506401358) (lf 114912656949392) (lf 114912656949392)) (node (lf 136905775325369) (lf 7305658328797149446158) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 139277) (lf 1144016568389681159) (lf 139277) (lf 139277)) (node (lf 828761849185206420) (lf 8043744281021662281772) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12765696388194831515674) (lf 846754801915494414) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277077) (lf 1044956069761974292) (lf 3277077) (lf 3277077))) (node (node (lf 50031738740763) (lf 810742494416699420) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570745373) (lf 9371765743541136310324) (lf 68723570745373) (lf 68723570745373)) (node (lf 108807751488355205353373736) (lf 846773493613166640) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293509) (lf 999902481704517658) (lf 3293509) (lf 3293509))) (node (node (lf 8486322021408760414342) (lf 1144034160575987740) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638143177) (lf 9371972910223507357750) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 6789077436038792790028) (lf 8523735087) (lf 8523735087)) (node (lf 3408255) (lf 118761216065606) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1384581) (lf 95666572230702) (lf 1384581) (lf 1384581)) (node (lf 11745419407) (lf 1144040757645852702) (lf 11745419407) (lf 11745419407)) (node (lf 14161584277) (lf 1035947768579670106) (lf 14161584277) (lf 14161584277)) (node (lf 8389566525) (lf 122060555796494) (lf 8389566525) (lf 8389566525))) (node (node (lf 10403094675) (lf 1026940570734198874) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 9372062976718496792620) (lf 135802102669463) (lf 135802102669463)) (node (lf 138553297944780) (lf 1022420479438716948) (lf 138553297944780) (lf 138553297944780)) (node (lf 3227941) (lf 999889287296352278) (lf 3227941) (lf 3227941))) (node (node (lf 4093878293) (lf 1116988373152940060) (lf 4093878293) (lf 4093878293)) (node (lf 2089135) (lf 9371864822732938641460) (lf 2089135) (lf 2089135)) (node (lf 909387) (lf 1022424880169648188) (lf 909387) (lf 909387)) (node (lf 3473751) (lf 936845490522554404) (lf 3473751) (lf 3473751))) (node (node (lf 12416524455) (lf 783720896249823262) (lf 12416524455) (lf 12416524455)) (node (lf 1495254455082893380) (lf 9150548933142830039098) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 958515) (lf 6936714439023520940044) (lf 958515) (lf 958515)) (lf 113258623778844)))) (node (node (node (node (lf 548899) (lf 100064618266654) (lf 548899) (lf 548899)) (node (lf 12550758539) (lf 95665028186142) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 9371873843126332932172) (lf 1695823) (lf 1695823)) (node (lf 8121131061) (lf 122060555780108) (lf 8121131061) (lf 8121131061))) (node (node (lf 11476885643) (lf 963870384741597238) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 7896017206044386557996) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 9372081023002843512934) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040505) (lf 6936714443421567451156) (lf 1040505) (lf 1040505))) (node (node (lf 84023517438318590189256710) (lf 1135033558995271782) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136901614297241) (lf 9371783754641110941742) (lf 136901614297241) (lf 136901614297241)) (node (lf 57731139018789) (lf 1022413882771505178) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 999906879482658838) (lf 3244337) (lf 3244337))) (node (node (lf 12013887651) (lf 1144014369366392860) (lf 12013887651) (lf 12013887651)) (node (lf 13758931139) (lf 1135006070466281524) (lf 13758931139) (lf 13758931139)) (node (lf 9224444023323630321834) (lf 1044959921408114758) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539303) (lf 8560118003799113007142) (lf 3539303) (lf 3539303)))) (node (node (node (lf 106501) (lf 139646903238686) (lf 106501) (lf 106501)) (node (lf 97318390243469) (lf 1026922976333217822) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191291231262545068174) (lf 1035940071998275660) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712130775) (lf 6493947546356924235790) (lf 16712130775) (lf 16712130775))) (node (node (lf 43433863667727) (lf 963872583899070522) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916265447603) (lf 8412553061706957799468) (lf 103916265447603) (lf 103916265447603)) (node (lf 16711885015) (lf 124808529543180) (lf 16711885015) (lf 16711885015)) (node (lf 3293449) (lf 999902481301864468) (lf 3293449) (lf 3293449))) (node (node (lf 12416393367) (lf 102258473943068) (lf 12416393367) (lf 12416393367)) (node (lf 12550758555) (lf 9371972905825460846638) (lf 12550758555) (lf 12550758555)) (node (lf 9076870068535266394310) (lf 1022424878559035428) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277113) (lf 999890387076431898) (lf 3277113) (lf 3277113))) (node (node (lf 8412526040113757855876) (lf 113257214492700) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4899528773) (lf 9150503894947532996662) (lf 4899528773) (lf 4899528773)) (node (lf 16980484269) (lf 6051198665889813790732) (lf 16980484269) (lf 16980484269)) (node (lf 3252619) (lf 936852088934596664) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 1135001673023848492) (lf 1630343) (lf 1630343)) (node (lf 26941189316623) (lf 119854284357662) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794259) (lf 9298140915524447191126) (lf 1794259) (lf 1794259)) (node (lf 136905708208312) (lf 6936804512115580141582) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 11879456911) (lf 1035940073407561804) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 8412697176895033917484) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733439131) (lf 124808529559566) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211543) (lf 6936669408524805292054) (lf 3211543) (lf 3211543))) (node (node (lf 102264984453258) (lf 981879282806915100) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399665325) (lf 8043618184630142189620) (lf 103916399665325) (lf 103916399665325)) (node (lf 136904835899593) (lf 124809335144496) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342667) (lf 999907979262738458) (lf 3342667) (lf 3342667))) (node (node (lf 2751782949) (lf 1135032458745249820) (lf 2751782949) (lf 2751782949)) (node (lf 99739700883462732043010058) (lf 9298276005921082507318) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 999881590043754508) (lf 16040911023) (lf 16040911023)) (node (lf 3539327) (lf 127557846040680) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1646737) (lf 1135002772669693998) (lf 1646737) (lf 1646737)) (node (lf 62125695672361) (lf 1135043453861691422) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832672917) (lf 1135026961187209306) (lf 14832672917) (lf 14832672917)) (node (lf 139105000063196) (lf 6789077440436839301140) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 12013723795) (lf 1135026961791287386) (lf 12013723795) (lf 12013723795)) (node (lf 12282290327) (lf 7527082325669036064814) (lf 12282290327) (lf 12282290327)) (node (lf 140202699579599) (lf 124809469132820) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227943) (lf 999890386807996438) (lf 3227943) (lf 3227943))) (node (node (lf 2080595983) (lf 837768490630152220) (lf 2080595983) (lf 2080595983)) (node (lf 1548473) (lf 927840486801653812) (lf 1548473) (lf 1548473)) (node (lf 614443) (lf 124808529936444) (lf 614443) (lf 614443)) (node (lf 3440987) (lf 8560081973902582349860) (lf 3440987) (lf 3440987))) (node (node (lf 15637749925) (lf 918828887084204062) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849485) (lf 9298140900131284402234) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 6494001588452941152268) (lf 811091) (lf 811091)) (lf 125353386082332)))) (node (node (node (node (lf 1335429) (lf 117656804573214) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 837768490630152222) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920480632667160590) (lf 9150548943038434689100) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023543) (lf 6936642382528994508814) (lf 2023543) (lf 2023543))) (node (node (lf 80999653353768227677749252) (lf 1035927978913873974) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 9150395803058917769260) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 9372081032898448162936) (lf 122609976631495) (lf 122609976631495)) (node (lf 1024113) (lf 8560027921910960783380) (lf 1024113) (lf 1024113))) (node (node (lf 963853893275631750) (lf 138547525812336) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622809) (lf 8486421103894734667822) (lf 16711622809) (lf 16711622809)) (node (lf 128108474179749) (lf 1022424877887946778) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424565) (lf 120960238927894) (lf 3424565) (lf 3424565))) (node (node (lf 55528894341157) (lf 1026922976333217820) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 9372080995515052818484) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194637) (lf 127558584238184) (lf 7584194637) (lf 7584194637)) (node (lf 3457387) (lf 120960239058982) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1155205) (lf 810742494416699399) (lf 1155205) (lf 1155205)) (node (lf 103915460010125) (lf 1135009369000722462) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 1144026463994773580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114783927) (lf 936833394418073614) (lf 17114783927) (lf 17114783927))) (node (node (lf 927820697673220230) (lf 1026922978682372154) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996995733) (lf 8486421102795223040044) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711885001) (lf 1044959917515800588) (lf 16711885001) (lf 16711885001)) (node (lf 3260685) (lf 936857584076898324) (lf 3260685) (lf 3260685))) (node (node (lf 14564139161) (lf 119852807471132) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504349) (lf 1144009971320356910) (lf 33539064504349) (lf 33539064504349)) (node (lf 62129454243941) (lf 846767996055027750) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440955) (lf 999895884634652698) (lf 3440955) (lf 3440955))) (node (node (lf 56628540203047) (lf 117655261069340) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 9150548930943806783542) (lf 14027399367) (lf 14027399367)) (node (lf 7584211047) (lf 7231790286609372577804) (lf 7584211047) (lf 7584211047)) (node (lf 3375485) (lf 122060287705144) (lf 3375485) (lf 3375485)))) (node (node (node (lf 598057) (lf 819750798618968110) (lf 598057) (lf 598057)) (node (lf 11142328842871013425166) (lf 1035953265466703902) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14430134419) (lf 1135024762163953750) (lf 14430134419) (lf 14430134419)) (node (lf 1040507) (lf 936852086116024334) (lf 1040507) (lf 1040507))) (node (node (lf 14027202705) (lf 1144026464464650316) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 9371927868729675431980) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029675162) (lf 1044959917650018318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162395) (lf 990876590483390486) (lf 3162395) (lf 3162395))) (node (node (lf 981886983751221386) (lf 1135001672419213340) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16980091053) (lf 9297996781644673400884) (lf 16980091053) (lf 16980091053)) (node (lf 1049465172316979368) (lf 846777891659677752) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539277) (lf 122060287459354) (lf 3539277) (lf 3539277))) (node (node (lf 3288670245) (lf 1135033558256893980) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 7896125300132025040954) (lf 13758980235) (lf 13758980235)) (node (lf 62129856913457) (lf 6936669403027247153164) (lf 62129856913457) (lf 62129856913457)) (node (lf 94567060045852) (lf 14899970264) (lf 94567060045852) (lf 94567060045852)))) (node (node (node (lf 7379454317793767374980) (lf 918833288956182580) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702701) (lf 6715398563727063498796) (lf 11879702701) (lf 11879702701)) (node (lf 120960373522580) (lf 1035953266137808996) (lf 120960373522580) (lf 120960373522580)) (node (lf 1139548160517701820) (lf 999881590580625428) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7748434236364146507923) (lf 125353251962980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 9150395804158429397038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139652943790286) (lf 846759199962005526) (lf 139652943790286) (lf 139652943790286)) (node (lf 3375405) (lf 990888685111476246) (lf 3375405) (lf 3375405))) (node (node (lf 2080612377) (lf 1026919677798285340) (lf 2080612377) (lf 2080612377)) (node (lf 12617973936) (lf 981883682330198068) (lf 12617973936) (lf 12617973936)) (node (lf 2056429) (lf 124809335242812) (lf 2056429) (lf 2056429)) (node (lf 3318163) (lf 8560118002699601379364) (lf 3318163) (lf 3318163))) (node (node (lf 8560118009301034123428) (lf 1026915279751708702) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960662733) (lf 9298185936127558189114) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056439) (lf 990888684440387596) (lf 2056439) (lf 2056439)) (lf 9060614172)))) (node (node (node (node (lf 1335431) (lf 126452897726494) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 1116991671687872542) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131406606508239) (lf 8486484170782192386124) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523800679) (lf 6493929531958414721038) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552835723) (lf 1116992772206690358) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 8043600165833586163756) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 1022399588180606988) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326211) (lf 8560081965106489327636) (lf 3326211) (lf 3326211))) (node (node (lf 1253401) (lf 1135043454599921784) (lf 1253401) (lf 1253401)) (node (lf 11585104750433446281242) (lf 8486430111093989425198) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1062975421309026468) (lf 124809334964250) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408183) (lf 122060287426582) (lf 3408183) (lf 3408183))) (node (node (lf 88255274414894044227608580) (lf 1135009369000722460) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127007486173379) (lf 9297996782744185028662) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315693613) (lf 15235530972) (lf 7315693613) (lf 7315693613)) (node (lf 3375473) (lf 8560118009296671146032) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1105927) (lf 963864887183458348) (lf 1105927) (lf 1105927)) (node (lf 6936768500368374268044) (lf 112157702848542) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 941365585509941392) (lf 9298140911126400680014) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2039929) (lf 6936714440123032567822) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 1116994971229945914) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 9371864818334892130348) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547387064394) (lf 1022407284896333838) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244303) (lf 122059750539284) (lf 3244303) (lf 3244303))) (node (node (lf 17044376608779) (lf 136347495153692) (lf 17044376608779) (lf 17044376608779)) (node (lf 68723570860061) (lf 7527091336166825705524) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500755017) (lf 124808529756198) (lf 66527500755017) (lf 66527500755017)) (node (lf 3350935) (lf 999900282681229338) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952419553286) (lf 1035947767908483100) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270277) (lf 9371927874227233570870) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 990873291277369356) (lf 8523735143) (lf 8523735143)) (node (lf 3506557) (lf 122059750867004) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1384583) (lf 963865986829303854) (lf 1384583) (lf 1384583)) (node (lf 97318524477583) (lf 1144039658134208542) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564352197) (lf 8486529214475047567450) (lf 14564352197) (lf 14564352197)) (node (lf 2089211) (lf 118761215606798) (lf 2089211) (lf 2089211))) (node (node (lf 1812111379) (lf 1144027564110495822) (lf 1812111379) (lf 1812111379)) (node (lf 12416639127) (lf 9371972904725949218860) (lf 12416639127) (lf 12416639127)) (node (lf 14832853197) (lf 1022408384810631188) (lf 14832853197) (lf 14832853197)) (node (lf 3211553) (lf 6789140491931134230550) (lf 3211553) (lf 3211553))) (node (node (lf 4093878299) (lf 918829986595848220) (lf 4093878299) (lf 4093878299)) (node (lf 1532079) (lf 8412634130898297126964) (lf 1532079) (lf 1532079)) (node (lf 909421) (lf 124809066774584) (lf 909421) (lf 909421)) (node (lf 3457359) (lf 6936723459416915230756) (lf 3457359) (lf 3457359))) (node (node (lf 7046832169) (lf 139646433361948) (lf 7046832169) (lf 7046832169)) (node (lf 14698504387) (lf 9371864826031473524794) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510992432) (lf 972862191302819852) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 98965106622492))) (node (node (node (lf 1812062219) (lf 98965107114036) (lf 1812062219) (lf 1812062219)) (node (lf 11879686289) (lf 8043564137036567134252) (lf 11879686289) (lf 11879686289)) (node (lf 1540295949585891398) (lf 1144039658134306916) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 17114783983) (lf 6936669407425293664276) (lf 17114783983) (lf 17114783983))) (node (node (lf 10182836929063844724740) (lf 1135032459349426276) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511025036863824265240) (lf 8412535048407959912494) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 843875) (lf 124808529625110) (lf 843875) (lf 843875)) (node (lf 3522861) (lf 990893083158052886) (lf 3522861) (lf 3522861))) (node (node (lf 1297053187236364304) (lf 1135006070465789980) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 13624713411) (lf 1026919678603984948) (lf 13624713411) (lf 13624713411)) (node (lf 2056431) (lf 1022425980218163268) (lf 2056431) (lf 2056431)) (node (lf 3424613) (lf 936856485638996004) (lf 3424613) (lf 3424613))) (node (node (lf 3959808043) (lf 1135001672419213342) (lf 3959808043) (lf 3959808043)) (node (lf 130305886822541) (lf 1135009369001164858) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 990893082486964236) (lf 2056419) (lf 2056419)) (lf 138547525812252))))) (node (node (node (node (node (lf 155659) (lf 95666571690014) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 963865983540641822) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 8412643151291691417676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1126035161941164210) (lf 8560136003903971360780) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10403045515) (lf 837769595174993974) (lf 10403045515) (lf 10403045515)) (node (lf 3959873587) (lf 6715425585324827770924) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 1144040757645934694) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523849841) (lf 990876590349172756) (lf 8523849841) (lf 8523849841))) (node (node (lf 1237015) (lf 1117019160351539302) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 837765195719196718) (lf 12416639145) (lf 12416639145)) (node (lf 1859779) (lf 1044959918186889238) (lf 1859779) (lf 1859779)) (node (lf 3522863) (lf 999902481436082198) (lf 3522863) (lf 3522863))) (node (node (lf 12013838499) (lf 100063074762780) (lf 12013838499) (lf 12013838499)) (node (lf 11953832472922519257092) (lf 9298194940028278063156) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2056395) (lf 1044959921273897028) (lf 2056395) (lf 2056395)) (node (lf 3424615) (lf 8560081975002093977638) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597587) (lf 136348502523934) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 1116992771199516702) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 1026932872743518284) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986667575) (lf 990874390923231246) (lf 7986667575) (lf 7986667575))) (node (node (lf 918828891447050372) (lf 918836587625283642) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 7600896322462261133356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061472918) (lf 846753702403866636) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211529) (lf 8560117993903508357140) (lf 3211529) (lf 3211529))) (node (node (lf 3825410069) (lf 95660598870044) (lf 3825410069) (lf 3825410069)) (node (lf 12685107355) (lf 9298140893534214635566) (lf 12685107355) (lf 12685107355)) (node (lf 108203214782563297027211302) (lf 1022418281489170468) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178809) (lf 999889287564787738) (lf 3178809) (lf 3178809))) (node (node (lf 8412490009117514285188) (lf 1144026463994478620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093574) (lf 8412634131997808754742) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15906676941) (lf 6789041407241773760524) (lf 15906676941) (lf 15906676941)) (node (lf 3391859) (lf 122059750768688) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1171591) (lf 94566926385196) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488437388) (lf 117655261069342) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 9298276019115222040654) (lf 1728595) (lf 1728595)) (node (lf 136904835801273) (lf 936839991487938574) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288473613) (lf 1144016568994218042) (lf 3288473613) (lf 3288473613)) (node (lf 846776247694688404) (lf 8412679162496524402732) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610379350227) (lf 1022420479036063758) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293461) (lf 6051225692985136201750) (lf 3293461) (lf 3293461))) (node (node (lf 85232590831888008332066826) (lf 819749693805658140) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107381) (lf 7527109350565335220276) (lf 12685107381) (lf 12685107381)) (node (lf 136904835916005) (lf 1022420481317765168) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342661) (lf 8560136011600552755226) (lf 3342661) (lf 3342661))) (node (node (lf 8486322024707362447494) (lf 1035953265466703900) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5302231115) (lf 9150620988537844842550) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 7305586270103599759372) (lf 7449731119) (lf 7449731119)) (node (lf 3441023) (lf 1044949476047650886) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1646725) (lf 1116988374025961518) (lf 1646725) (lf 1646725)) (node (lf 8781442908838841073806) (lf 136347495825438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832836805) (lf 9298194960918998990938) (lf 14832836805) (lf 14832836805)) (node (lf 8389500989) (lf 1044957168870948878) (lf 8389500989) (lf 8389500989))) (node (node (lf 12013707411) (lf 1035947770123173978) (lf 12013707411) (lf 12013707411)) (node (lf 12282388647) (lf 9372080991117006307372) (lf 12282388647) (lf 12282388647)) (node (lf 122610245099727) (lf 1022424877485293588) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309861) (lf 6789149499130388987926) (lf 3309861) (lf 3309861))) (node (node (lf 4093878285) (lf 1135002771930857500) (lf 4093878285) (lf 4093878285)) (node (lf 12550856879) (lf 7896134304032744914996) (lf 12550856879) (lf 12550856879)) (node (lf 909355) (lf 891816086956720188) (lf 909355) (lf 909355)) (node (lf 3490135) (lf 972874287541518372) (lf 3490135) (lf 3490135))) (node (node (lf 15637749927) (lf 810742494416699422) (lf 15637749927) (lf 15637749927)) (node (lf 1495254455082893324) (lf 8412697184591615311930) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 974947) (lf 7231862344203410636812) (lf 974947) (lf 974947)) (lf 117656670355484)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263507337246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 1116988373152940062) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1504262753983479878) (lf 8412679180088710447180) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 8389566565) (lf 1044956069225103372) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624369291) (lf 981884783251111990) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 8043591158634331406380) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 1135043453861691504) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040497) (lf 7231862348601457147924) (lf 1040497) (lf 1040497))) (node (node (lf 84023517546408279848181766) (lf 1144040758115811430) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416622761) (lf 7600977388355065577518) (lf 12416622761) (lf 12416622761)) (node (lf 107598678076773038304280644) (lf 1022418280818081818) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260721) (lf 936857584211116054) (lf 3260721) (lf 3260721))) (node (node (lf 8338730055520019054755) (lf 927843783054671900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369609413) (lf 1144013269855240244) (lf 15369609413) (lf 15369609413)) (node (lf 1941613) (lf 15235481808) (lf 1941613) (lf 1941613)) (node (lf 3309929) (lf 8560136018197622521894) (lf 3309929) (lf 3309929)))) (node (node (node (lf 172037) (lf 139647037456414) (lf 172037) (lf 172037)) (node (lf 130304007577765) (lf 1035930175722176542) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781587041621250719886) (lf 9150621000632472748108) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16712130743) (lf 6789095451536813932558) (lf 16712130743) (lf 16712130743))) (node (node (lf 81604190059559036492267526) (lf 981886982274367546) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973740197) (lf 837764096207568940) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384921) (lf 124809066414092) (lf 14564384921) (lf 14564384921)) (node (lf 3326217) (lf 8560136008302017871892) (lf 3326217) (lf 3326217))) (node (node (lf 14563877015) (lf 112155286552604) (lf 14563877015) (lf 14563877015)) (node (lf 9224218816401005428890) (lf 9371981913024715604014) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076870068535266394278) (lf 124809335046180) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309881) (lf 6936768489915630878746) (lf 3309881) (lf 3309881))) (node (node (lf 1368103) (lf 1117005965339246620) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 9371864823832450269238) (lf 7047028807) (lf 7047028807)) (node (lf 15906480301) (lf 6493920523659648335884) (lf 15906480301) (lf 15906480301)) (node (lf 3449251) (lf 8560136028093227171896) (lf 3449251) (lf 3449251)))) (node (node (node (lf 335889) (lf 1144008872278605868) (lf 335889) (lf 335889)) (node (lf 61026184060943) (lf 1117012562409111582) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728707) (lf 1035945569556414550) (lf 1728707) (lf 1728707)) (node (lf 1121531562716496056) (lf 936849887092736014) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14026940559) (lf 112159112429644) (lf 14026940559) (lf 14026940559)) (node (lf 11437512781245968695334) (lf 981879284283686956) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122610245066907) (lf 124809066430478) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 7231817313704694988822) (lf 3227927) (lf 3227927))) (node (node (lf 119857170497674) (lf 1035922479140667420) (lf 119857170497674) (lf 119857170497674)) (node (lf 139100906021037) (lf 8412553066105004310580) (lf 139100906021037) (lf 139100906021037)) (node (lf 136904835899561) (lf 138003474677808) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375437) (lf 120960238960666) (lf 3375437) (lf 3375437))) (node (node (lf 3288670247) (lf 1144039658134208540) (lf 3288670247) (lf 3288670247)) (node (lf 13893214411) (lf 9372062982216054931510) (lf 13893214411) (lf 13893214411)) (node (lf 17114718415) (lf 6051225687487578062860) (lf 17114718415) (lf 17114718415)) (node (lf 8925724700) (lf 14899970256) (lf 8925724700) (lf 8925724700)))) (node (node (node (lf 1384601) (lf 1144009971790233646) (lf 1384601) (lf 1384601)) (node (lf 11215841098488869093392) (lf 1144050653250650142) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120960776290500) (lf 1144034160576168026) (lf 120960776290500) (lf 120960776290500)) (node (lf 139105000063164) (lf 6936651393026784149524) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 14161207443) (lf 1144034161046044762) (lf 14161207443) (lf 14161207443)) (node (lf 16577388711) (lf 8043591159733843034158) (lf 16577388711) (lf 16577388711)) (node (lf 1144036915530088654) (lf 1044959918052671508) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3260711) (lf 8560036930209727168534) (lf 3260711) (lf 3260711))) (node (node (lf 2080563215) (lf 918833285130780700) (lf 2080563215) (lf 2080563215)) (node (lf 1548465) (lf 9150512901047276126260) (lf 1548465) (lf 1548465)) (node (lf 109412288176133264657432618) (lf 118759873077308) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473755) (lf 6936804524210208047140) (lf 3473755) (lf 3473755))) (node (node (lf 12416589993) (lf 927836086473162782) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301381) (lf 9371927876426256826426) (lf 121510062301381) (lf 121510062301381)) (node (lf 811059) (lf 936839991353720844) (lf 811059) (lf 811059)) (lf 126452763508764)))) (node (node (node (node (lf 1597573) (lf 119855827861534) (lf 1597573) (lf 1597573)) (node (lf 33538393350157) (lf 918833285130780702) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609573945547) (lf 9298122895628379537484) (lf 122609573945547) (lf 122609573945547)) (node (lf 8121147495) (lf 936830095883141134) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000833945388945089052676) (lf 100064484524086) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 9371756731943835041836) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 138001326563388) (lf 122609976631447) (lf 122609976631447)) (node (lf 991345) (lf 936839991890591764) (lf 991345) (lf 991345))) (node (node (lf 7896026202252887867526) (lf 139646903238768) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9150418326558640242840) (lf 918829989012013102) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1062977070778040516) (lf 124808529657882) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3473717) (lf 122059750555670) (lf 3473717) (lf 3473717))) (node (node (lf 88253503491431971867082756) (lf 1035930175722176540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 7527109351664846848054) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194605) (lf 15235514584) (lf 7584194605) (lf 7584194605)) (node (lf 3506539) (lf 122059750686758) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1220741) (lf 819749699107340332) (lf 1220741) (lf 1220741)) (node (lf 130304812884133) (lf 1144016568389681182) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858317001) (lf 9298276018015710412876) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577781975) (lf 990876589946519566) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 102263507779642) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 99517816152213) (lf 918828889500385324) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711884953) (lf 1022398488803180558) (lf 16711884953) (lf 16711884953)) (node (lf 3293453) (lf 8560181044298291658772) (lf 3293453) (lf 3293453))) (node (node (lf 972878684850667668) (lf 125351036698652) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 68723570860085) (lf 9298276001523035996206) (lf 68723570860085) (lf 68723570860085)) (node (lf 66527500755045) (lf 1022420480646676518) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473723) (lf 8560081968405024210970) (lf 3473723) (lf 3473723))) (node (node (lf 88858040197222780681601030) (lf 1117010363385823260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 8412697182392592056374) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 7305577262904345001996) (lf 8523751535) (lf 8523751535)) (node (lf 3416479) (lf 122060556140600) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869320014184452) (lf 837765197128482862) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11142328842320922066958) (lf 125351842578462) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14698569923) (lf 1144031961552912470) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 990895281644470286) (lf 1007707) (lf 1007707))) (node (node (lf 936845489248256140) (lf 1035941173053407310) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12416639155) (lf 8486529189186280128556) (lf 12416639155) (lf 12416639155)) (node (lf 9224371956933029609626) (lf 1022399588717477908) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408159) (lf 999883789738131478) (lf 3408159) (lf 3408159))) (node (node (lf 981886983751221386) (lf 1144008871808172060) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100905971885) (lf 9371783757939645825076) (lf 139100905971885) (lf 139100905971885)) (node (lf 9150634525732254580904) (lf 1022420481854636088) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359055) (lf 122060555894810) (lf 3359055) (lf 3359055))) (node (node (lf 3825541157) (lf 1144040757645852700) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 8043699252721969889338) (lf 13893198019) (lf 13893198019)) (node (lf 7584210993) (lf 7231817308207136849932) (lf 7584210993) (lf 7584210993)) (lf 95666437472284))) (node (node (node (lf 1138699) (lf 981883683739484212) (lf 1138699) (lf 1138699)) (node (lf 11879702697) (lf 6862972516317008347180) (lf 11879702697) (lf 11879702697)) (node (lf 120960776175764) (lf 9298194966416557129828) (lf 120960776175764) (lf 120960776175764)) (node (lf 2089087) (lf 8559964871516177481748) (lf 2089087) (lf 2089087))) (node (node (lf 1220629) (lf 125353386180708) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 9371756733043346669614) (lf 1515577) (lf 1515577)) (node (lf 139652943757518) (lf 1022420479572934678) (lf 139652943757518) (lf 139652943757518)) (node (lf 3440941) (lf 999895884366217238) (lf 3440941) (lf 3440941))) (node (node (lf 253981) (lf 1035926877187244060) (lf 253981) (lf 253981)) (node (lf 4765294659) (lf 9150566944242804670516) (lf 4765294659) (lf 4765294659)) (node (lf 1941707) (lf 122058407960636) (lf 1941707) (lf 1941707)) (node (lf 3514795) (lf 936852087592419364) (lf 3514795) (lf 3514795))) (node (node (lf 1400875) (lf 1035922479140667422) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 9371972912422530613306) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 999895883695128588) (lf 2023651) (lf 2023651)) (lf 136348368306204)))) (node (node (node (node (lf 1204363) (lf 7516438533) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 1135006070465789982) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609573945487) (lf 981896876469731404) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523800663) (lf 6936651389728249266190) (lf 8523800663) (lf 8523800663))) (node (node (lf 112711552868493) (lf 1135007170581987382) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538930286629) (lf 8412535047308448284716) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571270) (lf 1022401787203895308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3514795) (lf 6936804515414115024916) (lf 3514795) (lf 3514795))) (node (node (lf 1677910037) (lf 1144050653720461432) (lf 1677910037) (lf 1677910037)) (node (lf 11585104750433446215706) (lf 963865985285799982) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1892455) (lf 124809469181978) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 122060555862038) (lf 3424567) (lf 3424567))) (node (node (lf 99517413499043) (lf 1144016568389681180) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023109831) (lf 9371783759039157452854) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501005) (lf 127558584336488) (lf 8389501005) (lf 8389501005)) (node (lf 3457393) (lf 999902483180912688) (lf 3457393) (lf 3457393)))) (node (node (node (lf 122887) (lf 981879285692973100) (lf 122887) (lf 122887)) (node (lf 8707709976289488486564) (lf 1117004865827602462) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 941365585509941392) (lf 1035941171509903438) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121032761) (lf 936838891976294414) (lf 8121032761) (lf 8121032761))) (node (node (lf 1140973581) (lf 1135009369605242938) (lf 1140973581) (lf 1140973581)) (node (lf 103915996881045) (lf 8043708252224643252268) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558312547387064346) (lf 1022408384407977998) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3293455) (lf 1044949472692207636) (lf 3293455) (lf 3293455))) (node (node (lf 32437673631771) (lf 138546786844700) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661785629) (lf 8043600170231632674868) (lf 33538661785629) (lf 33538661785629)) (node (lf 66528037642341) (lf 124809066627110) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 936852086921330714) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 119854284357660) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012101) (lf 8486529194683838267446) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 999880490532110348) (lf 7449927759) (lf 7449927759)) (node (lf 3539325) (lf 120960776110140) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1646727) (lf 981880385338818606) (lf 1646727) (lf 1646727)) (node (lf 11879702671) (lf 126451354222622) (lf 11879702671) (lf 11879702671)) (node (lf 14564352149) (lf 1026940569324912730) (lf 14564352149) (lf 14564352149)) (node (lf 2056411) (lf 120960238862350) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 117656670568534) (lf 1812127763) (lf 1812127763)) (node (lf 16577405111) (lf 9371981911925203976236) (lf 16577405111) (lf 16577405111)) (node (lf 16980353243) (lf 1022413882368851988) (lf 16980353243) (lf 16980353243)) (node (lf 3244321) (lf 6936714444521079078934) (lf 3244321) (lf 3244321))) (node (node (lf 15944730714125) (lf 927837185984806940) (lf 15944730714125) (lf 15944730714125)) (node (lf 2089147) (lf 8486421107193269551156) (lf 2089147) (lf 2089147)) (node (lf 893027) (lf 124809335210040) (lf 893027) (lf 893027)) (node (lf 3490127) (lf 936839992964333604) (lf 3490127) (lf 3490127))) (node (node (lf 7046897705) (lf 1135043453861691420) (lf 7046897705) (lf 7046897705)) (node (lf 14698504331) (lf 927843785336537146) (lf 14698504331) (lf 14698504331)) (node (lf 974965) (lf 990876589812301836) (lf 974965) (lf 974965)) (lf 100064618266652))) (node (node (node (lf 9597722763) (lf 1116991672560844852) (lf 9597722763) (lf 9597722763)) (node (lf 797232803100295312) (lf 8412499018511429255212) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1540295949585891350) (lf 9298276031209849946212) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 17114783967) (lf 7231817312605183361044) (lf 17114783967) (lf 17114783967))) (node (node (lf 10182836931263069331460) (lf 1144039658604183652) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11511308765289750265880) (lf 9297978763947629002798) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 811075) (lf 124809334931478) (lf 811075) (lf 811075)) (node (lf 3408175) (lf 999900282412793878) (lf 3408175) (lf 3408175))) (node (node (lf 1335331) (lf 1144013269854748700) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 9150611980239078457396) (lf 13624729795) (lf 13624729795)) (node (lf 1958091) (lf 124808530001988) (lf 1958091) (lf 1958091)) (node (lf 3457381) (lf 122059750670372) (lf 3457381) (lf 3457381))) (node (node (lf 90067113590792198824411146) (lf 1144008871808172062) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306960629901) (lf 1144016568390123578) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056371) (lf 999900281741705228) (lf 2056371) (lf 2056371)) (lf 139646903238684))))) (node (node (node (node (node (lf 286731) (lf 98964972404766) (lf 286731) (lf 286731)) (node (lf 11745452171) (lf 981880382318559262) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 8486430127586663841868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389599349) (lf 120960238845964) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476787339) (lf 837769595309211702) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 6862999537914772619308) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 9298276032309361573990) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040509) (lf 999883789603913748) (lf 1040509) (lf 1040509))) (node (node (lf 47832447049751) (lf 1117019160485757030) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 9150422825756193669166) (lf 16711622839) (lf 16711622839)) (node (lf 1859747) (lf 1022407285701640218) (lf 1859747) (lf 1859747)) (node (lf 3178801) (lf 8560136009401529499670) (lf 3178801) (lf 3178801))) (node (node (lf 11476983971) (lf 1116992771199516700) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 9371981916323250487348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056363) (lf 124808530018374) (lf 2056363) (lf 2056363)) (node (lf 3457383) (lf 6936804525309719674918) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597603) (lf 138547391594526) (lf 1597603) (lf 1597603)) (node (lf 103915460059277) (lf 1135007169977434142) (lf 103915460059277) (lf 103915460059277)) (node (lf 131406606491791) (lf 9298185946023162839116) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114800375) (lf 999881590177972238) (lf 17114800375) (lf 17114800375))) (node (node (lf 918828891648401540) (lf 927843786880041018) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593337364) (lf 7896044227642150830124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 1022420478901846028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 936852086518677524) (lf 3227913) (lf 3227913))) (node (node (lf 466969) (lf 98959536406556) (lf 466969) (lf 466969)) (node (lf 103916399648923) (lf 9371927869829187059758) (lf 103916399648923) (lf 103916399648923)) (node (lf 128108608413863) (lf 846766896543399972) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211577) (lf 6789149501329412243482) (lf 3211577) (lf 3211577))) (node (node (lf 8412526037914533249156) (lf 981897974504865820) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 8486421108292781178934) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676909) (lf 936826797213990924) (lf 15906676909) (lf 15906676909)) (node (lf 3424627) (lf 1044949474571255856) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1237127) (lf 1116987274514333740) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 1117010363385823262) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 981902374027870294) (lf 6107619411) (lf 6107619411)) (node (lf 136905708339416) (lf 936845489046159374) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 401425) (lf 981896877879017548) (lf 401425) (lf 401425)) (node (lf 846777897163456660) (lf 963864885774172204) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122610379350219) (lf 1022424877082640398) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326229) (lf 6493947550754970746902) (lf 3326229) (lf 3326229))) (node (node (lf 120409073868947) (lf 837764092583575580) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 7600896326860307644468) (lf 12685107373) (lf 12685107373)) (node (lf 136904835915977) (lf 1022424879364341808) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162439) (lf 936856484967907354) (lf 3162439) (lf 3162439))) (node (node (lf 8486322024707295297670) (lf 125351842578460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107537483) (lf 1135007169977909302) (lf 6107537483) (lf 6107537483)) (node (lf 17114718439) (lf 936831195260567564) (lf 17114718439) (lf 17114718439)) (node (lf 3473791) (lf 14765719760) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1253521) (lf 1116988374160179246) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 138546787516446) (lf 1450033) (lf 1450033)) (node (lf 14832836757) (lf 9371981937213971415130) (lf 14832836757) (lf 14832836757)) (node (lf 14020088513050675347516) (lf 5682272796012252938260) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161191059) (lf 119855693824090) (lf 14161191059) (lf 14161191059)) (node (lf 12282388631) (lf 6715425586424339398702) (lf 12282388631) (lf 12282388631)) (node (lf 140202699612375) (lf 124808529608724) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162407) (lf 936839992024809494) (lf 3162407) (lf 3162407))) (node (node (lf 33537050976269) (lf 1144009971319816220) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114292399) (lf 8043708256622689763380) (lf 17114292399) (lf 17114292399)) (node (lf 811083) (lf 1022425979681292348) (lf 811083) (lf 811083)) (node (lf 3359067) (lf 990888686051000356) (lf 3359067) (lf 3359067))) (node (node (lf 11879653541) (lf 819749693805658142) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301387) (lf 981886980865081402) (lf 121510062301387) (lf 121510062301387)) (node (lf 974931) (lf 972867688861040652) (lf 974931) (lf 974931)) (lf 119855693643804)))) (node (node (node (node (lf 1138821) (lf 102263641554974) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 1135002771930857502) (lf 1417261) (lf 1417261)) (node (lf 1504262753983479822) (lf 8486466156383682871372) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 8389566517) (lf 5534689832924518449166) (lf 8389566517) (lf 8389566517))) (node (node (lf 7453250302387237781643) (lf 1026920779524898870) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550856883) (lf 8486313016404165951532) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 1144050653250650224) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599345) (lf 936838892378947604) (lf 8389599345) (lf 8389599345))) (node (node (lf 118209782145171) (lf 1144040758250029158) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622837) (lf 7896125293534955274286) (lf 16711622837) (lf 16711622837)) (node (lf 107598678076773038304280612) (lf 846761398985261082) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309873) (lf 999907978994302998) (lf 3309873) (lf 3309873))) (node (node (lf 1351717) (lf 963872580610506780) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 9298276004821570879540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584194661) (lf 15235514576) (lf 7584194661) (lf 7584194661)) (node (lf 3359083) (lf 936856485773213734) (lf 3359083) (lf 3359083)))) (node (node (node (lf 303109) (lf 783720902088310828) (lf 303109) (lf 303109)) (node (lf 103915728511117) (lf 102262098051102) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125297806) (lf 9371981929517390020684) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114783975) (lf 6936669404126758780942) (lf 17114783975) (lf 17114783975))) (node (node (lf 81605370651179753903570950) (lf 981886982408585274) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 101716973740181) (lf 9297996777246626889772) (lf 101716973740181) (lf 101716973740181)) (node (lf 136903762043081) (lf 124809334849548) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195149) (lf 936856484565254164) (lf 3195149) (lf 3195149))) (node (node (lf 12416393365) (lf 113254932398108) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 1116988373153480750) (lf 1548349) (lf 1548349)) (node (lf 9076870067985174806694) (lf 1044959919126413348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359035) (lf 936845489851465754) (lf 3359035) (lf 3359035))) (node (node (lf 30239724216359) (lf 1135020364117164060) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028805) (lf 927841586313281590) (lf 7047028805) (lf 7047028805)) (node (lf 1135037413527748780) (lf 6789068428839538032652) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3187075) (lf 120960239206456) (lf 3187075) (lf 3187075)))) (node (node (node (lf 598033) (lf 1144008872412823596) (lf 598033) (lf 598033)) (node (lf 11142328842871013457958) (lf 1135026961187029022) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1728659) (lf 9298194958719975735382) (lf 1728659) (lf 1728659)) (node (lf 136904768684216) (lf 999900281875922958) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 11879456909) (lf 1117004866700378188) (lf 11879456909) (lf 11879456909)) (node (lf 11437512781245968695318) (lf 9150566939844758159404) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122610245001371) (lf 124809334865934) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 7305604289999667413014) (lf 3277079) (lf 3277079))) (node (node (lf 119859250946194) (lf 94565516541980) (lf 119859250946194) (lf 119859250946194)) (node (lf 12685058221) (lf 837768494254080052) (lf 12685058221) (lf 12685058221)) (node (lf 1117020816129425608) (lf 124809469362224) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457357) (lf 122059750588442) (lf 3457357) (lf 3457357))) (node (node (lf 3825541159) (lf 126451354222620) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 9372080996614564446262) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 6493947545257412608012) (lf 17114718383) (lf 17114718383)) (node (lf 9059942428) (lf 127558114476136) (lf 9059942428) (lf 9059942428)))) (node (node (node (lf 1646745) (lf 1144009971924451374) (lf 1646745) (lf 1646745)) (node (lf 11216124826914795094032) (lf 1144052852273938462) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 120960776290452) (lf 9298276025712291807322) (lf 120960776290452) (lf 120960776290452)) (node (lf 139104999932092) (lf 936831195797438484) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 12013756563) (lf 1035953267547095140) (lf 12013756563) (lf 12013756563)) (node (lf 16577388695) (lf 8486313017503677579310) (lf 16577388695) (lf 16577388695)) (node (lf 122610177982670) (lf 1022401787874983958) (lf 122610177982670) (lf 122610177982670)) (node (lf 3309863) (lf 6789194535126662774806) (lf 3309863) (lf 3309863))) (node (node (lf 17044242358287) (lf 927840484519739420) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 963869283820683316) (lf 1515697) (lf 1515697)) (node (lf 1958125) (lf 124809066807356) (lf 1958125) (lf 1958125)) (node (lf 3490139) (lf 936849888569131044) (lf 3490139) (lf 3490139))) (node (node (lf 15637815465) (lf 963864884028997662) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323589) (lf 1026922977138868282) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 6936768482219049484300) (lf 679987) (lf 679987)) (lf 126452897726492)))) (node (node (node (node (lf 1138823) (lf 125353251864606) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 1035926877187244062) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609573945543) (lf 9371909871923351961676) (lf 122609573945543) (lf 122609573945543)) (node (lf 8121147479) (lf 999880490666328078) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000834017453136398098436) (lf 100064618741814) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12550824083) (lf 6863008545114027376684) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 1022395190134030348) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162371) (lf 936845489448812564) (lf 3162371) (lf 3162371))) (node (node (lf 963870386017198214) (lf 139647037456496) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1531963) (lf 9150503890549486485550) (lf 1531963) (lf 1531963)) (node (lf 1062977070778040484) (lf 138002669191194) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3506485) (lf 1044949472826425366) (lf 3506485) (lf 3506485))) (node (node (lf 88255274378863047984037892) (lf 102262098051100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486189767) (lf 837769593765707830) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389501029) (lf 15235530968) (lf 8389501029) (lf 8389501029)) (node (lf 3539307) (lf 936849889374437424) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1351813) (lf 837764097616855084) (lf 1351813) (lf 1351813)) (node (lf 130303739076749) (lf 1026932871938015262) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858316945) (lf 9372062994310682837068) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577781943) (lf 999883789201260558) (lf 16577781943) (lf 16577781943))) (node (node (lf 927837190414786694) (lf 102263641997370) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103916265447589) (lf 9150503889449974857772) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117012018962432152) (lf 1022399588314824718) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3162383) (lf 118761215655956) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 126450682544156) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 9372062977818008420398) (lf 33539064438813) (lf 33539064438813)) (node (lf 57731273498697) (lf 1022424878693253158) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506491) (lf 6936804518712649908250) (lf 3506491) (lf 3506491))) (node (node (lf 88859811084653856798556166) (lf 1135024762163740700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 981884781841825846) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 936830095748923404) (lf 7584211023) (lf 7584211023)) (node (lf 3441021) (lf 118761215983676) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1187975) (lf 837765197262700590) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 1117018059967332382) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 9298276023513268551766) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 999902480899211278) (lf 1007675) (lf 1007675))) (node (node (lf 1204243) (lf 113258624057422) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 1026915280557473836) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224362949183415074970) (lf 1022401787740766228) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490079) (lf 8559982887014198624278) (lf 3490079) (lf 3490079))) (node (node (lf 1946378261) (lf 810743593928343580) (lf 1946378261) (lf 1946378261)) (node (lf 1135011022429913260) (lf 7896125296833490157620) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1117020816129196200) (lf 1022424879901212728) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3408207) (lf 1044956070164627482) (lf 3408207) (lf 3408207))) (node (node (lf 7046766629) (lf 136347495825436) (lf 7046766629) (lf 7046766629)) (node (lf 14698537163) (lf 8412634134196832010298) (lf 14698537163) (lf 14698537163)) (node (lf 7584194609) (lf 7305604284502109274124) (lf 7584194609) (lf 7584194609)) (lf 95666571690012))) (node (node (node (lf 1006739467) (lf 1026919680013271092) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 7527055302971760164908) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 9371981942711529554020) (lf 1761367) (lf 1761367)) (node (lf 8523800687) (lf 6493947549655459119124) (lf 8523800687) (lf 8523800687))) (node (node (lf 83417800140907063963435012) (lf 1117018060839911524) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772813353) (lf 6863008546213539004462) (lf 31339772813353) (lf 31339772813353)) (node (lf 1859683) (lf 1022424877619511318) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 6936804516513626652694) (lf 3457325) (lf 3457325))) (node (node (lf 253969) (lf 98963563118620) (lf 253969) (lf 253969)) (node (lf 5570601027) (lf 9371927873127721943092) (lf 5570601027) (lf 5570601027)) (node (lf 1941675) (lf 1044938474623098940) (lf 1941675) (lf 1941675)) (node (lf 3375461) (lf 999902482375606308) (lf 3375461) (lf 3375461))) (node (node (lf 3154485291) (lf 94565516541982) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 1035930176393625658) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 8560081960708442816524) (lf 2023635) (lf 2023635)) (lf 136348502523932)))) (node (node (node (node (lf 1335435) (lf 8926396446) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 1144013269854748702) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609439695047) (lf 9150566957436944203852) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523800631) (lf 7231799294908138962958) (lf 8523800631) (lf 8523800631))) (node (node (lf 774698310208405636) (lf 1135007170716205110) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538930286613) (lf 819749697698054188) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191327264458147414166) (lf 1022407284762116108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3547567) (lf 936849887495389204) (lf 3547567) (lf 3547567))) (node (node (lf 204823) (lf 1144052852743716988) (lf 204823) (lf 204823)) (node (lf 94905178115550791936065562) (lf 9298122879135705120814) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 57731273252903) (lf 1044959918455324698) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473719) (lf 1044957169407819798) (lf 3473719) (lf 3473719))) (node (node (lf 99517413531813) (lf 112157702848540) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 7600977392753112088630) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389500973) (lf 127558584352872) (lf 8389500973) (lf 8389500973)) (node (lf 3482023) (lf 8560136023695180660784) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 1026915281966759980) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 1144026463994478622) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912791199888) (lf 9298194954321929224270) (lf 114912791199888) (lf 114912791199888)) (node (lf 136905775456473) (lf 972867688995258382) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 139279) (lf 1135009369739460666) (lf 139279) (lf 139279)) (node (lf 846777897163571364) (lf 8412643133699505373228) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1558312547386998810) (lf 1022413881966198798) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3195157) (lf 122060287410196) (lf 3195157) (lf 3195157))) (node (node (lf 50029859676187) (lf 139646432690204) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570810925) (lf 819754095744565300) (lf 68723570810925) (lf 68723570810925)) (node (lf 66527500738633) (lf 124809335062566) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178821) (lf 972880883940294682) (lf 3178821) (lf 3178821))) (node (node (lf 6715398561535624495238) (lf 1117012562409111580) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564335817) (lf 1026920778115612726) (lf 14564335817) (lf 14564335817)) (node (lf 7449927727) (lf 8559955859918876213260) (lf 7449927727) (lf 7449927727)) (node (lf 3359103) (lf 1044956072446328892) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1187973) (lf 1035923580867362862) (lf 1187973) (lf 1187973)) (node (lf 16040468655) (lf 1117019159478976542) (lf 16040468655) (lf 16040468655)) (node (lf 14832787653) (lf 9150612001129799385178) (lf 14832787653) (lf 14832787653)) (node (lf 2056379) (lf 122059750490126) (lf 2056379) (lf 2056379))) (node (node (lf 5570224147) (lf 1135024762768031830) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 1135001672419770412) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766861) (lf 1022418280415428628) (lf 139103053766861) (lf 139103053766861)) (node (lf 3277089) (lf 936838892513165334) (lf 3277089) (lf 3277089))) (node (node (lf 33537051025429) (lf 1035923578652311580) (lf 33537051025429) (lf 33537051025429)) (node (lf 1499311) (lf 918833287546896436) (lf 1499311) (lf 1499311)) (node (lf 893003) (lf 1044959920468590648) (lf 893003) (lf 893003)) (node (lf 3408215) (lf 972868789983297572) (lf 3408215) (lf 3408215))) (node (node (lf 11342766245) (lf 1144050653250650140) (lf 11342766245) (lf 11342766245)) (node (lf 8043708269824413548682) (lf 9298086856935755857978) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958563) (lf 999883789067042828) (lf 958563) (lf 958563)) (lf 102263507337244))) (node (node (node (lf 10403029131) (lf 1116991672695062580) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 783720900679024684) (lf 1466419) (lf 1466419)) (node (lf 1540295949585793046) (lf 9372063007504822370404) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 17114718431) (lf 7305604288900155785236) (lf 17114718431) (lf 17114718431))) (node (node (lf 12147925139) (lf 1144039658738401380) (lf 12147925139) (lf 12147925139)) (node (lf 11511308765289616048152) (lf 9371765740242601426990) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 811043) (lf 138003474464790) (lf 811043) (lf 811043)) (node (lf 3440943) (lf 7305757412386998288406) (lf 3440943) (lf 3440943))) (node (node (lf 2617548835) (lf 837769590141796380) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 9371972909123995729972) (lf 14161600707) (lf 14161600707)) (node (lf 1958059) (lf 124809066872900) (lf 1958059) (lf 1958059)) (node (lf 3506533) (lf 122060287541284) (lf 3506533) (lf 3506533))) (node (node (lf 11745468587) (lf 837765192095219742) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 9298276008120105762874) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859795) (lf 972880883000770572) (lf 1859795) (lf 1859795)) (lf 139647037456412))))))
set_option maxRecDepth 524288 in
private def p29064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c741674f5b9eda3b741658f5a8def1e7c37b4fe183f63f82873c267049d43963bb87110a1e0a9429882f50c91438e22384bc8eb71e7c3ad4dd382ae05846e950d3806a00dc86950e18532181218cc65703f60c623bec2a50ef71df43cf87148deb1dec3d686f4a1bf148c8338318a1bb1c0439a50cf806a00dc838c287219d094e2df8623036641c412950db832634a286cc1cb1a81435e3298678a1ab0c1c3168648a1a70c3c16150d18f3e1df2867c30705851a9e3d586a700a9433625a864aa19709640e046c98f5e1b223d2c7b50f4a17c285cd0b90d991afe3d886bea1932a5419a8ab0a18f036408550c5825a0442861c3a3086543063e290bf8f5a1c7285dc6110f4f1eb43d385f08d6f1ebc35b50b98f561b72833c7870e691486310847b20ce1482357c7b10d5d42d619c83351061428e1df864693970cd44e55091808a10b2846cfe70e35418635d86e38f561b8a47fc8fd11fe01ca5c7c0cd00e52e2609980729707197432f814e82a312ac250414f82a200740a744c3863a2d842614b7d8caa0a140a18ff1097a2d8639c873d0ee11d8620887590f5a1d8423f4b518c4a428a5a0c65d20c12bce2408a938f5a1d823c9c793211a2d42540c44b15011d763ba875c8f2742d45c785ab152607e42d18b7d09f216a45b08b890cae16342b9856f15e642445c886810c5e18cc5c18b410b660a1485c8b75078e15b43c9879f0e6a3fc450d50b9a16a2e3c8488b910ae615bc57986810bee15d4540501181a601ca5b6c65702824042579cb8915e61a345c84af3a1762dd485a8b8f0b562a4c0fc85a316fa13e42d48b611712195c2c68af309d2286c5b683c50ada1e543ba875d217142f639e8738a17742d45c785a916c20f1c2d58a9303f2168c5be84f91712195c2c690bd172216d485d50bda16a2e3c2d48b61078e16ac54981f90b462df427c8b890cae163457990bb8ada1e4c3cf876d097e050c50d4af38b722bca85cc40f01562bce1b18af2a16f1c7c3c3c79f0f0d42d63498b88a16742bc0d985bf0e6a1c0483550658ada419439a50b1a0061eca857c285215b195c18c50ab888e12ea854c657028612fa853d0770b151d563e08754a0d313ec83450a58b0217fc26b50a3820e0b4a850c3930a4140062d08091200141fe1de80729fb30f4422584db09ad082e32f820b065a3f6414a829720fd1b4e3d786d29faf1b7c354c6a900a9082e32f85890412082c7eb47298f561ca284fc1eb0aad1e463c887b50ead1cb63b9872ca13b111c23e46a18d421bca84dc7930ad941f632f8603052a0a5c83e84d8a1330e341ff47678f821d9a846d0912119425e2e19008a12b197c1058149065906f61ce81bca0af015482b82fea12703a408c50918d1a2e22847c44d089e00a2846c35d1721129614b8604893f12942fb849ea1170f641ea8028a1130c541b9452589f61492843c5030b920e7431a852ea10b18c4340508383ca077c28b478f8a06141c0e0476f8d421e3c2b6469d8d3a1dba840c7b50ed141fe1ee907d87b600a283dc025029941e62998522a0ef141428380288e9f1e7c3a750758b5a40e2839c5a50b151c1628085a30a2d1a7e34f8704a0e3148c837c6ff0f0b1eb43c2506d83f6093a835c1f704d2093a7efcfdf0ad941a61c98524a0cf1e1c3cf8762a0cb1e7c3c942498492103a831c1fb050a0c82830c4dd0cd5417e25d905d87ca1d9c3e0874c8e031e7c380505b85fa416602a90578e561aa63cc86a8a0ab0de41d05053806e077c0c081a6a0a301240f08259037d027e019822f013d413e35f87b10db54136061817a81cf039c0728604a097044431c8112a09300d41438293020506f631b81bca08f17e4301849ca08b120c2448604a08700d40978072892f149c1db84968a53140c294858aa08306040d2503f83d6155281ec5010a0a0e3a81dc5a50aa50df620f837d073d40e632f82030b1540de09983c3206d125e0248496a06f01240f18072a06b038c081503383b20bea818c14b029a0cac267858aa05f038c0978102892f070c01383a28927125c2498604a05b0ecc815c417088140a602583b700e5409e078844b02994096281865b0c5e1812811c2332031408607182bb0205407e80c80a1203b16b411e501b864a052a80cc033013d1b863d886e0a02b012480a501783be01240c081c28e8f09643a350158386004c0394747809207840e247318f5e1d1a36ac32102e21cc43da86d4a027194439787370d421a743d9876f097a12fc2f0855f0ccd403e32b83c70282403c350872f0ece404618f85ef0981403e3a683e4a01b19642d1866ca0170c441898072a013194c30f8678a00f0f0403950059fca2972801c7c10e5d10fe32e844b09a110e621c806b087d40061e283e49fab3f5426c4fe38b423f8a7ffc6590b560d4c3364ffd85120b1228ac5010a293fee36687ab0d753fe631c86049fef19741e884d68ce719642d486729feb194c09e833703f20c727f9c30f05813fc60a183209fdf197422884e507ae13427f6c65d08a213941eb84d89fd714041c6851a9fd31f0c7f3c7b50e613f960ba89ce9fc7024410e4fe185060c627efc7b50f213f76142831e9fb719540a1831c8f7f1f043df4fd989ae180c1964fd789ae3f5622a8457005106f628185cb037a14ba540c4dd09a115460fd81f91501153e2a780710aa1) (ReplayFast.packedGroup 6 0x192428b835306a20c448bdc185034545e60c08516a2ef06b41c8852ea2eb0de41cf517389b6112c899911b071a0f0c25b813108e545be317854722de191a8b8c7650be145be2e3862f076a0f0c295516d8b8e18bc297852b03ca15628b5c38f08d945a60f281bea2cf06240df5165a1e20e3c238812f01ce0abc081515d8c0a128c07590f48f2f45743cb51638682199a1c2c3850e8a01528b0c5a30cd5457e5b6842ca2a318ac257807100de01ac8a8515d8d3a1f2486b515b89ba19ba8acc69d0be1455e04280b0a2ab0f0c32551538966192a8a8c64720520ef422484710946453e0708110a1eb04ac08850218c5643d40958111204200941d0514d83e2154a8a5c4ab0c8d4526549876aa28f157c33351458e1e1a928a1c12f02051ce639c87689f870e4c7e151418532007c0a5513f8ae2181289ec1931ed944ee04280b8a27314041c68471226f039c081513583420afa899c44b09b60e34236513186c613d2897c6c90d3544b631584b10c9542662d29098a257021405951298b9e449e3138680a24b09dc13a8072a247136c21f51218b9e421288fc44721c544762cb850ca23716941c6851489bf16a426f866aa233033405b51178b5219b2886c5cd210943de24384b6a1e316a4270866aa1c70f1c25d505b83b2416a865c1e70355431e0f78552a1570f2425d50a184f609e4039509b866a199c858879ea0d703a4088505f827e0f1c25f42718d4a1c3c1385021893e12742298110a03f07ec190501b83de155a7f8c6270eb31734340447b8eb22a4c23d4fe1819602da215c57d08553f761bc83a29447288c0ba89849edb18447b644c38cae130a7eac65520bd1b5632b86d496db011488647c18a0243da1ecc01707b1148627d85208f6b0f1c5b647b18cba3f523d7c033203d094e27d82528f5b188485047ab8cae3fc233cc6530cf11ea632e90f08f47058c6e9479f8cae3f823cec03f218d1e6602490ca8f2f194c87147958caa42aa3c6c5b920d51de609790208eeb01fc80d431d8cae0c72286c4f90a1903de01680f6832f00bc0cb4199805e06620cac02f03290e1e0188386870b00c41c2438980620e22049c02b012502560158094812f00ac04b410b807e042a086c03f0219042601f810881f700b407d40ad807a02b2057c03d015d06de02081b6837301040dc41b5808206d207ec02d01f9066e017819a837701040dd40f9805a03e23b9c6571fb90e5602183948a4713ec291473d8f6a1de2356c7c10d591bb63cc86ec8d671e64359470d8f321c3234cc7ab0d311bae3d586ea8d9b1eac36646c18f561b02391c73d0e451c6639e87188df71cf437d47658eea1d923a8c7750ea11b5e3ba86d68e971e7c84d473b8f3e1e72389c7ad0e250f2e39d83ca8e8b1cec3a247418ee61e32387c7730e1d1bbe3b986ee8dcb1dcc37246f18f621d0234bc7af0d2d1b9e3d786e68be31ea42f846ad8f4617c22b6c7970ad91aae3ca856c87971d2c1e541fd8de207f202ac6ad00a91a9635580548d471a9402a469b8d460152006c69b00191a6634c800c8e731ce439e87cb21ad41e62d984fb20f11da60a1831b0bde194c18e856b0bd2159486b87c30f6a1da426043218cae0c8218dc65706350c7e32b831e8ccf194433344bf8caa12fa25dc655097512f632a84bc89831954260450f89f2143a87fc04521fd431602390c4a10b196c842504b808e412a04fc0cf013d420e2809082a0ab012c82a5093808e424a1bec04b06f941060ef9040a05f00d4817449783ca125a81ac035206906fe02481be838301240e041c38092070a0e3c049038d0e8e02583a2874f012c1d343a180960e821cfc04b073d0e9602583a48d03196c34041c5809207120d2c0370349135632e84d489a7197426944d98cba1362268c65d09a1135e32e84d695031974540467389be19ca337c6590cdd029601980a4814300cc050418d8a0e06321c0c5050701040e01a8102816b011405a40b9808a02e2297c5030a5d044e0238112822b011c08a4119808e046208bc047022d02de02280b68163011405840b3808a02ca051c0330145029e01980a68223011c08845178a02145a28cc5010a3114b6281852c8a57140c29541a3806e068a0d5c0370355069e01b81a6835300dc0d4438f80720e3a196c65f0659146e280851a8ce31964338466d8cb219b2335c6590cd52fae3288bea9fb319747ec50ed806e43b2852c65d21491e3e024878ea07b00e481e47918f2215b27edc14320263f6a88ac35d029d1a5e34b800ca223189c324510fa21e06cc8885113a1ba0952888ca5d020e3132887cb1d020e282a886c0b1010e442e044858aa21313240a75107874614141bf8604a20b181407991038b0616040479076a20317d432350ff811202ca87ec045009209925f5c6550cae2faa87dc59b0326086287ad0f521f3012c24f46798b7e186c33c50f78a0e160c0d3823e86170f14207430986160c22861c62b0956192a1ecc02107b2430a87ac62b093e12841bf83a0a1e7055c0b08ddc88bf117c30250f188961812184c30900e543be76081611c1543b602d801b034d43ae00b8019029943a62598646a1bf0c3c163472f89f616fc311872e9087210c41a882f106e13ec2df8623036607ec86f472f8366148a350c6a10e5d4396837824e9edb13e4872471d9ba639ea167c1070f5a)) (q (ReplayFast.packedGroup 6 0x1ce41ae8c6d09e213cc32f834906b231a4806866d0ae245720b9c73902e544fe2e190d6a0bf19b42bb832c9feb1d543a64c698d1631a20b9cc6b06b205ca68bc6b30d8530c689f866c869b16ac1a6866c965f18b48ff47cb81d2044a3b4c1f723a11ce668b87cb165e12e427884e123c63ffc3b4905f236612fc2f38563078e2f644cf8ab5066e1ce23b4c771217a4844618832f0ed24822618c771217a3ffc22486590cda15c49049151144618e48fd860518620a1c90a8ff515214856199876898631a2c4eb4b2f897213c42798b2f06921964806835909c219b42b8915d18621a2c82fcc3320be276a909c5c90c6a0e742954b2f8d3a1f2425c84f309e20d2432c900d06b2288c336857122ba484480485c306b62cba908c17513b54576224862b230a12ac861864722ba0edc8a6520f87861562597c68b165d482e0c986110a1d1f2e68b87caa40f0c04900c2870581476619a879ea3af18b48ec47cb89721f2c27891d719221a2c8fd8c8ca3af47ec6474d17a4020b2425c8d1706ba482c90384eb241e050c27091d6a41f2f8422391b2a40f19848f19206a4170b2425c8d170caa1dc485e920b050a050c831831b0f560cbc0fc836314fe48362d5866ca4170d74904c175132d481e8eb84bf09c20f24620520586a219b2901c1fb0f5548061b08a22a3ff0c0c32551fd86760cd44bb51fb860e430a8f6c28706060afa8f2c1ff0b1547860c982a4a3b30c1c3254c3193ae417c61851d7a3b212fc27591d6a3bb0f242e28412a383171c29751af864e18128a8c28522a144861e390a88f9705cc53384a582ea27620b9cd17094a44840b9468383662d422adc69f0ad905ce5118be7050a292c4de814f067604f47a1831b06da0dac39a8733217a3ccc79d8701217e1ef43e580c702e607648d78c6d06d21a0c80482470ab609bc8b1870b0e520bfa8d7c28506c646245918c6303f6188c2df81b305a605b412a5121894a0d7428b4bf7867605048db44a58d0e288c25291af14d112965118bf7094a2ff41428143236e2fe619d89da8abb18d430244a597ee323c5fc8bf70ca2345c51189db09c604fc2528c550c4a111c25e876b0d3a1eec2ae44a58cbe4784224862b218612ac81084a10626140c2528110a21f159c25d4bf985120d1418782c1057e2fdc1ad8b331a2e0c3c51190c308ce040462a91f3022e041c642901703663baa5fbcd1717f20d745fb86911e552fde1b191891fe21944511902122421dac3b88a93217a2fdc22391e4a043430c25591dd20413cae0ba89d697f3345c7958bf898a301f40144bf986c60d748c48a2317f246b4328910f2366111c3488c50a367478c25e5121a3da111c61c91b317c12fe68c4865b22424214318910d0af20d745fc84490942181424e80eb022201bc094905508e12fe622c84ad095218141468111094e0e8401080b902aa38dc0a18bf89c6f38dc0b68ed49e57196c68b862706c647ac18791890d0215e41ae8a232186116425a8605022e0a2c0e38f2aa21f1dac3b88a93217a47048f24f2ba3c6053c76a910f1e5547e60558252a3ef0d6c5fd51f58c5214ba8f9c62923dd47c631591eea2c7183c8b1455d93b62e34140860f068215743d351eb8c4e47ba8e1c285238547965f08b1d0286418a5fbc65117ee183c8f551cf86c6282a5fbd1ad239e2f745f091e517ed15762ae8666a3df0c3c32551ed897612f41e4813f135547ae8d68b6b16de2e048f2c107072612028d6c6230c4a313268bd1ad1a2e299c3438a68a3bf04a40884d17a35a13cc27891e51a2e32428a8c7710d3a42f43e487ab0aca402268bcc6b1226244427189d9027e345c3458c8c9a2f430c8a891df2016197c21b814f1a2d47968d691e50a2f1a1c63641a18342145a8f2d1ad09e2479427951e98c4606cc39790b7a16e0b328f3c4fb0c461e9a8f2c4e323c34784647c691191d478651190c323be0c3c32f868723c1478e0a1813f132d47865c689db17fa0a04199813f236d323e3438c8ea3bf112486184ab0c564614189830f0c8e44e48a691dd80ca45428edc5310a59476625f84bd078e111c60851d787920f1c60451d596c242a28e9c1f9067242ba8e8c0ab0b8a09428e7c143050a46fa8e6c6ad0f653f5e7eb817aa35b46b45118a67149646be1ae8a2f06c6282c49c865102820cec8d751cb850a2d428e4c0ab0b8a0c2a8e3d17108f947160d6852ea3870a045a751c1820e42728dfcb7d097a15a48ac51bd820e189484e51bb879202ac2e2840ea35b46b40ba89bca3730a1418d51b7a0260c6a8dac12d022d46b61ae8a2306c605d48d64bf98d222fe28d6c65512c2265c8d6814320c613ac39b89ab0d3a46ce1e490a8a36346c45c5833317f546c61a0833b169d46be8099062a35b26cc4b089972357111c0fd8b7ca3530f3427751a783c607128d2d1a506820cf456f51a597160d0c54851a393b21a444eb50a78292051c19590a6a3431124237519f80ce110a8cec13d0635466e14482c0a3330c940a74e619e3605b47304235846a162a8cbc1a1232b169c28d519383f20c728c8c2890c09463e0409018a31b0334221518b950215d45a051898c5e171c3405187803e0a628c2c6290a060e7422490c3095645728c1c5a30a8a4606335864708ca14528bcc69d0979420e8419179037d45fe225846ca2fb18a42a285a3201a) (ReplayFast.packedGroup 6 0xe8a9bcc3c3096d4dde0d192ad034d4dd61fc80a08db31b640bd53738db61afc218537181ee413c0bd536f80f202529b6c1f100e54dae22584d6a26344c405b533194ca1a445335313823a4cc498953698aea10ca057c077017a02ba177c2e705de18129b3c3b5073d4d9603e80c901414d8e070811285ab0b7416a8604a6c307ac814535f8896134a9aec82d105601ca9adc3bf096d490e0219242a6b3004400c8072a6af061414c5355801e005c03952318d5e48c293bc06700d649da9a9c37b071d4d46315862907450e16021837507090ab615681a68863048c218534f81e2112c0a9534d857240ba9a5c0810106162a9a4c48b0f954d1e289838ea54b077c952534582de092c056534382de4862992c02d2649272e4c989cb12e51f2e09687caa683032480c533f8892129a3a4c6f10e914c8621583cd0852491c2e89320a21b13ac886533d81b60a8407b533b825a122c0894495892a03b408950ff884243fa99cc0e921894cde211839ea66b072c0bf8198a66711242558470a663457407c500781a6401a6d4c07b01591e8e3d18da902b636c298fd31f02ca056c64e473d8a1e1cf43c1532f810a41da95dd30b25754cb62c1932c9a4b338c6928d550546337a665c0bf19954cb6121922104814cae2ff838308e14ca614f812501ed4c4e06c8108a1b34c4c86c8d2ea64f0a8c90a53258d521b0c07c532381924c8603e80b0a63f34440ac8ca6994735540b28ca2a63b00dc0198242a62f160c30085010a0e090411e92bd262d4c6e061931980f2024a910c5010a0e488298bc2c1034d338e98b8ce3053a336298bc29f054234a298ac3f501414c4e0eb81d11a414c46018802f1a554c3e987816302b6335a987cce302ae3442655c0c3195548c635f9230a61b00b40188ce4a6074c0c653816119c54c0e0b19302a617005c02b80a0a6130aec97a5307808200f465e530580fa02d2981c16519314b6e1da92daa603055c68952ff82ae3452973c24b19a54b3e2808503259e4b9c4e2c5390a7a271297ecb7b0a6a2e0297dd03500b24af297bc12925ed4be635b80ac8db31b643648108a5ef038408152f58a02141c96052f3803a0282978cd0d1a0e0a8466b52ef88320e82976c0a125d7007408152e98bea17fc28185050946128420b83a09ab7366431e8d5aa5cf140428189cf0a6a271a972c56b09814b8e280850703d6069a970c41d24494b7e22384bca5bb017c03480d101a61f0296dc5030a0a121c1d152d98fb21f6c03952d78faa1f5c03952d587da4b4e1dc838ea5a316ac33552bd806a4af2967c5010a06275e4e489d70a662742966c3b901a20fc422152cb8a02140c02e805b0aa54b26657816119d14b1e657816102b233a47ce8d1aa49f034492752c5a18e1922961c0d10875428e2fa83c121454b060f481a6a57f048c0e89260a57b038c95dc07f20ed4ae62808503256f01bc0368552a56b1dc485e831aa5670f2425f52b181a61102957c18905314ab62d38514a55704b42478114a5530f5c21752a783c6070a952c18103454a8e29791690a554a8628d81eb0a293e7609890349eef380c7bb82131f394a7e06780d3080541f6301907ca53b0f44268529b895647c294cc4490c094a5e94b89608f5b13ec3d652978d1a0d744b3507d89b20f7483e4709818a09b404986af0e114a563b786f2a5271d443bf529183d606aa947d1430c954a361a8866e889b17dc226864725170ef41c745dd8bba1784549847c8a430e4c29052898cb618cc943c2870c094a160fc90aca50716a4902528183f2250293fc181037d49f62fc82bea4f70e342d2851b057a11ca77fc10707263bfa93cc3c1088149de22484b68a9716941ff84070a2a03442a6854b00e506761228241033a08140145275871a11ca0d0c5a7034149ce39781b30f161c8c16951678a92459c2975271a4da04b408990c5090a0b9c935526f8872110c0668432a4db03ac076926b8c7e1812934c11524cf03b40758604a09701f406490190142489405883cd0ba24792824c1290222412c8248604a4cb04b42478112a3eb15bc2be84028813154c8fa8558880310242ba8400852b0ff41f5858a84130a54104832ca4c703dc17d872d0d894986061802b007e036435186bf24b9497e1e08442a4bb058407c443181b6055c07c442b885610c292dc043007e3c3a92cc55724af01b425b525588b21812929c0d30885494603384b6a49f0fd4221524d81a21102925d23f0885492608480090369448e1e89122a48f15bc2be8404a3cb16b48f2524580e201a42205243875a1a9a920c5750b1208f291fc3e907ee162a91ec4b70c52181291dc45b0c091446288838ea47303bc302523781b203e291ac185034d48ce15a8102832b01440278053032a1b9436286b5246303dc0028092a45f0b8c16b8604a45b1b9435a522b81b6057407c5229882e12641cf522780fe028235cc6af0d71489603e80c90165488e30085f505e548860f381a6a2a3422c8a8521f83d2069283fc03920fd487622884a0a4370374084521980f602ba746c02d006200bc746521785b6045a2a1c6a50e82150a7eec3b11fb948560bf8194a42308ac0d251b3872212020b9c17309ba46cc25251ff8c5a1ea28d9c6872365478e34389d8a3670d74908515d8d7e1b2a8a8c5c90b1531a603f814c8e730324053417382e6))) (q (q (ReplayFast.packedGroup 6 0xa92923c56f248e101c1dc8440a93f019c13e455d88a21572a4ec33727a5526e0d98733217e0b329fec0230295443e3db87b30f4e1d9c8874763a7fa1d8aa4cc53920cf1de4833872e991f18ec3478c8ea5cb4b941905149820e04fc84e91490979525e8378254a92b166c355542b866e07e42ca942aa927410417954918b1e09a4905948f8dea43ea3bdc35120190aa60c9920b0ef60aa2745c193067a3a2aa46c08b0295522e2cd828306624a140c993d6a913400c3bb54458286195c901943b2889516e1e4945aa90f163c3a5548583c209f2149c50120820afa148c29105250d562d583550cd9520e2be947ca90318c4302547f85621812a3ec45109ce13629ccd3990afa51d2a3dc037006a0b12a3cc39d0c6a1724951452583661492a3bc4e90eb151d62739084a8e70f342015471a25e042aa16c08b285951be2e3852aa8db168c28d546b873a14baa34c039006e146a24ec6310939519e1e88404a85750ac18f5465a7561812a31c143027a270aa30c5a508050e1e2858386a8bf2b6c2998adca8bb18a4295545b8b8a1d2aa2cc049009614baa2bc589047d1b3e0da86ed0d9d515603881c0a8a706cc3c6545183020702a27c5b30a72185429152f380ce4bca870c025004e43823b2c7650e6d513627d85bd0e95512e228860485270a4c014544982b21e8aa23c06f00da1562a22c7330acf13042b387a6a88705045285441849e41bc291543f8b8e18bc296543da1ba4742a1dc6570ed61dc43d390bd0ad20c82a1cc037006608eaa1bc13d02862702a1acfe7063950ce01080250295309e2c9858f184d50c61e68404a85f00940aa542d81e20552a15c5ed0e9550a604885a10435509e06780a2a84b3aa40b08e00a8473c1472bc16d1cad393e7278efca843080c144834b0659323629c82529907323463ccc790a6a320aa0fc53d190d50762fb84d8a83702ac72354199e7205646fc541782c605946df5415878e1302a09d34b0141504606780a6977715bc2be83fe964f2eec1b28b26a81f151483dc6290a59395672a816d1e053cb6010907a9bdf37bc0ac8f2ca81b3a640ab8f30a81703449c854098a66322a8afc57f0b0616248af5407825a044aa02c53918ed135e301832709ad500e95085570a2950062ca821aa7ff146c95081a2a7fb1e1c29247b5878e15b43a590bd0eda1ed29fdc69d097d4fe603f80a4a7ef07ec14281b327eb0b3412793f38e021c7a9f8d063022e04a416053ef8b2e183428753ed87a241d29f5c02900964ee22adc3c90ab647429edd3df041143960d990e527b54fa60f88558a7cf07dc87d53e58b3213e40c981f7067a1dbc3798fe2a7c714d439753e1876e0e7a9efc01f004605329eec3c727a14a5613481f7252a086a6f1c091067a378a39ec58f0a661cf49ed50b78c4606cc85b93db8a661cba9ecc28306664672942c28306624a129ebc6110e6a1ccc86887130a1e18f4152524b81a2492a91ec503247945462819150a14f197c853408d8b0a02329ddc1ef27750e161d58384a62f15c498b444d88b61132931c12524c5459e2fc9166a20f012c8834fd5878e3f529a1c16f26854d1603d9344a4c3047c930504981c2412292cc3c324b149ce31192728f8315c43e053d3850a4a129dcc5c727a54e5e09293b8a67b049499e532787b64e5a0e5c1cb264d4aee01992baa4bb048c92e53d58d26323a9e5c12d27954f1620e9118a7830edc9e2538f83d64f029bfc3c120354d8e1e9938e855b07a4156534782524d8a996c3bd268d4c6e0f2937ea42b072c90a52dd8ae24b7297cc571265948a60ac931a8f5b16f43d65217876648a2908c1e72421418e09592168f3b04743ce479983c21e623bcc65720c51c1e01a877884df030413792f90e0d256694b89588ba303242e8534180fa4d0293fc1df24fd4c160649304a2eb0ec48ba505587624152820c03720814f4e31792a2811b03c404681549c9f05b472753ab851a4eaa9e8c141097d130e22384c28c6f18dc2974b8983da2e229e7c1e703454f360f78558a797124408a47a58f4a1c6c16653c981a2029a231c4630c09174603e92250ba202c29e3c51503494f1629383a0a257033420e912aa787174421653c18a26069a9dfc0cf27214ef60659156a777494c7f58558a7730a8407e53b780ce11029dac0d107ea489a9d9c64506e54ec68b6854e9b5305ac6d44245848a03f2803c1ef200d022e046808b0b154ebe06981ef04f94eb6255854ea7570a2c01453a98b5a162a21dc41d019a10ea9d3c28505a6423485651918cbe46428e6c28b051a422a1f1c3c507c5458e8b1828123994e962fb864aa7470ecc1d053838cb6173c34085f50b154d0e9a180dd27054946035925084a316e412853a189f616cc3b7539f8b4619c29cec4d509ae114427a539b85120d147f9538da71a0ffa22bc45709a14e6622884e709a14e5e010802508aa4e560a584d6a7270ccc18d539180fe40629c7c09b040a023a9c6c5ad20321002989c0d926254e2e08e9236a70f01dc9c353898a9e3fae2d28feaa70f02f404a4225844a162a005c00b032d4e1600c801102620efc03950e3876a01ca5b0cb6121c54c560689314a473106405942458d8a1cb417f423b847615dc12240f181e248e29c1cffb02114e0614682c08e930e543a48388a6ff149c0e1537d8766105c1cf537b876e) (ReplayFast.packedGroup 6 0x1cc53285351aa24b9c06686151a3e1f2c9a4913b091e10a230ac13d13b50bae197850118f6140c64285f50c0201a41af835906da2ccc5fe8a690c9216fc0fd8a650c2a14d46a882eb05e64b9c058801d2676367a175c1ad05d6148c682878302d250d28aac5f50a02140c2a781e522a955761e18552a2ab45542a9555ba2a6431aaacc23d15c1555e0348552874f140c282840b01560e4c1d38cc8a5cf4b9c6a05555877e1102a48c1f7292154fe1e0953298f331e4532869318fa321a63cc6910d2a31e29eacb9116fe14d45c3529d93be1a3c4f04ff9a72a323e7fc8c8f25394e5634593698d1a299294ec69519213fe69ea8c92971f0efc5c74fc585223fe2453c56f26d1148629080570096011402e88a70856110c0258045114a3f12453cfc5114e148402b804500ba22dc22086951176397c89488570156203a462c451253922be31884512a9122ae1eb953e914b17341e684328a43556c29088a70032005c45288af07ae112c26e9394914b22dcaaa88ab21e2229488f876b15261a34462880f06c246f44435555916e148445384eb0d1a2312290d5570a423f16aaa88c48a433f14aac88bf22c2554c4ca955d0a621482aaec6271f8a556445f91818b4646027e2c40b00ae01742208fc52ab722fcaacc693116d3f16459804b0032006c02d805d0cb255544629553132a555c31388b70aa614cc3248d931f8a0e4c45590d5061e0a6482245218b7a12ac26e88ab115e111c290555791761a5445b55558d1a22daaa9c5c70c5e5162aa8c3b5077e10a2aa7c3070c5a55368a992c4aa97447c5f3868d17d91dce3c190810ee54d8601b93608dc3078c0df40fb824a0bfc39386bf0dc203ec0048198aa93011c02584a6a81f09cc11f5083a81e169c2a29082aa8f41dc3d45545859606e28efc0e123bd438e02590e29e572d449f982548dab0a1436a4a659e5629929c9c2832725464e19b9192aa5f16fca97554383f20cdc32a94150b4217ac3da55418b3e0d0c333553f8b9a10caa9ec56521ad54ee1d983a2aa7316ac5a0553788961362834c62120d1519632e858107ba519230dc61b21ad539e311949a9fd34a147f494e6a90f13e4a43553583f60c72a99c5030a021552a98c1371fb1093e2dc872f0366176412747bb8672167c0fc87370f76050433385e3063d525627c865703f25252a97d4cb0366437412754a18506476419a860f294154b60f581a49cdb39b40b68e129c97392c0b68ef6aa571d9c3df84bf097a158c2f3c5e721ad4f7e9ef81a8a0d316f4834552980fe00a2a25c65d2895549e2de839309f63f7c3ab840caa4b00dc01a82c2aa4713bc340501d84060d2c80e545b8cae516aa90c33b2161547e2f784bca8b7050c1e4945b0e6a1db4a9092028f2313e42cc879106151d8e0a183c90ec61cd43b6951eaa4317bc260551f898217bc80f551d869e0b1aa8dc33912a954660fb813d066e0c722c4c58907fd545e380906caa2b033c913545b83f6516aa1dd43b09811d8e3ad91ba89031d8c24055138a66297aa88c5330f59471e32b8285020e18948e3550f82ea277236ac1070da95436069843c882316e405584110ed1542e1eb84d8aa1309a44a95507941e09a44fd4c7d8a7214cc63e55058b9a10a2516c3b5074513461eb84e909a126565168994aa0712ac2774a2d82ea28b2a80cd17271553fe0428154a6db0f049b654fd8b4202447ea54fb831e1c12a7cc46523e905462248150a9ef007c0118152a49313c421444138eb6104a366c6cd0dd64922a7ac0770159132e30280f10996054aa79c117022218ac93354f1845e4efaa77c01d00ce040aa76c655223e111c8ac50ab867a1df23b9c447215515861e381410ac21d343b384be8ac30f1c0a084bf0ee242f43b9856129c54ace0a092b2a09f413c07e54eb81b24c92a74c3c70e954a9638292a50a590a4e3008292a50f19649434387875e0e1a9a2c0c12689539e30e94b08abb19742ae4c278b22309a905c59b24150ab60c282aca2cb17e48b251638c1e458aa6cc30d29b153960348558a9c70f1c1f2477d8b36482c0c9877ca9c3048c99254df8a6a31eaa6ec333066e2a52a4dc2852936532aa6dd1c928df1d7439b528183f64a023d3c62f28dd15a63b587710f4e42f42b4831ea9b307ac16354a58b3e5292a6bc1e706e5535629c853516f5534e1428169064151a62d19468a9a31a847f1519d850a4672a4bc1b3292e4f8a3c8c3c50f21104620894cf8eba1c0aa66c69f04a9411e32d86310c0a129c823812d24ce0442a65c285063153262ba867086f30de41c752e59fce42049724ab98b262ae2a63c1631ce14e4e0a09392a98b0e3c23954c38afa101aa60c609050a0be40c9928506625286a508732a97f195c0fc85950e9552f609e8a4aa9770eec23954b9949e041c62554b7a96e2a44199894ea96f0cc419b8976a96b415423854b3959a05044a75415828250522b3c1410acd4f5e0c9859b27ad52c62e090d6845b01a40338314843f087c116858aa0a341441b954af8f0e1cba3b4c2690ed152b60948114a9470a04a5154ab867a07dc1349428a907520ca3a54a983f60cdc0488269215a1a84a0054a783f642c22aec5030ab91e7e801879ea37f0a1432a8143237d507627483d7283a51da858d0b12159529619c91d3a3a642c68588666a94706b416654a18e26)) (q (ReplayFast.packedGroup 6 0x15c428385051ffe067c4878241262e0cb4596826500fa03fc0144c679a1233bc1658d0c965b2ce4585833b12cd243e7ff827316721a4c599490d821e140c80b85790b061404283805b008a21bc0d2827304c90a4e2819565191622845968c93021e18046448d55121a243c1608293170f477c9324add859633d2487c50315ba140463b85070352436c5c3490d8a06298c6498d550c020d6c4ca890d121e043c2bc85830a0215c4283850504e608f412090171a6a0994165922500fa33d401491df01d20b0468881a7028601b46338ca39fda045a644c50306b634744ca48a18a06141c0878247038e324c6b588a119120dcc2808507064a0d141a38d0903523484ab4815719b634fc2338d3c991322846b585010a06141c0d98c7719120c941a28347170e27540d48add0326348c683824b02b232ec9a08c9e9913324c1b948a19ad6091c649810f0bea160c300850319e222840d9836d065a27546518d312ace3222651cd5502c6328c95e8cde9a63140c4ea86010b060cb4649810f05960be45c3919b23be4af467a8165193533c62818507021e071c64985830c0234c4aab836d1a6a0cb49de8cbd2b0229b40b689df19e2058c8ef8cdaab03324c2fa956785d61922aabc63b0c7a3504ab88d3ca5cf4af402b9390a4cb33d41658d349ad7043c12383689a3b0cec4ea4c9386de0dac2b8866d19260c3c6474c93ab02324c6a8836b1af2043c9538d410ae219b42c185010a064bd4697823d0422559c56e8aa106b606cc5414c9386d6043c95385830a0215c42818c931ad60dbca6f8c8517920c3c0d992f51a4208f468e50c98c4616fc9fb4d6b86de324c2b8836b0cda160c280850729be564c5998311061e0d6c0d38b8d17fa08f419a8d1d1a51324e2b8836b0cda563409985830a02141c9328c9306220c3c0d395912b1e0d6c6b5823d219217646a24d6baaae141c28081a70ae219b4649827304ee4b9c8648d29032635ac1df88feab23499418795570a0e140418881a70ae20dac3368c9306de160c2b8823d25ce564419f8d44ab27324c648559184d24b9aac7c5010a062cb45998533165556361b595810bea191c2b8866d191d32266448bcd03662cdaac5c16119654a7694e89daab1314cc6bc5585ab0a361aa6fd2650a02140c53294df1909561e1d68d98a5ab140428292d4ab0b364c28f8d3aab070ebc6bf52a78a06141c95348a19142243c0d9886e992714042818c929a3b31ec68e8b8caaff1404281957eab0355ec32285030a023634abfc3c1229955f62808503229955ee28185010a9d55e6abb8ae512aa0cec5585577aaee300c1a1899caaef0ce419b89e0aaeb27340ba8a5aaae7482ca449284aad355a44be5571878655b2ab7c16102b2335aab6c1ef2a654976280850724b955ae048900eaacf4324ab38b92a193432419f833916a932e6677816d197107060f281c09a17341c6858213193955866a58d2d042632baaacc5f50c95553e1a78372aa330fc41c754358a06141424783a2a8130cfc86d4b918a06141c3cc9222821f043c5c885312ac1324ea048c8097232e44aac810f0a02141c649829b286a357caa78fff035234bc14e835f2a31553eab6943599260a6c5c89559021e4b8c1af954f286a3492aa7c32f2a331404a008fff2a3205d44aa89cd2922259aa8cca1114b652444fe540194de05d44f04c93992650045c886012a3250d416055198c021404283834f2a5a50d416154018a0614042a79559021e15c45c98fff06b2475c54a8b552a9e19b433581f9065e119c1af8a1f12fa2bd4a8c82690e6a337437b81612801324eab7836d19263ffcab78351152a043c6a8826906be2bd2649d56f2ab2043c5c9834f15ca55acaac8b910c0208a486a82c3192636742338d5aaadf5594ab6d0d5191d55ae1af8d5104d22ce2ab2c5710cd92e4608783070602559434a8b90aacb0dacab2556992aa064c4e655658a061404183854f021e499418092f51a5e55642b895650cda559e640819315c955962c1857106de08f2ab1c68f1801555e28085032aad50d6a1a85030a02153c8fd9346aac34354932555f83d64d84aadc3c308115566349810eaaaf2dfc2998b86a8bf0d3c0d25435a4460d7c0f2878ea80b1404281932f80d6555a932c50324c94b9e280850328bd4996932853d0a663222932c5010a06501463f42298a02141c114925d83ce069268ec19315c12fe6696850b1b010e9e1dd846e860b001492e410f8a0231ec2818c850b0615c4283810f06b22ff41d38373060a0c0468e81a72ab10e9e1d3810f06b22ff42808c7b0a0632142fa857106de19b43248c9114ca14d45fc8d789a3b0bd4183830114ca2e34304853506620a0c3be43a78a0614042a7810f060e0bae28185010a9e17d4aad8372821f140c64285f50af2160430085010a0a0bac2a792b9060e0d7c1ac8b3317fa29a48aa864b05e60f0c2a980691a3a4994074810f18aa4dec1d38c43085a10cc278844309b64292932ca690af21604932933b0866310c0558cd09a3b29a405b80b122ae0074089933b1fda31b40a18d1c85d70dac2808c7b0a0632142fa92e705d60efc3248a650a6a364a973c5f50c9a34166ad8a648c2b03a499742eb85d618541af878e8c2b0bac2808c7b122e24542818c850bea15e42c0860105e60d7c1ac836d025a2ccc5fe8a690c92) (ReplayFast.packedGroup 6 0xea41e590c71b09143e17a82290a1e339469582a1024a4c340e780410d521cac29dc09f05fd143e05f80c3198e32a427bc25d00fa02ec05843cb8752560c1d694351af508a63008229058248820ddcce5024a073c695817f054206d4373872505f5027e04f863b2ada0f0c6bf409f8c7a3612004c00905ea06b408292230596073c02082fb05fa06ec695931102fe0a740da8d630dde0f2c05f80c3018e331c6548d4700fa027a1e5c63b0a02140c352957b1b0a14ec29f8bbc80130b2c39286c90dce0d1c004810902da05a46c18cc71a2644ac6be41bb8596073c02085010a0e0bec17e829b244206a49718d47041e3614063826d0e161bac1a381bb000214ec353437788ce35fa1a3c1cf059606d2175c0bf018e32fa149c307254d09be2fa91550c9107f629a853314c90646032890e821f05a40b58cb6801b043c280800d1786324c2fa81fd03221924298826f05263ffc1a8834915422d0cab98b9c852700340878bcf021e00343498bc884df17d464986490c960f0c08785011786160c30085710a0619b45e782930aa50646087800d0ae209bc0c8429383d608f415f8aa128122d0a137c10f001a2f341378691179d09be0878501001a2f0c7ff835106922a845a1948b173907f6006836d192605c40878571032319b45e7810f179a1a3c5e4400d801a0db413741718bea1404281954c8277140c28381e1038504e6a928882801b04e42c1857905d6324c08785f5001a09941ad834705ee334c324813b02d6347c6cf91091b3904ee536868f14d10036137829305d6003409c813b06b605c409c85830af20bac87e829304de324c08786010a020d5c9a082c323be2e1c0c8899d139a255430694a4832304e4137832f0a02064451a8a5b13fa0a142cb860d0c9906460b48159193505c6137800d02720d3c3498b8c82770cbc280818f06b60d1c09d834f16aa2dfc50f897d27de52248ce413b992617d42808507035254b415e8649268233b4ac5929c82730034175829304de0cbc2818c8b1726188c1ad834f18062784572828503f242b439a878702764d0409c8a6f027a342c64e82bd2add04e6137829305d6140c6458623065e00345c9835b18060a141a78ae503f242b439a8787027204ee2808c810a06322c2bc858304ca06b483c8c9082730a4c0068b9304de0bac1a785830af243f464986010a02141c58582c32a5a2a0a006c17105d60a4c649810f0bea15e42c1800d04ca0bdc1ad8c030c92558c5fe400d84de0a4c17586d702e2228414d832f0b0613dc28085710a060d6c1a38c03132a230c4608bf5133a0d5c51a86510c1e188c2cb820f027e04ec09c866722c61ee43d990d10a1e14340c7819106ee08fc34c800d26ca48940fe83e108160f2c9d08bfc8daf0a6c2c1857905d643f4649810f0a06141c36b92f7170e09940e182f700da40d41a38d1e970f2c2c1318c66961700d42838505010a038c01446d782e20a6c1758c930bea1b5c971835b068e19246af82f918011b5e1378c9325e20c944ce8175146905c614d85830af20bac87e829304de0cbc649810f0ae2141c282831706ae0d1c54192e305ee503c132803326ca01f491280a90052323c95c8b0b2802183c5c391b925e21cd439b814f21a21b5c8618170991316442cb8c7a82e30a4ca0085ff0a02136c239838302e2447452d417182e2041c0ba89b8970f043c2ff8601026e2b7465180f29617324c97b92fb18ce3f6456ed463288624fa541c293192617d43248c8e92cf050c8db490f8a02140c0318552868f324c2fa85310c92537a175c26f021e0bac1a3836885d722841498b390a022cac2cb860d04de0cbc54182eb15ea0d148e98b0a8c9b07e485842eb91422a0c1498b390a022cac30689672a821ee4868958f24150a4e13783510c9a324c137850105260d24140850305d618ec2a794df1abd1936137834904de0a4c14082f905d70cbc1b685071ffe14040d4810f0af2160c1b482eb0a620bdc13293410c9a24364fe817512a91936280864d17ea2674308859b03260aa40b08c9e8c9b1404ab9957485ef140c28381e503850bae64985f50a0219246008c7f15c6537cab94293943e05d44be426f91420a4c486826f0c02160c1968c931aaa0bac17c810f0bea140c283835b038e2cdc3258d3526722b72175c10f19260bac1ad8af485d718046aa8503057e0b0480b8b8684df324c087860105ee33d413791df058109be137850116fe324c175958917190bde1378c931aaa043c2fa86010a02140c28382cb1a6a070c80b81e5057e35e432493d484df324c6aa810f0a06141c14d82f70c9a34d40e181c704c61d1c80b806d03ca33146a28d251af2453c67a826f206a3442137c50100f605bc137853314b519366498d5505f20a6c08785010a0e0b2c67a864d022201b409481a719c5193614d8c931aaa17d428085030a0e141407080e919c6344497181a71af201c428f8d6707420e8ca1a8fed0c9a29b463881431801243648688a12aca243c1ad8c77965a2e4c5aa833b12f92cb659683410666300a596c9e1066a2672487cb3915ea0d044b3490d9142324c30082bf121a15c44878b2d18ee0cec19b866d15c931de63b8175142131de2b8835b156219b4abb4b2d965a26741ad8966965b243ca8d85710cda2782487c10f0a06324c30082bf202e0b04a9285790b06)))) (q (q (q (ReplayFast.packedGroup 6 0x11a41d383e102524e2c16f853f1a2a027c67d42df80021c3c2328cae82531abc35f8305012900b600180c71a91000e3cc80010e1e119423483a707c21ca465780c3005a3624001870b1a3500b6000870f08ca4b6c6cd400380021c3c2328799195e030c1dd8469074e143c6ce8729024600b438483e1075a000c66793870d621abc360924302524e2c0ee8d3f19fa0b7c6ae400380021c3c23283bb0f32143c6ce8caf0e5200e402280030c2a34fc95f8cfc8f73030c385c4311a2e1c2a3ccc0010e1e14fc2328d8e8f1f0974058472980021c3c234846519d11c26000870f08ca11a4964870929e233a4000870f08ca058c6b9470980021c3c23284690e111c3e0008d9525aa3632385c15926dd036e0ab80db26491c2668d815719d11bb668d815b1ae50aa630882a88dd7031c0618ca08dbf010c0208d388dbb26d46248bb317c6050463346bd8bb21af236bc1f120851af631e8a648d730d6c0a746b586ba4422354c07b0d4f073410a86a584961c2208ec11d29d51a8e37786bc85bf0b7c95346998672199a1d3c5ff0a0214141d3838e8a7f140428283b92a31027e02380e9013d14ee8ef84a28a6f1ae404943cb808a31421bbc13126b500060008d80868f119c33542fb82420b2c1a382fd0dda1caa12dc3f527910006000837719c907b62b8866a836b17fc2364195808a2c2a07bc5030a0a54ea000c00101ee32a49808d81276a35f207bc161000300046be409f8a0e14140199528801309749de400383c2096c3c740018002344c06d809f1aae002414d800324c603d430082c30a060b2480b8d37059633dc020812501ee1b1439682ff0c7608a46a386c3005a031c35483a91b0635fc096848b096d00260008d1301b6027c6ab8003024a00b4282800901ee1b0c35f86db032a351c063926302f60b240b4816b1b0633dc663841d242e03340598d7b003a010c08890c50d524ae4ac34195813e000468980db1aae049400480f70d8a1cb4001853a832318f417f40098002344c04f8d570006049407a802d0bea17fc30085fb0a02140c283850505420a7c6958d63006e08a40d392e321da06a482982331a8e01c46c2820f1a6e32a4062804126321ac43539243079635ec97791048003000405f8cc72256360a000c09f1aae000c09285010a0e000414d82a1053e34ac6b18037034e43b40d49053046601a41078d3719520644049807500ee41dc66380e922ae33dc123800883231ac435a870f0321000e2808503039207746c283c10aa5000604f8d57024a06d40bd85030a0e07b4358870b000606543cc8d370002091c9de8cc702da360c67b93491afd065604f80f50c020b0c6958d57024a351c17d8195281632a20cac02d0426024c9188833000e065435142fb8bfe160c2b8823f276a11ca001c09f01ea140428382291a8e000c0d49053041e4b7469b826d048e092c8ab8cc68007027c07a8d57024a00b430085010a0e0b0429b82fb24c61cac06b8003000a0364354877519ee0f2c6548d850126083ca9645378a02140c28382c9202e34dc1658cf701d20444036945e83db027c6ab81250d8203f20dac09f1aae049407a802d0a02140c36d86dd0dbe1afc394870d02be34ac1148d4703b2064414d80f705fe000c31d863d0d4e36141d4903e8323027c6ab80f50452351c0ec8125005a140428185070a0a4b8c0d49053034e36141078d3700e2490c1368d7b04960e8420c8cc682bf1b6c35f9396813f06d43578d7d02be351c04f80c703da06440da86af1afa057c6a3809f018e07b46c28d470bb21fcc3f892cf2146402a0c8c5790b06140c0f8953f07820644183900b052643f43f787dd1a6e06cc3eb41ed81a203346548cc70d3201dc049415f82be027e04f8d7d02c232a49da8d8082bf027c0da86bf0a02141c0af8ca9006601fc90894f11a56358c151812301ee035c06c9077008e33da0afc1b50d5e030c0af8cc700ee024c107925d0a6e34aa0afc0c302be06d40f68d2b024648c429bc2170a7d057e14d92f51a560a8c29f409f9a26027c65481b50d5e048c914815f0d321b5c6b1409f9a26036c04f8d7d036a1afc980812301ee0a6c97a8d2b0a6e1a940eb957f1b09027e020809f254e34da0afc0db036a1afc0af80f705360a8c97a8d2a8d4b344c06d81b50d7e4c0409180f705364bd469582a31ac61a9436bc3711a8d1a960918d13005a031c35386bb0d4a331c6d4824b037634da352cd7d25c2360a34cc5010a0e083c109921f1a5514fe1b88d6283db01140f681b50d5e1404283803725ea069490882b70536083c6548d6302ce48c498c811d1a26185467b41b5836a06ee16c92a6836b34dc0dd8cf7023a06d401680410a6e1a8c1b780c71a8d14de2818505075235f46bf85371b0a0eb46bd83a1082e360a29bc1f10c8a54fa0ddc1bb06de351a0ddc0c71a6e0734020802d0376048c35141bb8a02140c1d483cb229a36120dac1d11b0a55fc6be412980820744351409f808200fc69b82df19ed00060dd8127013e04a40e780410a02141c17e87250e561b9c0da800102fe1aa469580c3242232a20ddc1bb05920b2c8ef8cf6825306ec17a81ad0bea1404281809f025233dc91182cb0a7e36143248bc10a6e2f1229fc3a90a1f140428190c6825300d40238129079636148038d7c83770bd42808503045206ec1658cf70a1e) (ReplayFast.packedGroup 6 0xd8414c8605098a05542d580331ba61f523fac033006e3dac6fb82171f3d1e661a887988fd305840ab8dce8e1304540098063287e06fc16c87088f2302ac3c847e783f654ba3f2c8cd15051f6630891e08f330cbc426801100260d741a987990c4e1f541b583610c96192414c85310fb205d440347d98fb21f8e0ba880c8fb351a43ec8175102d1f661418657109a196408a84f90c2255cc42188351002140c8c49025208a11148e3883a8fab2134313835d28d21fa43ec87df0fa20a0c2cd87cd83263db480192848f330d4c197870b909a0d74a34811500c2017c0318065108243c438592d910a221c4418887510ee21cc0fd956a8e170044426835d001e21040a990f10f9a1c2c14187e10fc6233c3ea88e88e17198401980370e16228c4568837032602443cc8dcc8fc751a414187e10fc623243ea88e28fc71f843f1883d0f3e231a3f1c7e10506050418f87d527ae20e23f0c11503f607e441747d582820c7c39b869d27b91f3642690f110820d74a3481150faa1fa43fa87e10fce1f7c27c8611050621b43f2910d0f9a1f8a436c61729d91f363b187cc874f0e9c7d682a31d492136152891d054a213452d8882909b0a9442088ed21e2234c01c80352666238488f876d0dee51a447e811510da3ffc3fe884d03ee064c19e8fe2919b14f429a89008f6b19543da42a597661a341528fff10891e7e19b819329a24a12152d4690f3e0a94479479fa1e22332152c7f10b3613e44208c0303ee170c32982a511ce0f1c3a5876d2a8621e4379c8dd11690a96878884103ee170c329819327ca0cf47f183c70de61e7c1524c03822a21825e2c28529512f0602f8033006e01942218df1042e3d8a5dec87904d220c25cec1591ced21de439859910ed0e9e14e83a6961700d401b832f21be42d246ec035006e0d147fe48c1822a004c46b88dd28f22402454c281121d22360a5939c911723cc388c1ff11991ab6187864883ff00dc01c85a50a35045646086871616230408a81ff14b61a3443c41ff9766230208ac8c1022a21045d9411583fe23045d988c100722c2c01a9333177a0d7c019803721e22e7427c8611032604544458889111a18746f194ed06920a0c4424115918200e458580352666045435684470d1a239a356c68d11b90a960198037118e22b41a48de2822b0a04460861f00722c2c01a9333173a166c0c9861109f243c45de833d00c200441af81150cea194c02f803700c6019448786ad0e661dac3888f6d293a0a9431482f5202a3d6c1a488a32a9622a25cec8c10d1a2e720ffc1ff00722c2c01a933306be23044258835107651a4878884114b6187c41f8839107a20c427c8611050253b20ffc8c103fe2eca38ec71d006a00cca244bbd91821a343f84bb38d0e1a344884a5b806a00dc52d4b9da8d223ca08ec03f02392e4647d853d12212c2e4608b0b26d12e1e04881f9201d2c2e34588c0950714e4477491d923a1a5448a4841889600d401c88408e831d042034a5b86a2437a487c4f9217523c60c98de29187111c8b891bc91830d8c415c82b02ea1ff2450c2151ed1210626e84728e3b00d4019871c9067180c23947b98bee11ca25ed2b509791e660a0813f10191d061e684408e5336c40ac8e7a827309fc09c470f8c624872385c8b128d222f2384c2872a491bae2cb859f107d1b6644e888105f22462367c59f0c9914de03b80bd0a6e53d2294d20b0662523a20cc639050e512a1d8c287060254920ffc35303fd0e1e143947a83ff07fc2d5931c82730a0c09c400b8a16002c1c34087808200f492d8eeb1c4e021c37584191b960ec429485a5208210947718f1f0d9e3bd410988410a163c541f78f0a8d9f032ca424529807a389c92d8f15019a1b621d8d25b0762021c2d6803d1c4e496c78a80cd0d9d1066375803d1c4e496c98284191e2910960f283b70a4e154a1d8c3b31e290de61d88378810f00f47138087019a3c52044c2131dc5021e92d803d1c4e340c0208eeb0dd6021c680842516d9021e05a8021003e021c044852928aa0e82375c03d1c4e01041318eea8db30ecc367c419087909b6125826c8d5f01a403692eb203118563ac9189074915060b4811f0db114fe85c817a8a1f117430244f78d1a265a1e5c221231d0e9e1508eac85bf0b7c000430580024ed416fc38305bd04a620b812885d700cc2838505079504ee2fa85ff0276128a0dac001070606d209dc3b325d104269958000800704240618003017e325c655825d278a32c2084c109000613dc6654109817e042466680bf02120bac66480010006027c66985070a02484465d850b006602ec28183bf060a32dc09d8cbd0a3e23c45c48b9119820b2c5de4305877e000405f810905d633241ba8003013e334c2838501242232ec2858033009e02ec023812d171201cc66081e1197a147c182874307110c160bf804f009a1bbc372874103724cd417c85408277012409d8b8917210bae05f81090252105c66842df8bfe11ca094c5030a0a4e8a084c07d000602ec3c7409f8782143a016c6cf0211000e06386eb05d635249708d4e80030004001809f0dd614fc016409f80021c3c2328469074e0f843948799195e1ee468d92c90ae21604202809f024641346cd912b2692333c0b68cfc813f0004387846508d21b6c04f92c90a7e363a04fc0010e1e1ca435f843108ca)) (q (ReplayFast.packedGroup 6 0x16540fb82690431018e14082f90fb10186010942e80bf0d2c15f4039a42a41849a240378b5a081404d823e806b058c99440338a6214cc3238629132900560078073171207bc3244013801e034c8038b890c9100461b782c70582079c0c281a4801f0054007827f2a4a0daca3d400f802a0ec405a800f0c1a165c08a80110026214c0fd90b1002a0ec40098011006602d419c87f11069004e00880b5001e18342cb801306721932009c013002202d4007860d0b2e045401a86670f661a3c80194cb10c100d60088033016a0cec3f887d0802700440198013016a003c3068597022a21940fd90b106721fc44234033802602d438e80330d2222e2019c015006e00d4163834f065e02d4007860d0b2e1f8485840138022005401b8035061e0b1c1a787e1065e434c13f80b5001e18342cb90b080231c743f187de801f1c7400a811500be00cc00980370072018c007885511620ec40ff8519232e06fc44288a3106e09f445a8269002222e42a287df132a02440d98dea80231c7400788b50d1e02d2007c015054a0454030805f006a004c01b803900c60194403800f232e23fc1d8834f0de606fc44782c704ce0bd418793e911e650fc2dc84c111dd003e05a80370072003c28d869311e5003e05a800f107e2114008868f108d004600a83b1106a0a1401b80390a3214c438e80b50ca2045458585451085003e00785dd0169003e4038015054a0c3c00781390ffa23f40ff88d329522452007c627002a433c05a83390d42201c38e80350022003c01b830f21a60b1c324827f02960db429883190e6a42f437b87010f0e1ef404a81550e5e1a4c44785e30d31025600a90cf016a0ce440381fb053600d401986eb11161e3413481af0362094410d8219033202f403b86e30d6202543f48b9c8dd7223c0ff888882ab0f8440381550b5e151448094a90fd91a8605a80370072163428d86ea8bc700dc01c80150a3214c405a85e30c0e0c645328735219e15143c388950e5e240205ac01511ba055405a86f30d42212a379c6f300291a860aa88bd0d4201840088111104e003c08a805f01621c2446880330ff2052c048813d0f333704388c16d1b411a861d88014816b055400a8039016a099c0aa870911a2045443482a5123e005442588dd06c222f444e87f903ee0cdca1486a1299502d68cb80b48e1305540ff80b59222055408a8869002a02d4133826910961bce1a79438816b055447d806300ca02d42ac8155022a21a42dc82a5123e0054009806311ba0ec445e81bf113a07eca1f90e5121102d600a811500be00d401b8063016a09f4187951c816b055400a90cf113a0a9448f862711f60454008800f0026018c03280b50aa6171c95188dd23d622f495587f90d02121c413814b11be1b66083813d1d8d02d60aa889d00c6045400981bf10d20a9448f943f121214cc0d98f84802b1e64384800f00be045437980b502aa018401b806300ca0d8400a83150fea1c4446c88d11232209c36c80ab1fd62e442ac8e508e231a4c38847f5802a1c4408a8155101a21a200ac711022a05543fa87110f32055400a869311a1005600a805f00ca1bcc220870906ba1c440aa8033007247d4a3a869311b2209c45e876311d50e1e3078816802b017c03286f308821c24313881f06c20d7438881150066004c00a8039073e4ee41c3840109b647d4a9143878f320e1c0aa88d11196228c415c33523b21f9c39a85d9295d207e38483610e220554349889c8e230554488871111e6165c1c3860f022a2184384835d213622d240bc335294d1c4638887998f321bcc46b81550d2623623ccc799100f04544038860901b1a3c432480782aa04543fac69310d11fc6019803706d61f961b7823a8fab02ac0838e228f33017c03286f307c210f40078115016a0e1c01a80370f3238f470a82a30542394c1b58e4c8f3302ac3cc81550d26209a3ccc0ab103d1c761ae870982aa0a94384470b84d24f9a379c2a50de620aa384c91f0d262452379c6f302aa1a4c41381750ff11bce3798a6502aa244408a886108160e1c40f8361112a0a0417c861906ba22d419a91d929361ccc16788c08de7189c0aa8911070e0d841ae881f112a22d48e19477066a259c47346a9888e46fa2eec6930d222992265d4450bba1cca260c62327ed0e1e43c81550d2622020b3c447098105560b38115070e21443cc805f00c621e434a887d1ffe19b413e8831177a16a45e08154870f0d541c3884514b61a54423438789961e6401a80371ffa0044007838704d21bcc3f8814b066e1c72265c11510c21a5452d8864870f1e64426805f022a018c1aa827d070e51a403281f714b6156438487f50996299446688f289971f942dc88f711324394482416785361e6442686590022004c3ea86270cda19bc2b8835d06c2059c14c92550c95059e14d87d500be01943cc866d0b52110c08a80630b5609f442686270ae219bc3858659006a0044007801306ba0c1c0df829901621814265845902ce0a8c75b4167806a00dc7488033006e379c7918e3f1ebe3d940b386a88fab0a6c426806100c61f54400c36106291f563cc866d0b56017c08a806304fa0dca385c29b0e1605560aa87d48e170a6c3cc866d0b561c2a3eac799006a017c032866d0b52110c7534155909a0d74008800f0c4e1e64336856f0d0219bc2b886590026) (ReplayFast.packedGroup 6 0x1dfc946834906322d3c4cb85f117b10c6622f868d0cde19ac2d5888a837b1a2c3468a6508be1cdc3bf85e90c3e18740de888922c219ac33785ab0632221414d834906ca2e5a33bc6290a8a19221b2d0d5069214c444a4319865e0c6418d41bd8f9219dc30e861f0d161a343438a650c36401422f86f90e6e1dfc0de835f178e2ebc8b0866b07924b44946866f177e16a454f8985167e0cbc1a48ba9292a17c20dec2470816288c1b281bd1102314c9688ac70a8e26ca355c28502820c822b1c1410f29151e0a0919288bf158c87886ab10f24e543e4861b0d1a158c80286290a063ffc32c86f90efe151c442834906a219a45ec89970be215148be845f0a2917c65568bef112a064c2988fe321aa15948048b968a8f21e49ca87c90c361a342b190050c52140c7ff86590efe194c806888d0a8e1814222844908b2475c3238531112a0d6c45588a31446184427c861f050217c22a3c27f111e180c13f8563272a1f2430d868d200a140c314888d0cda15bc80685470d5621e47ff87210e2e0bd418388ad115e1f6459f861f059a435c0d685c30a5a2bc43228898915f2fbc1ad88a2915b1f2430d868d200a1c8456b8a91156a2a7c27c86110c3e0b34a5894ed035a2b04a358ac6911f158c9ca87c90c361a3480285030c522234336856f28b240342a388791ffe1dfc32490c3219a14c4447889506b2228c27c88ab0c22482c55a8ac70c3a53b2455cb6f15e2187489f48a39652425c5df4895969e2ab49058bee911f20fc1b9488da01a3ffc32c888c8d574e543e4861b0d1a158c80286290a063ffc32c832f201a1aac446c30f23de192422c8467111a1812355c5630d1a0cbc33685a91ffe21e42c686ab111e225244cd00d0cb218148b28025004e0d6c14c45478c52151c87448958d1a2252355c7c90d562ab453f83590b86402454f46ab8f92194c44c85c303ee435c2f2861f0d560f1c5ec889d86b22ea244cc959067a2bc244ac35b1559223e447835b169d223e19e835b132d21e69ca87c90c361a342b190051ffe222c43c900d0c523ffc32c94b7061e47bc86190cd22a611642338649247a2236163828b2a5921e63e4868d0ac64e547ff861b200a18a4281873709721e540a0887923de52cc22c93d3250e2612445c73709720cbc1a88795028221e6a59928512ed1e563e48737063617bc43c45638d161a34532868d0ac61e54444c68718a647ec5e347958ac61f24346861d21ae170c3438b3106be2f1a2b1c8890f921a34390861f21ae52c434385630b62222c3ca876b152646f4533488b8d0e187c3148c4118a6484c25590c3073a15142a4854723de0bd420494a3171522263e4868d0c364012442c34906a22d3a441c35112ed22064408b0486330cbc0a0831912c122065ee8b97037a2f8230dc5bb0c3521f659f835f15e121e625e831d0bd254f20efc1df28a121de134852881474d2c051487588520f0493748738caa53a21e7c3cf070121c60818023034520c6418838090df0b2c2a048698c4e192a432c07f0295218e067827c8b7b13a47f8447b8c420e4c2de83c9088e11ec206400f801e2e3a430c00f2a8d2156007946490a7003c8714851801e3f12148c00f0521213e00793ea909b003c8e6484b801e4eaa423c00f171121160079006833b003c0ce454b801e152a421c00f20f921060079150907f003c892483d801e429a3e0c00f0f8120ee00791049073003c8814837801e4282184c00f0611082e007820a906b003c8454831801e423a417c00f20ed1ec600787b0905b003c81b4827801e40a2014c00f005101ce0078072903f170c3cb48178bf2192a406d52d0c9d201e32d94808ffb003c1df90108ff3112482447f58b7e525a3e8c5b90fa106460ee819084db0304136454181ba1502005c1d700151e7e0fc879e870f0a0c1c342fb839e0bea3cbc61d0f2d1c7630890aa8de7189438e42a98b360aa22c3c5870de514a60fc85288fe3033491c405f8512017a3c7c0cb0f1d1c3e273870e8fdb13a445540bd817a53d224ac4490929021e01f80868fc7139c45747e1825e04c4327455b8caa156a3efc65728551f462ca92948f7b022c818477d8afa491a38ec44722911c2632a910e8de715dc8af46eb8b664392371c6110ef902362c0808c8d630f0481546a187824eea33cc031070919c611593be8c9b2d3419e89928a330d0c19f897c8763011402583b10856130428c864d09e20f5c21693c30b92178c3508863200a19e43e18fe70d0e244c338832f0fe61ac41a488b68d6304f4a9a46a18d1a1462326c3b10a32011402584c108921254326469982d63892326c6870d1619ac48d46398c6a51622f1c68d1045146648b8519008a012c1d884c10cd514663498920898315bc2ba842c87630ec441688db0982248448b866b0cde0db402480450ade15dc2d58265109e21bc134941a89830ec4349891687631a1c34683b11226006400b866b0cde15d41a4888c893707348a2826c892b012c02384ab0c56128a210ce5d02da3c4a1d8c4f31f990a96173860484a3109c210858a8437122c8da4219825612549178111022e126c93341ff880e10141dc80cd0881066614381988363003c80541af801e4db20ccc6392531057e0b4810a82ab04940b0815f209904e61ba83ab0711045603f84c9029902d603580690aad0256315914a80cb))) (q (q (ReplayFast.packedGroup 6 0x166c89e44118c522272127c24f0c3e10441ac868d17b110463468ba8849f1a345ec913f06b62c52032c8b705361044141833103f24a1439a90030dee093c60485950aba302c1b18627161a44f41348065180a063c2d191610e0a146c2a28c072a5e2e7c23291d68abb1a34604424f916e0a6c20892850e6e1a741278fe90b821a3486b861b0f5a304430f9005183a2ea42ae90d522fa14c4ab98c24849f093c38547ada566267a385ca3b02ea267a127d2850e6e1a74801833105061654385862b227a093c6149161134a4acc26e8c20849f16dc1b191fb049e28040ba895a8e17165494287350f0e400c19882830e1618b486a913d06c214c460b8c290f5a1514617470b8b2a4a1439a86f7200607e419882830cae3ffc3858c17118e30bc31488c1227a2c6461480650a8a53ea463c7872a22513461483c90b462d0461048c18536172c314913d185222762a292a48e1716dc9428733217e1cd43c38283062e0d8c313824f161e2be43858b13231245bc2e38a0109de2d440d684dd0a5e4c9c1cf470baa221eb458885312301093e2ca92850e6a1cec3c387010dee07e419882690f1a019438585db035a063c298943f0e0a308c1278ba48823230444e806317b22f6c1b186271602231c5e98361111e2e5451481f70b6e1044055839107263cac4ca81ad2381231e1b18b0117b228a43b484110e060e443ae91bb17aa11441b0947509ce15e4823489d8b821a3486b8bd90c3e2272460cc0911722f4245ecaa311731a3403148b79ffe25240ba89ea916b4f644f548b1850653b40ba89f0915f2b0c4f783c723aa4e4a261c96f16ce2d940a083c7098522b601280270531126e1d5849a91574d549ac81529147049c0918ea29133050c71b408783aa021c7878e731e160db41d582a11dea0bfc0639058912b02442d094e28f6b07e42d087b4911f2e541408b4491170dac861417f82fe0bea444c281152d1bd690586f51fc5221634687c321022ad41e384bf0d1a253c09f89f68e2b1c5456d868d15ad20361ed83dd00511e5614581a48e2b1c541b18a7c8e370a148e581430e351c561b08a9d13e61c544068ad50c5e171c3ca8acb28ee139c55f8ac50b8a02ac31281070ec20e4429781ad06ba2aac0fd82851e551e564068ad513e61e548868abf0b8a02ac1ae8361153a2aac44281fb050a1eac0d691128f2b12e4123835d0f2a2aaa406c361153a27cc38a862303662034562810711122afc2748acb06ba2aac0fd82850f5642348e548898b7e02ac1c98760901b27cc1b08a9d0e2a44342738abf159602ac40681b30b7e07ec14291130f55221655589f306c22a7414281fb0e2a18bc2e3852f07222214562910d09ce2afc56580ab0f5651bc8ee488586c22a74123871508ee18940838885157e13a43ca48858b8a220605587608ee706cc3b9906890db0c0c324480d86ba2aaa38ac71523122b541b18a7d0b7e06cc4068ad90c4e3fc4340835d157e15f44f98aab015607ec14282551e561bf45628fe70ef21eac09b947d1595203634a8ad68e374b9438d47df897e1a740de47d98c0a11b41c180008f2b2b14565844714fa07ec5be871586c22a72366c5332415018e1a4835d00c61c54366911716c51b361ae871500c61b341a4900d1ffe2a542cccb7716fe16641e38a1f12fa04fc048877fa0ba12fa38ac6cd251a0d241ae93db0e2a1dfc0ba89df0d2a276a3bfca690d2a29b2292c5bf0a491c561a4900d1ffe0a241878ff308ce203415f406386924034031434d9f763aec1518f7c80c71b341ae806314a205d44e14063869a0d241ac91171ffe0d7432a806315422f245d683c706b62bfc2dc93e51315018e7ff835d121a018c1a48655069a184427c866d0b1a15bc88b8fff05361b341ae819306b64f6c0d487530efe269494b83c703ee16e439e876f1fbe27543bb87148eff1dfc0ba8a3e8eff0cf432a83c71bc602449fc87d10e2e28423a9c9db02ea29a238cc719037d1c5690586fd0c521c5238ec62921a21c0490587158e2a476a38cc1e303ca192238ac1ad0f190d361a4911706ba30a463d8fff15b61b34630866d0b1a273404894e30ea61beca55835b1655018e1a686cd06ba1e540318c6118e2270c19e871918d9018e1ae806318fe0d743bf40638fb219543ca835d069213e488b8063186e277c53283c7067a02443e8835b166d018e17c861109f20a0434a8c3313b621b419e871d18aa018c29885350e2a32143a792132002310a3ecc35d0fb20d645e147d98f2a0d741a4859b06b22f3488b8bad13160f1c5e480910a7a1f26905929307c91e561ae8ae306ba1a54570477f8d2a31ea38cc53d24161e0438c806329222c9a390c3490cdd1c5e09f833d1e411be6570869515c51b361a4915a8be301bc8cf45e983d607c416145cf8506243a2d5d4bb08dd1506109922889bf030c0ac85408633001c15f828b037d051606e816f02890c2e2808604815b45e40de402d8b62173c2e68b8115de2da40168b71142e1a4c0558b8509be3ffc5ae8a8f12ea40047fa830a805b17345b483c9170216c43498b851ffe2a3c4ba92b302821db43b890bd0fbd001e14382be800b073436686bb015a0014003802c837b1cdc3e4868d0d0e06f486b85650b860c6459891f706be2f1c35589d886331f2422f868b0d1a2994337832f0cd616a42d591610df2) (ReplayFast.packedGroup 6 0x1db43b89487217a4e4c940434d842e05f4336858d201a3ffc1a68715151a2a4427c83c707ca2a1c2868547152914361e3850c8a8f19541b1836114e22a144f281fb0b720a1483292028a1b05f43378fff128621e434e93d087cb05f47ff834d11722a421a6c17d069a2dcc88b8fff12e20f943468b7706c60d843c043e582fa0d3445c8b72869b085c1e3865502fa19b42c6900d1ffe0d34286868d07ca25cc4be896b09f20d8c1b081f912ae25a449385b920ca1bea1f2c3c701220f943a687672006447c2a38b4d16aa2d2427c8363221a2ba45098b4704d216e40fb855a8a1b2d3c4bb94b7170d0d3610b83c702fa018c3468977143204fc3ef4217815a05f488b8217069a01943d68b5f0a1a22e45a2450d92da050419b8f3e89db0cf40c98e8b02ae3c821a6c17d222e0d3210bc17d222e085c1a6c06516b1085e10b834d02fa445c032868d16bd0d360be911700c601945a281431429085e10b806302fa445c03287ad16c62d141b081f9167628545be84ab088e2d5a10bc17d222e01942558b5f0a1a2d5a056c797069a085c09b817d222e13b40de80ad0d3a111c25f83c709562d5a3cbc34d02fa2dcc34684ec8a1b16d43cb434d9ffe19bc806817d27be053c194850d222e085c233866d0aea15c42b786591e5a12cc22c860526a249bc1a647778506178619887cc8a1b13b433a8217095613c222fd18702a509ae4dc89c3131625544ce844705020cc425e42178cde445c09b821704d601941e384bf0d3a117c276426b842e05f4135902f026e19b42c6900d222e13b4a958777037a02b434e84450bc2111c25f8471078e0e0c5ad8b570a1a14c404a44ed80c6053a10bc2170cde442445c84ec8f5b05f488b86b99ffe019454445c98b7216dc2d98b1a89db05cc5254217842e13b4336856f224e40340be8fff04d60c440d5902f222e4fe409b858d0aea1eb435c843306f211c422285c90f7e25522e4c5c90f6a05945448fd515191efe056894a8f6b17240b28de9054636f210bd00d02fa3ffc13583110356445c9fc82168d73033435c91568f5b19b42ba856f201a445c214842f06f202148138470842f0dbc7bb87ad0422085c6fa47ad914237a23c0cb4b151a2d6459e8aed178a2dca38ec9c3136225c44a589a71fd22642276d11708723f22135d00d0c9e192c31492b7274a05f481a826b077a11c2135d00d0c9e192c31490c706e505f6187866f0cda15c444685f90582119c3278629201a49f40f5855307823ffca9690c3004e4dec0be862d01fe52b4820862709ba15d42b7863b06e614a4123924909da09aa385c68d18b91bee14281f90f55093e27c824e8dc71894a76456196c625f45aa8b77152a2d0ca6e80910ac11b3634689388b93380c0b08eaa8b371c545bd833d138d157610b850b8a161c52294c06b00e209f20a8c62b02a110464f48aa9027e251a17dcf2f0bb23d42154c5d91f4909ae7d88f1505f63e52127c3370f6900be7ca8fb11efa05fc78a402b806200bc0158de4843b07e4198863b032614a47b6920b05521b8c13590030f02049418f86fb05fa087439386bf2455019603287c3049e3ffc7f39285116a2522127c0650f8e434414d8fff049e0a042ae859b172a18b4183841121a9166e868834906b20d6c336900d17522be42b78ba50e3a1b345d3455d9ffe2a8c1ac8a98849f3ffc12788bd1569093e03287c721a20a6c7ff855d049e0c1c86a8359082314c49058bd7059b140430d424f80ca0b34208824f11722652127c065059a104445c80650f8e0b342088701172a514c127455d80ca0b3420886270aba1a345ed455d8c5a18ac2fc80650f8a42fc3e390d100c60d241ad85b50cde19b48068577065a04dc2ae86cd0e162e922aecc0f0f2e137460d44118f8a42fc5ec8c2b06920d645d484110c560d6c6088a3b0d062c52208d00d184a1efc2ae833d133d0b3603287c5217e1f1c86886290b3610445ec8c2500c60d241ac920b0cda2ea4298856f0c9214b417a81ad0599166e31491828823104445c8bd6882318a403287c70e0243443df855d24160cbc298866d0ade14b40d6878d049f1a3412742cd8c3e0b32127c06317b60d8c580406585363ffc45b8065049e018c3d686290b9210442cd8bdb17ae51dc88684f90c2228a45ea8bd306c219544478b950c4a230a2cdcfff05361724208862905060cc494290030aba30946148361221a51dc94287370d3a1ccc549900306620a0c2ca913d0b36306451b91bd18191eb612788b70536227414187ac913b018c5ed8bd9132a0d8c580826903ee0d843828b950dd62f5a3d6c24f116e0a6c198928520061eb46178c2b0c4e165489e870518451eb645b92850e6642fc12780650f5a30cc1b1910d162a28ec60883610d062ea23d6c8b7250a1cdc34e8733217e400c198824f00ca165444e87ad06c2166a44ec8c70b2a0cc461488c1182e18ac44e48c78a6655ca460c5a3134a2d046108141088e12f244ec00d250a400c198829b1ffe44f4614900d06d6186e8b085a30cb2186a3d6c29b06c6189c886913d0e0a1c2e6068a370d062c42382c6271ffe196428085a3201a45841b5861b8c96192422c846524d617069ff81850a35166e5d6862728ee44345108ba31742050c96f424f80ca22dc127928520060cc4141829b1ffe1a3430d90050c5217242088c250abb)) (q (ReplayFast.packedGroup 6 0x9ae14b84f100660d240a7808921e20d447ff85611e9e09ac7aa8f532792119c6ef81611d0d10960de83650d1a2b745f6813f13390d96511810702ea26ca0dec1bd0d1a1b34525834d828228ba0decadd1469022601983510c5a435407d85cf06c23ffc8788307059a14c4044835f015a0d340de84f902ea25ca1a6c29700660d441978fff0b3617845758b5716b204fc40f41bd852e0d8401983511ffe06f45468a9506ca2a2a0dec36100660d442d085990d1a2dcc25d8af0815b28643468a1e81130a5c01983510c5a435407d85cf06c2475c05684671ffe43c418382cd037a0b241a48659029e13c41a6808919d63aec28993c91ce6137c2764089829e13c41a684b302ae10c436186b3084a4f2492f925309da02eca02807909be024c28980891de910967be82a11f610d3679d8e8705423c92056c62d1ffe00cc1a890f1060e435407d85cf059a0d240a7853123ae12d416482970cb219ac2b785710aea44dc2898473088a180c179836d06c20d7c21284f110ea02b41a683e50e390d361a683e59d82055c7aa434d80660d241978fff0a1a4a0414184f6815b00cc1a880ad00660d240a78065052e13c41a8832f1ffe0f94a06873909860d3457a868d10f9130e4f28a8d11322a1a1a6c34d03ee09a42618a190ec62dca032c03306a2166c0328613281a2bac1348b5e8bc330cc58c8abb16c65244614421d8b4208722e7c65909ba2d042b885e086cb18747ff87150ca600cc1a88447223e1db43b590d10d1a0d942e78a908c3701c4221461380660d4435c45e7968215c426e916121e200cc1a883490cb21ea445685e101f643a41c745e1889645fc23984b5226d174e26e8b410aea4daa2e1c023020516ee9d284708acb0dac01944f780660cbc2cd8b61215911361418888869b25aca7e8b4a81f743c401983510692196407d844d09ee0c1c320834c89ef00cc87880fb25160d2427b84dd264d14364ac8997128e52444c944f78aca0a5c27884f682fb00cc1a8817c89ef00cc87880fb25160d241a88659089a13dc1a68629077a154c034844307060004456926b1f9113de019834921e203ec94580610aca3ffc01080a5077a4d4c1bc83510a1a0a5c8eb846508d219ac2b784f107ca49bc27b80ac8b3700cc1a8806512d9159687880fb089a00cc1a883490cb2189c1b0834c8a8f0f1c2a340fba2c21194019829708d6168c5a085091ffe0d442868383000203ec1b5861b0c4e13c22b1c0cb00e5156e078845e81f718ec1b58fb31efe03ec75f4513896a49b408940fb83aa0a8407d450d8a264a42056c0ad110513de7be8fb505423aea276cdbd1bfa0a846f443e59c163d540ae8ec082fb01940be8b5e869b0e0c945800121c10a5e4458032842f062c1068209803a0a620dec03306a23ffc0d59291062219220c9c04903ca01ca019c66f09ba00ca0bec68d16c502b6346897c806706f4806803318ba0f941a6866d0b1a15bc0568be5250a1cd4380873b02fa31841b1862706c22c845da85b904d21e34a2985db035a476c62d417da01a06f4019870a815b06f4806803311723172019c3e5069a064c0de8217015a05f43368577201a19bc7ff84f7067a1e7c1048be70ac600cc2b586f48413082419681a90bf20a5c2768467251d13de1f2834d037a19b42c689bd09ee22e44c844f7918e1ddc31489ba87cb0d347ff900d0e2a184427c81bd159a085c346806315a62aa41b183610cae29ec4f881fb0b720f94561910d0f222af21f2cfff15361894458894a837b3ffc0de806306b60f94286835909ed14362da85c314fd13de7ff84f721ae187c3468a9e89ef445c7ff888487cb0f9427c80ad0cda06f47ff817d201a08240d4835b00c6085c1a6858d032613dc38b929709770f1c2e181f710e61db43e385e7097513de0de821707ca0d6c031834d09ee1a3450544f7878e19542e193e50d990f960de80ad02fa19bc8068fff1172166c4e38a55027e05cc7a141bd842e02b40be900d07ca06f427b850d17ea2fbc1b18b0314560f1c32a89930c9a024409f8d0f0fa1143627b83e5042e0f1c1a6900d250a1cd439b874f0d3a2254854893489ef06f41f28655069a085c336858d09ee0a0c942879f0bc21ccc30986270c56243c22389b889ef0d340de83e5042e19b42c6865909ee064c30884f9133a265c1b1836112b225fc49582690b7207dc39e82810dc6156c4ca898f230a263227bc217078e0f941a680ad1ffe15920dec3e50a1a0d3410b80ad0cda16348068fff09ee264c04881bd0ea2538a27bc3c709ee15962b18175145d158e048866d0b1a1f24019c66d0ade40343378531006614cc233899509da18a4820852c8a1b0d3410b866d0b1a4034141833103f24a1439a874f0dee143427c879f2ae6178487d88730c52174c2dd89ce8a1b225434689c687cb0d3410b83c707ca14342a38fff0d1a253a2a3c14106664fec2b1450d87ca3ffc3468aac87cb0d347ff900d0e2a184427c8217078e0f94558836306c229d454b89e90502104437184bf154e1db4886875b23922a921f2c217078e0d347ff828307ca2b841b18a7f13ee475490143e5869a3ffc10b83c707ca25549c987370d3a42a44fe43e59ffe085c1e3834d06c60d841f285650b7216dc4f18a7914e62df48868941088e22ba1f2cfff201a1c541f284bf0282050c49143e58caa) (ReplayFast.packedGroup 6 0x1e8a3e4ce3102da3b323e3c5570a9e07aca3643d58b9a10bc21583d507451f1678681691e911f0e0638fa68e4f031c393473d82461cf2382c1ef0e091efe04580288f6b141c30241d583aa07747b547ad83aa0a8409247a3808200f470c471182d21c423cbc04903c201ca3c8c7911db60a8c77b4791853e0a8476e478d9e5e05a477847778d261a5459a42078eee081a3c0d10d0a8d1d6e349875a8ac701142b1477782d605a4707475b8d2a29aa3a8c0c31be102fe06180bf1b4d1d3e316886c8e8305b4724473d824e047c735472989da02b2393c0bf1c8d05ee091904f02f51c7606180bf1b451c5e3a0844286f7137c277837b10a91c2e737816d1c29028e051934b00ae212a049ce9f1bf239340498ef8848b0764092c1250489081e708816d1ccd05f6103910b04c9047608e8ed1024605f2382c5572aa601ca37bce3302da3b4237ac12302f51b8e10980968dbf031c73a8e931d623ad408f81d30cf11b3601e8e208a17084c28546c1a2ea0e7c1bf8472812701dc04946bb82da3c7a35cc16d1ce5194e6d28dc302da370c09180d926e1193606884428c3b17745e54613896e11dc2f3c79d22ba4e2a2f0c3b5091e04b425b45cf8cb61974278459b8ae2160420145998566143a2b5c22b284d15962b28f9903a63dc22b2c1d503b23d9a2b0c5610aca076c0e68f8a8acb15847c081d11f3515860e781dd03b23e122a3c68d191d150655b8c2d1756514c58b44f789ee05943d145378c6a128a289c53d2ae514362ec8ed689ef374c394400584960012152c485054913b60b581691c4d137e9b5950281275404049449b9d663abc24d8e9489a33d1c794849b1e9100e674a8e971d1e36dc70a8e811cde084c01c44c38d16276a212c289084a12ee4cd844d932e1a540178998884b0a241be4413a87e265210ec1b3072608721bec693132d0d9634a8962868f17e435642cd8a9e0edc82a9402852f14042d3858a84d7112c26e84d0843b02ac2e28b511e561c7c2b58412801f0114007421784ba3f820d1c3b924a5060e0c181a2841316042bc842c83871fe49a341bd94460be4532410580da527a07dc5bf09f61c04a2994bf13020f144c140db939e253449b895f0ed226a2056ce2b02da3b1a044c2170b15021e00f820880cb06240e1402fa1e200cc1a88349011200bc26e844b0ba6179c8b0932700ca021c32780fb22fd021e25a84b3206a5312032d02f0c8611ba017c033015a189c017836b0c9100be7ff803306a243c405686270aca0b34017932f014e036a017c297005e02b433f86270aca192c866915306c60224019835106923ffc32c8503226e019433484590c0a459c10b837d0b1501960198297005e0db47ff835121e202b43138565059a454c07d808706c60d240a78089065e11cc0328445037a04140bb89251252248c4958933124e07dc14084f682ef055421d81691e9905560b4816d1c690416a068175020a27944f889e9089a050425e4105a9fa09a450340db9ffe00cc1a890f1015a189c2b282cd052e00bc1b6867f219a454c04383630692053c0448659265e154c92f81c903ca055408280b1003a040c06d8b6d0cd205dc7d141bd86ca295449c817f93ee28bc3cf8a1882ef031c7a68f931d723ebc879886e81b700fc0008003023e345467380db1b0d041632c803306920d4414b8089015a189c2b2915302aa43c47ff82cd265e497c01784ef0c9613041a3810482ab441c45683a2820b02b4313856522a63ffc019835121e20b342a981e503924cbc92f929101f60a5c01784ef08160db433f864b0a62021c1b18349029e022432c842d0982160433584590c0a09fc31d810502aa05dc0bf82cb1d2a3e446f68f8f075649820bfce4d1bf250647b7816d042614da0bbca2315f62b9c57c8af7043a29ca0aacf831f2e05fc7b14105823e04147c18f971c8e3cbc16580bf2685041606381051c66391470a8e4d02ae21ba082c24b02da3e2474a8f5d02aa37b2017cfff00660d4487880ad0c4e1594166929122a6021c08283630c7646247f8836d265e154c21c80b703ca397c7d28f95049600ba043c087015a189c1b1808921e20a5c019835106923ffc32c84ef0cfe0db41b587050c92454c866864b01f6045c0bb846703da44da0bbd291029e05dc76d8ec91dde39ac21886c31df21acc9e485411b8505de948814f024e06f476c8e691d8a0764063815708621afc76f86db082e05dc0bd41bd824e4a44746814f0c7606f420b8e6f03aa0a8417f87270d7e10c476841bd83aa192c0a7863b04d606f4000826f000633e436f80db19a909ae0ea8ec71d9a399c76780c70542010c1d59056837b053c0ea840b02ee05f49e4841d088602ec99781bd22ce486430286bb08b21b0473890f3267905f67788f0d1e1239bc063817c82ef05ac0bb81bd08763c34784817d1cdd06f67108e0f1c3e05f602180db8756036a043c0ad0c4e0a5c01983511ffe18ec32c912706d61c142bc864922a64334325929101f649c430a91371dc63a3477e88a3010d02b60198349029e0a5c27880ad02fa06f404490f104d612cc8da816b1e2a4634713426b80660dac056829709e20d4432793a501f611c497b8f1a82fb022414b803306a23b541b592f7236a193c07d85ba815b0a5c04490f102fa00cc1a48351084a09ac34683650d9a02b45258547145d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c2c00a40ad815a1bda117c22f28211cee1df844285230a4417d454d8a061404aae84d089374cec096811326b20f0c268411d9f4617647e740ad82d605a471140a3815a05ac0b48e1a807312d425986270146011401c80658196005201cc03901461074a0e8065096618ec017835d06d6138c08e835705363e8c75c82451f5d028e32d8627096600e4a0e80a3022600bc271811d06f71a6447e40a38c0217fc10484430c9a501402b864920c620ea01cc36d087200e405183630a061404268932f016d028e31384ef0f5209fc01c922500ca174c4458439065e0d8c05c8021003e4d9c051834706c214c49dc85c91232109494090ad06131cd438087870e76036c2ed817b04d202fe34989648147174c1ae8356807313bc2e9843900ca12cc01c85030a021804268855306ba17a41ab40398c4e0194277844b0ba60d8c445832f0cb61ea4089827f06ba0d5c1a38361061e51fc14585310e3219fc05184650072029c05280bb00424d9c8b385c9017e10949408657215a1cd438087870e76036c2ed84fb0e9605ec134895d078a256a0bdc9450e5e250205fc7a30e7a10e44ac803d04d205d44ff8a0314022814504865703f20f14a93403d92b23a3401e849a80730d5c14d827f08720cbc05f8309084a4a0401c90ad02f61cd4349870112ca254c3b489ae8147044c31384ef0f5210e425a84b30cb6137c993837b0aea028c02d805706124b5c3e787d304d21e32184c43912310a460b48f1682ef0c24148864903260bca032c4b3069e0d8c1a9835d06c246d4032941d09c604741e981770d32107478943d3925a164c1e9411d8126193447b40939e9a055c75c406586c246d4313836b0c920db433f835d06a60d8c1a784b30cb613bc21c844b0fbe4d9c480811d0f52021c05c806508e6131c049411d800633ec1378d3b1a2a21bc6ac4093841e18ec300808722ce088c8ca8c27265e154c39380a10392024c1e982070f8a04743d683ab1ef50f4e492892b127a0e1c49340658c9212cc232903d2476227499684df010e459c2a688a10142019405d83d31f45240648092250172237404387a89203112c21c8649120211cc26389190472089c2c5896ba5fe339a480c959096a12cc232903d247622748b3854d00ca006c05d83d392860f4a34cc90102aa1a621bdc4ef08960dec239496985f625640ab89638bb23af200dc07326b2154c00d82990615257e0c9807308124b2ca3f851a89a3364c2ec8d48807b00f4091815709a238ca4accf2f02ae3a5a4abc44b2a1525367aa81691e3920d641a845908ca166c302494992761a4449e4935820644dc00e90190f292136104842d109a143a467c5cd0cb60f545b680b10aea0084aa88a2d119d144e495893b1246249c289893492873d340b48f1292430f3484c46bb8d7639921e9cf131f5e3e4c72e800582420012047c3d3011d234e4698e0102b23d02469c15b11a5247e76181611c1924760a784f689af135c1ab48ef91be247474447e991de1fa40ac8dac8dbf23a436f891d82c2378248dc52f277206248124919923236dc0ac8e809233055c0b08dd8922b37cc0b08e98922715c42c083fe8f2b15c42c08406880b1e5416043fb880a0b7c23983fb114520d616f88348f2b1e5416349119f720594703490f8992138a486c65b01e205323fcc6010bfe1fe2484c0e12959241616082c70c020892002c2cb00091b3601f86cc9203055476948ff9be2058474b48fd8d2624f247dcef502d23cca38bc717080123de8798e8502b236ea479c1330629044e096811291df1fa473b48ed9ba2058473c48eb9cfe19e473e48e982ae05646d98db51b5e36b4473c1d90cf1238ea0b8e0502c23ab2470c16302ca36da038c07124ad237e0ab81591b7d2376ab78c9902ae3272426c84d0b95236e9e6943e85670acc28748d98b4e500a159c2b30b95235e7ee87b88ac707bc2b148d382ca3772468c9dd13320cd44bc48cf8b9a49bca824209a5b60822466c86526d5232e04d809d271923262b88583048516662cc9136918f140423488bd0a35230e2c1823c874f25cc4e583a691830884118858a917b04c407392330a1d044e32d8113236a18cc93348b9a71a028245bcea702ae3cf245acfbf02c63b0a458d42502ca058c6dd48af9eae055c76148a38cb603c4a4643a5938a275a11ac3b50749088e1118234906b48ec20045cb826244da202c07f269d05f62d684048167140c03481e5016602dc2e5817c846f20d42164225846e0892450c57528ad0dfe1bf87de8937126c70a489d88b61f7c1c74899a9aa14f45bc489593d20cd44fd488f82463f5a418c831005122369b986f4808322340208ea705423dd2446c041053e0a7474743a7874e3de2445c5910b2a2ae2444cc7d283e31d2020cf6f1d3e0a8c7d5403d8086010401e8e428f9b0f0c84f47b5a6ee48d43da46cd80861b3238ec0bb0f9a1c72442c48724a240b2441c3c30ab24ec4036882e90fb0e8ca82487981e253fa3a8c0c70ea10b960c482e5053121d67ac81691e3d1c5e1df871687ab10ac1da83d490db000411d8ca11a8a35442ae8d2290ab395c78046df8dbe3a6a40fc81f14ae14e4529482f876a43da40fc53d2a2516262bb85888ff303cc41747df8a0a43823e8c529020a12da3e6c41d08811afe35d8e3888631bd436d86bf271610c476b47a3807e) (ReplayFast.packedGroup 6 0x4944104865b01fa0a54aa7918e81fb025c0198fd901fa13ba0bbc65b20964c8c12e854c824b03e404b80331fb213bc1e685cd21e2196c104842d105e04cc1ae836312da0dcc0828221275103f6490892c81f3025c03892510cfa00cc7ec84ef079a43c432d883502fa18042b1811301f2220c1c6946081f30a443ad40978cfa00cc7ec84ef079a17341f0865b012e11a4233845d268e03e420b841d086e0e0407e83f7118e05dc07f839b0a0e140c087836306ba0d8418787190c9205c41b9955b065e0d3c0e481250e9d0e6e4638469096a12cc15782010c92016c024955a8403492c9a5918f040220c20bbc65b268e119c25a84b321e20f840819137003200749c2850302ee07241b1835d021e04944b9410f821e32e2092c003000205e433c8d8881fb119c23484b509661c5c3ca85770b4a44dc15780e70a1e023c324828b1062064c02d955a81f311742338469096a12cc1e685cd0cb6100448988cb0b1224849a09137055e039c2879289085a1924145804b092e1e344ae82650735025e25a84b30cfa00cc7ec84ef079a173432d8125082e107421b809701f20d8c1b0830f0c92194c1a780fd231e0fd416f924a8ca70c3c7f982c706e6180410f93ae81fb19f425a84b3061e19240c9852f0e7a0d741b1829b0c763f6487883e1065e0db41a7871d0e221d3c10380a301fa1b0c35982450ca61f549c38e2c8e9f24ac4948925124624dc94090b28e2312d425986490e7a43c41f0865b0fd21bdc34c820707da0fcc22c895f0e96072433c81610e22371237bc1b104d21a4c4fd41b18d26283a07cc047236a01cc3a781eb20e1025e25a80331fb213bc0928437083a105c259867d079a1734878865b06c60d741b091b5012e03e427b83f507ee0b7c9a5858b203208841b9940d0c8a176445a40f986c61bdc322831103621e9c96b92d901f2148237bc64906e6064c009852f0a421f6c3eb80f98ff61fbc41587dc812f12d425990f106d60db41ab86490b5a4d8c0c9852f01f2162c113871d12e2025c4b940f9a5961fe204bc20721e20d5c2d6820f0e7a3f641f082230b161bdc4a0829901ae03e436186b3012e1c443ea8dc092e7249c4958929127a2494415893692e323741118feb2ab607244b8471d818e1c724b8c73d07c223dc1f688e911d605846eb86791ba925062bb85832476181422c8716824b12d4259867d00663f6427783cd0b9a196c1b091b512e20c3c32481251fe60b1c1b989410c020a2c10f952d071a169494f41258cfa00cc7ec84ef06c246d44b8830f0c920d8c25a84b3079a1734878865b069e04949918209085a02b43c689730c0a116404988fc92e70a3414582b11fd60e6a3c6c0690a921e3480c439b904e154c04c839b109d04960198fd909de0d848da8971061e19f4324829b21e20d741b1863b0b9a196c41a828b05621c647f589730846556c0e489190faa3a040928f3892e743c4056891911f925c61ae8363096a12cc33e83cd0b9a3f64878896d12e24c8c216804b12ba0dcc32282fb12d21f524b8c35d06c643c432d84f7106a021c4b880b101960dcc322829111f925c627b80ad11f925b61e685cd0cb60d5c2d6817d2646089c104858a9283192416381eb26c24244039417d8b5a05f423284028fab1a4c49e943713351c16a7c877c8def16b41e9c201047d0a5e2b794c2807b1c9c01e4205861e0afa01cc0cf0e0900ce01c8205006624049288071052e0f4ca0e84e306c225048068fff236a220c148856386c609f21e9c297006613bc2e987c4852f081401992511202119c01c84f726ca0284053801d1ffe501c056875a8067081423380390c4e12cc25a83630066138c2748439052e0f4c10b88fd06c246d434989af136e25943ea898887a700cc1b183730c8a0c3c831835d05220f4a14bc4f70dee0dcc3228968840b158c48080390cde196c928820526d642942ba857d282624cc3e242058ac600e433787c50072158c03892511202196c46993650142029c010801f040a020c1b1836109de06fc2e6842d052e28b4441943e8ac700e433784b3096a25c4313896d06c223f41b791b50d32158c324496d86c600e41b98645061e418c1ae811d12da0f4a4b8c4b50966189c01c88d30c9a1bdc9d9811c92df180416f82bf020525b621d869892c7082426f42afa26e0abc287495d819e00523c6c02114590a463c685d90521256e0ad81571d59254e4a18f5680730db401c494382b23832499cf4d02b2381a128cdf10bb2382201cc25100722404038854d0cb619f4159461d8bb23c5a2ccc6950c3909461b682508937017402c84b684a3166401c807124a2240432d854d1266174c33484ef0b9a126c128826116d9126e2cc80390cb6494403889010a9a24cc33485d309de1734a09849b015a24644a0c695127524ce2cc803900e2494448084e309d2126c3ad9131015916661b6859892630d848da492f86c61f422ccc59900724584480892d91060472480c3bf0be212da450c9631d2d222e49d868f12791f4e4978933126211ec49b47c58d261a544ee45998072494439d8361236a250c3ad40398072119c3e281310c4e196c2cc837186e205c23e2c0390f8a189c32d87d290df088c8bd47d38e7604c42cc94051a9617646ce47c9857219223e2c0390c4e196c3d6c1311b1e16623a5c7c902d605a470f46f7819e)) (q (ReplayFast.packedGroup 6 0x12cc01991270af246247f891290c4e18ec32d8439011604dc3e581532276023422c84650c0a4a248c8827f029e462c18783470a6205dca6c8553232e3eec0ca842525020c8439a87010f0e036c0bd80fb067225920cac43911c105de8c8829b08720cbc1b6834f02ee1d3c7d28ebb048a393a0bbc8ff0dee1c2c0b0831a82a700cc0458627224e15e432d80f1011a1164302832902960d84043408da24e15f421f9114811700cc893808b08b215f426c81be811700cc7f884391f9900ce32d8033011604c40718467011a054c081846908ba05dc23480e308ce494424d837727224af45dd821e82ef01fc31384b302ee4934274814c82ef244c8c8886482a702340458467012e196c019808b0c4e0234233846908ba1e54302832902a613a40a741538116119c0468469080212cc95886270cb61e5407ec2b302620abc1b9408d8066023407e9251244d03f6045808d1202119c03880fd0ae2153433587c506da244207ec67d0116023448084670cb60acc33789110f890236019808b08ce038c098865b0c4e023403f810326164aec9fc84b312ba0acc15788bd00be49044668152811b189c019808b01c6196c22e808d032a181407e84e9065253fa07ec0330116023404280e322760d9c0a5408d8116117432d80330c4e0ad4046817704de19fc2d782ad09d203f4a02873b04110ab6046865b0066022c31382b504de16bc33f80e3055a140c3de42b588ce19ac337857105650ab6045803302ee09bc259855303d619fc322808d08ce038c098865b0b5e0ab44b787bc855b196c04584670c4e10e43d6426f8066022c22e862708ce4d2432d850122c20c2c1598329029e13a421c84210872244447e41778c4e1924187808b1f3a00ca07ec605065250b2046c08b026200cc04686450cfe03f40bb85710b0650140b8826f2abe08fa0bbc0330116023407e84b308ba189c098865b0c0a05dc159823b218e554c41b4177856a07ac91a40fd8066022c22e84690c4e038c32d830b232e4654194836126ad023623486270cb64ab4324934d011a4c24464408d88ba181415687e4811700cc046808b01fa44ac0388176843f16b43de40fd8066022c03f808d01fa132498a9251244e4e441f584ef0b9a082426b40fd811600cc16f832701fa087c1df924d0b9a13a426b940a843f0c9c04682df24a2022c019867d0cfe10b410f83fa885b19fc19380fd011a0b7c0389251006613bc8cc842d105e04cc26b856306e5135e2d69039029d0c9e046803324a2489c045431b9b8e05b46d3408b864e0234019865b00e20c6c44183c324b254cc8b985a50b8e18bc045890c863700cc18d84e922290c6e046832721e2494401984ef2aaa132418d87c487ef1874778432786ba00cc32d83270cfa0d840a79109099a4a348b084730b5622721d3c25102c22282193c08d00660d74480890f0cfa19fc1b18361029e50cc26684e926ce1f1418d891b24b10c6e458836d02390c263498a1c83eb0e34997408d8066023431381f4852f181422c829683eb19fc1ae814f2212133427482df08e610e41f788a2822b13248cc408d8612023431380330cb607d4193807f022a4064a0280f083eb00cc18486270cb60c6c193807f0c4e196c264811508b207d488484ef01e202741b380b104110c9e31380330cb60b7c0788309064e1ea41cdc32910c90c9e31380330cb60b7c0788c6906110c6e3ba832501e2442416f4309811a19141e185310c4e00cc09b865b0cfe0d8c017835d06c20c9c07e883502fa09fc0a784e90992519c36090990b1a459c86385c906e60cbc26b839b084a0c2418d439b922a05d437b432786ba00bc33f808d0786189c019890f029e50cc16f84cd1146144423943118d2620a2046c6270c920234019865b06ba0dbc26880f110c90356349897a811b189c019865b0c924354187808d099a132423982df247603c41ae9140811b189c32483110066196c27785cd06ba0dbc04684d110f2035210fd3ed2721080603f832702950236324808d0266214c216800929fe134407841f5829e138c1948c30837f00bc27141878786155c0f59388824b061c0df40fd87a246a207cca1d13ca0ce450940f3a1e21d6a04bc37708d21002019c0331fb213bc2e6865b0cfa025c24d80f302620ddc2348467105e2134489904b080103ce04b849b24a200cc7ec84ef079a173432d80f9077e221425b812d01fa0fd496683f705be20cc100844f01e503f604b80f9077e12dc099812d00663f64277841d093601c4928867d079a173432d812501fa07d42b1821f2a3907d632d867d012e126c0198fd909de03e420e83bf096e04b409280fd026643c41b0836306e60d3c0fa894901461a4ca84877683eb0efc25b812d1fb243c4349875b0b321ddc051826915a21bcc56441258c0217fc41d40fd812e03e41df84b7026600cc7ec84ef110a01c492883cd0b9a43c432d80fd04ce158c10f85ad207247947f586a106c20db42c5916d09ee07d41d283a70d2616643bb86eb13a503f604b80f9077e12dc099812d023600cc7ec84ef083a22141e685cd21e2196c38e835d06e60d5c1118feb11061f141f087e90eb6176434c83ed0dbd03e604b807124a200cc7ec84ef079a173432d80f902ee10b4092882f026603f42b1834f120903f604b80331fb213bc1e685cd00e205dc216882f0266) (ReplayFast.packedGroup 6 0x47c77d417b92260acc2b9858507fd054e70581591ea9044e194836881fb20349b540f39fb210e204bceb902c2381a020c33713f500d66a68d4b0a1d00ce0669156801f003c019803506c601047f8918926460ddc1ea4041801e119c01980351fe2025c01a80331fe205ea01ac00f268e003c233846900664624020803502ee085c49792ad25a205f2045c0e318d100d607e8041006646240c38035244a003c9a3808b01e503f6019800f08ce010401a918924b204741df92c2806b00cc1b1800f268e119c0209189026203f494692d122c2462c81a81030a9e007405c808b0fa6207c01a89431e6903f60198363001e4d1c020918924b2494405b808b0eb503261e194030a9d023619c87e68083010401991270ade189c00791890cb60dbc2598649118e431a020c033224e196c00786270af203f201ec30f06e500d60fa82690335003e498800f006600f4064815307ea0ff41f58191264600d4056835d09b6053a01ac153019206fc0199189001e03240a983f5007a0ff41f5819126460fe41b6808d06de0d7439e8e4f036202b435d93bf10ca08ac06b870b10aa010408980348363033c1e181ef218e158c115851a811b003c064815307fa00f401983eb03220db43139189019e0dbc1b0835d011a09f402d81b0811b0ff433680cf04560b1c04681b1896a12cc00a4153801e00cc8c481531fe224041ea818586c64c8a0bbc3c32035054e01e80c9030a00cc893857d0ade003c064803d019e489c117866d2a6e138a064c00f007a033c019918902a603240ff875881930324019918902a6061c01e821721e2446c0be415382a60324007803d006605ec067821702ee489c0564153801e00f406780332312054c3ac81ff0066054c064817b8eb217d48c4890106c605ea0c8c2572705054e0a980c9006600f48c4818706da43c444588b52236207a0a9c03d001e033c9138033007a05dc8c4809326be1f4a089c6c50e5a0642064c03d01920efc0198ff125610326019912701922eec1dd857d2312189c01e836f21324b12064c0331fe2003c912803d019e032491386988193449c2b7866b1fe248941b7836d019201fc2b58041058e0c22064c09306f500f6007803d0226087c0d880332312196c12292250ba20324991875904c217d414a92270e720a442328152848b00cc8c480ad011601fc0c380b50141087e019800f007a044c8c4865b24b20b7c825808a83ff07fc1f887b883ff235c990419b8336280a0fac9ef13ea27b423d89f083630fd44804113822600f40d881bf89c21d6a0d8c03d001e49440538fff0eb5054e3e691950a9d044e019918903620efc08988d70c29044e0d883bf0066003c01e925123120d8c99181530b9a044a0a9c1b1077e00cc007803d24a210f41f481bf06ba054a0dfc1b1006600f492883bf087a46240c390f1111650342ec88ae836300f4019918924b20472089c8a507b2028201ec0331fe2003c31391270af2196c0898099007a1164078839b0c0902661fa8438807b00cc7f8800f0c4e48940568113224e15e42be9189046a44a432d8459096a12cc232860509b20e04017835d09c623f401780ad0d9a25a4322873d06e606c41888099032601cc0f5895904d200f204cc099013a212c1ab41138066449c2be856f1fe2003c335835d02a6044c1df924c811b0234290415380fe053c22b814a8227135404987d51e9d003e019800f236a18cc34085790225003e0078153037e00cc1b19189030e196c878911b24a205f405b80b10eb217341e680210bea2db451683f3085106fe0198363001e46240a9818721e2446c0df925122ae1d6c349888910e906fe0a9800f006646240c3911b21e243bc1d286bb1115066e5038a0908f628120cac9150bb2247a0a9c931001e24040199189001e0d8c0a987590bea05ee92888ce82a7003c0a9817b030b00cc10b8363231249643e884651ffe4ab40bec6930eb6222435d417b82a600cc1b1800f0fa24b4487787c482a700cc8c4800f24b200cc007890102a60e9c1ae817a8117022c2ec86ba82f7053c8c587c482ef0efca864153874e22843a88291111a0bea07dc50d1d8d036e830819a811f05843cc408d901620a4402881b10562022045c7411de9006e476815902ae36ba007c033224e46247f882350c4e196c25a808b2246023400d8289029e054c301857d0afe15bc06d846508060e04aaa800f011d036e2be857f0ade101c3be81ff0716023e02b808f1095006e01991270116196c313808d224615e400d832901f5006e0198ff1224e022c06d865b0c4e023430190f1096a15e4894918906ba006c32282d506de49a404384f7017225cc27687290bb21afa00dc033096a022c32d8627224e023430180db06ba3fc40a984b30afa15fc2b791890c9205dc2a9836108ca3fac00d917b253e09020a9c06902a505de2be856f080e07d43be40db8cb6189c0199127011602342598ff12312036c15582b10c923fac2a9932f02a7491438240db8066189c893808b0cb60234891857901b60c8c07dc65b06c2156a06dc0330cb6189c893808b011a0c8c878912307c212d42bc857d0afe15bc8c48ff1046a44a41ab836106da0dac0be926922321cf411f86492aaa06149c780bb01b625cc3ea80a30e96393c4738f4a81b723a43f48ddf11da07640b088ea811b15e491d82968117))) (q (q (ReplayFast.packedGroup 6 0xe041cd865d06e6034c7e9902d099a0e5427a802904ea03ec12c85af086a1024191402981a60e6c181827d06d2044c0f381e10292051c195883d031a00a41f783ce87430d7c1c08373020a0c9a1cdc3d107ae10e21cac41b09e90e061c08fc6871746c44bb89d9066a265a1c0c65d070216b47e9837309ea106c3de80d304f210d407480e3026a4d621c0c5f11ff20dcc422864e869f0344913434780d65392193c8450647193c7fc4321861e3fe218dc5f1045a186c18a43038a52494a158cb2d17250abe8f785f91fe5078e0f1812485574cbc92f42a9850e0c0c8f6862d29250a960ed85428323064426942978bba05d453342918986299213fc27f1d0e05646de427f82c2055c6ef41d78532075c1e94061a9ee018407487be84db00041d783ab1b15099617c94e6829b006400b8045008e053446e810f0f9d09860008031000633f401f812101ba51c20fad1e313b5079636790b10b2e1c520ccc01f27f904762cb838680cb0114032400b86da002a07dc25704be162a064cf1d02da398a059c5b50b66298a005c0c9001602cc268811d09c21a3421c910d0019032608e800b019215e42558547022a4212064c00b016613441df811d249e12ac23388dd0f8902ce08e800b08ca15c428184ab019102167fd80bc80170474059800b078612ac23384ad08ca2e0c8cc84dd01f602d42ab854f019223640c9805b0ade15dc192947528660d5c2f482af03320214132811281f7047405984c9095646242a340b380160f0c08e80b3095611940f2936501f61224248863503621f1c3ad40fb80160f0c08e80b3249e119422484ab01f609fc0fa94e483cb047400583c30166493c25584e101f71d6c2a3865b0642412c05640b3823a002c1e184ab08ce03ec48c81e508ca11243e286590cd21f1c1a98351069218d40fa8559068e144c05980ac83cb12b4255800b078612442f0826d0a9e15640f2852f0af60a9207dc4ab0016047407d834f08ca11241e18443087202d4886863504c103ee1a7846509c2136c2d28feb07ce151c06492a10c62443407d918884db124408e83210956119422482618a8e07d632c866906a60d442e0860483bb033439d41d7a8fe4d5a0dfc731072906c62768e36811f055c04740fb890613cc33f865b100e51fc437400b895a0474255800b077e493c0d8873b0872033488687810cb213740df8349029e03ec24882a481f7028c2ec80fb02d205b471c41bf823a137423381bf0692053c13041b1823a112425584e109b606c415886310a8d06c600583bf023a12ac927846709c209843e2415d8d1a277a005c323023a119c0ae800b1706080482281b082bb047425583f708ce22842568449095209440d8848903ae0bec0ae82910c25075e0fa910882f7075c0ee856120a63d8207dc26d01f605ac2ec817a84db028c11788fa82f721d41178e288017047423b83f712d22284148879d0da21b2c37286f102f602ec06387c30ea21c9c9b2934100fa4dd481183e1041e3e840058f6282f70fdc23b829102f509863f4826d04c2176446f426d82c205642ec8e8884c317646f0417b81b2048c29f810a82bf03740af40898bfa022208ec11d0a0614040bd93ad09a105ee08e81ed077e12ac3c08001070649343ca8438823b0474255817b04da151c31882610a9e220c8c44261889245842a381f5032b4e640a7417b895604740bd819504da151c3e2863104c2024a136c44907864584878866b0ab2153c2b781e50c6a14bc130837908e506561a791610a8e44348c480b52aa905ee255811d04da121c2448449078605ec1308093032a1f148b094e504fd098614b82b2832b0f0c48c87c522c20d2433582610ab2153c2b781e50c6d05ee0bd819484db121c2448449069e45842a388070cb6443433f835d2aaa10e405a927524f614bc07382e482f711a40bd85f30c6a0c6c2d2854e832b120c93a838111060aaa08ec4ab032a12a408e80d1249a09fc3c04195895609b42f0848b09220aa40ca81c3052f0a5c32d854685531f14193811c84db047425684ab04da0aa41c583a1029e0d1481a839a874309b41c584ab129a1d6a1c5c44922c243c41938379091a0a5c239426d889212ac244826d17060acc1c5839b832a1f121c5d161069243c4a1992d308e509b611784ab04da1a643ad422f883a08ba136c489089212a4255916121e20a5c21c873b087609b490980bb074a1a642188ec2870324841a3437b81d231a2193d0f108720c9c39d4347a41e0d1c2a7434f8a9e483c922834783ca421a193c66b019a229a148c2910647122c0d843218c62196c09682a4863711a4159863501910c2e49d868b127d0a9693382a5022109b623992cd11ed00461b68010818b0314371415f823e057a10fc1cd04d9080607782008413082410f41d583b20752184d2230db9004e1df8012858f26542998bf2856b1a343498bce856307d40a742af80e6212c2f442ad8d1a24fa155c4831fee13ca154cfef118a10e214bc65903da0aca13fd0f106a6029a137c5a90b15098632c9161251a227423942458d1a1a4c59c422f819a555210fc5810af210ba0ffc3b5074107d632f91ae828b3c3c78f851f1dd501ee03d8144837f24fc344893a83630aa47e8419b8d261a344f0419189e213d41eb936a830f061c0c8815b1d0906460b181879d52055c7a0417d824e) (ReplayFast.packedGroup 6 0x138c0a788f70102027404784e303c6053c97b836302ce1a6405b841d1265023e0f1808f0102027404d8373065e01a43e0865b029e006c47b87e906c219fc0b381d70bb2246447783e7068e088c7f541d7944606f48e18b731716259c5a7408f8102026c2d681e30cb602740a788dd06c219fc1b18b6d02ce023c10d84ae811f023c103409b83c602040eb806900ce1f04081809b089e039440384ee83af4bdc2d681e30cb6020404e814f06e60d8433f83630cfa075c1818b6d03e31a640b341d7a5ee053c23381d70a0614043e083950a9e49146ad841d14ca043c40f8d9883c73fe404ec35306e5026e2d68437286211aca3940818136078c1ab9341013a020432d814f06c219fc33e81f1014e02949e4806b00ce008400e8087022207cc9a586690b4618141c7927708e907ce2809405021e25a44fb8a19145e295453294c1144507c604d853f03c7026c04e8081029e0dcc32d818706c219fc116918f014e4c3c14a409b9ffe026a0b3c75b2661026e04d8239013a020432d814f06c219fc1b1816709c60b7ca0980d10125059e113814f02ce0b7c91f809282cf4c8c0a782950212086c087813a81370dcc04e8081029e061c1b0867f06c6138c116809b02ce160c97a87ae82cf061c1fe83eb0cb608942c58feb03c607c41ec943f18f104ee3ad8296813b020404e84d90d5e0d5c1b9812f100102767ff846306d6118c11992f70102196c0a7867f06c619f4991809d09c6159434c813b026220bc1598d8902ce000468d8d5d075611dc130413b89c64bdc0a7869902ce3f1c8868438813b0d8c9918361044e08e4119865b013a128c09d84690262231c15981030a06244c9c2854f038a07ca09dd2f7029e3f1c91f813b021e059a251c46707ea363414a4463a5ee020432d814f06e6450c097836106c619f400e844f01ca08b418a9323014207a42d685430f5e160c28784630a96128c34c81678eb6059a040c5510a9a0d5c26c814f0a7e4c2c05380a52792007c00e808101260d5c32c84f3029e19a442080b512d2144a2a8c54d06a63fe22a6c4f109e6053c1b98ff9201a3ffc26c818704b61534843921305b207c22a6c54f07b225a480281fd272a31ea2a1c467025e44e42a1416782ce29920d5c18320e606aa0b3ca4502ce299a0ebc35709c611842d680e703ad059e50c8a2f02ce292a1cec39d0a6d0c6e09d88510635152e04e9241205a22e22a1d1430046039430292c111851286224933f10a612822a0c36b116114fe878835688e70dac27b41f183e21564037831482c7058c239443b8d2a1e4c346843b086a1be421e8c368a330db427b424f8d1a1a541278434838f071c636451394ca1a2c5708c6d17fa071e21e8c32838b07140e3806d0b85122632c846703da1222288c62b274a128a041c0670105143660f8c5f17d22b3c3cf8b7489b343c4214446d819e13621bcc4a306f211b226cc3cb2825070629381c0891312242e54151a5ee0542246cdc902b23b4a0b1c1630919135e30184a2824b049429744d5844e08e42c544d385be4112261d4c71e0512c67e583af1f8112be2578db902b23a0a257c16102ae376a1f4c3e9116d127624e8f3e83af075c30244a9896212bc039429d82c605946d7829d1b5512760ac8dfe891b056c73c43e982b6058c74043d987d20f6223dc449296a1272239cf3702ae3a7222ece1302ae38ba22bd2fd14c90f2e06783cb052910fe28f8c7287ef0ccc1fb443d866e07e404885a1201d10ee5678c5f11e2307a1fbc447050605041fb44359ff2018c5fe8695180110c6346842d8d0e314a1a0c68717150cf619e851906822a521fbc3f725bd10a605294ef014d109679881591be5108675081611bf5100e0ad81651b9d0fce31288a8867b2e4c19e8ae4863b05042a88a65063a1cd439b87010d3a0fcc2a044018b2a0fcc1e3809120b90ffe0fc81fb14fd093e61b8ae318fe093c63843fb9112320a1fcc2852372423416941678506181c0a0833b088e185c1fc83fb228e059a1fdc7b30ece1edc32884470acd0fe6141860b07ef195c2b443f3888e50521c0c5f507010fc61d7838887df112c23843e982b6058c74443d992b63d121c6c38d0a950f56675816119610bee0c4871884a30bec0ac825087a7174c7fc4083a246489c05080832a6d0016060800481ef15e407b8432879f48347fc43bb85820ed62fc86488227137408941d58cda3fe20bdc1d502f63dcc0e98f9a874f454c0c98648874b19742ba857d07a2504a1d0c6e120a101de03b86a682f7076c0bd439580020e0c2cd43818c0217fc3ec433180de4eda181c00107061e5207cc30301f10cae12e8368864f1904302432381d60b9c08c432182d605a470e4303912a0cc419f8a3285631ae470b4029836a00a2156c0d1055a4f22014cfd3005213c2156d18f247d044ea64936a805300a47e340fd81fe03f2014c0290225068e156893882270e6c9b540298cde3f1c0148113281607d44588321205d044e1cd802902263f4c266839520ea0d3c0fa88b10e0e11b40d1823a83eb066c0fa411380523fe41878fbd07161a3434982b081f716a4a3340299f8e00a4089835b01f5044e0149433273e445c969917e81f70dcc33992d1060500a67e383a107360e0432e811306e6034c7e9902d099a0e5401480fb0b4a17c4193418d93c214644aa41138742)) (q (ReplayFast.packedGroup 6 0x2566c880a5012a02dc2fa80a50c9203cc16f80a30992442427784f106ce4c8c10440f386d64c3a052cd91014602942338d8e81cf119c96340e581ca028c00083830b02119c07f891305d64aec4b140e5814600041c1858125f6119c26f891326ca0822052c0a5016f4c0c96480a7822a2372052c0a30c8a430c05182df014a136c27784f1030a0822052d405244e25aa051c5f50c960424051830f205d028e2fa864b01460dac98f40a38bf60e04084812f0bea191c6c683f501a24c2c0d7409baafa440204cccad02ca35ba047c05d00ae110a003c301000d022602e805b2a6501c65718c37180210f4638403780360d4401b402b880637ba00dc01b06ba3fe49ca80628037023c01580710036028c04488d300db119c05a402b8146023c00d802b206a3e74a199109099a01bc03680670132026a051c01b2a7200da04cd0f102a9023e00d80710102023c05184e9030e02641f440a3803601c4052808f8056006c0388081277e1324267865d01460b7c33f88c0810313dc26488b080e30db4015c08f0056006c0388081045a02dc7ec80a6816f3ffc01b40979d9605b47174081803601c4015836b06c20292038c01b099200ac04b84e709d20d8403880811f8d025e00d84c9011e025c051cff90ce64b449fc409786d600aa047c0970056023c817801b0ba604bc97b84e90cba0d8c33e80a30276043c89b408f8056006c0478472814b044c7fc4097824a00ac817801b011f13242a0403782ea059a015c01b006e13a407d802b244a131c04b865d0cfe0dcc05292f701ca022404784d4814b006c04b8fd9006e0dcc33f8361003613a407d802b01324894263809709ce197405b8357014e029433480672696045c0f940b786a6135408481670436043a015c01b01f613142638097006e13a41b9867f06c619f4079891902b60dcc32e83530146119c235802a814702e4a7780b680574bdc047820f25ee1d4411191370c0a039c015919500de01b408d82e50ab205ec3d18251096204ec13880a282b306f450c40fb812e006c852803709ce0dcc33f867d01f605649b583a524a23f1a0acc65d0736135415640fba14a197447b82b326d60e6c7e3409786e6066400d84c9099e00dc32e8097004a01fc33f836301f60d5c052820d03da09ba04bc01b02b2132404b8f9d1f8d05660cc801b0992133c01b84e909ce49141988439206a2454210815903160d5a0acc91506c616b420383b922ea10841b086bd2772155c48f40fb85be135201bc03700360564272817f286613242668183122a10847fc81ab01f63fe48b086bd123e511c945937908e106ae00d817f099200dc0c18ff9084224540c5d1610d7a247c1a390f124bd060e00d817f099a13240ac84e5006e078c9c8925108dd05fe00d81e306e6056e2e9835682b300dc00d81250992056448a84211ff21af48b0891f068e49e404b4159803604941b980370402132427a865d09a6468201bc01b006e04947ce903528661324266806f1ff205568b0916a824b0f4c00d4037803604947ce903501c644cc8788036824b3f6400d403786e601b40a58357003e069c01b40e5aa72022204ec06900da4bb2044cfd90851009607188648037006c0a7836d004a14640c3808904b6053c1f44089829e006c1b68025030e146411880890cb619fc987846c81133ffc7fc402580360db40a7802511a60274072865b06c619f4082808881cb3fe4878900d0cda432c21d8512813b0db41e7865b06c219f47ff809c816b12740b2815b1bb5027697c84e30b5a1184073860526ae0a640c58242804b006c067802509b21abc04dc5631ff1009600d836d04e60884118932303aa196c33f8fff0049023e0878166804b4bdc0a781f10946138a00dc01b06d60092040d24506620c52038c07111e5009601280811239009600d836b003604bc040814f004a196c33e8089a63e44da012c14f11a6119c8a1844f003a006401292f709e613c41ce8ff90cb2483480690f10636144c2a78250803702040a7808f0112026c1b98357013a1964034801b11ee1fa446e83610cfe0d8c33e86690d7a23bc05a83471232039421c8415082e04942c540e587da0f9c0d5851a813b13cc04780810112026c1b983570cb201a40a7801b11ee1fa446e86691232106c20a858b03061af44778347095e119428d409b8112019c0478081029e040c1b9835701360272059ca0b14ba539c517409b8cb219f407381ed08ce02ca044c0890102053c04d84af0e76246204dc08f0a7e0dca044c08f06e60d5c32c809d0cfa43c404481ed05663f1c2f891368113053c0408373011e0d5c04e83630cfa43c433f92f706c21964197866908ce11ac23087df0112071404d851501ca10e42f884eb083a44dc0878d5b0a1a0c2418e8a3081cb4bdc0a7825102aa29946ad8b6d0159022681280870112039495783df083e14ba0aac51504a229540bf8a3a816734640ac8cac8113140c0449024813b023c1b9835725ee02040a784f309e21124244839d0a7e02748b084250a9e144c2ec8952813b020404783730a7e13c497b844909e60d5c244839d029e19a4235809b0a2a144c128841d013a028c2ea824e813b02cc127409b8a9e1f1c28d92a100de21c2047c081029e027404784e311ee026c040809d011e138c97b814f091a059c0aa80cd1265026e040809d011e) (ReplayFast.packedGroup 6 0x46241b1835d22ae03141d187ec818b50cc06240e981d241ac87a912c82f30c941b9400180020f2a0b8c00108d9057e000832682b700041774061800201820aac0011179053600081c28277000440341298002143a092c0010831047600091fe82370004a7941158002411a087c00123210426000913681e3000407840ff80020b5207dc001253103de000926681e700043d440ef8002124a073c0010b15036e000860481af1c2433340c58042009c1ed87b0814f0d148cd40258bde009204ec09d18dd028e1a180a2814b07ec0fb89e881470cec4f4409f86c22612015c269005502765ff8c57179646ac59a4089842e02b2034d36500d206c203cc231282101a608b92f30231010e0008218807b0c8c9f8403ba2ce5172016c28910c100963108480801b03bc22f40038b8e00b2000c03d004a17ec0068381093611dc0128089009609b40238003009200ec0068001006233f469f8d891b3a047c0e883750a3e06fc34d403d80860034012800100620e0c00182df026202946ce83af007a244c3ca83bf06ee034495e847700e6346c0e4806919fa00fc08f912f02bd01a6006848b1b3500f6006804305be04c40528d9d013e0efc01e809d001a027c02180a51b3a01e405180690e75028e00682df0a0215c42838505034e069407f82bd03390276001800d00020e0c068834f25864d949e480731a36102c667820f039202740cf816b24320a6c5fc80db1a5901e6006800107062fe403c409f801a363a021c1b5001b003402b801700863ffc04f846709ba40640a6409f801a009402180a30ae219b401b809e8087003402180a3804a17d42ff95490936365a021c0a7001a005c02193150145029e00680250ff61a443fb40a3801a009401b931f099243aa04fc0250112140428187f70fd61fbc29a8d98813313244554043804a003404480f3006e363423380c4801b010c2bc85f50d0200949ca800c8087027c2b8866d0086039c04c80a708ce00943e28d048087028c021802501ce027c30085010a0e006c05382bf24224c7c35a80d6814f0dbc02140a3813203cc04f85710cda009400d80e7013e010c30085010a0e029c98f92110145039e04f85710cda010c04f80e7004a180407b82c1045234944bd869112f103de02180f7021202de06980b681ef010c04f80e7013203ce01292cf1b25039e01286010a02141c00d930324220b1205bc3bf108d027e1b680428133010c012809f2ae23632021c099008615c405280b70cd9035e09484670bea17fc264910909e20d6429d40b7804a00dc01292cf08ce3662053d2bd072a243a04cc0b70086119c2c18571014e0dcc984823d1b1a096c04c404381ae15c433680d70212009401b8fff25b6000401885010ae2140c283854f259e09b46768d511b16000c0218349240a06a469781d3111e364c117910919a605ac68f40d7816e031601280a7261e1ad47fc40b7804a00dc053c0250f8a468a052c0252af5028e1b782be81370ce436740798b0614042b8823f2ac21c52012c02502e20dbc012403d877e494a012c0a506e60c3c04d813300f200041c1802512261e5406880a50ae217d42c185fb25ea08f449a82df004b02941b980a50b0615c403c80a707ea090404d83e1004a18042808645037600f4336886d0146119c16280c50bb202dc1ae838a818b32cc6768d2f1a82031410a922d0395029e052809b08ce00041c185030a0a4ccc51680a706e501e6052809b0bea160c280857100f2035c3249309047a039c07983bf0c9a21b405180010a023674696855d195d03ce6c780e780f2119c04d407985be035c04d85f50c92039c1df81bb0ae20294336802500020e0c2c085830a06141421c81dd0c9a4c1c120803d266628b407b826d121e01e2073c09b0956140c282809b145a035c2fa80a70c91035e05293b3013502961b880d71a96140c282809b095628b46c48001070617d428080e71b3a19242ec81bb014a34fc5fc843e81cf00042818505145a36241d58043000618ec01886451aba049c82d82c905ee34fc8da82cb19f9035e04d846706d617d4324809b01ae140428181eb2ab90396435890b0fce227a06bc36b013612ac30082c3004a140401780b7001e0d741b189c713b225844bb811d132d02de006819b23c501e686c8003011e077441c80d729c2326466c8cd719ba336c65a807904261a92053c09b0c8a009428184d1139e0a4cac2409baab23634851809a814b00041c185f50bfe17ec28081e9056e1ed2051c0010a02329c694850b1af1025634389b6807b00041c185710a0e07a49e3403582e624e2012c0a3014a00d407380950bea009404f86ac804b028c0528025006a00f40734035804a029405184670dda4af424a80a3014a009423386ed0c02029c01a8671040900d601e8025814a028c01280e70a06000404a8467070616042b884070bea140415587c8804b028c05280351f3a4b9c1a58024806b02940518131012a12ac23380d10bea029c15c87c901fe0e9c04f82eb0bea18049a3810f19fa333c6ae8d3f000a00d2053c0a5014604c404a846701a2140c2828a2d000200c40818003003a4e1405081c907c236240bc8384814b02540529303060a4c3a052c2df014a0f5405380a5814602541df924e812b0294051809508ce366a052c0a30bea02943248095016e0c3c07340b781ca)))) (q (q (q (ReplayFast.packedGroup 6 0x33e00f802f0c4e0dbc1ae8bfb019e05c688680a8819f007c017835d06c60294584806116a628cc294836f06da3f849588bdf01563934729829f1cba38542338e5a814b007c072836f0c4e0292054c00f0c950296324864b0786433441b4061803e0dbc1ae91eb2186003c9048a2e803f177400f403983c206a200fc36d06c60d74133801f0c5e265401c8a3313fe40347ff8a2b145e0294375403986ba007c317899506c21d1c33e836f06da0d8c01c8061201a153c05481fd02e22fba054c87503161aea030c26717fe2c245fd81d10a7202a41294039803e19ec318836d06c60d841ae865b23be424c08b8105241a00e200fc36d06c60d74133801f0eb246244ca8061201a2ffc5848a3317f62f7c0558c8c80c30d7400f91890d0215bc3ac836306da099c3368995161228cc5ef83fb23f1007e00f80cf00c105c629c853317e1033e33f836123be0d7432d809f015a44240ca9092815b0db40c3851900f305c4000807880c3007c1b0867f06ba0d8c1b680e523be196c03080399336061c28c8171046200e2030cbfb14662c2432d8267212641ac8869475020a2f7c03080ad0156169c4ca82c704a500e60678bfb16122ffc2948105155e00e43cb81bb082502b684994f709324ee200fc36d06c60d841ae81a1132a007c5ff900d1462171c0568a6517c6003c08391171e22494c1e083b30f4d007e1ae836306da0dbc0d0899506c203940df801f0d2a28ba00fd00d0b8e007c056d10d28ea02b4a7b911708720222056d3b907420e6446d401fa312007c339947708720224264866e803f46242e3801f09de075c0378397254614aca7b88450159075e8c484ef201a4f348b6943f082e4144a7b80ac837f1a545fd401f9fc2032c0588423003e4a8a0d0c36306ba06845838695160906861b0851d0e8e0db41ae8267037e2ffc518900d17e214742a781fd034106fe2df81b306de0db41ae81d71466403451593e30f161a7c0df80a506aa284c51782f9050242da0ebc1b306c214743a3836f04ce0744054800904a618f477281691e4d07460d9851d04ce074431e825303424dfc0b68ee683a339040b68ee4834306cc0e840e586de0db41b1836106ba099c02e805b008e0124aa980e5132a215c40788870366068445d8691117e40342aa88b30a6a0746129816d1dd90686290886881cb0dbc1b6836306c203940d081d1005e227c19d87dc83a3068444d8695112d0686aa9805d04ce07440eb833506720cec05f81fb03ba241c43f884914ca406c37581a111f107760eb805700b6017413e901b03ba1a3c43d41dd83f606843478903104623d429a87f502d6419a0ebc05700b6078c0eb81dd10d5078e02b805b12160776906827c83af07ec1428623036616fc0df86ff0dfa42fc3c28fe705a6534c4148825201a4f8c40c41d1850a554c01781d1121620a44358623036616fc0fd81bf0dfe1bf485f8fe729a60b4a0e8c33b017e0cec31381fb03a2188c0d985bf037e1bfc3c2852303ab14c432441d1aaa61fba072d553008a011c1b7836d06c60d8413381d1050a075407281d703f61f9ca65881b0e6a508c38091d111aa13a44b388e483af0a14aa9804b008a011c402885f12ce21743f187ed10b63bfc42c41d58096012402d805d005e40342aa81d503ae18f47c38fa903ba147c40d41d791f2075c48341dd808a011c72541d78fce14d443341d58092011c7d68f0705963e320e8d553008a011c02d805d06da0d8c1b082671016224c0e580e5005e403444d8555112214d472c816d1e0d072e1b086931445071683690dd23b106fe8738372837b011c87c41b5889204ea0d5c00f23d5066619d901303f21eec18f869d2a3d05fe0bf8c150d2630420bfcc11005e1a5460940f18c5603ea04fc17f081606ac04f918909de18bc1b1836106ba196422585d309ba4094a19819901e24a34043884e82ff00bc0bf893b0d2a24e20bfc1b50356027c1b0862f02fe26144d589b328ee06fc4de86fb035f1d948de417f805e05fc34a89ac82ff027c317947702fe3ffc0da8363038905fe1078695036a0d8c05f802f02fe26fa0d5c363017e0d7488681bd0356265c495898d1ffe251c8dd94cf0ed106ae04f85c728ea44341b181ab035e07444d541ab837a0d8c0d58938835f06f41b180bf06c2050c0e589850ef2536c0d741cb837a0d8c0d541bd813e171ca3a802f137e1a544de409f805e027c4e88695139d027e0de81cb013d07460d589a683971a540de802f06c2261a0e2c1ab129506f60de81c386c602fa0dec1bd036a00bc0e18fff12a1070e0d981fb0b7e0a140df9499289e14e43c591e924e61a7c17c825502de249c1aa8922837f3ffc4a741bd8c4613ec0da8657005e07e41b180bf0b7e06cc87881bd0b4206fc0dd81c30ada0f1c1e289bd04d626aa0e1c2850d3e1c8c85e825505a61de40b78938837706cc0dd41bf83f2299413487e70dd60cbc80689c8837b06cc4cf89a10377513c8379452836b0d7422641afa1e2267a0d5cfff017e1a540bfc5b9005e25442ca817f21e226820bfc02f02fe448449d417f805e1db43b890bd02fe24ea05fc96106ca258401780be835349fc18c41a78d4602f20d2c5b70edd067e566800f15a5067619c833712c9062e0048372830b0cd45b74183a6ce14ba09fc13f069905fe0fd92030bda21ca0bdd41d221a) (ReplayFast.packedGroup 6 0x28bc21e89f681472934518809d887a27e204dc09f0345010e02190c2811b0ec411b40898cde174c04484f30cb202348d0802f006e05341858fc7083a1a62046c0890cde12ac00580370521022633781b50c6243c48b08089095600dc04f4089a342022417391de806b02341448721005e018c00d868d006902361a4905e811311241bc407982d23c12036c0d3092246d2032c03722b50186255800e80830d1414482048043477c9c08110803f0b2c08f921a802b4f2c24280da8027188c2df81b3288100060008061003e0dbc1b6836306ba099c0098021231200540208065218642142b7866d011101962948105256201b401780f91f75010600a802106c6004c000801f06de0db413d920d00820194434816680cb003caaa8a0b14ce28647dd8665070d01061b6920d00020dbc8618166802b00848c480130002018400f836f06c60d841ae865b002a18c486180fb210a0a342b79205008209ec13c806502221282032c4ad020211ea020c26700ca01044a440158042004c0008061003e03941b7836d06c601e413d920d02ce189c8669153002a47aa03cd18904ce041429492b100da00bc8f5800f141629744fb808d14cd01b625b8fc88083028c02040218cfa19fc0098001003e018414280e506de0db41b1836106ba196c133809b00da02745058a45148207ec2e28625004201e40ac90c927ea29740d6943f0a5e0edc1bf839e80f3286452085c50cb600bc3258a6709de0cd40e2844b0fce06b43ef818314b9008604e8a0b04ce00e4277807922b619248a991eb01e6299c0f78837051a0a2c4fb83390fce2974297867726ce10140108467029603f204ec00f0c9601e6277915b02cd01b6000836f2186059c1ae836d0cfe004c32d866f21e2027c8848079087201b448c409b86da0d8c082867d06de4334000920d02cd022607c806580ca1f9c5068691141d019652f869114c1004e0008061003e03941b7836d06c60d74032801302e213a4052401381ca0d8c1b7801f00c2000400980890d2a2932044d10d01ca0d8c1b7801f00c20004009836d0d2a291c0b390f1241a027c51e840113f101960098267141607ec032862f14ba16fc0d9906d01521bf452589391fce1aaa032c5cd28ee01940b3865b0cde053c49c8079016901960bb81668027443414282670c4e00bc866915310d220dc0078a6713ee282c19c87e714ba026c33b860d14a90006030801f01ca0dbc1b6836306c219d40008627005e430c8669153022e21a40328013106e003c1ff808928ee0274056819f158e111c5be40ad850a0ce40568967188d02b619c81071e0102761428adf18a62cc463586fb0c4a041c22384ca811300bc133808909de462489384ed284616c404e819d067202b2044c267094a022409b809d0672508c2648e54813b2b0404e8a7e815b02743bc8c3f0e6a06cca8b409d83f650f43bc400186da0d740648001013a19b42b7818a813b0004064836d06ba196c337866d08ce053c04f856f015900061b185dd003e0184064800102f6099c886809d03f60a140ca9202813b0a145928c3b03f647440d486fc800303242ee801f00c20d8c07b85cd034200045928c4b297206ec31294370ef21ccc85f809d072211fa04ec28523961a0c0d68c650c5e14ba000c001034203dc2ee801f00c20a141b182670286027458f8c5724061cd438081bf001e314a0dfc5cd1fa63f1c33e841718a616e4a4c906d238a313a04ec143050a111c972875f237900060d080c90bba0d8c1b0835d013a068407b85cd0192177400f8061050a0db41b1835d0cb606fc58f8c4b24061cdc34e912102fe00040a789b700da02b20dfc0610c32068406485dd003e0a141b18107037e2c940a1909d088e4b943af41bf80c2041c30c81a101ee173406485dd003e0a141b1836104ce06fc2228447037611fc1c8818918ca16fc0d9868327e641b20c4c65b0c5e14bc951818901b506ee03081a10192177400f8285037506fe00f8061020e18640d080c90bba0a1423e81bb8ebe06a67f39437203d068607b85cd01920db41ae81770317196c3378079029e02d404f41778cb619bc03c8467029e13dc04f40f786ba0d841b180c91fc213bc0a781b1022e46d403792b11f9103261b6915b003e01842ee80c909d2099c0c581a1026e3f6407b8176834307ec142901f032b1cd438091d102ed062e1b185dd02f71ddc598417782ea26ba07bc1fb02ea47444d187030eba4722064c17101ca02941b0836d0bba448c21c918906de3f240bb81b1284603dca8780c9013e545423388e082ef46d499c9482814b1734052417186c60024a0e8fe081ef393c730863d02ee1aea054c5cd09d202a2052c7ed014a4aa206bc6250d51034e07b90c4819f0dbc86140a9a83a0f5c0c5842f0866029606983b302f501860e5801f06de0d8c1b08267144601840178afd144e07ec0528bb903f600bc313817117624744a6791ba814b16e43139477176202ac8e887030d3e1d743d0840f0abe07542ed406186c201845128175130d018634a8a22803f0d841ae801f00c22e6c0178b990d2a2e5a030c693172d007e1b7836d06c60d7400f8061014a033c29480d71fc24ac40ca90c3015106565178b05155a2d3c5ee833f0156394a06bd10d1fe213a40548aad17c22d3c8e18be7067e167c312860f088e035a054c6270151)) (q (ReplayFast.packedGroup 6 0x1e2c0b794cc817b165c05dd52100b902be2e38188810b0cf40c64017896612d400b405586822e32028c2b51445013e027868d00a1014e0298054808f011c025864e80eb1a343498c8a80b728c40178a3280ab29a43498a6e80a71a2c343868d14ca00bc5334051aaee2ac419d8ae4809f013c19d833715bd013e556834317f50136088811708a603ac09d404981de4cda01fc13f297a2f9a018c411028204f44f8401f861a535c15f40059ae235b400284651ac100166b68d69000a03b40248cf2800b00146708d6901fa0efc01880ed19e600fc02884f9003e354c099805b0c26350c31d8645018e35dc2ec83af0549007e0028ce11ad203f400f80ed19e613f427c838902724c4c2f383af1aca0b2416584771aee125c6994005803e13f427c800507e235da002c01f09fa13e41c48053075635a46b280ed19e60014024c16902da343c661912b1ae900160028cc3019a1ac46ba40058262011c6a183c301da33cc02680490326354c0028d32809b13fc27d80d1194a0134699824b034e06da026c0d1194a03b46798051009a105c6ba404d8a4e4f0411a802708ee4c6c0e082c9048e0214086401f806203b467987430e7e1bc437786b70db6007c1d48053009e0ebc1d58d6d1ad235dc6b2804d1a8601d46708055019a03446618ca502da02f405782470496102c69993c1004e070203ac0ed19e600fc27f84fd01b2044c34b816d00ea1fc4661405581da33cc27f84fb026201240c98d532a8a34ca026c01f075e35dc6b48d6d0e8a1b1c0768cf300a2011c098811f19c1007e39f86c90e861b943a2803101da33cc6b680c30246338409880550176031c07d804d1a8635a46998d0f00b6007c6a940558246338401887451ada03b4679803f00a2325402a81271a8607640e681db03a6354c6998d771a4e191441682bb045a0b840aa412781da33cc01f80510e8a00c402a81c91ada048c6708131009635a2091c7450d8e03b467980511ad2047e07e9236818703b4679803f00a205a40b68d0f198600246a180c700aa07640e681db03a6354c6998d771a4e060416c826322d1013627f84f9009a031c0618d43194a4e44338820f032e349a076cd6d01da086c6ba41138dea03f60b08157194a343c9da8d7080fb01f43c740ed81da35b201bc1ef006d03ee0638d691a86078402540ed992a03b422d815a81db0b6c6a98d6101da03ec1648c9509fe13ec07e812d00a213f427c86e90dce1bc4392813907120bf46b283af0c76123c9bc8d7681f732540e780fa81db03b4242940681fb06e407dcd3305d20bc406d4051992a048c093811f19c235b46a98cf300a20b5c171812880a3047c679812319c203846b6805109fa13ec27c8909255611dc2348d650e92358207bc0f701f303e40cd40f781f203dc2c983e10cb603ec31380610c96044c1b18313017e042407e838307c61d3402e87552391044e07d806123d503f623a84710896138a07dc0f90f89009610e81070726009207cc695005e027c0ae40f78d2626bc34a802f135903964d980e50d2626da072c095013e26e204ac095005e1a2c4da40d78792050ca2d85eb0bbe17942f6943a81a719541e481a4818b054c21483e4816f018c017939481370f3481d80e680cb01948c5409989ce053c01a408f913202a2039c53d10ed017604d893d0d2624e2005c00b0189016e00580b680b3002c254405780160e32014c00b0051012e00587fc8093002c36b402d801600b2023c00b108901160058842806f002c83f402b801620fa00cc00b0415005e039800b802e002c01b800f0031005e07b805900ae016c02e801726b9006600c802b1f9100de07b88228033016402b80f71046016c02e808f01ee002c40988230056012caa9800f103600647e188108033034c01580fd00960114260866d005e00da00bc0f70bc5002e24a80d30096011c00b8037037a002c99f8a650c621a2c48b4017802e03dc3ad8822802f03dc06980570096012400b805b00ba19b488b900d0ade0284204863901320064471881f104500660158045009619b4260866f00b20064023810308c2119c8ad8289027613cc24f4099802e034c02b9117014200ac022804b0cda13042ba866f008e026427b846108ce044c24f80d7027613ca04cc05900ae016c02e88ab01322a02015c0f71046016402d805700ba012c0228441005643ac3f6808f8d1a4d72015c02b01ee034c02c80570032005c0478103101203e4411880f01ca00bc1a99019095e002c9ad40e581ee208c4148591070e20141b180e4811f03ec07e92d109c2023a07dc0fb06a203f607b8311104503ee0698057002e406401588d301ee034c4078803011e445c26d8829102a05040cc40f981a613dc0c383f5261500ae1ae80f700ae016c411835b06b22014015827d1ffe0392015c0f71046034c02b801701f250841a290190056200a07cc0f71046039402c805b005e0d2484440f782ea034a072c05900ae016c02e935d0d0a20a206bc04b008e17e426b40d381a61fec04f87ff005e1a2c3fb40d38d261fca064c6230a4902d6a838a66815b47243ab8fe7203d02a650d817512f102960a18447050a035c33184bc814719c44584035805e00d404f80898522057434a829080e31a543468070806b05d4017808909c200d42e9809b1ffe028c51d86951479028e05186951496) (ReplayFast.packedGroup 6 0x3edc7de818f03ca493c11d403f8bba189c325803f01321a4c0358a2300e614c406182850bba189c0fd806d013e02940838625013a000c5c08b7328ee2dac2e280ab0ec245dc795409d8d2601ac51185dd00e600fc29880c3013201b40fd809f014a18940838627048e47643998a9308fe11f41c88445015e318ca3b809d187902963138c4728ee027461c409f8d263f6c052818480db01ac3498247221a01c4054403f8d2601ac51182850bba00fc5fb80a52186039201fc65b00d6177431391ef00da02643498a2300e614c406181fb048e0c5c054809f28ee311c0a789bd0002041c31286d9067600fc1fc824b0da902a62738487090602bc631409f8bba189c8f780730d2601ac511809d02ea26aa04ec53101860a140fd85c502ea02ac4d989cf020e189479586770b8e15243b081ad0722556a04cc69300d6288c0398531018646247f24091a3121a4c7f24073a2221772038c69303f63f6c332833501ae2daa035c36100e61774349868703f6198403580550c1e0a0c19a896718da01c4644859d1866015e26d805680d7177431682870d261a1c03580f318d901ae039866100d607d2039c6930d0e0d845344071aa4207d2035c33b03f63f6a032c12f013a1f82031c5b701a60332016c69300c61a54016806506ba2ffa032c695005a018c0388695005a01ac62b8073190e02440318a6b06c22f2c142806480d71a540168073190e02440358063221a3114535876318de139ca3a948308a2049408a856f026e2f2c82a82cd20ce14541fd40738122018c34a802d23120d8c1b08b35179629ac0398c57221a139c622876318dd01ce14281fb0b8e18bc312810700e631bc90180d1088e1ccc0d68a93236614ba039c1070c4a171c317947700e631141c880ab0a5e06b4795409180c61a5401685b900e101ae0318695005a01ac1b08bca80d71a54016806300d601c61b18b3480d71a5401680a900c629ac141806b18ae18940838065190e18bc2e38071035a14bc1c8807318de480c2238af30e6501cea3b8881188901c6083862503f602a418b93a706662342032c683018606cc032871e80d71a540168063221a31143b18c6f09ce520c8918137015a30d2032c5d92a2d018e34a802d0a8d00f61158862806b4d1c903803c806300bc7fc401581c20054484402f805a1a2c01a8031005e022201ac031006a03647ff8ae0806b019401a84dd00c600c4107806507c200bc038403180c601cc902856f0132163404f806506c23ffc03584b9005a024401880b70d2a27da05bc3c7097e1dac5498695144646f4563409181220f1c06a877e80e700bc04f8065006a0d847ff806b09720f84031802d0036053c8c4836300e6024405b80d58d2a04fa05bc01b1e9e10e42f8825b1bb644349ad4073897200b4018817513ee27a44fa89e32932279a035c06b013d00ce1b1910d0b9a0f5ca0e800b00664aa4a9d87ec80d701ac016869502ea292a035c06509ba00d2032c06300ca03ac878809f00d605d4514406b80e601ac197802d005e0d8400d918906c602dc0ba8a151472099450040b782ea2882035d00d00d600b2039c02d0ef64a0c035c695184901960318065005a43c434a8bd880cb018c07590f1013e195c016860909f200bc0358361240a15bc032809902fe03541428695183a050422380b680d7027c284802d005e0d8400d918906c601ac7ff807280d701ac59d8a1515d62d7409e906680e703b454c8a2300e62be2076c2f90506530455a8ab3216e29da075d0f11866036634a802c81ab1a545d440b78c4a456496f402da1e200bc016809f26d2277a016c02f00ca02dc0178fff0cc205d4016409981324212038c6f9086a01c40e340c78c7e04a204ed2b70c524332047c5f301e2189c014406b811e115a019d157227600cc035887c80ef10b462a405b865203ca016ca3d00b602745264019821a00b400c836f098603f200cc02d00320ca4781807702ca3724338836f057e03fa03bc109005b01dc01680f680ef00b477980fb01d500b61ac8077005a3bcc7388e251e06130c03382a31dc20d6c06a4077805a00648178178805b3bcc71280190292051c01680c700ee0b740be80d8818f00640a48147005a17dc7798e2519fe031c7fe835b24fe3ba4261824b017d01de00c8e2506b601dc08880ed203901de7818ef31b9208ec0b2807724fe3ba2088c019069e3c4a06cc2dd1df6083c14d80d90059043600c835b00663c4a084c01900020dbc07e80ff251a07d207fcf9d1e3103f677d8f031ce2466c14f806681f73c0c10882151dc237249a08e2506b60d6406ac0bf24fe035207bc0191de63c0c07582111dc2130c076c70702f103ae779801901da0bd40758e2506b20d6c1ae8945017e2554125824d0c3e0b44860900881db05e400c40eb9e0605946e4940b1e25036616482ed20663ba4395870d043d03561258ee8819b1e6c2ed406781aa25ec03380cd0d1625f206ac0cd0d0e25f2068c4470e3503364bb809f01a9015e1e88057096a44ca062c9a301ee2762049c52f27c214b201ad2d107c24a3401a93f9279213640494035a51a00d4877802f0035019e01780a8806b019c94685d307c219640628933003600d42f884f10c4e0422033c3e1251a40d47ce806f00ce110c7e34031816e00c2063c0ff2401030e14281fb0b7e06cc397906724e6))) (q (q (ReplayFast.packedGroup 6 0x35c0518036809b19dc0ef40439c7605ac79040379c9639b4150879102da38ea011c36f045600f49e7835f004644b408c401b8036019c021820304f609e41b6836f009a005c40b864f065a0dec0458135006e16ea026c01b00ce010c13d827906da0dbc02680a1212a005c40b404d80ce010c101835904f609e4000836d06de005c40b864f00ae0cb4413906b0a22013202bc00106de0db4033804306b2080c00d80d7102e0cb4026805d00be04d2026c4db0051006e033804304f609e4000836d06de01cc026820300aa205c196864f01ae006c81a90c300ca00a427880570191006e04088b1053a4f6c9c7801a809b019c021820306da0dbc0398817065a00241ac806300020154026805f00d9013606b805123be05440248107009901ce033827b04f2005a021c001008501b6727829f0561019e03680670d1a030c04f406d80020212033c001010a1a140618067067e253a031c00100a50186098885280bf03a4849401b8992006c27880590b7501761b793bf0ce201fc071814b0116017c03c90c3003500f60f3803c809f2c8c001806c809b05946e5404980ee034c34980728087035434680d0807f0d74029403b8bf2190c047400f80a6196c03d8363005a189c01d80b5008602f400781ab0092013c04885c706c20d740599083013200fc32b804d0e660fcc2228447015e1f7c04e86470b7a4f82026c07b005a0d8c02181ab00920d841ae8099016602dc02694ca809f01ec01683630076010c0d58049001e176431380b706c202cc14091e905ea192a021c36100860244886807b005a0d8c01d85d9016e02cc39790210f121d743c18043012213ec886804f00f600ec2eb8363016e16e4273809d0caa0f241248fde80874434027807b005a0d8c01d80b50bae02dc2dc865b0b8e46241b0835d28ea420c04c80c1013a00fc0fd83c909f23f7c3ab840d00c2112402183910a6d0136199805c807701ec016862706c602dc01d86470c92435400782f50166013404890c906ba0262026c6270cb650fc3d3918905f603ba01dc07b005a01841ae807b005a475c4348313009a0bd405991eb009214c41b180b7013207ec86480910a8a462401f84f90b1e184401d80bd09d61c3c0278063013900ee03d802d10d20bd48eb80b306c602dc04c90c9012246242e381fb23d6012414086270b7211dc31293f5035a00eca3b809d07ee017201dc4ef0076024a044c36101d2520a027c0bb0d262902009c05304e63fcc8ef832b00d6013c00980d901124a6c04a406b8642025a02ac0550d261a3403540a980260392019c2870c5a0c1c01982f28027035c23b80cd01b6003c00980ab06c602fc00291d7015102ae01680da8027036c349836300ba033405f80dd002603740fd80a5018a02aca9886d481bb07ec14280dc81b7036c04f40dd815a06bc3d540db83860014066c37d0975009602e89ab139e26cc05f81b30b7e0092041c6870d2600145fe4071819a01c43438b3280f3020c081404b8262012a03ac0791e8500be017807480ef00bc03b4055805e0152027c02f009d0366017957880a300bc02840c5805e0312029c02f00a5035e01781f4816b00bc05a4085805e021206ac02f18ed034e017843081a300bc1c540cd805e0912064c02f121d030e01791a4818300bc5f540bd805e292205dc02f148502de0178a0e816700bc51340ad805e2702054c02f1311029601789ae813f00bc4ec409d805e293a04cc02f146502460178a6080f700bc5334073805e3162038c02f166101b60178c6a80d700bc5c94049805e287201fc02f14b100ee32e84550fbd00ce83193472401009e16d812b0235004ea3b84e90c5e00ca002c06b048e0c5c1b4800380d61a4c51181fb0d2601ac2ee8003000a009c31386ad0a620a6c52e82850d2207ec2df927323d2419c00981b30e5e04840ec82ff01ba1e0c3c587251fce1a7c35b86c90da6532c12a810b0676030490c877300f5009e31386ad0a8a295451185970c1a0a1405d4005804e14740024027800601ac34980270b7e07ec12383170ca2288c40e882114320a140d986230c1e0cd48ec93a701661f9c39a873302420764380878723ce095439780c901be030423c83ad28e100162ee800300d61a4c0fd80271446286414280050cee183c05e8a54800b1a4c035802714460a140018a19000217748b7862705ea0014323854506d62954306806c804f000c3498a5c800b1774001806b0d26091c32284ab14ba0bd4313865b0ca250fc1b581ad05f6288c50c8a4501b647f4142860f0c4a111400287a480071774313865b00d6091c18b803f0626046c0018645007645bc8c4943f0f4e0bec38c80f301b6009ca7b845900921a6201dc03f0bba000c18782f50d2601ac51184ab23fa46b414281fb215e539c39982cf1899000e01f82f50d2601ac51185dd0c4e191c29880c3000652840c7803b1fd61514615859d070d00ee001803f05ea183c19a869300d6288c14291d90e661c4c15380f503f6177431386470a62030c7ed803b229a318c1de83ee8077000c307803f05ea1a4c0358a23050a17748b7800106d601b2001c5dd007e0c3c349806b1446189c323853101860244189865b0236000c5c0803b221a139c0388b7280771a4c0358a230bba07ec1238317013e2dbc5b9810701e63c44456937d007501b60fd83352942) (ReplayFast.packedGroup 5 0x1bcc06d4005801a2f840048007000a0d8c58e400d8012196c00180010972001c88683630bba0d8425590c323e203c41b58027001a021c05c80d100d500260098752800700fc51780070d0e29a400291ce8003004400b844b0036000c00a800905920d740008fd9032205cc022953712ae01a4079835b07ba02e431481b1004a242413f400180060c940008003003a17e41ad835d0c52401400b814700120b2400a801b21260064225865d003e05cc01086432286057c8d384711fba05140838076804305e4001401f807605e200ec01700b6000a00cc00306ba005403b8003002e112c1ae835b00e2000c087862906b6005c004801b020e4014164804124fe00549cd9347068a06cc77581730031006e01f80038006005400d4003803a0d8c0038a2f0006282a00ec015002629a400dc1750151005e003868718da0d7400d4015802a0d7400b4015802a005c00dcbe706c6013a00bc015002631b200ac0130ea6002c008400980122edc00383610a2d0026511836106be0024003808300e1002e1ae85bd0c4e022422884e70e1e4624253800b03fd004e3438006802317740034009851e0474018400780f605d404f4001800200c400e800906da0dbc008801306b2430c003401386de0db400080090022004c038801d020a014c018805106d200e40108289003e011c00b91f10029005e01880170d5a18ac31480490036119c08381b31dd1005e144865f018d004e90080a706d10046000803100120db413b82750022005c1574011801204041af91df00260044000805104ea09dc029803106de00ac41383c30a220056011804880270044000835f00a2097412c825f06b609d413b8053006200241b6836f0c9e1ab41da83bb20f6016403085f3002a006c0248013020e119c071802909ea0512014c08d278610ac26794f6802309d4000803100120db41b7804700221f841dd4011800200c413a836f008e0cc42f8806f04ae097c00e800906da00a402580111fe619dc2fe809a805347bc8f985f30135001e1b48035000e00cc02682a8803b09e4004800106da0dbc018801d23e22cbc15788170c9e47cc024890900a244d495b804700a6008e0838f10803b000413c803104f6005a00dc02f2009002600480010061002600480cf0036018c000836d06de015406b801d25ee13dc0b1807d08ba00a401e802306be045a014c04302d60a8473d401d8002035c00480cf0036018c1b6806b00ea032c12e807d1fc24f1421190ff084e173c05885190b0e039c00e810300ca169c0824009819e006c031800106da0dbc0048057284613c426480291f3a00da02bc0cf21261f2c8eb403780aa)) (q (ReplayFast.packedGroup 1 0x1600080a9000a03e4005802c800b0334054800301f21a4c8868363015a02943b180be80070004349800e800300241ae8003001200041b080051446) (ReplayFast.packedGroup 0 0x506ba0004001817501f1001600281750005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29064 : (runProg 6 (evenMask 217) (s29064,get4 s29064 0) p29064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h16 h48 h64 h78 h79 h95 h96 h106 h112 h120 h122
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u64 (R u48 (R u16 Z2464 16) 48) 64)
  have u46 := (R u64 (R u48 (R u16 Z2470 16) 48) 64)
  have u44 := (R u64 (R u48 (R u16 Z2473 16) 48) 64)
  have u40 := (R u64 (R u48 (R u16 Z2474 16) 48) 64)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29064 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4050 u79 79),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1056 117),(R Z4925 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1972,Z5585,Z1972,Z1972⟩,⟨(R u121 Z2943 121),(R Z6844 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4306,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),Z5070,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2215 u47 47),Z5862,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3258 u128 128),(R Z7062 u40 40),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4694 u120 120),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 Z1421 96),Z5223,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6222 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3540,(R Z7251 u40 40),Z3540,Z3540⟩⟩,⟨⟨(R u65 Z840 65),(R Z4801 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R Z5408 u120 120),Z1706,Z1706⟩,⟨(R u117 Z2747 117),(R Z6614 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3783,Z7567,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4107 u79 79) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R Z4954 u79 79),Z1105,Z1105⟩,⟨Z2018,Z5686,Z2018,Z2018⟩,⟨(R u57 Z3013 57),Z6910,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4368,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1302,Z5101,Z1302,Z1302⟩,⟨Z2238,Z5982,Z2238,Z2238⟩,⟨Z3341,(R Z7124 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z554 4),Z4732,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1473 u31 31),Z5286,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2634,Z6350,Z2634,Z2634⟩,⟨Z3578,Z7310,Z3578,Z3578⟩⟩,⟨⟨Z908,(R Z4846 u78 78),Z908,Z908⟩,⟨Z1814,Z5445,Z1814,Z1814⟩,⟨(R u53 Z2763 53),Z6715,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3832,(R Z7661 u40 40),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4167,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1126,(R (R Z5008 u79 79) u120 120),Z1126,Z1126⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5748 u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3087,Z6960,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z340 4),Z4417,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1337 u122 122),(R Z5144 u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2320 u46 46),Z6058,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3415,(R (R Z7167 u46 46) u47 47),Z3415,Z3415⟩⟩,⟨⟨Z609,(R Z4751 u78 78),Z609,Z609⟩,⟨Z1519,Z5324,Z1519,Z1519⟩,⟨Z2690,Z6442,Z2690,Z2690⟩,⟨Z3633,(R Z7358 u46 46),Z3633,Z3633⟩⟩,⟨⟨Z966,(R Z4881 u78 78),Z966,Z966⟩,⟨(R u68 Z1863 68),Z5496,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2820 53),Z6748,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3881,(R (R Z7803 u40 40) u44 44),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4238 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u95 Z1169 95),(R Z5049 u79 79),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R u106 Z2169 106),Z5827,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3158,(R (R Z7028 u44 44) u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z415 65),Z4618,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R Z5189 u120 120),Z1376,Z1376⟩,⟨(R u106 Z2391 106),Z6129,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3489,(R Z7211 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4780 u78 78) u120 120),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u96 (R u95 Z1586 95) 96),Z5360,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨(R u53 Z2725 53),Z6537,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3719,Z7501,Z3719,Z3719⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4903 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,(R Z5555 u120 120),Z1924,Z1924⟩,⟨(R u57 Z2917 57),Z6777,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4002 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4060 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1067 117),(R Z4932 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1976,(R Z5659 u120 120),Z1976,Z1976⟩,⟨(R u57 Z2948 57),(R Z6872 u40 40),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4322,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),Z5076,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,Z5867,Z2221,Z2221⟩,⟨(R u64 Z3269 64),Z7066,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z514,Z4702,Z514,Z514⟩,⟨Z1429,Z5233,Z1429,Z1429⟩,⟨Z2560,Z6242,Z2560,Z2560⟩,⟨Z3546,(R Z7266 u40 40),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z851 65),(R Z4811 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1736 u42 42),(R Z5412 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2751 117),(R Z6638 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3791,(R Z7582 u40 40),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4116 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1113,(R Z4967 u79 79),Z1113,Z1113⟩,⟨Z2024,Z5697,Z2024,Z2024⟩,⟨(R u121 Z3027 121),Z6915,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z281,Z4386,Z281,Z281⟩,⟨Z1313,Z5107,Z1313,Z1313⟩,⟨(R u106 Z2270 106),Z5998,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3355,(R Z7133 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4736 u78 78) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u95 Z1485 95),(R Z5299 u120 120),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2658,Z6362,Z2658,Z2658⟩,⟨Z3583,(R Z7326 u40 40),Z3583,Z3583⟩⟩,⟨⟨Z915,(R Z4854 u78 78),Z915,Z915⟩,⟨Z1818,(R Z5450 u120 120),Z1818,Z1818⟩,⟨(R u117 Z2787 117),Z6732,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3840,Z7690,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4180,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1132,(R Z5027 u79 79),Z1132,Z1132⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5793,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R Z3100 u122 122) u128 128),(R Z6979 u47 47),(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),Z4490,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1341,Z5163,Z1341,Z1341⟩,⟨Z2325,Z6074,Z2325,Z2325⟩,⟨Z3422,Z7177,Z3422,Z3422⟩⟩,⟨⟨Z645,(R Z4756 u78 78),Z645,Z645⟩,⟨(R u96 Z1530 96),Z5331,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2701,(R Z6470 u40 40),Z2701,Z2701⟩,⟨Z3644,(R Z7377 u40 40),Z3644,Z3644⟩⟩,⟨⟨Z970,(R Z4891 u78 78),Z970,Z970⟩,⟨(R u53 Z1885 53),(R Z5505 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2844 117),(R Z6760 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3885,(R (R (R Z7834 u40 40) u44 44) u47 47),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4246,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1186,(R (R Z5053 u79 79) u120 120),Z1186,Z1186⟩,⟨(R u106 Z2177 106),(R Z5832 u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3204,Z7039,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z424 65),Z4638,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,Z5194,Z1381,Z1381⟩,⟨Z2441,(R Z6154 u46 46),Z2441,Z2441⟩,⟨Z3500,(R Z7223 u46 46),Z3500,Z3500⟩⟩,⟨⟨(R u16 Z706 16),(R Z4784 u78 78),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u95 (R Z1605 u79 79) 95),Z5368,(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨(R u53 Z2732 53),(R Z6545 u40 40),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3735,(R Z7509 u47 47),Z3735,Z3735⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4907 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1954,Z5563,Z1954,Z1954⟩,⟨(R u57 Z2922 57),(R Z6803 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4026 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4080 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1087,(R Z4936 u79 79),Z1087,Z1087⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5676 u120 120),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u57 Z2955 57),Z6885,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z248,Z4348,Z248,Z248⟩,⟨(R u121 Z1276 121),(R Z5084 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,(R Z5871 u120 120),Z2225,Z2225⟩,⟨(R u64 (R u48 Z3276 48) 64),(R Z7090 u44 44),(R u64 (R u48 Z3276 48) 64),(R u64 (R u48 Z3276 48) 64)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4714 u120 120),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 Z1438 96),Z5252,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2598,Z6254,Z2598,Z2598⟩,⟨Z3563,(R (R Z7278 u40 40) u44 44),Z3563,Z3563⟩⟩,⟨⟨Z873,(R Z4818 u78 78),Z873,Z873⟩,⟨Z1765,Z5416,Z1765,Z1765⟩,⟨(R u53 Z2755 53),(R (R Z6662 u40 40) u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3803,(R Z7612 u40 40),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4126,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1118,(R Z4976 u79 79),Z1118,Z1118⟩,⟨Z2028,(R Z5702 u120 120),Z2028,Z2028⟩,⟨(R u121 Z3037 121),Z6924,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z328 u79 79),Z4398,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1319,Z5114,Z1319,Z1319⟩,⟨Z2278,(R Z6018 u47 47),Z2278,Z2278⟩,⟨Z3375,Z7150,Z3375,Z3375⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4742 u78 78) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1505,(R Z5308 u120 120),Z1505,Z1505⟩,⟨Z2666,Z6406,Z2666,Z2666⟩,⟨Z3591,(R Z7339 u46 46),Z3591,Z3591⟩⟩,⟨⟨Z928,(R Z4868 u78 78),Z928,Z928⟩,⟨(R u68 Z1848 68),Z5462,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,Z6738,Z2806,Z2806⟩,⟨Z3868,(R (R Z7720 u40 40) u47 47),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4190,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1153 u31 31),(R Z5035 u79 79),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 Z2121 121),(R Z5811 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6990,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4506,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1366 u31 31),Z5170,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2342,(R Z6090 u47 47),Z2342,Z2342⟩,⟨Z3428,(R Z7182 u40 40),Z3428,Z3428⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4765 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1539 96),Z5337,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2714 u120 120),Z6486,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3677,(R Z7386 u40 40),Z3677,Z3677⟩⟩,⟨⟨(R u4 Z980 4),(R Z4895 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1905 117),Z5521,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2848 117),Z6768,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨(R Z3978 u78 78),(R (R Z7840 u40 40) u47 47),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4258,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1208 u32 32),Z5057,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5836,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R Z3208 u128 128),(R Z7049 u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4676,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,(R Z5204 u120 120),Z1387,Z1387⟩,⟨(R (R Z2450 u79 79) u112 112),Z6182,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3521,(R Z7232 u40 40),Z3521,Z3521⟩⟩,⟨⟨(R (R Z731 u31 31) u47 47),(R Z4791 u78 78),(R (R Z731 u31 31) u47 47),(R (R Z731 u31 31) u47 47)⟩,⟨(R u96 Z1643 96),Z5392,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u117 Z2738 117),(R Z6553 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3741,(R Z7518 u46 46),Z3741,Z3741⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4913 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1963,Z5574,Z1963,Z1963⟩,⟨(R u57 Z2929 57),(R Z6823 u40 40),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4034 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4100 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,(R (R Z4948 u79 79) u120 120),Z1098,Z1098⟩,⟨Z2010,Z5681,Z2010,Z2010⟩,⟨(R u57 Z3003 57),Z6904,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z258,Z4358,Z258,Z258⟩,⟨Z1282,Z5090,Z1282,Z1282⟩,⟨Z2233,Z5958,Z2233,Z2233⟩,⟨Z3321,(R Z7114 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R Z545 u79 79),Z4722,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1469 u31 31),Z5257,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2610 u122 122),(R Z6274 u44 44),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3570,(R (R Z7283 u44 44) u46 46),Z3570,Z3570⟩⟩,⟨⟨Z888,(R Z4823 u78 78),Z888,Z888⟩,⟨Z1799,Z5428,Z1799,Z1799⟩,⟨(R u53 Z2759 53),(R Z6682 u44 44),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3823,(R Z7639 u46 46),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4142,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1122,(R Z4997 u79 79),Z1122,Z1122⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5721 u120 120),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u121 Z3041 121),Z6930,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z333 u79 79),Z4410,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1326,Z5136,Z1326,Z1326⟩,⟨Z2295,Z6038,Z2295,Z2295⟩,⟨Z3384,(R (R Z7159 u40 40) u46 46),Z3384,Z3384⟩⟩,⟨⟨Z600,(R (R (R Z4747 u78 78) u79 79) u120 120),Z600,Z600⟩,⟨Z1509,Z5312,Z1509,Z1509⟩,⟨Z2671,Z6422,Z2671,Z2671⟩,⟨Z3596,(R Z7347 u40 40),Z3596,Z3596⟩⟩,⟨⟨Z941,(R Z4875 u78 78),Z941,Z941⟩,⟨(R u68 Z1857 68),Z5486,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2810 53),(R Z6743 u44 44),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3877,(R (R Z7755 u40 40) u46 46),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4212,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u95 Z1160 95),(R Z5045 u79 79),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨(R u106 Z2163 106),Z5816,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6999,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4546,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1372 95),Z5180,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2347,Z6114,Z2347,Z2347⟩,⟨Z3469,Z7203,Z3469,Z3469⟩⟩,⟨⟨(R u16 Z654 16),(R Z4770 u78 78),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5355,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨(R Z2718 u120 120),(R Z6510 u40 40),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3683,(R Z7395 u47 47),Z3683,Z3683⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4899 u78 78) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),(R Z5528 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u64 Z2877 64),(R Z6773 u40 40),(R u64 Z2877 64),(R u64 Z2877 64)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4298 u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1219 96),Z5062,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2204,(R Z5858 u120 120),Z2204,Z2204⟩,⟨(R (R Z3237 u31 31) u47 47),Z7057,(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R Z462 u42 42),Z4684,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1398,Z5210,Z1398,Z1398⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6206,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3533,(R Z7242 u40 40),Z3533,Z3533⟩⟩,⟨⟨(R u48 (R u16 Z771 16) 48),(R Z4796 u78 78),(R u48 (R u16 Z771 16) 48),(R u48 (R u16 Z771 16) 48)⟩,⟨(R u65 Z1689 65),Z5403,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2742 117),Z6562,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3776,Z7529,Z3776,Z3776⟩⟩,⟨⟨(R u53 Z1032 53),(R Z4918 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1968,(R Z5581 u120 120),Z1968,Z1968⟩,⟨(R u121 Z2938 121),(R Z6833 u40 40),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4042 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4052 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1058 117),(R Z4926 u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1973,Z5586,Z1973,Z1973⟩,⟨(R u121 Z2944 121),(R Z6845 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4310,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),Z5072,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,(R Z5864 u120 120),Z2216,Z2216⟩,⟨(R u64 Z3265 64),(R Z7063 u44 44),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4696 u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1424,Z5229,Z1424,Z1424⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6224 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3542,(R Z7253 u46 46),Z3542,Z3542⟩⟩,⟨⟨(R u65 Z843 65),(R Z4802 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5409,Z1712,Z1712⟩,⟨(R u117 Z2748 117),(R Z6618 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3786,(R Z7572 u40 40),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4108 u79 79) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,(R (R Z4962 u79 79) u120 120),Z1107,Z1107⟩,⟨Z2021,Z5693,Z2021,Z2021⟩,⟨(R u57 Z3014 57),(R Z6911 u40 40),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z277,Z4374,Z277,Z277⟩,⟨Z1305,Z5103,Z1305,Z1305⟩,⟨Z2239,Z5986,Z2239,Z2239⟩,⟨Z3351,(R Z7125 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4733 u78 78) u79 79),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u95 Z1474 95),(R Z5288 u120 120),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨Z2635,Z6354,Z2635,Z2635⟩,⟨Z3579,(R Z7315 u44 44),Z3579,Z3579⟩⟩,⟨⟨Z911,(R Z4847 u78 78),Z911,Z911⟩,⟨Z1815,Z5446,Z1815,Z1815⟩,⟨(R u117 Z2784 117),Z6719,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3833,(R (R Z7674 u40 40) u46 46),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4170,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1127,(R Z5010 u79 79),Z1127,Z1127⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5749 u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3088,Z6964,Z3088,Z3088⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z4419,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R Z1338 u122 122),Z5157,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2321 u47 47),Z6061,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3417,(R Z7168 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z615,(R Z4752 u78 78),Z615,Z615⟩,⟨Z1520,Z5326,Z1520,Z1520⟩,⟨Z2692,Z6453,Z2692,Z2692⟩,⟨Z3639,(R Z7359 u47 47),Z3639,Z3639⟩⟩,⟨⟨Z967,(R Z4882 u78 78),Z967,Z967⟩,⟨(R u68 Z1864 68),Z5498,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),Z6753,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3882,(R (R Z7818 u40 40) u44 44),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4240 u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u95 Z1172 95),(R Z5050 u79 79),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R u106 Z2171 106),(R Z5828 u120 120),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u64 Z3171 64),(R (R Z7031 u46 46) u47 47),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4626,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,Z5191,Z1377,Z1377⟩,⟨(R (R Z2398 u78 78) u112 112),Z6130,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3491,(R Z7212 u47 47),Z3491,Z3491⟩⟩,⟨⟨(R u16 Z664 16),(R Z4781 u78 78),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R u96 (R u95 Z1588 95) 96),Z5362,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R u53 Z2728 53),Z6538,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3721,(R Z7506 u40 40),Z3721,Z3721⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4904 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5556,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u57 Z2918 57),Z6796,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4006 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4064 u79 79),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1069 117),(R (R Z4933 u79 79) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1977,Z5662,Z1977,Z1977⟩,⟨(R u57 Z2950 57),(R (R Z6878 u46 46) u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4334,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),Z5079,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,Z5868,Z2222,Z2222⟩,⟨(R u64 (R u48 Z3270 48) 64),Z7085,(R u64 (R u48 Z3270 48) 64),(R u64 (R u48 Z3270 48) 64)⟩⟩,⟨⟨Z515,Z4704,Z515,Z515⟩,⟨Z1430,Z5234,Z1430,Z1430⟩,⟨Z2576,Z6246,Z2576,Z2576⟩,⟨Z3547,(R Z7269 u47 47),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z854 65),(R Z4812 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1743 106),(R Z5413 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2752 117),Z6646,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3792,Z7586,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4118 u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1114,(R Z4973 u79 79),Z1114,Z1114⟩,⟨Z2025,(R Z5698 u120 120),Z2025,Z2025⟩,⟨(R u121 Z3028 121),Z6920,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z301,Z4388,Z301,Z301⟩,⟨Z1315,Z5109,Z1315,Z1315⟩,⟨(R u106 Z2271 106),(R Z6006 u40 40),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3357,(R Z7134 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4737 u78 78) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u95 Z1487 95),Z5302,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2660,Z6370,Z2660,Z2660⟩,⟨Z3585,(R Z7329 u47 47),Z3585,Z3585⟩⟩,⟨⟨Z916,(R (R Z4855 u78 78) u120 120),Z916,Z916⟩,⟨(R u4 Z1822 4),Z5451,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2788 117),Z6734,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3854,(R Z7691 u40 40),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4182,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,(R (R Z5032 u79 79) u120 120),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5794,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3101 u122 122) u128 128),Z6982,(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z4494,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,Z5166,Z1349,Z1349⟩,⟨Z2328,(R Z6078 u40 40),Z2328,Z2328⟩,⟨Z3424,Z7178,Z3424,Z3424⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4760 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1531,Z5332,Z1531,Z1531⟩,⟨Z2706,(R Z6478 u46 46),Z2706,Z2706⟩,⟨Z3670,(R Z7380 u47 47),Z3670,Z3670⟩⟩,⟨⟨(R u4 Z973 4),(R Z4892 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1893,Z5506,Z1893,Z1893⟩,⟨(R u117 Z2845 117),(R Z6761 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3886,(R (R Z7835 u40 40) u44 44),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4248,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1195,(R Z5054 u79 79),Z1195,Z1195⟩,⟨(R u106 Z2180 106),(R Z5833 u120 120),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3205 u122 122) u128 128),Z7042,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4642,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1384 95),Z5196,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2444,(R Z6158 u47 47),Z2444,Z2444⟩,⟨Z3501,(R Z7224 u47 47),Z3501,Z3501⟩⟩,⟨⟨(R u16 Z707 16),(R Z4785 u78 78),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5369 u120 120),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u53 Z2735 53),(R Z6546 u40 40),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3737,Z7510,Z3737,Z3737⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4909 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1959,Z5564,Z1959,Z1959⟩,⟨(R u57 Z2926 57),Z6806,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4088 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R Z4938 u79 79),Z1088,Z1088⟩,⟨(R Z2003 u47 47),Z5677,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2999,Z6891,Z2999,Z2999⟩⟩,⟨⟨Z249,Z4352,Z249,Z249⟩,⟨(R u121 Z1277 121),Z5085,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z5872,Z2226,Z2226⟩,⟨(R u64 (R u48 Z3278 48) 64),Z7093,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4716 u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1439 96),Z5253,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2602,Z6262,Z2602,Z2602⟩,⟨Z3566,(R (R Z7279 u40 40) u46 46),Z3566,Z3566⟩⟩,⟨⟨Z882,(R Z4820 u78 78),Z882,Z882⟩,⟨Z1782,Z5417,Z1782,Z1782⟩,⟨(R u53 Z2756 53),(R Z6666 u40 40),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3806,(R (R Z7619 u40 40) u46 46),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4127,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1119,(R Z4977 u79 79),Z1119,Z1119⟩,⟨Z2029,(R Z5704 u120 120),Z2029,Z2029⟩,⟨(R u121 Z3038 121),(R Z6926 u40 40),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z329 u79 79),Z4400,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1320,Z5133,Z1320,Z1320⟩,⟨(R u106 Z2282 106),Z6022,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3376,(R Z7152 u40 40),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4743 u78 78) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1506,(R Z5309 u120 120),Z1506,Z1506⟩,⟨Z2667,Z6409,Z2667,Z2667⟩,⟨Z3593,(R Z7340 u47 47),Z3593,Z3593⟩⟩,⟨⟨Z935,(R (R Z4872 u78 78) u120 120),Z935,Z935⟩,⟨(R u68 Z1851 68),Z5478,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2807 53),Z6740,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3873,(R (R Z7724 u44 44) u47 47),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4194,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1154 u31 31),(R Z5042 u79 79),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u121 Z2125 121),(R Z5812 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6995 u40 40),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4510,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1367 u31 31),Z5171,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2344,Z6094,Z2344,Z2344⟩,⟨Z3441,(R Z7184 u46 46),Z3441,Z3441⟩⟩,⟨⟨(R Z650 u78 78),(R Z4766 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1541 96),Z5338,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2715 u120 120),Z6493,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3679,(R (R Z7389 u44 44) u47 47),Z3679,Z3679⟩⟩,⟨⟨(R u4 Z982 4),(R Z4896 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),Z5523,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2866,Z6769,Z2866,Z2866⟩,⟨(R Z3980 u78 78),(R (R (R Z7843 u44 44) u46 46) u47 47),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4266,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1210 96),Z5058,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z5853 u120 120),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R Z3209 u122 122),(R Z7050 u47 47),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z436,(R Z4678 u120 120),Z436,Z436⟩,⟨Z1391,Z5205,Z1391,Z1391⟩,⟨(R (R Z2451 u79 79) u112 112),Z6193,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3527,(R Z7234 u46 46),Z3527,Z3527⟩⟩,⟨⟨(R u16 Z759 16),(R Z4793 u78 78),(R u16 Z759 16),(R u16 Z759 16)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z5393 u120 120),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u117 Z2739 117),(R Z6554 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3756,Z7520,Z3756,Z3756⟩⟩,⟨⟨Z1018,(R Z4915 u79 79),Z1018,Z1018⟩,⟨Z1964,Z5575,Z1964,Z1964⟩,⟨(R u121 Z2935 121),(R Z6825 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4104 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1100,(R Z4949 u79 79),Z1100,Z1100⟩,⟨Z2011,Z5682,Z2011,Z2011⟩,⟨(R u57 Z3010 57),Z6905,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z264,Z4360,Z264,Z264⟩,⟨Z1288,Z5094,Z1288,Z1288⟩,⟨Z2234,Z5962,Z2234,Z2234⟩,⟨Z3327,Z7116,Z3327,Z3327⟩⟩,⟨⟨Z546,Z4724,Z546,Z546⟩,⟨(R Z1470 u31 31),Z5263,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2611 u122 122),(R Z6278 u46 46),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3574,(R (R Z7284 u44 44) u47 47),Z3574,Z3574⟩⟩,⟨⟨Z890,(R Z4824 u78 78),Z890,Z890⟩,⟨Z1803,Z5429,Z1803,Z1803⟩,⟨(R u53 Z2760 53),(R (R Z6690 u46 46) u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3826,Z7641,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z88,Z4154,Z88,Z88⟩,⟨Z1123,(R (R Z4998 u79 79) u120 120),Z1123,Z1123⟩,⟨(R Z2078 u112 112),Z5730,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3052,Z6949,Z3052,Z3052⟩⟩,⟨⟨Z334,Z4412,Z334,Z334⟩,⟨Z1328,Z5137,Z1328,Z1328⟩,⟨(R (R Z2316 u46 46) u47 47),Z6046,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3385,(R (R Z7160 u40 40) u47 47),Z3385,Z3385⟩⟩,⟨⟨Z601,(R (R Z4748 u78 78) u79 79),Z601,Z601⟩,⟨Z1510,Z5315,Z1510,Z1510⟩,⟨Z2674,(R Z6426 u40 40),Z2674,Z2674⟩,⟨Z3613,(R Z7350 u47 47),Z3613,Z3613⟩⟩,⟨⟨Z942,(R Z4878 u78 78),Z942,Z942⟩,⟨(R u68 Z1859 68),Z5487,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),(R Z6744 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3878,(R (R Z7756 u40 40) u47 47),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4220,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1161,(R Z5046 u79 79),Z1161,Z1161⟩,⟨(R u106 Z2164 106),Z5823,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7022 u40 40) u44 44),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4552,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1373 95),Z5182,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u106 Z2379 106),Z6118,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3470,Z7204,Z3470,Z3470⟩⟩,⟨⟨(R u16 Z655 16),(R Z4772 u78 78),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5357,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u53 Z2721 53),(R Z6514 u44 44),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3684,Z7491,Z3684,Z3684⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4900 u78 78) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1914 117),Z5531,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2882 u40 40),(R Z6774 u44 44),(R Z2882 u40 40),(R Z2882 u40 40)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4300 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1222 96),Z5065,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z5859 u120 120),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u95 Z3255 95),Z7058,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R Z464 u42 42),Z4686,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1415 u32 32),Z5216,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6210 u40 40),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3534,(R Z7244 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R (R u16 Z779 16) u32 32),(R Z4797 u78 78),(R (R u16 Z779 16) u32 32),(R (R u16 Z779 16) u32 32)⟩,⟨(R u65 Z1692 65),(R Z5404 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2743 117),Z6602,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3778,(R Z7540 u40 40),Z3778,Z3778⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4919 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1969,(R Z5582 u120 120),Z1969,Z1969⟩,⟨(R u121 Z2939 121),(R Z6835 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4044 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4056 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1059 117),(R Z4928 u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1974,Z5657,Z1974,Z1974⟩,⟨(R (R u121 Z2945 121) u122 122),Z6846,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u65 Z212 65),Z4314,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1248 57),Z5073,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,(R Z5865 u120 120),Z2219,Z2219⟩,⟨(R u64 Z3266 64),(R Z7064 u46 46),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z493,Z4698,Z493,Z493⟩,⟨(R u96 Z1425 96),(R Z5231 u120 120),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6226,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3543,(R Z7254 u47 47),Z3543,Z3543⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4809 u78 78) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u42 42),Z5410,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2749 117),Z6622,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3787,Z7576,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4112 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z4963 u79 79),Z1108,Z1108⟩,⟨Z2022,(R Z5694 u120 120),Z2022,Z2022⟩,⟨(R u57 Z3015 57),(R Z6913 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z279 u78 78),Z4376,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1310,Z5104,Z1310,Z1310⟩,⟨Z2240,Z5989,Z2240,Z2240⟩,⟨Z3352,Z7126,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4734 u78 78) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u95 Z1476 95),Z5290,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2639,Z6358,Z2639,Z2639⟩,⟨Z3581,(R Z7317 u47 47),Z3581,Z3581⟩⟩,⟨⟨Z913,(R Z4848 u78 78),Z913,Z913⟩,⟨Z1816,Z5448,Z1816,Z1816⟩,⟨(R u117 Z2785 117),Z6720,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3835,(R (R Z7675 u40 40) u47 47),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4174 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1128,(R (R Z5025 u79 79) u120 120),Z1128,Z1128⟩,⟨Z2083,Z5750,Z2083,Z2083⟩,⟨Z3098,(R Z6965 u40 40),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z346 4),Z4420,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1339 u122 122),Z5159,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2322,Z6062,Z2322,Z2322⟩,⟨Z3418,Z7174,Z3418,Z3418⟩⟩,⟨⟨Z621,(R Z4753 u78 78),Z621,Z621⟩,⟨(R u96 Z1527 96),Z5328,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2694,Z6454,Z2694,Z2694⟩,⟨Z3641,Z7360,Z3641,Z3641⟩⟩,⟨⟨Z968,(R Z4889 u78 78),Z968,Z968⟩,⟨(R u53 Z1874 53),Z5500,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),Z6757,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3883,(R Z7821 u40 40),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4242,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1178,(R (R Z5051 u79 79) u120 120),Z1178,Z1178⟩,⟨(R u106 Z2173 106),Z5830,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u64 Z3173 64),(R Z7034 u47 47),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4632,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1378 95),Z5192,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2438,Z6138,Z2438,Z2438⟩,⟨Z3495,Z7216,Z3495,Z3495⟩⟩,⟨⟨(R u16 Z666 16),(R Z4782 u78 78),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R u95 Z1590 95),Z5364,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u53 Z2729 53),Z6541,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3722,(R Z7507 u44 44),Z3722,Z3722⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4905 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5560,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 Z2920 57),Z6798,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4014 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4066 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,(R Z4934 u79 79),Z1070,Z1070⟩,⟨(R (R Z1998 u40 40) u47 47),Z5674,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u57 Z2951 57),(R Z6879 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4338,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),Z5080,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,(R Z5869 u120 120),Z2223,Z2223⟩,⟨(R u64 (R u48 Z3272 48) 64),Z7087,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩,⟨⟨Z518,Z4706,Z518,Z518⟩,⟨(R u96 Z1431 96),Z5247,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2581,Z6250,Z2581,Z2581⟩,⟨Z3548,(R Z7272 u40 40),Z3548,Z3548⟩⟩,⟨⟨Z859,(R Z4815 u78 78),Z859,Z859⟩,⟨(R u106 Z1755 106),(R Z5414 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2753,(R (R Z6654 u40 40) u44 44),Z2753,Z2753⟩,⟨Z3799,Z7595,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4120 u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1115,(R Z4974 u79 79),Z1115,Z1115⟩,⟨Z2026,Z5699,Z2026,Z2026⟩,⟨(R u121 Z3029 121),Z6921,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z302,Z4390,Z302,Z302⟩,⟨Z1316,(R Z5111 u120 120),Z1316,Z1316⟩,⟨(R u106 Z2272 106),(R Z6010 u44 44),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3359,Z7135,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4739 u78 78) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1498,Z5306,Z1498,Z1498⟩,⟨Z2661,(R Z6386 u46 46),Z2661,Z2661⟩,⟨Z3586,Z7333,Z3586,Z3586⟩⟩,⟨⟨Z917,(R Z4856 u78 78),Z917,Z917⟩,⟨(R u4 Z1828 4),Z5453,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2789 117),Z6736,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3861,Z7695,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4186,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1139,(R Z5033 u79 79),Z1139,Z1139⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5807 u120 120),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3102 u122 122),(R Z6986 u40 40),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4498 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1363 u31 31),(R Z5168 u120 120),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2334,(R Z6082 u44 44),Z2334,Z2334⟩,⟨Z3425,Z7180,Z3425,Z3425⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4763 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1535,Z5334,Z1535,Z1535⟩,⟨Z2707,(R Z6480 u46 46),Z2707,Z2707⟩,⟨Z3671,(R (R Z7384 u40 40) u46 46),Z3671,Z3671⟩⟩,⟨⟨(R u4 Z976 4),(R Z4893 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1900 117),Z5507,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2846 117),Z6765,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨(R (R Z3974 u78 78) u79 79),(R (R (R Z7837 u40 40) u46 46) u47 47),(R (R Z3974 u78 78) u79 79),(R (R Z3974 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4250,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1203 u32 32),(R Z5055 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z5834 u120 120),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7043,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4646,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1385 95),Z5200,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R Z2448 u112 112),Z6162,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3503,Z7225,Z3503,Z3503⟩⟩,⟨⟨(R u16 Z710 16),(R Z4787 u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5370,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u53 Z2736 53),(R Z6549 u44 44),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3738,Z7512,Z3738,Z3738⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4910 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1961,Z5565,Z1961,Z1961⟩,⟨(R u57 Z2927 57),(R Z6812 u40 40),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4030 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4092 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1090,(R Z4940 u79 79),Z1090,Z1090⟩,⟨Z2005,Z5678,Z2005,Z2005⟩,⟨(R u57 Z3001 57),(R Z6895 u40 40),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z250,(R Z4354 u120 120),Z250,Z250⟩,⟨(R u121 Z1279 121),Z5087,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,Z5914,Z2228,Z2228⟩,⟨(R u64 (R u48 Z3281 48) 64),(R Z7101 u40 40),(R u64 (R u48 Z3281 48) 64),(R u64 (R u48 Z3281 48) 64)⟩⟩,⟨⟨Z543,(R Z4718 u120 120),Z543,Z543⟩,⟨Z1444,(R Z5254 u120 120),Z1444,Z1444⟩,⟨(R Z2607 u122 122),(R Z6270 u40 40),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3568,(R (R Z7280 u40 40) u47 47),Z3568,Z3568⟩⟩,⟨⟨Z885,(R Z4821 u78 78),Z885,Z885⟩,⟨Z1789,Z5419,Z1789,Z1789⟩,⟨(R u53 Z2757 53),(R (R Z6674 u44 44) u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3808,(R (R Z7620 u40 40) u47 47),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4130,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1120,(R Z4978 u79 79),Z1120,Z1120⟩,⟨Z2057,Z5705,Z2057,Z2057⟩,⟨(R u121 Z3039 121),(R Z6928 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z330,(R Z4406 u120 120),Z330,Z330⟩,⟨Z1322,(R Z5134 u120 120),Z1322,Z1322⟩,⟨(R u106 Z2284 106),Z6030,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3378,Z7156,Z3378,Z3378⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4745 u78 78) u79 79),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1507,Z5310,Z1507,Z1507⟩,⟨Z2668,Z6410,Z2668,Z2668⟩,⟨Z3594,Z7341,Z3594,Z3594⟩⟩,⟨⟨Z938,(R Z4873 u78 78),Z938,Z938⟩,⟨(R u68 Z1853 68),Z5482,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),Z6741,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3875,(R (R Z7727 u46 46) u47 47),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4198,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1155 u31 31),(R (R Z5043 u79 79) u120 120),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u121 Z2126 121),(R Z5813 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6997 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z384 u80 80),Z4536,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u95 Z1368 95),Z5178,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2345,Z6102,Z2345,Z2345⟩,⟨Z3462,(R Z7185 u47 47),Z3462,Z3462⟩⟩,⟨⟨(R Z651 u79 79),(R Z4767 u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1544,Z5339,Z1544,Z1544⟩,⟨Z2716,Z6494,Z2716,Z2716⟩,⟨Z3680,(R (R Z7392 u46 46) u47 47),Z3680,Z3680⟩⟩,⟨⟨(R u4 Z984 4),(R Z4897 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),Z5524,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u64 Z2868 64),Z6771,(R u64 Z2868 64),(R u64 Z2868 64)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨Z175,Z4282,Z175,Z175⟩,⟨(R u96 Z1213 96),Z5059,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R u106 Z2188 106) u122 122),Z5855,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3211,Z7051,Z3211,Z3211⟩⟩,⟨⟨Z440,(R Z4680 u120 120),Z440,Z440⟩,⟨Z1394,Z5207,Z1394,Z1394⟩,⟨(R (R Z2452 u79 79) u112 112),Z6194,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3530,(R Z7235 u47 47),Z3530,Z3530⟩⟩,⟨⟨(R u48 (R u16 Z762 16) 48),(R Z4794 u78 78),(R u48 (R u16 Z762 16) 48),(R u48 (R u16 Z762 16) 48)⟩,⟨(R u1 Z1663 1),Z5394,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2740 117),(R Z6557 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3763,(R Z7525 u40 40),Z3763,Z3763⟩⟩,⟨⟨Z1023,(R Z4916 u79 79),Z1023,Z1023⟩,⟨Z1965,Z5576,Z1965,Z1965⟩,⟨(R u121 Z2936 121),(R Z6826 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4038 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4105 u79 79) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R Z4950 u79 79),Z1101,Z1101⟩,⟨Z2012,(R Z5683 u120 120),Z2012,Z2012⟩,⟨(R u57 Z3011 57),Z6907,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z270,Z4362,Z270,Z270⟩,⟨Z1299,Z5096,Z1299,Z1299⟩,⟨Z2236,Z5966,Z2236,Z2236⟩,⟨Z3337,Z7118,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z548 4),Z4726,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1471 u31 31),(R Z5281 u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2613,(R Z6282 u47 47),Z2613,Z2613⟩,⟨Z3575,(R (R Z7287 u46 46) u47 47),Z3575,Z3575⟩⟩,⟨⟨Z895,(R Z4825 u78 78),Z895,Z895⟩,⟨Z1808,Z5430,Z1808,Z1808⟩,⟨(R u53 Z2761 53),(R Z6694 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3829,(R Z7649 u47 47),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4158,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1124,(R Z4999 u79 79),Z1124,Z1124⟩,⟨(R Z2079 u120 120),(R Z5743 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u64 Z3070 64),(R Z6953 u40 40),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4414,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1331,Z5140,Z1331,Z1331⟩,⟨(R (R Z2318 u46 46) u47 47),Z6050,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3388,(R Z7161 u40 40),Z3388,Z3388⟩⟩,⟨⟨Z602,(R (R Z4749 u78 78) u79 79),Z602,Z602⟩,⟨Z1517,Z5319,Z1517,Z1517⟩,⟨Z2677,(R Z6430 u44 44),Z2677,Z2677⟩,⟨Z3620,(R Z7356 u40 40),Z3620,Z3620⟩⟩,⟨⟨Z961,(R (R Z4879 u78 78) u120 120),Z961,Z961⟩,⟨(R u68 Z1860 68),Z5494,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2818 53),(R Z6745 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3879,(R (R Z7759 u44 44) u46 46),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4224,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u95 Z1163 95),(R (R Z5047 u79 79) u120 120),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R u106 Z2166 106),(R Z5824 u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7023 u40 40) u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4606 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1374 95),Z5186,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R u106 Z2380 106),Z6122,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3471,Z7205,Z3471,Z3471⟩⟩,⟨⟨Z657,(R Z4773 u78 78),Z657,Z657⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5358,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u53 Z2722 53),(R Z6518 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3686,(R Z7495 u40 40),Z3686,Z3686⟩⟩,⟨⟨(R u4 Z990 4),(R Z4901 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1917 117),(R Z5538 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2914 57),(R Z6775 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z3992 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4302,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1231 u120 120),Z5067,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5860,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u95 Z3256 95),Z7060,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R Z466 u42 42),Z4690,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1419 u32 32),Z5220,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6218 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3538,(R Z7245 u47 47),Z3538,Z3538⟩⟩,⟨⟨Z811,(R Z4798 u78 78),Z811,Z811⟩,⟨(R u65 Z1698 65),Z5405,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2744 117),(R Z6606 u40 40),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3780,(R (R Z7554 u40 40) u47 47),Z3780,Z3780⟩⟩,⟨⟨Z1044,(R Z4920 u79 79),Z1044,Z1044⟩,⟨Z1970,(R Z5583 u120 120),Z1970,Z1970⟩,⟨(R u121 Z2941 121),(R Z6836 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4046 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4058 u79 79),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1065 117),(R Z4929 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1975,Z5658,Z1975,Z1975⟩,⟨(R u57 Z2947 57),(R (R Z6870 u40 40) u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4316,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1265 121),Z5074,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2220,Z5866,Z2220,Z2220⟩,⟨(R u64 (R u48 Z3267 48) 64),(R Z7065 u47 47),(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩,⟨⟨Z512,Z4700,Z512,Z512⟩,⟨(R u96 Z1427 96),Z5232,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6238,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3545,Z7255,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z849 65),(R Z4810 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,Z5411,Z1735,Z1735⟩,⟨(R u117 Z2750 117),(R Z6630 u40 40),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3789,Z7578,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4114 u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,(R Z4964 u79 79),Z1110,Z1110⟩,⟨Z2023,Z5696,Z2023,Z2023⟩,⟨(R u121 Z3026 121),(R Z6914 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z280 u78 78),Z4380,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1311,Z5106,Z1311,Z1311⟩,⟨Z2241,Z5990,Z2241,Z2241⟩,⟨Z3353,(R Z7131 u40 40),Z3353,Z3353⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4735 u78 78) u79 79),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1479,Z5291,Z1479,Z1479⟩,⟨Z2649,Z6361,Z2649,Z2649⟩,⟨Z3582,Z7321,Z3582,Z3582⟩⟩,⟨⟨Z914,(R Z4851 u78 78),Z914,Z914⟩,⟨Z1817,Z5449,Z1817,Z1817⟩,⟨(R u117 Z2786 117),(R Z6725 u40 40),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3837,(R Z7676 u40 40),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4178,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,(R Z5026 u79 79),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z5792 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3099 u122 122) u128 128),(R Z6976 u40 40),(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4482,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R Z1340 u122 122),(R Z5161 u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2323,Z6070,Z2323,Z2323⟩,⟨Z3420,Z7176,Z3420,Z3420⟩⟩,⟨⟨Z644,(R Z4754 u78 78),Z644,Z644⟩,⟨(R u96 Z1528 96),Z5329,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2700,Z6462,Z2700,Z2700⟩,⟨Z3642,(R Z7371 u40 40),Z3642,Z3642⟩⟩,⟨⟨Z969,(R (R Z4890 u78 78) u120 120),Z969,Z969⟩,⟨(R u53 Z1879 53),(R Z5504 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2843 117),(R Z6758 u40 40),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3884,(R (R (R Z7833 u40 40) u44 44) u46 46),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4244,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,(R (R Z5052 u79 79) u120 120),Z1182,Z1182⟩,⟨(R u106 Z2175 106),Z5831,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3183 u46 46),Z7037,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4634 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1379 95),Z5193,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2439,(R Z6146 u40 40),Z2439,Z2439⟩,⟨Z3498,(R Z7221 u40 40),Z3498,Z3498⟩⟩,⟨⟨Z669,(R Z4783 u78 78),Z669,Z669⟩,⟨(R u95 Z1594 95),Z5365,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R u53 Z2731 53),Z6542,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3733,(R Z7508 u46 46),Z3733,Z3733⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4906 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1952,(R Z5562 u120 120),Z1952,Z1952⟩,⟨(R u57 Z2921 57),(R Z6801 u44 44),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4018 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4068 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R Z4935 u79 79),Z1076,Z1076⟩,⟨(R (R Z2001 u40 40) u47 47),Z5675,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u57 Z2953 57),Z6884,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z225,Z4346,Z225,Z225⟩,⟨(R u121 Z1274 121),Z5083,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,(R Z5870 u120 120),Z2224,Z2224⟩,⟨(R u64 Z3275 64),(R Z7089 u40 40),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z535,Z4708,Z535,Z535⟩,⟨(R u96 Z1433 96),Z5249,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2582,Z6253,Z2582,Z2582⟩,⟨Z3550,(R Z7275 u47 47),Z3550,Z3550⟩⟩,⟨⟨Z864,(R Z4817 u78 78),Z864,Z864⟩,⟨Z1761,Z5415,Z1761,Z1761⟩,⟨(R u53 Z2754 53),(R (R Z6658 u40 40) u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3801,(R Z7606 u40 40),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4122,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1116,(R (R Z4975 u79 79) u120 120),Z1116,Z1116⟩,⟨Z2027,Z5701,Z2027,Z2027⟩,⟨(R u121 Z3036 121),Z6922,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z303,Z4392,Z303,Z303⟩,⟨Z1317,Z5113,Z1317,Z1317⟩,⟨Z2276,(R Z6014 u46 46),Z2276,Z2276⟩,⟨Z3373,(R Z7146 u40 40),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4740 u78 78) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1500,(R Z5307 u120 120),Z1500,Z1500⟩,⟨Z2665,Z6394,Z2665,Z2665⟩,⟨Z3589,(R Z7337 u40 40),Z3589,Z3589⟩⟩,⟨⟨Z922,(R Z4857 u78 78),Z922,Z922⟩,⟨(R u4 Z1834 4),(R Z5460 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2805 u120 120),Z6737,(R Z2805 u120 120),(R Z2805 u120 120)⟩,⟨Z3866,(R (R Z7719 u40 40) u46 46),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4188,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1151 u31 31),(R Z5034 u79 79),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5809,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3104 u122 122) u128 128),(R Z6989 u47 47),(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z372 68),Z4502,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1364 u31 31),Z5169,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2336,(R Z6086 u46 46),Z2336,Z2336⟩,⟨Z3427,Z7181,Z3427,Z3427⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4764 u78 78) u120 120),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1537 96),(R Z5336 u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2713 u120 120),(R Z6482 u47 47),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3675,(R (R Z7385 u40 40) u47 47),Z3675,Z3675⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4894 u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),Z5508,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),Z6767,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨(R (R Z3976 u78 78) u79 79),(R (R Z7838 u40 40) u46 46),(R (R Z3976 u78 78) u79 79),(R (R Z3976 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4252,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1207 u32 32),(R Z5056 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R u106 Z2185 106) u122 122),Z5835,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z7047 u40 40),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4674,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1386 95),Z5203,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6170,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3505,Z7227,Z3505,Z3505⟩⟩,⟨⟨Z716,(R Z4788 u78 78),Z716,Z716⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5386 u120 120),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u117 Z2737 117),(R Z6550 u44 44),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3739,(R Z7516 u40 40),Z3739,Z3739⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4912 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1962,(R Z5573 u120 120),Z1962,Z1962⟩,⟨(R u57 Z2928 57),Z6819,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4098 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1093,(R Z4947 u79 79),Z1093,Z1093⟩,⟨Z2008,Z5679,Z2008,Z2008⟩,⟨(R u57 Z3002 57),(R Z6898 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z254,(R Z4356 u120 120),Z254,Z254⟩,⟨(R u121 Z1280 121),Z5088,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,Z5954,Z2232,Z2232⟩,⟨Z3317,(R Z7112 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R Z544 u79 79),(R Z4720 u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1447,Z5255,Z1447,Z1447⟩,⟨(R Z2608 u122 122),(R Z6272 u40 40),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3569,(R Z7281 u40 40),Z3569,Z3569⟩⟩,⟨⟨Z887,(R (R Z4822 u78 78) u120 120),Z887,Z887⟩,⟨Z1797,(R Z5427 u120 120),Z1797,Z1797⟩,⟨(R u53 Z2758 53),(R (R Z6678 u44 44) u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3809,(R Z7637 u40 40),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4134,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1121,(R Z4996 u79 79),Z1121,Z1121⟩,⟨Z2060,Z5706,Z2060,Z2060⟩,⟨(R u121 Z3040 121),(R Z6929 u47 47),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4408 u120 120),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1325,Z5135,Z1325,Z1325⟩,⟨(R Z2293 u112 112),Z6034,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3382,(R (R Z7158 u40 40) u44 44),Z3382,Z3382⟩⟩,⟨⟨Z599,(R (R Z4746 u78 78) u79 79),Z599,Z599⟩,⟨Z1508,Z5311,Z1508,Z1508⟩,⟨Z2669,Z6418,Z2669,Z2669⟩,⟨Z3595,Z7343,Z3595,Z3595⟩⟩,⟨⟨Z940,(R Z4874 u78 78),Z940,Z940⟩,⟨(R u68 Z1854 68),(R Z5484 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2809 53),(R Z6742 u40 40),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3876,(R (R Z7754 u40 40) u44 44),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4200,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u95 Z1157 95),(R Z5044 u79 79),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨(R u121 Z2128 121),Z5814,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6998 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z387,(R Z4538 u120 120),Z387,Z387⟩,⟨Z1370,(R Z5179 u120 120),Z1370,Z1370⟩,⟨Z2346,Z6106,Z2346,Z2346⟩,⟨Z3465,Z7186,Z3465,Z3465⟩⟩,⟨⟨(R u16 Z653 16),(R Z4768 u78 78),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1551 u78 78),Z5354,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2717 u120 120),Z6502,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3682,(R Z7393 u46 46),Z3682,Z3682⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4898 u78 78) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1911 117),Z5526,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u64 Z2874 64),Z6772,(R u64 Z2874 64),(R u64 Z2874 64)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4290,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1216 96),Z5061,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2189,Z5856,Z2189,Z2189⟩,⟨(R u64 Z3216 64),Z7056,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z461,Z4682,Z461,Z461⟩,⟨Z1396,Z5208,Z1396,Z1396⟩,⟨Z2507,Z6202,Z2507,Z2507⟩,⟨Z3531,Z7238,Z3531,Z3531⟩⟩,⟨⟨(R u48 (R u16 Z767 16) 48),(R (R Z4795 u78 78) u120 120),(R u48 (R u16 Z767 16) 48),(R u48 (R u16 Z767 16) 48)⟩,⟨(R u1 Z1668 1),Z5396,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2741 117),Z6561,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3775,(R Z7528 u47 47),Z3775,Z3775⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z4917 u79 79) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1966,(R Z5577 u120 120),Z1966,Z1966⟩,⟨(R u121 Z2937 121),Z6827,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4040 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4106 u79 79) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,(R Z4951 u79 79),Z1103,Z1103⟩,⟨Z2014,Z5684,Z2014,Z2014⟩,⟨(R u57 Z3012 57),Z6909,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4364,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1300,(R Z5098 u120 120),Z1300,Z1300⟩,⟨Z2237,Z5974,Z2237,Z2237⟩,⟨Z3339,(R Z7122 u40 40),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z4730,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1472,Z5283,Z1472,Z1472⟩,⟨Z2623,Z6286,Z2623,Z2623⟩,⟨Z3577,(R Z7290 u47 47),Z3577,Z3577⟩⟩,⟨⟨Z901,(R (R Z4845 u78 78) u120 120),Z901,Z901⟩,⟨Z1813,Z5443,Z1813,Z1813⟩,⟨(R u53 Z2762 53),(R Z6702 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3830,Z7650,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4166,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1125,(R Z5001 u79 79),Z1125,Z1125⟩,⟨(R (R Z2080 u112 112) u120 120),Z5745,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3086,(R Z6954 u44 44),Z3086,Z3086⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4416,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R Z1336 u122 122),Z5142,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6054,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3413,(R (R Z7164 u44 44) u47 47),Z3413,Z3413⟩⟩,⟨⟨Z603,(R (R Z4750 u78 78) u79 79),Z603,Z603⟩,⟨Z1518,(R Z5323 u120 120),Z1518,Z1518⟩,⟨Z2680,(R Z6434 u46 46),Z2680,Z2680⟩,⟨Z3632,(R Z7357 u44 44),Z3632,Z3632⟩⟩,⟨⟨Z964,(R Z4880 u78 78),Z964,Z964⟩,⟨(R u68 Z1862 68),(R Z5495 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2819 53),Z6746,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3880,(R Z7764 u46 46),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4236,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u95 Z1164 95),(R Z5048 u79 79),(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨(R u106 Z2167 106),Z5825,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7024 u40 40) u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4614,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1375,(R Z5188 u120 120),Z1375,Z1375⟩,⟨Z2382,Z6126,Z2382,Z2382⟩,⟨Z3472,(R Z7209 u40 40),Z3472,Z3472⟩⟩,⟨⟨Z658,(R Z4779 u78 78),Z658,Z658⟩,⟨(R u96 (R u95 Z1584 95) 96),(R Z5359 u120 120),(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨(R u53 Z2724 53),Z6526,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3718,(R Z7496 u44 44),Z3718,Z3718⟩⟩,⟨⟨(R u68 Z999 68),(R Z4902 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1919,Z5540,Z1919,Z1919⟩,⟨(R u57 Z2916 57),(R Z6776 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4304,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,(R Z5069 u120 120),Z1235,Z1235⟩,⟨(R (R Z2214 u44 44) u47 47),Z5861,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u95 Z3257 95),Z7061,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u106 Z476 106),Z4692,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1420 u32 32),Z5221,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6220 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3539,Z7250,Z3539,Z3539⟩⟩,⟨⟨(R u1 Z814 1),(R Z4799 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z5407,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2745 117),(R Z6610 u44 44),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3782,(R (R Z7558 u44 44) u47 47),Z3782,Z3782⟩⟩,⟨⟨(R u117 Z1053 117),(R Z4923 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1971,Z5584,Z1971,Z1971⟩,⟨(R u121 Z2942 121),(R Z6843 u44 44),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4048 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29064 ok29064)
