import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37836 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 8560145022098342395936) (lf 90117)) (node (lf 855771900802154638) (lf 16912449541) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 103916399583387) (lf 7896044228741662457902) (lf 103916399583387) (lf 103916399583387)) (node (lf 1663131) (lf 6493920523659648335884) (lf 1663131) (lf 1663131))) (node (node (lf 1646737) (lf 3539277) (lf 107764488110136) (lf 1646737)) (node (lf 7046897705) (lf 963857187447488540) (lf 7046897705) (lf 7046897705)) (node (lf 1026930679425286276) (lf 9298194940028278063156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803303) (lf 1146892) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5436219409) (lf 3375485) (lf 5436219409) (lf 5436219409)) (node (lf 34637904994319) (lf 1008923970718318620) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432139) (lf 123159664394326) (lf 14027432139) (lf 14027432139)) (node (lf 7449731119) (lf 7674539170375017906196) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268893333) (lf 1135001673158066220) (lf 10268893333) (lf 10268893333)) (node (lf 33538930286629) (lf 963857187447930910) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704933443) (lf 9298185947122674466894) (lf 5704933443) (lf 5704933443)) (node (lf 7986798679) (lf 103364159832086) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1138823) (lf 3178789) (lf 7231916400593078714404) (lf 1138823)) (node (lf 1008894837821472912) (lf 1144026464598868044) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 68723570810925) (lf 8412634127599762243630) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101206689) (lf 6936669403027247153164) (lf 15101206689) (lf 15101206689))) (node (node (lf 13624369291) (lf 3359063) (lf 114361826410556) (lf 13624369291)) (node (lf 11745468587) (lf 11677319196) (lf 11745468587) (lf 11745468587)) (node (lf 7896134315035445444742) (lf 8265060181606887161914) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579047833768) (lf 84671925010446) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10134659219) (lf 1089543) (lf 10134659219) (lf 10134659219)) (node (lf 105015105872015) (lf 1135039055815114780) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 138553766936676) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510795824) (lf 7231862348601457147924) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671579283) (lf 12080021511) (lf 10671579283) (lf 10671579283)) (node (lf 6936804533563976614036) (lf 9150620975343705309214) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106587207) (lf 1135032458745249876) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 7231844337501482516506) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1155205) (lf 3195187) (lf 8560081975002093977638) (lf 1155205)) (node (lf 125905692565667) (lf 138547525812308) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216705583) (lf 8855464071760653877294) (lf 69823216705583) (lf 69823216705583)) (node (lf 1062977070777794724) (lf 7010501415318493364236) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 7527046280383705464964) (lf 3424613) (lf 108864805060676) (lf 7527046280383705464964)) (node (lf 33538393350157) (lf 13825064988) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512069) (lf 9150666026733141884986) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 91268994875406) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 125353251864604) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524526761) (lf 8855247890182446678046) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843434569) (lf 9298086866831360507980) (lf 62127843434569) (lf 62127843434569)) (node (lf 958515) (lf 103364025614356) (lf 958515) (lf 958515))) (node (node (lf 33537050976269) (lf 102263641767994) (lf 33537050976269) (lf 33537050976269)) (node (lf 104465954128038) (lf 9297996777246626889772) (lf 104465954128038) (lf 104465954128038)) (node (lf 1777753) (lf 9298239994716249522262) (lf 1777753) (lf 1777753)) (node (lf 2089198) (lf 114359544709146) (lf 2089198) (lf 2089198)))) (node (node (node (lf 204805) (lf 3522875) (lf 7010609521500759752752) (lf 204805)) (node (lf 15503532199) (lf 1135032459349426276) (lf 15503532199) (lf 15503532199)) (node (lf 13356277955) (lf 131953475846196) (lf 13356277955) (lf 13356277955)) (node (lf 130857387475110) (lf 7674692288364302270476) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 113811198828687) (lf 3482023) (lf 118760544075846) (lf 113811198828687)) (node (lf 130304812916909) (lf 1135019264605519900) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679563) (lf 117661569302606) (lf 1679563) (lf 1679563)) (node (lf 15906676941) (lf 118756785979406) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429659287) (lf 963857187447488519) (lf 14429659287) (lf 14429659287)) (node (lf 3959840803) (lf 139648580960286) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353743) (lf 9371981929517390020684) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389566517) (lf 5903651740395191353366) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551681742394114621454) (lf 688133) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 136901614280857) (lf 1135001672419541036) (lf 136901614280857) (lf 136901614280857)) (node (lf 103972048137830297449857048) (lf 9298276032309361573990) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3326217) (lf 7674638256163890004000) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548871) (lf 3293463) (lf 108862389141536) (lf 548871)) (node (lf 53328528777241) (lf 17046683653) (lf 53328528777241) (lf 53328528777241)) (node (lf 855787295844221082) (lf 9297996778346138517550) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 2072801) (lf 7231790286609372577804) (lf 2072801) (lf 2072801))) (node (node (lf 7379454317793767374980) (lf 3457359) (lf 118759604551736) (lf 7379454317793767374980)) (node (lf 15637749927) (lf 1080950779503951900) (lf 15637749927) (lf 15637749927)) (node (lf 47834058006599) (lf 9372062981116543303732) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915945) (lf 81373390077966) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14026940559) (lf 3473789) (lf 14026940559) (lf 14026940559)) (node (lf 91277957943850287122169870) (lf 1117010363385823260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906513101) (lf 136353804124246) (lf 15906513101) (lf 15906513101)) (node (lf 16175194287) (lf 6493974571253223391252) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805780629) (lf 927837189810274350) (lf 10805780629) (lf 10805780629)) (node (lf 93091568025198314593337380) (lf 1144001175227105310) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 9371981930616901648462) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164280) (lf 107762206408726) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1204363) (lf 3260711) (lf 101166076067876) (lf 1204363)) (node (lf 11208532131) (lf 1144027563506122757) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665325) (lf 8265069182209072152622) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731139018789) (lf 84671790792716) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 42333143965709) (lf 3178841) (lf 1540156) (lf 42333143965709)) (node (lf 11745452195) (lf 837768490630152220) (lf 11745452195) (lf 11745452195)) (node (lf 8486466157489704943750) (lf 8855364999165921312826) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 7010483402019495477262) (lf 892971) (lf 892971))) (node (node (lf 10403111059) (lf 95666437472284) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 1144052852273938460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967695) (lf 138553901154406) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057856721) (lf 91269397528596) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550627475) (lf 1008905281503756340) (lf 12550627475) (lf 12550627475)) (node (lf 9002857884217955877012) (lf 9372026940224896368670) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511405016791359471638) (lf 1144040757645852756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 208915598770236) (lf 90170288537626) (lf 208915598770236) (lf 208915598770236)))) (node (node (node (lf 122887) (lf 3522869) (lf 103365233573926) (lf 122887)) (node (lf 125906229469349) (lf 1035945570965700694) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325103) (lf 9372026949020989390894) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 91268860657676) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 43433863667727) (lf 3424615) (lf 114362363281476) (lf 43433863667727)) (node (lf 90673421238059478307651596) (lf 15301640220) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399365) (lf 9372080998813587701818) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 101164599672846) (lf 7584194605) (lf 7584194605))) (node (node (lf 98966046916740) (lf 139646432673799) (lf 98966046916740) (lf 98966046916740)) (node (lf 132503030849681) (lf 7600896314765679738910) (lf 132503030849681) (lf 132503030849681)) (node (lf 62128917192781) (lf 1080976068271833164) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396741098422322) (lf 8560145015501272629268) (lf 1666396741098422322) (lf 1666396741098422322))) (node (node (lf 10478020867438799912972) (lf 1026922978548154426) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 104465551376534) (lf 117659287601196) (lf 104465551376534) (lf 104465551376534)) (node (lf 53332287348809) (lf 9150666047623862812768) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114710206) (lf 127553684439066) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 79791760605869320014184452) (lf 3350935) (lf 104465416306736) (lf 79791760605869320014184452)) (node (lf 15503581351) (lf 1135039056419192944) (lf 15503581351) (lf 15503581351)) (node (lf 14161600707) (lf 918833285667848244) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 7231979437793722482700) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842271574581174406) (lf 3424627) (lf 118761215164496) (lf 7600842271574581174406)) (node (lf 130304812884109) (lf 1026933971449659420) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893197963) (lf 131955220676686) (lf 13893197963) (lf 13893197963)) (node (lf 15906480301) (lf 5903633724897170210836) (lf 15906480301) (lf 15906480301))) (node (node (lf 7895918115861830975622) (lf 1080950781048127518) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550840499) (lf 8486421095098641645598) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353741) (lf 9372081008709192351820) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980582645) (lf 6789122477532624715798) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357615247) (lf 14362386518) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638710399003) (lf 8855464070661142249516) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043081) (lf 9372081032898448162936) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260685) (lf 7969822190140798730272) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286739) (lf 3359007) (lf 118757993938976) (lf 286739)) (node (lf 10625756950164884619280) (lf 112159112200268) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1548349) (lf 117659421818926) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 81373255860236) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3260753) (lf 104466221613116) (lf 9597722763)) (node (lf 12416589993) (lf 810742494416699420) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821732469624815622) (lf 117660227125306) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 7010438366023221690382) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (node (lf 105015240155303) (lf 1080987063388209180) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 126458870415456) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718415) (lf 7231844334202947633172) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563942553) (lf 1008901980485435399) (lf 14563942553) (lf 14563942553)) (node (lf 103915996995749) (lf 9298122870339612098590) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972254741) (lf 9372081009808703979598) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641238713) (lf 114359276273686) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597587) (lf 3457325) (lf 104464611000356) (lf 1597587)) (node (lf 12013887651) (lf 123154228576340) (lf 12013887651) (lf 12013887651)) (node (lf 103916332548268) (lf 9371873826633658515502) (lf 103916332548268) (lf 103916332548268)) (node (lf 130307766132901) (lf 6936696424625011425292) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 108864402407486) (lf 81000834017446539126980612)) (node (lf 12550758539) (lf 1026919677798285340) (lf 12550758539) (lf 12550758539)) (node (lf 5973286983) (lf 1116994970223018042) (lf 5973286983) (lf 5973286983)) (node (lf 1630363545496010794) (lf 6125057700878335901710) (lf 1630363545496010794) (lf 1630363545496010794))) (node (node (lf 14161240211) (lf 1089564) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959233624260750) (lf 7600842271570151194654) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 936862535504150670) (lf 139654083887216) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1085498367919587536) (lf 96766955749396) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 18143888236557) (lf 1144013269854748679) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416606359) (lf 95669054717996) (lf 12416606359) (lf 12416606359)) (node (lf 119311441748119) (lf 1144050653250650196) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980484285) (lf 96767358402586) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1171591) (lf 3277113) (lf 108862791794726) (lf 1171591)) (node (lf 8412526037914533249156) (lf 1026943869403299936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200551866543) (lf 9297996781644673400884) (lf 140200551866543) (lf 140200551866543)) (node (lf 13208400242012120989734) (lf 7305703363693911605260) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 96216999387275) (lf 3391851) (lf 8560262135479863541828) (lf 96216999387275)) (node (lf 103915728511147) (lf 16912449564) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638077641) (lf 123158993305676) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 104463134605326) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256524826167014998022) (lf 837756401169678366) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1080961229026328744) (lf 10603888670) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 101553310987325458780586000) (lf 9150548943038434689100) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16376283314) (lf 108861583835156) (lf 16376283314) (lf 16376283314))) (node (node (lf 34636831121435) (lf 1144016568994218042) (lf 34636831121435) (lf 34636831121435)) (node (lf 1405189058262794264) (lf 131952938975276) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526963769429) (lf 9298194966416557129828) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 90170691190816) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1384583) (lf 3162439) (lf 114361021104176) (lf 1384583)) (node (lf 3288670247) (lf 1135043454465704056) (lf 3288670247) (lf 3288670247)) (node (lf 55531042054213) (lf 9371873829932193398836) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227497) (lf 107761535320076) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731791) (lf 3375481) (lf 127557308317776) (lf 2214731791)) (node (lf 8707709976289488486540) (lf 1135020364117164060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 14362001492) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 82473304375316) (lf 8523751535) (lf 8523751535))) (node (node (lf 3825410071) (lf 11543085061) (lf 3825410071) (lf 3825410071)) (node (lf 1466531) (lf 9371864810638310735902) (lf 1466531) (lf 1466531)) (node (lf 8855446076609906966728) (lf 1117005965339295822) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16980549813) (lf 87970996813846) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282383) (lf 15033475168) (lf 105014166282383) (lf 105014166282383)) (node (lf 11584834534455804051482) (lf 9298239971626505338924) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1117015867454570696) (lf 6493893502061884063756) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3244303) (lf 7231970441589584003104) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3211553) (lf 127554087092256) (lf 1138821)) (node (lf 88521290481808) (lf 1035940073407561804) (lf 88521290481808) (lf 88521290481808)) (node (lf 33539064438813) (lf 131953073193006) (lf 33539064438813) (lf 33539064438813)) (node (lf 193520556703776) (lf 5903651734897633214476) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 10403045515) (lf 3424597) (lf 107764756545596) (lf 10403045515)) (node (lf 3154485291) (lf 94563637493788) (lf 3154485291) (lf 3154485291)) (node (lf 118211393151171) (lf 131953878499386) (lf 118211393151171) (lf 118211393151171)) (node (lf 9150666052579048063176) (lf 82472901722126) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221903) (lf 1117019159478976540) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364581849158054887438) (lf 139653010145376) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1974385) (lf 8560009907512451268628) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 1144009971924451374) (lf 32437673631771) (lf 32437673631771)) (node (lf 101716973625493) (lf 9150611968144450551838) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974708232082422267924) (lf 1135030259721961556) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905574121656) (lf 127553416003606) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 106501) (lf 3211569) (lf 114360215797796) (lf 106501)) (node (lf 55528894275619) (lf 136348368306260) (lf 55528894275619) (lf 55528894275619)) (node (lf 1135011022429913260) (lf 1135002771931168814) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 134706081079461) (lf 87970325725196) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 112711552835723) (lf 3490145) (lf 127556100358206) (lf 112711552835723)) (node (lf 33538124898341) (lf 963872580610506780) (lf 33538124898341) (lf 33538124898341)) (node (lf 7047028805) (lf 9298122885732774887482) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 6936723447322287325198) (lf 1958091) (lf 1958091))) (node (node (lf 46731190542357) (lf 113258623778844) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688721) (lf 98966650126366) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071970524325265550) (lf 927853679062138956) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1085498367650955440) (lf 7010609506107596963860) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 33537051025421) (lf 12483354682) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819259559) (lf 8264952087519248678956) (lf 12819259559) (lf 12819259559)) (node (lf 118761685926038) (lf 9150621006130030886998) (lf 118761685926038) (lf 118761685926038)) (node (lf 1720444884563640382) (lf 103364428267546) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 139271) (lf 3391803) (lf 1359910) (lf 139271)) (node (lf 10846892702916925472774) (lf 1135030260460388448) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 17114325151) (lf 117659824472116) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 6936804511016068513804) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113811198713999) (lf 3375473) (lf 127556503011396) (lf 113811198713999)) (node (lf 103915728511141) (lf 1008918473160097820) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167996995) (lf 136353133035596) (lf 5167996995) (lf 5167996995)) (node (lf 16980517101) (lf 7674737325460087685134) (lf 16980517101) (lf 16980517101))) (node (node (lf 10268893331) (lf 10604306462) (lf 10268893331) (lf 10268893331)) (node (lf 1080961228892078224) (lf 126454441230366) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595533) (lf 9371972922318135263308) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121131093) (lf 118757188632596) (lf 8121131093) (lf 8121131093))) (node (node (lf 17044242358287) (lf 13825064965) (lf 17044242358287) (lf 17044242358287)) (node (lf 16711622837) (lf 8265060173910305767468) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769369) (lf 9372063007504822370404) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211529) (lf 91270202834976) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384581) (lf 3391821) (lf 127555160834096) (lf 1384581)) (node (lf 3825541157) (lf 10603446300) (lf 3825541157) (lf 3825541157)) (node (lf 125907840311491) (lf 8855401024664405458996) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642281) (lf 114358605185036) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473613) (lf 3473785) (lf 3288473613) (lf 3288473613)) (node (lf 26941189349415) (lf 126450682986524) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124497688531386380) (lf 16107044948) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927759) (lf 6789095454835348815892) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972893717) (lf 1008900883457245228) (lf 5972893717) (lf 5972893717)) (node (lf 1482805) (lf 8486430102297896402974) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906933904) (lf 8855401038958056620110) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121147495) (lf 96767089967126) (lf 8121147495) (lf 8121147495))) (node (node (lf 105014031999119) (lf 15301927012) (lf 105014031999119) (lf 105014031999119)) (node (lf 105016045559987) (lf 9297969756748374245422) (lf 105016045559987) (lf 105016045559987)) (node (lf 9150593986187843141784) (lf 5682263784414951669772) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3195157) (lf 103364830920736) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90119) (lf 3211543) (lf 104464342564896) (lf 90119)) (node (lf 855771350710796430) (lf 16912523388) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015911276699) (lf 8412553062806469427246) (lf 105015911276699) (lf 105015911276699)) (node (lf 14161633435) (lf 6789068428839538032652) (lf 14161633435) (lf 14161633435))) (node (node (lf 1384601) (lf 3359055) (lf 108863999754296) (lf 1384601)) (node (lf 11342766245) (lf 1008893184392282140) (lf 11342766245) (lf 11342766245)) (node (lf 1026932878448541828) (lf 9371981916323250487348) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404873) (lf 127552744914956) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956877) (lf 3391869) (lf 9731956877) (lf 9731956877)) (node (lf 34637770743823) (lf 1026938369496236060) (lf 34637770743823) (lf 34637770743823)) (node (lf 112713566560397) (lf 125358687682646) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 84672327663636) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805780631) (lf 11678031918) (lf 10805780631) (lf 10805780631)) (node (lf 33538930286613) (lf 1035914782559600670) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704933395) (lf 9371972923417646891086) (lf 5704933395) (lf 5704933395)) (node (lf 2039929) (lf 7674701301061115166742) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204359) (lf 3195173) (lf 7674638258362913259556) (lf 1204359)) (node (lf 123156108083344) (lf 113258758045774) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570810909) (lf 9150503890549486485550) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709622460577) (lf 7010456379322219577356) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 118759872987196) (lf 7453250302387237781643)) (node (lf 11611234467) (lf 1026916379263352860) (lf 11611234467) (lf 11611234467)) (node (lf 8486430125394151096454) (lf 8412634134196832010298) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052578913616040) (lf 84671925010446) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10403094675) (lf 86870344319004) (lf 10403094675) (lf 10403094675)) (node (lf 131403384938639) (lf 1144046255204073500) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300559) (lf 139653278580836) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192074449) (lf 90169885884436) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 102815008776331) (lf 918833288956182580) (lf 102815008776331) (lf 102815008776331)) (node (lf 9002857885867424759972) (lf 9298194927933650157598) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 1144039658134208596) (lf 48934106488855) (lf 48934106488855)) (node (lf 208915598835820) (lf 7674566195271317061658) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 1220741) (lf 3375413) (lf 96768163708966) (lf 1220741)) (node (lf 125906229436579) (lf 139646903238740) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705567) (lf 9371981913024715604014) (lf 69823216705567) (lf 69823216705567)) (node (lf 1099005867796758692) (lf 90169349013516) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 918828891447050372) (lf 3457381) (lf 8560181070686570725444) (lf 918828891447050372)) (node (lf 33538124849165) (lf 688156) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399367) (lf 9298239979323086733370) (lf 14027399367) (lf 14027399367)) (node (lf 7584194661) (lf 7674638246268285353998) (lf 7584194661) (lf 7584194661))) (node (node (lf 810731505810817156) (lf 126450682527751) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318524526737) (lf 9297969747952281223198) (lf 97318524526737) (lf 97318524526737)) (node (lf 62128917192783) (lf 9371873843126332932172) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 103364025614356) (lf 974931) (lf 974931))) (node (node (lf 10478020867438799962132) (lf 963872583899070522) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 104465954128022) (lf 112161729380396) (lf 104465954128022) (lf 104465954128022)) (node (lf 53332287348821) (lf 9372026971011221946454) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114710206) (lf 114359544709146) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 204817) (lf 3244349) (lf 103365904662576) (lf 204817)) (node (lf 11745419427) (lf 1080990363332509798) (lf 11745419427) (lf 11745419427)) (node (lf 13624713411) (lf 136351522422836) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 7969840193544191967244) (lf 1908841) (lf 1908841))) (node (node (lf 6420178585566483398790) (lf 3506545) (lf 118760544075846) (lf 6420178585566483398790)) (node (lf 130304007577741) (lf 1144026463994478620) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 123159127523406) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 127552879132686) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546515) (lf 963857190736281630) (lf 10671546515) (lf 10671546515)) (node (lf 3959840787) (lf 7600977379558972555294) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573265) (lf 9372026965513663807564) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852564565) (lf 7010456384819777716246) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551816850933027127310) (lf 1089620) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1116994424494424216) (lf 1144008871808499756) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709622509769) (lf 9372063008604333998182) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178765) (lf 96767761055776) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3162395) (lf 108862389141536) (lf 155659)) (node (lf 53328528777233) (lf 17046741118) (lf 53328528777233) (lf 53328528777233)) (node (lf 855787295844155546) (lf 112161863598126) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 2072781) (lf 7674512144379207122956) (lf 2072781) (lf 2072781))) (node (node (lf 1006739467) (lf 3490127) (lf 1507384) (lf 1006739467)) (node (lf 11879653541) (lf 1116979577059786780) (lf 11879653541) (lf 11879653541)) (node (lf 56630687899719) (lf 112162668904506) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803301) (lf 5682272792713718054926) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (node (lf 91277957943849737030778894) (lf 1135024762163740700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027432077) (lf 138552827412566) (lf 14027432077) (lf 14027432077)) (node (lf 17114718439) (lf 6789122476433113088020) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393365) (lf 95666437783598) (lf 12416393365) (lf 12416393365)) (node (lf 93091568025198314593337364) (lf 8412679154799943008286) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728707) (lf 9298239990318203011150) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466033208) (lf 107762206408726) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1335435) (lf 3309863) (lf 7010609514903689986084) (lf 1335435)) (node (lf 11476967587) (lf 1144027563506122759) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021045) (lf 8855364992568851546158) (lf 139100906021045) (lf 139100906021045)) (node (lf 13134604257418583777348) (lf 6051252709085342334988) (lf 13134604257418583777348) (lf 13134604257418583777348))) (node (node (lf 42334217805837) (lf 3227993) (lf 127555966140476) (lf 42334217805837)) (node (lf 12550791339) (lf 12080021532) (lf 12550791339) (lf 12550791339)) (node (lf 1646665) (lf 9298086856935755857978) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 7674566188674247294990) (lf 909387) (lf 909387))) (node (node (lf 12013723795) (lf 98964972404764) (lf 12013723795) (lf 12013723795)) (node (lf 8781442908838841073806) (lf 94568603549726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 113813078204559) (lf 139653412798566) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057856689) (lf 6789194534027151147028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12550627467) (lf 1026919680013271092) (lf 12550627467) (lf 12550627467)) (node (lf 9002857885867424645268) (lf 9298275992726942973982) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419557713690646) (lf 1117024657037197396) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1711436585663037500) (lf 91269800181786) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 188423) (lf 3178809) (lf 104464745218086) (lf 188423)) (node (lf 125906229502117) (lf 1135024762902249558) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325087) (lf 9298276001523035996206) (lf 12819325087) (lf 12819325087)) (node (lf 13208400242012188368966) (lf 6936768482219049484300) (lf 13208400242012188368966) (lf 13208400242012188368966))) (node (node (lf 81604190059559036492267526) (lf 3457383) (lf 8560226106682844512324) (lf 81604190059559036492267526)) (node (lf 90673421238057828838834188) (lf 15435874332) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270277) (lf 113263388508236) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 101164599672846) (lf 8389501029) (lf 8389501029))) (node (node (lf 98966248267908) (lf 783713205641134110) (lf 98966248267908) (lf 98966248267908)) (node (lf 132503030833321) (lf 8855274911780210950174) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750395921) (lf 1117004865827668044) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007251) (lf 104463537258516) (lf 2007251) (lf 2007251))) (node (node (lf 1302559) (lf 1080966174210916410) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 123156845821996) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 9372026976508780085344) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 1261594) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1106053) (lf 3547567) (lf 107763951239216) (lf 1106053)) (node (lf 8486285992611741450374) (lf 1135039056553410672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161633475) (lf 8265060178308352278580) (lf 14161633475) (lf 14161633475)) (node (lf 66527500754985) (lf 104463000387596) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7600842271574514024582) (lf 3506547) (lf 8560262142076933308496) (lf 7600842271574514024582)) (node (lf 6936768500368374268044) (lf 1035941170838618140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663171) (lf 136353267253326) (lf 1663171) (lf 1663171)) (node (lf 9298240007367613317292) (lf 6789077440436839301140) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253401) (lf 1134993976576671774) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 8855355976573503766558) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579089) (lf 963883575726997582) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712114405) (lf 7010483406417541988374) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014166282395) (lf 14362001415) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638576115755) (lf 9150620983040286703660) (lf 34638576115755) (lf 34638576115755)) (node (lf 136903762043033) (lf 5460875833932270125068) (lf 136903762043033) (lf 136903762043033)) (node (lf 3326221) (lf 101165807632416) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548883) (lf 3408159) (lf 118757993938976) (lf 548883)) (node (lf 10625756950164750401552) (lf 1008918473160097799) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 33539064504365) (lf 123156980039726) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287299617) (lf 5903633720499123699724) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10403029131) (lf 3342673) (lf 8560145037491505184828) (lf 10403029131)) (node (lf 15637815465) (lf 837764092583575580) (lf 15637815465) (lf 15637815465)) (node (lf 118211393167559) (lf 123157785346106) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835899561) (lf 7305586271203111387150) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14027071633) (lf 3408255) (lf 14027071633) (lf 14027071633)) (node (lf 97318524477583) (lf 1035953265466703900) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 131956428636256) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 7674566191972782178324) (lf 17114718383) (lf 17114718383))) (node (node (lf 14564139161) (lf 1008901983103090734) (lf 14564139161) (lf 14564139161)) (node (lf 103916265447589) (lf 9371909846634584522782) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486623812) (lf 1135024762163740756) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905641107641) (lf 114359276273686) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1597603) (lf 3522861) (lf 104464611000356) (lf 1597603)) (node (lf 801734203301724323) (lf 125353251864660) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1135011022429913260) (lf 1008901980485746734) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 134705812644037) (lf 7010483400919983849484) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 81000834017453136398098436) (lf 3408225) (lf 114361960628286) (lf 81000834017453136398098436)) (node (lf 6862972516324592599178) (lf 1080962874132037660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047028807) (lf 1135009369000935482) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 7305649321597894688782) (lf 1958125) (lf 1958125))) (node (node (lf 7748434236364146507923) (lf 229383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 783713202218582046) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 138555109113976) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1085498367919587504) (lf 6936804515414115024916) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 33537319477275) (lf 12482723845) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819308711) (lf 783720898799976492) (lf 12819308711) (lf 12819308711)) (node (lf 119311441649815) (lf 1144052852273938516) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104597409980) (lf 101165404979226) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 1237127) (lf 3309881) (lf 114360350015526) (lf 1237127)) (node (lf 8412526040113757855876) (lf 1035951066443415559) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200551866527) (lf 112162266251316) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777095) (lf 7674638245168773726220) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 113809185431691) (lf 3457387) (lf 118760409858116) (lf 113809185431691)) (node (lf 97318390292621) (lf 17046683676) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638143177) (lf 125358016593996) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 104463134605326) (lf 8389500973) (lf 8389500973))) (node (node (lf 84023517438318590189256710) (lf 10603446277) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855234388183685070992) (lf 117658348077086) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 101553901283135817486237712) (lf 9298122895628379537484) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007157) (lf 108861583835156) (lf 2007157) (lf 2007157))) (node (node (lf 18144022421519) (lf 13690830853) (lf 18144022421519) (lf 18144022421519)) (node (lf 11511308765289616048152) (lf 136350985551916) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426865737) (lf 9371981942711529554020) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 90170691190816) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 3260743) (lf 114361021104176) (lf 1646727)) (node (lf 3825541159) (lf 1144052852877934716) (lf 3825541159) (lf 3825541159)) (node (lf 55531042086981) (lf 1026919677798547508) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738633) (lf 108861046964236) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473615) (lf 3408249) (lf 1769560) (lf 3288473615)) (node (lf 8707709974640019669132) (lf 1144027563506122780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386436) (lf 15033172052) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211023) (lf 5903651739295679725588) (lf 7584211023) (lf 7584211023))) (node (node (lf 5972893719) (lf 11543814188) (lf 5972893719) (lf 5972893719)) (node (lf 1466515) (lf 927828390294700062) (lf 1466515) (lf 1466515)) (node (lf 8265082710607389065360) (lf 1135020364117213262) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16443547829) (lf 90170020102166) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421577519247) (lf 15033171975) (lf 87421577519247) (lf 87421577519247)) (node (lf 11584834534455803985946) (lf 9372062976718496792620) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1008925627905540248) (lf 7674485122781442850828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260687) (lf 7674692299359418548256) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 7010510435711887654948) (lf 1204357)) (node (lf 1008894837821472912) (lf 1135019264605519879) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 68723570860077) (lf 136351119769646) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585320401054597152) (lf 6125012663782550487052) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 11476787339) (lf 3473749) (lf 108864268189756) (lf 11476787339)) (node (lf 3959791659) (lf 1080958476085461020) (lf 3959791659) (lf 3959791659)) (node (lf 127007486173379) (lf 136351925076026) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150666052579048063144) (lf 5903651735997144842254) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (node (lf 105015105904807) (lf 1135033558256893980) (lf 105015105904807) (lf 105015105904807)) (node (lf 12322920481182758551566) (lf 126459138850916) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129454063665) (lf 87970862596116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85231410240267290920763402) (lf 837768495663366196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 134702591025301) (lf 9298185920734395400222) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308434414017740820) (lf 1144037459110920276) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905573990584) (lf 6493974574551758274586) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 172037) (lf 3244337) (lf 118758262374436) (lf 172037)) (node (lf 55528894341157) (lf 138546787287045) (lf 55528894341157) (lf 55528894341157)) (node (lf 138551150149804) (lf 8486466139891008454702) (lf 138551150149804) (lf 138551150149804)) (node (lf 134705543946405) (lf 87970325725196) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 112711552868493) (lf 3514795) (lf 1556542) (lf 112711552868493)) (node (lf 24741897609229) (lf 1080966172666970140) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973352521) (lf 8486529196882861523002) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 7305658328797149446158) (lf 1958059) (lf 1958059))) (node (node (lf 46732801187861) (lf 8926167068) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 7600869293167915466782) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 8486430127586663841868) (lf 1712209) (lf 1712209)) (node (lf 1085497268139327664) (lf 7231970434992514236436) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 18143888187405) (lf 918836587491065914) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819259543) (lf 9371756731943835041836) (lf 12819259543) (lf 12819259543)) (node (lf 972895731106496662) (lf 9298194958719975735382) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 210015244697662) (lf 104463939911706) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 204807) (lf 3440955) (lf 6936804530807277813808) (lf 204807)) (node (lf 88859811084653856798556166) (lf 1144037459110920199) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551768223) (lf 123157382692916) (lf 140200551768223) (lf 140200551768223)) (node (lf 130857454854342) (lf 101164465455116) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 96217938911371) (lf 3408241) (lf 114362497499206) (lf 96217938911371)) (node (lf 97318390243469) (lf 1026932871938015260) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996939) (lf 138552156323916) (lf 5167996939) (lf 5167996939)) (node (lf 16175177933) (lf 108861181181966) (lf 16175177933) (lf 16175177933))) (node (node (lf 118207768879251) (lf 927828389891653639) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 131951999451166) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 8855473095452583051340) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121131061) (lf 118757188632596) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636696870935) (lf 13825515598) (lf 34636696870935) (lf 34636696870935)) (node (lf 16711622825) (lf 9150503889449974857772) (lf 16711622825) (lf 16711622825)) (node (lf 103971162662587912732344344) (lf 9372081021903331885156) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227913) (lf 6936768493214165762080) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646725) (lf 3440973) (lf 103366441533496) (lf 1646725)) (node (lf 7046766629) (lf 918821190502694940) (lf 7046766629) (lf 7046766629)) (node (lf 125907840344261) (lf 9298122882434240004148) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807456308923179341512744) (lf 118756651761676) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435957261) (lf 3506553) (lf 5435957261) (lf 5435957261)) (node (lf 26941189349391) (lf 136347495596060) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124496039062568972) (lf 16643981396) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927727) (lf 6936669407425293664276) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825475609) (lf 1026915281966759980) (lf 3825475609) (lf 3825475609)) (node (lf 31339638579237) (lf 8855364983772758523934) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609772716176) (lf 9150548944137946316878) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121147479) (lf 101165136543766) (lf 8121147479) (lf 8121147479))) (node (node (lf 720663361889681550) (lf 15436128358) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 105016045559979) (lf 102266258800686) (lf 105016045559979) (lf 105016045559979)) (node (lf 1117015867454455960) (lf 5903624713299868942348) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3227925) (lf 7231979448788838760480) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155655) (lf 3227927) (lf 107762877497376) (lf 155655)) (node (lf 1318945) (lf 16912449543) (lf 1318945) (lf 1318945)) (node (lf 105015911211163) (lf 8486340039101441851438) (lf 105015911211163) (lf 105015911211163)) (node (lf 14094516378) (lf 6936642381429482881036) (lf 14094516378) (lf 14094516378))) (node (node (lf 1646745) (lf 3408207) (lf 114361557975096) (lf 1646745)) (node (lf 11879653543) (lf 1026907583170199580) (lf 11879653543) (lf 11879653543)) (node (lf 1026932878649892996) (lf 9298239976024551850036) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789404841) (lf 7674512145478718750734) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805715087) (lf 3416479) (lf 10805715087) (lf 10805715087)) (node (lf 34637770711055) (lf 1035945568885194780) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980237) (lf 126458199326806) (lf 13758980237) (lf 13758980237)) (node (lf 17114734831) (lf 8559982885914686996500) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416393367) (lf 11677319175) (lf 12416393367) (lf 12416393367)) (node (lf 31339638464533) (lf 1080950779504394270) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761491) (lf 9150621001731984375886) (lf 1761491) (lf 1761491)) (node (lf 66527500640313) (lf 104463671476246) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1335431) (lf 3227941) (lf 96768029491236) (lf 1335431)) (node (lf 2617548835) (lf 1026933973664432206) (lf 2617548835) (lf 2617548835)) (node (lf 68723570745373) (lf 9298077843139431333934) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709555343520) (lf 7674539165976971395084) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1155085) (lf 3424599) (lf 118759872987196) (lf 1155085)) (node (lf 12550774955) (lf 1080959575597105180) (lf 12550774955) (lf 12550774955)) (node (lf 8486466154191170060422) (lf 9150503897146556252218) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 6051252710184853962766) (lf 909421) (lf 909421))) (node (node (lf 12013707411) (lf 86863432089607) (lf 12013707411) (lf 12013707411)) (node (lf 131404458745999) (lf 1135043453861691420) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967751) (lf 131956831289446) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192074417) (lf 6936723450620822208532) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671579275) (lf 927840488210939956) (lf 10671579275) (lf 10671579275)) (node (lf 9002857885867424759956) (lf 9371981904228622581790) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788998) (lf 1117019159478976596) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1711436585663037500) (lf 87971265249306) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1351813) (lf 3424565) (lf 101166210285606) (lf 1351813)) (node (lf 99517413531813) (lf 139647037456468) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216607263) (lf 9150666020136072118318) (lf 69823216607263) (lf 69823216607263)) (node (lf 1099008066820014244) (lf 90169349013516) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 918828891648401540) (lf 3506533) (lf 108864805060676) (lf 918828891648401540)) (node (lf 90671650296583557193433100) (lf 14362001436) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270279) (lf 9372026955618059157562) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 96766553096206) (lf 8389533805) (lf 8389533805))) (node (node (lf 83572884127876) (lf 138547391594524) (lf 83572884127876) (lf 83572884127876)) (node (lf 132503030849709) (lf 9371756724247253647390) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434513) (lf 963882476215369804) (lf 62127843434513) (lf 62127843434513)) (node (lf 974899) (lf 7231979442191768993812) (lf 974899) (lf 974899))) (node (node (lf 10478020867438799962124) (lf 1008908580038639674) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 101167016493206) (lf 113261241024556) (lf 101167016493206) (lf 101167016493206)) (node (lf 66526426882133) (lf 9372062999808240975958) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089150) (lf 118757591285786) (lf 2089150) (lf 2089150)))) (node (node (node (lf 598033) (lf 3162431) (lf 103365904662576) (lf 598033)) (node (lf 127005338427555) (lf 1135033558861054054) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161584323) (lf 138550545711156) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 103363488743436) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7600770206283894702214) (lf 3359091) (lf 1622086) (lf 7600770206283894702214)) (node (lf 103915460010125) (lf 113255335444508) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198019) (lf 125358150811726) (lf 13893198019) (lf 13893198019)) (node (lf 16980484301) (lf 1163278) (lf 16980484301) (lf 16980484301))) (node (node (lf 14429642899) (lf 1026907585385365534) (lf 14429642899) (lf 14429642899)) (node (lf 11289668610479358230546) (lf 7896125284738862252062) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 132505178595473) (lf 9298276018015710412876) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852564533) (lf 7674539171474529533974) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551816850382935736334) (lf 688135) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1531963) (lf 8855401020266358947884) (lf 1531963) (lf 1531963)) (node (lf 136904298930391) (lf 9372081023002843512934) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195149) (lf 96767761055776) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286731) (lf 3490077) (lf 114359947362336) (lf 286731)) (node (lf 10625473221738958618640) (lf 17046683655) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 846779546229620890) (lf 113261375242286) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16980385997) (lf 81373255860236) (lf 16980385997) (lf 16980385997))) (node (node (lf 1812045835) (lf 3211601) (lf 127555697705016) (lf 1812045835)) (node (lf 12416524453) (lf 1134993975837704220) (lf 12416524453) (lf 12416524453)) (node (lf 56630687948871) (lf 113262180548666) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789388489) (lf 5903633721598635327502) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11879456909) (lf 3539325) (lf 11879456909) (lf 11879456909)) (node (lf 105015240155307) (lf 1144031961552699420) (lf 105015240155307) (lf 105015240155307)) (node (lf 13758931085) (lf 139652339056726) (lf 13758931085) (lf 13758931085)) (node (lf 16040911055) (lf 6936696429023057936404) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563877013) (lf 963865986829303854) (lf 14563877013) (lf 14563877013)) (node (lf 93091568025196665124454420) (lf 8855401012569777553438) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728659) (lf 9298276019115222040654) (lf 1728659) (lf 1728659)) (node (lf 13872496542763149099064) (lf 108861718052886) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597579) (lf 3375405) (lf 103365099356196) (lf 1597579)) (node (lf 12013838499) (lf 1144027564110495822) (lf 12013838499) (lf 12013838499)) (node (lf 139100906021037) (lf 9150512897748741242926) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604257418583777316) (lf 6493974566855176880140) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 80999653353768227677749252) (lf 3277145) (lf 107764890763326) (lf 80999653353768227677749252)) (node (lf 11745452171) (lf 98961684070428) (lf 11745452171) (lf 11745452171)) (node (lf 4899528773) (lf 9371873833230728282170) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 87970459942926) (lf 909355) (lf 909355))) (node (node (lf 14161207443) (lf 102263507337244) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651726) (lf 6641611579735509680158) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405532684431) (lf 136355548954736) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057660081) (lf 6936768486617095995412) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 837756402512576650) (lf 1035926879268028468) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819308723) (lf 9372062969021915398174) (lf 12819308723) (lf 12819308723)) (node (lf 12618104419007622332438) (lf 1135039055815114836) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1711436585663037500) (lf 91269800181786) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 319495) (lf 3211577) (lf 104464745218086) (lf 319495)) (node (lf 6641602578041397330052) (lf 1144031961552699399) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 102266661453876) (lf 17114325179) (lf 17114325179)) (node (lf 13208400242012188368934) (lf 7010555458514021908492) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 81605370651179753903570950) (lf 3342697) (lf 114362363281476) (lf 81605370651179753903570950)) (node (lf 90673421238059478307602444) (lf 16107044892) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638012101) (lf 13690896460) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 103363622961166) (lf 7315693645) (lf 7315693645))) (node (node (lf 1237015) (lf 810734803271188510) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 112160789856286) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843418129) (lf 1135019264605585484) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007219) (lf 107762072190996) (lf 2007219) (lf 2007219))) (node (node (lf 18144022454295) (lf 1135009369605242938) (lf 18144022454295) (lf 18144022454295)) (node (lf 1405154423310975000) (lf 125355869110316) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332287348761) (lf 9372063005305799114848) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227907) (lf 127553684439066) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1187975) (lf 3195205) (lf 108863462883376) (lf 1187975)) (node (lf 1384489) (lf 1144046255204073479) (lf 1384489) (lf 1384489)) (node (lf 945866985711370435) (lf 9371864822732938641460) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 66528037642341) (lf 8560145011103226118156) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187857) (lf 3539315) (lf 118761215164496) (lf 1187857)) (node (lf 8707709976289488486564) (lf 1080977167783411740) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663115) (lf 138552290541646) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 7674521155976508391444) (lf 1957999) (lf 1957999))) (node (node (lf 1677910037) (lf 1144001175697211422) (lf 1677910037) (lf 1677910037)) (node (lf 12148170899) (lf 9150503881753393463326) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353737) (lf 1008919572671791182) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712114357) (lf 7674566193072293806102) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357582479) (lf 14362402902) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576115739) (lf 9298194935630231552044) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930377) (lf 5903597691702104670220) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162383) (lf 101165807632416) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548899) (lf 3490079) (lf 127554087092256) (lf 548899)) (node (lf 123705863954585) (lf 1026932874152804428) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064504349) (lf 125356003328046) (lf 33539064504349) (lf 33539064504349)) (node (lf 193520556769360) (lf 7674521151578461880332) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 11476770955) (lf 3375445) (lf 104466221613116) (lf 11476770955)) (node (lf 15637881001) (lf 11543085084) (lf 15637881001) (lf 15637881001)) (node (lf 127007486189767) (lf 125356808634426) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803273) (lf 7674521152677973508110) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14027202705) (lf 3441023) (lf 14027202705) (lf 14027202705)) (node (lf 105015240155279) (lf 1117018059967332380) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523106831) (lf 136354475212896) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040714415) (lf 7969714097152671875092) (lf 16040714415) (lf 16040714415))) (node (node (lf 7969822190145161576596) (lf 1026916379263352839) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447573) (lf 8486529181489698734110) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544182333624451366932) (lf 1144031961552699476) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136904835801273) (lf 118757322850326) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 108862657576996) (lf 7158066364012550996100)) (node (lf 1351717) (lf 126452763508820) (lf 1351717) (lf 1351717)) (node (lf 138551150198964) (lf 1080959575597416494) (lf 138551150198964) (lf 138551150198964)) (node (lf 134705812644005) (lf 7231844329804901122060) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 95117487743115) (lf 3440993) (lf 118760007204926) (lf 95117487743115)) (node (lf 1417261) (lf 1144013269854748700) (lf 1417261) (lf 1417261)) (node (lf 5436416069) (lf 8855401027962940342330) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 8560027918612425900046) (lf 1941707) (lf 1941707))) (node (node (lf 1220629) (lf 1105948) (lf 1220629) (lf 1220629)) (node (lf 62125695688749) (lf 8855220868584682405918) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071971074416656526) (lf 139654620758136) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8892402629997261095088) (lf 7969822183543728963604) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15944730714125) (lf 12483338298) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819308695) (lf 8412499018511429255212) (lf 12819308695) (lf 12819308695)) (node (lf 118211661586583) (lf 8855464093750886432854) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089087) (lf 7010609509406131847194) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1368199) (lf 3326265) (lf 114360350015526) (lf 1368199)) (node (lf 1368103) (lf 1080987064797626464) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 113261777895476) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777063) (lf 96766418878476) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 96217938927759) (lf 3506539) (lf 127556503011396) (lf 96217938927759)) (node (lf 103915460059301) (lf 927853678659469340) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 126457528238156) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 107761669537806) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256777027746147745798) (lf 10604290078) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1080961229026328720) (lf 123155906297886) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901350691461298454544) (lf 9371909871923351961676) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389599349) (lf 114359142055956) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121431) (lf 13691297868) (lf 34636831121431) (lf 34636831121431)) (node (lf 12416622761) (lf 138550008840236) (lf 12416622761) (lf 12416622761)) (node (lf 66526426865689) (lf 9372026978707803340900) (lf 66526426865689) (lf 66526426865689)) (node (lf 3383707) (lf 6936723457217891975200) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187973) (lf 3342663) (lf 118759067680816) (lf 1187973)) (node (lf 7046766631) (lf 783713199668314140) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 1116991671688134708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738601) (lf 108861046964236) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5435957263) (lf 3424633) (lf 127557845188696) (lf 5435957263)) (node (lf 8707709976289488437388) (lf 117653516222492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12248998395249496195084) (lf 15301640276) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584210991) (lf 6125012668180596998164) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797333) (lf 11543830572) (lf 2214797333) (lf 2214797333)) (node (lf 12550824099) (lf 8265069173412979130398) (lf 12550824099) (lf 12550824099)) (node (lf 8855378520966094717072) (lf 1144027563506171982) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135043461982748852) (lf 7305658333195195957270) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 105014032031895) (lf 15033491552) (lf 105014032031895) (lf 105014032031895)) (node (lf 11584825526706189451290) (lf 6862999539014284247086) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1117015867454570648) (lf 78074720927756) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3326223) (lf 7969840204539308245024) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 6789194542823244169252) (lf 1335429)) (node (lf 123156108132504) (lf 1135019265344110668) (lf 123156108132504) (lf 123156108132504)) (node (lf 68723570860061) (lf 138550143057966) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101272273) (lf 6493947545257412608012) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624270987) (lf 3490133) (lf 108864268189756) (lf 13624270987)) (node (lf 3959808043) (lf 1135001672419213340) (lf 3959808043) (lf 3959808043)) (node (lf 127008023044291) (lf 138550948364346) (lf 127008023044291) (lf 127008023044291)) (node (lf 8855486620552901755048) (lf 7010456380421731205134) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3422724115) (lf 98964972404743) (lf 3422724115) (lf 3422724115)) (node (lf 96218744414351) (lf 1144040757645852700) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920481182758518798) (lf 131956697071716) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13577312605488510992464) (lf 6493992585651732906004) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10404098780955983101962) (lf 12080021509) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 103915996881045) (lf 9371972897029367824414) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308436063486509076) (lf 1035953265466703956) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1121530463204868280) (lf 6936696432321592819738) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 303109) (lf 3260721) (lf 1343524) (lf 303109)) (node (lf 88253503491431971867082756) (lf 138547391594580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 9371909855430677545006) (lf 1564735) (lf 1564735)) (node (lf 1099008067021611204) (lf 6493992581253686394892) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 774698310208405636) (lf 3375461) (lf 127556100358206) (lf 774698310208405636)) (node (lf 33538393350181) (lf 1144016568389681180) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047094345) (lf 8855464078357723643962) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 7674593210272011567118) (lf 1663147) (lf 1663147))) (node (node (lf 83417800140907063963435012) (lf 117653515763719) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795094032) (lf 810734799982854174) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53331750412365) (lf 8855365009061525962828) (lf 53331750412365) (lf 53331750412365)) (node (lf 974965) (lf 7674692292762348781588) (lf 974965) (lf 974965))) (node (node (lf 33537319477269) (lf 927843786880041018) (lf 33537319477269) (lf 33537319477269)) (node (lf 12013854871) (lf 102266124582956) (lf 12013854871) (lf 12013854871)) (node (lf 118761685827734) (lf 9371981935014948159574) (lf 118761685827734) (lf 118761685827734)) (node (lf 210015244632126) (lf 104463939911706) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 335879) (lf 3473723) (lf 8560118009296671146032) (lf 335879)) (node (lf 127004935774371) (lf 1144037459715145824) (lf 127004935774371) (lf 127004935774371)) (node (lf 1144019321196232862) (lf 125356405981236) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 130857454854310) (lf 7010609501709550452748) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 113810124955787) (lf 3441009) (lf 8560226107782356140102) (lf 113810124955787)) (node (lf 130304007577765) (lf 1080976068271767580) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 139651667968076) (lf 13893214411) (lf 13893214411)) (node (lf 16175177901) (lf 108861181181966) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671562903) (lf 927828393717252126) (lf 10671562903) (lf 10671562903)) (node (lf 3959857203) (lf 136350046027806) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 9150621000632472748108) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389566565) (lf 1212436) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636696870927) (lf 13825064967) (lf 34636696870927) (lf 34636696870927)) (node (lf 16711622809) (lf 9298077842039919706156) (lf 16711622809) (lf 16711622809)) (node (lf 103972048106303450790821912) (lf 9298240003512342544486) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260681) (lf 7231916398394055458848) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253521) (lf 3457357) (lf 103366441533496) (lf 1253521)) (node (lf 3825606697) (lf 927828389891653660) (lf 3825606697) (lf 3825606697)) (node (lf 918844288368394372) (lf 9298185932829023305780) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789404901) (lf 118756651761676) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288604689) (lf 3187075) (lf 3288604689) (lf 3288604689)) (node (lf 34637904994343) (lf 138546787287068) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124497688531337228) (lf 16912449620) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735119) (lf 7010456383720266088468) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972959257) (lf 1035922481221517356) (lf 5972959257) (lf 5972959257)) (node (lf 31339638579221) (lf 9150512888952648220702) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 9371909873022863589454) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 101165136543766) (lf 8523800679) (lf 8523800679))) (node (node (lf 855771900802187414) (lf 16107217008) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 105016045559963) (lf 7600896323561772761134) (lf 105016045559963) (lf 105016045559963)) (node (lf 1728715) (lf 6051198665889813790732) (lf 1728715) (lf 1728715)) (node (lf 3277077) (lf 7674701306558673305632) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286727) (lf 3277079) (lf 107762877497376) (lf 286727)) (node (lf 53328528793629) (lf 16912539772) (lf 53328528793629) (lf 53328528793629)) (node (lf 855787295844221098) (lf 8855274920576303972398) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1843405) (lf 7010429357724455305228) (lf 1843405) (lf 1843405))) (node (node (lf 1646761) (lf 3440975) (lf 114361557975096) (lf 1646761)) (node (lf 12416524455) (lf 1035914782559158300) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 9372026952319524274228) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 81373390077966) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879456911) (lf 3441021) (lf 11879456911) (lf 11879456911)) (node (lf 91277957943850287122169894) (lf 1080981565829988380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432133) (lf 131955757547606) (lf 14027432133) (lf 14027432133)) (node (lf 16175194319) (lf 84672327663636) (lf 16175194319) (lf 16175194319))) (node (node (lf 14563877015) (lf 11678048302) (lf 14563877015) (lf 14563877015)) (node (lf 33538661720085) (lf 1134993975838146590) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 9298194954321929224270) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543863466164312) (lf 104463671476246) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597575) (lf 3227943) (lf 96768029491236) (lf 1597575)) (node (lf 3422855203) (lf 1035941172919189582) (lf 3422855203) (lf 3422855203)) (node (lf 11658617006051033448476) (lf 9371864819434403758126) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1876069) (lf 84671790792716) (lf 1876069) (lf 1876069))) (node (node (lf 42333143932939) (lf 3473751) (lf 127555966140476) (lf 42333143932939)) (node (lf 11611234443) (lf 1135002771930857500) (lf 11611234443) (lf 11611234443)) (node (lf 8486466157489772093574) (lf 9298077849736501100602) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893003) (lf 6493974567954688507918) (lf 893003) (lf 893003))) (node (node (lf 14161191059) (lf 86870478536732) (lf 14161191059) (lf 14161191059)) (node (lf 7010555477762724118670) (lf 1144050653250650140) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858267791) (lf 136354877866086) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191877809) (lf 91269397528596) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12550660251) (lf 98964972666932) (lf 12550660251) (lf 12550660251)) (node (lf 9002839869819446395028) (lf 9298239963929923944478) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419557713788950) (lf 1135033558256894036) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 208915598835772) (lf 87971265249306) (lf 208915598835772) (lf 208915598835772)))) (node (node (node (lf 1613957) (lf 3473717) (lf 8560118003799113007142) (lf 1613957)) (node (lf 125905692598437) (lf 1026938371710943318) (lf 125905692598437) (lf 125905692598437)) (node (lf 1432179320012783646) (lf 9298239972726016966702) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1892455) (lf 6936723446222775697420) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3359079) (lf 7969930296323065118788) (lf 1171471)) (node (lf 90673421238059478307651620) (lf 15033171996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 9298276008120105762874) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 96766553096206) (lf 7584194637) (lf 7584194637))) (node (node (lf 810731505810817156) (lf 138546786828295) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132503030849705) (lf 102265185058846) (lf 132503030849705) (lf 132503030849705)) (node (lf 62127843418185) (lf 1008918473160163404) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 104463537258516) (lf 679987) (lf 679987))) (node (node (lf 10478020865789331144716) (lf 1008908577555300359) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 104465954029718) (lf 11543412780) (lf 104465954029718) (lf 104465954029718)) (node (lf 48934106603545) (lf 9372081014206750490710) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114710206) (lf 118757591285786) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 598041) (lf 3309887) (lf 104465416306736) (lf 598041)) (node (lf 15503515811) (lf 1144040757645852679) (lf 15503515811) (lf 15503515811)) (node (lf 13624729795) (lf 139650057355316) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 103363488743436) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7600842263877932630150) (lf 3391859) (lf 127556637229126) (lf 7600842263877932630150)) (node (lf 130304812884133) (lf 1008919572671741980) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695947) (lf 126457662455886) (lf 1695947) (lf 1695947)) (node (lf 16980484269) (lf 127552879132686) (lf 16980484269) (lf 16980484269))) (node (node (lf 14429708439) (lf 1080950779503951879) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 8265060166213724373022) (lf 1482931) (lf 1482931)) (node (lf 132505178579145) (lf 9372062994310682837068) (lf 132505178579145) (lf 132505178579145)) (node (lf 7852433461) (lf 84672461881366) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357615255) (lf 1106004) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638710399019) (lf 9298122878036193493036) (lf 34638710399019) (lf 34638710399019)) (node (lf 123709622509721) (lf 9372081028500401651824) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244301) (lf 6936804522011184791584) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548875) (lf 3522845) (lf 114359947362336) (lf 548875)) (node (lf 87046200935750735069642768) (lf 17046757502) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 855786745484361882) (lf 11677630510) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16913268940) (lf 8559955859918876213260) (lf 16913268940) (lf 16913268940))) (node (node (lf 1812062219) (lf 3244369) (lf 7231979464182001549372) (lf 1812062219)) (node (lf 15637749925) (lf 1144001175226662940) (lf 15637749925) (lf 15637749925)) (node (lf 98530627489893313900199942) (lf 12482936890) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388457) (lf 6124994650483552600078) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14026940557) (lf 3359103) (lf 14026940557) (lf 14026940557)) (node (lf 97318524510351) (lf 1026943867054456860) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906480269) (lf 125359358771296) (lf 15906480269) (lf 15906480269)) (node (lf 16040911023) (lf 7010483405318030360596) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416458905) (lf 1008901982968873006) (lf 12416458905) (lf 12416458905)) (node (lf 101716973740197) (lf 9150548917749667250206) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369477) (lf 9372062995410194464846) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641238745) (lf 108861718052886) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1335443) (lf 3440941) (lf 103365099356196) (lf 1335443)) (node (lf 11476983971) (lf 117656804573268) (lf 11476983971) (lf 11476983971)) (node (lf 139100905971885) (lf 9298086850338686091310) (lf 139100905971885) (lf 139100905971885)) (node (lf 13134604257418382180388) (lf 6789122472035066576908) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 107764890763326) (lf 81000833945388945089052676)) (node (lf 12550758563) (lf 963869282075574300) (lf 12550758563) (lf 12550758563)) (node (lf 5436416071) (lf 1080966172667183162) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 87970459942926) (lf 614443) (lf 614443))) (node (node (lf 12013756563) (lf 229381) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715618958) (lf 95668115193886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071971074416656582) (lf 138554572243056) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132506789224625) (lf 7010555462912068419604) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18143888236565) (lf 1135006071070359604) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416606375) (lf 9372080983420424912926) (lf 12416606375) (lf 12416606375)) (node (lf 119311441748167) (lf 1144046255204073556) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549821) (lf 7010555466210603302938) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 581639) (lf 3227961) (lf 107763280150566) (lf 581639)) (node (lf 8412490009117514285188) (lf 1026943869269082208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105015911243935) (lf 8855274923874838855732) (lf 105015911243935) (lf 105015911243935)) (node (lf 13208400238713586106406) (lf 7231916387398939181068) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 81605370723237347941498886) (lf 3359083) (lf 118760409858116) (lf 81605370723237347941498886)) (node (lf 97318390292645) (lf 16643981340) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564335817) (lf 117661435084876) (lf 14564335817) (lf 14564335817)) (node (lf 7315693613) (lf 7674701296663068655630) (lf 7315693613) (lf 7315693613))) (node (node (lf 47830836387863) (lf 810734797835190279) (lf 47830836387863) (lf 47830836387863)) (node (lf 797232803100295312) (lf 113260301500446) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62128917192777) (lf 1144026463994544204) (lf 62128917192777) (lf 62128917192777)) (node (lf 1728691) (lf 107762072190996) (lf 1728691) (lf 1728691))) (node (node (lf 18144022454287) (lf 1135009369739460666) (lf 18144022454287) (lf 18144022454287)) (node (lf 11511308765289616048152) (lf 126455380754476) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882073) (lf 8855473108646722584676) (lf 66526426882073) (lf 66526426882073)) (node (lf 3416479) (lf 7010501426313609642016) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253511) (lf 3342661) (lf 108863462883376) (lf 1253511)) (node (lf 2751782949) (lf 1144046255808168048) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 927840484922605620) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 104463000387596) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1140973581) (lf 3252619) (lf 1704016) (lf 1140973581)) (node (lf 8707655931444491223180) (lf 1117005965339246620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 139651802185806) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 82473304375316) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214797335) (lf 1144001175831429150) (lf 2214797335) (lf 2214797335)) (node (lf 1532083) (lf 9298077834343338311710) (lf 1532083) (lf 1532083)) (node (lf 132506252353681) (lf 1080977167783460942) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980549861) (lf 87970996813846) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014166282391) (lf 15033171973) (lf 105014166282391) (lf 105014166282391)) (node (lf 11584834534455804051498) (lf 9371981911925203976236) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136904298930329) (lf 6051171644292049518604) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211535) (lf 7010609512704666730528) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178785) (lf 1310752) (lf 77978150488493595035746308)) (node (lf 123705863954577) (lf 1026932874287022156) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723570860085) (lf 126455514972206) (lf 68723570860085) (lf 68723570860085)) (node (lf 193520556769312) (lf 82472767504396) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 13624254603) (lf 3391829) (lf 107764756545596) (lf 13624254603)) (node (lf 1400875) (lf 918828887084204060) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 126456320278586) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803241) (lf 82472901722126) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7674638256168252850316) (lf 3473791) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131404458762415) (lf 1144039658134208540) (lf 131404458762415) (lf 131404458762415)) (node (lf 12322920481182758551622) (lf 138553498501216) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9372026984762097385646) (lf 87970862596116) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269787) (lf 1080959577141149742) (lf 1269787) (lf 1269787)) (node (lf 134702859493557) (lf 8855464062964560855070) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308436063486623764) (lf 1080987063388209236) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136905574121688) (lf 1228822) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 1089541) (lf 3506479) (lf 114360215797796) (lf 1089541)) (node (lf 55528357404707) (lf 131950455947348) (lf 55528357404707) (lf 55528357404707)) (node (lf 138551150198956) (lf 1116988373153251374) (lf 138551150198956) (lf 138551150198956)) (node (lf 128108474179749) (lf 7674566187574735667212) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112709673787531) (lf 3473761) (lf 118760007204926) (lf 112709673787531)) (node (lf 26941055131661) (lf 12482723868) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973286981) (lf 9150548933142830039098) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 90169483231246) (lf 1941675) (lf 1941675))) (node (node (lf 46730922074131) (lf 112159112134684) (lf 46730922074131) (lf 46730922074131)) (node (lf 62125695688745) (lf 6862999530218191224862) (lf 62125695688745) (lf 62125695688745)) (node (lf 1071971074416623758) (lf 139654889193596) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1085498367919390896) (lf 101165002326036) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 33537051025429) (lf 12482723847) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416508055) (lf 98967589650476) (lf 12416508055) (lf 12416508055)) (node (lf 118761685926086) (lf 9298185951520720978006) (lf 118761685926086) (lf 118761685926086)) (node (lf 210015244697710) (lf 103364428267546) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 1630343) (lf 3359035) (lf 118758396592166) (lf 1630343)) (node (lf 56628003282983) (lf 1135030259721961479) (lf 56628003282983) (lf 56628003282983)) (node (lf 17114325167) (lf 12080283700) (lf 17114325167) (lf 17114325167)) (node (lf 128108608413863) (lf 96766418878476) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113810124972175) (lf 3285391) (lf 1605700) (lf 113810124972175)) (node (lf 103915460059277) (lf 963882476215304220) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302231115) (lf 131955086458956) (lf 5302231115) (lf 5302231115)) (node (lf 16175177957) (lf 107761669537806) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256777031044749778950) (lf 10603446279) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1080961229026295952) (lf 125354929586206) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085573325) (lf 8855464088253328293964) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121131109) (lf 114359142055956) (lf 8121131109) (lf 8121131109))) (node (node (lf 34636831121423) (lf 13691314252) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416622745) (lf 139649520484396) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769417) (lf 9298276031209849946212) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 91270202834976) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253509) (lf 3375437) (lf 1441840) (lf 1253509)) (node (lf 3288670245) (lf 810734797835190300) (lf 3288670245) (lf 3288670245)) (node (lf 97926681079912863791333380) (lf 1144013269855010868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 114358605185036) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731789) (lf 3449251) (lf 1900648) (lf 2214731789)) (node (lf 1433647) (lf 123151745450012) (lf 1433647) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 15435874388) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735143) (lf 6493947549655459119124) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410069) (lf 918828890909671468) (lf 3825410069) (lf 3825410069)) (node (lf 12550824083) (lf 8412643126002923978782) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966672) (lf 8486466157483194499150) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523817079) (lf 91269531746326) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014032031887) (lf 15301910628) (lf 105014032031887) (lf 105014032031887)) (node (lf 11584834533905444192282) (lf 98967723868206) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1117012018962432152) (lf 78074720927756) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3178773) (lf 103364830920736) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3326241) (lf 6936768495413189017636) (lf 1597573)) (node (lf 123156108132496) (lf 1144026464464650316) (lf 123156108132496) (lf 123156108132496)) (node (lf 33538661785629) (lf 139649654702126) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101272225) (lf 6789095450437302304780) (lf 15101272225) (lf 15101272225))) (node (node (lf 11476885643) (lf 3539285) (lf 114361826410556) (lf 11476885643)) (node (lf 3959775243) (lf 1144008871808172060) (lf 3959775243) (lf 3959775243)) (node (lf 127008023109831) (lf 139650460008506) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150634525732254580904) (lf 7674539167076483022862) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1812127763) (lf 1105925) (lf 1812127763) (lf 1812127763)) (node (lf 105015105904783) (lf 1117024657037197340) (lf 105015105904783) (lf 105015105904783)) (node (lf 12322920480632667160590) (lf 136354743648356) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312605488510992432) (lf 7010501419716539875348) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10404224881745549475850) (lf 12080685108) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 134702859460773) (lf 8855473070163815612446) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 1117018059967332436) (lf 1761367) (lf 1761367)) (node (lf 136904768684216) (lf 7010483408616565243930) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 565253) (lf 3309873) (lf 6789194543922755797030) (lf 565253)) (node (lf 99517413499043) (lf 138546787287047) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576082975) (lf 8855446057362144362542) (lf 34638576082975) (lf 34638576082975)) (node (lf 1099008067021611172) (lf 6789140486433576091660) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 918813498284261508) (lf 3391845) (lf 7674737355146901635140) (lf 918813498284261508)) (node (lf 26941055082509) (lf 13690830876) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047159881) (lf 9298185936127558189114) (lf 7047159881) (lf 7047159881)) (node (lf 130857723052202) (lf 91268994875406) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 83418980732527781374738436) (lf 123154228576284) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914660876304) (lf 7896017198347805163550) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434573) (lf 9150512914241415659596) (lf 62127843434573) (lf 62127843434573)) (node (lf 958547) (lf 7969840197942238478356) (lf 958547) (lf 958547))) (node (node (lf 33537319477261) (lf 102263507550266) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819161239) (lf 8412553061706957799468) (lf 12819161239) (lf 12819161239)) (node (lf 118211594469526) (lf 9150666042126304673878) (lf 118211594469526) (lf 118211594469526)) (node (lf 1720444884563640382) (lf 108861986488346) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 598023) (lf 3506491) (lf 101166881374256) (lf 598023)) (node (lf 11745435815) (lf 1035953267547095140) (lf 11745435815) (lf 11745435815)) (node (lf 4765294659) (lf 126455917625396) (lf 4765294659) (lf 4765294659)) (node (lf 127558852591782) (lf 7231970430594467725324) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 113811198697611) (lf 3457393) (lf 114362497499206) (lf 113811198697611)) (node (lf 103915728511117) (lf 1117004865827602460) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980291) (lf 13825114190) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 114358739402766) (lf 16980484325) (lf 16980484325))) (node (node (lf 118208171548823) (lf 86870478979102) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187603) (lf 138549069316126) (lf 3557187603) (lf 3557187603)) (node (lf 132505178595529) (lf 9298194953222417596492) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389566549) (lf 127553281785876) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636696838159) (lf 13825531982) (lf 34636696838159) (lf 34636696838159)) (node (lf 136901614280873) (lf 9298086849239174463532) (lf 136901614280873) (lf 136901614280873)) (node (lf 103972048137830297584074776) (lf 9372026979807314968678) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3293449) (lf 7305703374689027883040) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384593) (lf 3490125) (lf 104465953177656) (lf 1384593)) (node (lf 7046832169) (lf 86867055984668) (lf 7046832169) (lf 7046832169)) (node (lf 8412634141899923931268) (lf 9371972909123995729972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835916005) (lf 127552744914956) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436088337) (lf 3219847) (lf 5436088337) (lf 5436088337)) (node (lf 26941189316623) (lf 139646433132572) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082885) (lf 17046683732) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 7231817312605183361044) (lf 8523735087) (lf 8523735087))) (node (node (lf 5973155865) (lf 1135001673023848492) (lf 5973155865) (lf 5973155865)) (node (lf 29140480991253) (lf 9298086841542593069086) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 8486529207877977800782) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 103364159832086) (lf 8523800663) (lf 8523800663))) (node (node (lf 855771900802187406) (lf 16644087928) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 103916399648923) (lf 837765193840148526) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728667) (lf 6124985642184786214924) (lf 1728667) (lf 1728667)) (node (lf 3293461) (lf 104464342564896) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p37836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a440f527d8aaa49f403452ad965e11045a347dd80d21f7411e52ab918223dc48352a9830a0222953c31104d54a962d98200915322a4400c8fd10014a8e2f78088a50b063c94248e7920a239c3a452a1a5422ef420b8bb6a543106c2108c4ca53f083c944d28910091fe647f87f8a53b01a4056929b8fca1f62109c81b04254a6608c8152867b0cf41e89297909e20ea94ac4a50a714a4e2b78088a52334dc2208c1ca51f014c02a83c8a51b1d94474c8f711d21d22945c8170fdb23f43f648ab841e22ac944c8ef103546fe3c085a5237e192a446c88d0fcb23fc3f2528783224a160888088a507044c04452818fca23fc401527f912a165a3eec8230fb117862f080690fba22b293ec7db11de223a412c8ef104949ee0848088a4f3064c04452779a421b4c5e65275868a49ce384832ca4e3161423484a0a4df0f241e08129030a05a2936c2070c311f0e38587c2a4d7044411048a591ee2292934c8bb1115499e0c98291022a0222932c86b10c1232e47088caa4c7127c32d5261921e215c92fc7b924bb1d141f7525ba2aa240292cc71f06660ca292bc08706b121e643c9255920a22ca441c9111105494e3be86f70f6d494608380e4a49f1234325524d8daa02ac8a8524b85220f8a924c0ab08e613ea923c5590a6549162668088a487205c405c8fd1015490640e923f8fba01a291ec81b109f23bc427523b81923b92468c8d1120a2212429c8af10a548e632b869ea46f057404447d58faa20b291ac6f10f6d48ce384873691a7234c35852318e0a1f02917c6dd09ce481a916c48d1db548ae24690e4a3df1d3c1ba837723de1812914c58b00691f3e3e78902a44f14fc390522585561afa911d1ed0d7d114622892218e261f2290fc0e10a69481690288a4a43b0a948dd514d835613b48a6921b856206ac2065219893e087a90bc6fd0f79485610e90168f8f1c143e348b98e0e463a3e9c7d31171484e15881a32423112c8f051bb86de46ea2fac5c30b4d17c61b7844b08110d562f880850be90d461aa807f06a1483e22687c8a41b069c884520b82ce0f22904c1670b79481e38386bea40b23dc48a520389d2139401a52018f46471c8ffc77d0dee1ee28fec70d093e19828fdc4dd23a131d63af8c748f5b1d7c3d651f9a38e1ea28fbc289050618fa467c7d5119e1ac28fac7ab0d62240448888cea3e713b48f751f1814206a48f7c4eb006947b627184df006947ae050846b026200d28f4c42d0dce0bb28f3c31106ad4796332864ca3c7470c48a51e186de103a8efc77f0f6d4776484887d91c221f28edc9170f6d4766364853f09ae02ac27c51d78e3e4756481890511b5474e88088d8a3a31ba48c751cf8de21ee28e6c76f0dbe18fa8e5c6e3231d47260b383c2a38f46c448751c58e9e16fa8e1c8f71191441688286b0a383123432851bf9196238445351bd821a0d5a8d6c7bf235a0c1a8ddc44b080d46e635486af0e420bec28d51b78afe16928dac58502ce16fa8d9c19307c546c64888900906b238441a51af853a110418587bf235b20d44708916a35703ac074802900fa05a28d4c3d100d221443eec8d70fb9469e1b98751025a0f0a8d2c46109450eae0228283045209421d0c3a10e9a0eaa8d1c111044502f602082df017946863fc88ff1031049e07b820c824b049c09287508337000c002819aa33f0da4203519d855a1afa8cdc36707854666021876d0295465e32c86bea32b08a4127519380ae119c26e84a0a323015415082a304d5463e15286bea31b1c3426e86be8003003400082bd0479462e02a82870111050e0918142a31309f41e651878246062c0a1518590e202fc8c1c2a10dd2460627086bea2ff063c10c517d80ae131c044517ba0321c6c807517985ca21c28bbc1230732050a438c0410179208e47f8822801f003c001800100d2123c3eb885991fa21c2409c859120a204a8bac7d512021eaa0f1c43f0192078a8b9c2a505e60bb42068093021a02fa8b8c23b083e1f428b7c6df0ede1eca8b6c4d1011145ae48088e58faa23943a45169824205228b3c4432272448c3df47d188e61d8c055862f11821f44417887b22cb447435784faa2c701f42f9516190fe1ac43e988d4a2bf15fc2e185a4a2bb1c5429c515b8342069401a51598b0a442c302915789d6128a8aac91110ad15de89886148ae315c40408576a2a7059c10151518a7a453e26b84f8a29b1d3c30250fda1fa18128a5c53d0c31447636a911ca293092c177514788821bfc14e87bd22460fca88ac7650d9e44528a2c1670b71450e1b483a8a2831b34239859d070a18ba89fc1fd062a07ea89ec5c30c2944ee40288ef0fe144e62218199226f106414d83f2a26b132c3cb513386de1d42898d101116144be3d4912d8d520fba895c7610da610843d2512986de101a893c199223f447c3ea89010f4e1cf43a087bb224b0fc4891c9132243241442c511f90ae243c1f887450f75447605582caa2370d741f7511986de445e1558406a22b08ec31751138a7a1852888c3f30d521e92887c4cd0d4144363d186a50f6d442e27391098b0a1812883c6ff05321ee43588913220b2414468510388c213043b58480a203244448750ff8fa6246287ec58b0b1a00d210fc70f04d2198210ec21d00fa087a87dc467095143e626b848d0a2d1a6e03e808306b11a6634c80870d35) (ReplayFast.packedGroup 6 0x2354358436590820d92034c7e100d11f663ef80688faf1f6403447cd8fae01a200bc7cd002d4bee23986cd0ec613ec05282f3046a18ba8f2c6ef23c945c636a9170a2af015c8ab52e580a24b92969c6dd25a549460289250a4ab156492a4fcf8db63f3a938c05724e149d61509274817b043405e51a580ae46928f4c2a523d14be637e91dea32b0a0c8ca51878086461a0a1c043028545e6049917884d7015413544a580ae1292254c0570951128e02b84a28943015c25044a780ae129a87dc05721f5093e022824e8187010406140bf808202fa0a4c04302910516021814481cf014407340eb80a203aa8b4c04322d105a6029816881d3014407440e380a2038a072c05101c9030602080c0818b010406241478086051a0a5c04302950936022824c84a701141294251808a094223fc04708fd11f6023847c8907011c2414481808e1202242c04709094b9e02892e6a5631b5c95852b98dba4ae2881c0472205234646886b08f971f2c00b52f7820212bc93e52f581c6026c04e86bea5e701a409e87f90fb13eb67d68fd9039e3b02978cee7039e3f32977cd2f183a0cd45ea52ed894a11a43a84e139c263ba40da8f60a5d70ac4157875125d3161c2c48034a1ff1bdc326488b8dfa146c3df90ff11154b9e084852325cb027407252e38556112419652e180a2015419552df84d2248296ec76b0d161e5a96dc4050d7d0b1e367823b058d4b0e96192d980ae16f296bc6fb0efa1efa96ac4d70a7a146a969c34d1f514b463be877f1b754b3e0f88624a09b3b4c17f904ca2370f7488d52cd8ed644d431e52cb8e961e6a964c15f0bd64b2294ac02d09d24a52961c5bd258616e2964c5bd0b72130c961c46909454afe0c88222a57b1314265846ca54717b495152bb830e06143cd52618bde189292ac7072363137429a511b87b60222849cd29091a342a847c69707b61e62819cfd11e2e0e147f550019eaa3a1c28a8f509beb3a8474381b51be93fee5af8d17040e2b427e7c7070ab21cda7d4c7070aca1cda7d0c3dd02ba0f0a2afc7070d2a157c398486190c221ac7e74f9da20222f27a2c6cb0eba215e14e844110ad240e92a890290af1bfc78847d58faa215a78cc75d0d961e92035cf1900d64ae45018047256201141bc89f712e6108411d8f45257d211e423883191c220c27a4d02f1e860e1483e4f4580d60aac1bc92b9257901ae0358f189e3f3e6c78481b51c593c6675a899e9d631c1c2b085369cd30a7488d4e0f9e3606d471d49218d024ada035c0472562391403589f71242280a035c06b1406011c9588e0f13ee25cc11d842106f2011421d902e9c8b48c45054e4185a21afa707c36f00ee01d41528f1f081e069c10c406b808e4ac403589f69bdf248c12a8333060d20be78d83899c7606d47d3406b94060de403a807907120d3c491806b086601144b98421047640ba035c07500f20d3c365876106f20dbc3018a0b12e6108411d898313f61bfc14c877d00d610f495d86bb0e66198c31688bd1182244447b88c7105e193417e82c680d71b2c022806b2065243e38385610e6d01ae4fd877d13061bfc03c806b003a09ac03a80190896038c4aa8def0cc618b448788bc9bdf27ec035801f008a01ec399870713b6128c0648eb092471a0438187328c0711343e343899406180c4918389124324844c1844113692486365876125950e267208a030c06248c365876100ea00dc00c806b0f0610f44908983141626d422c8417053a0d7407183ef1bde215c48888bd108618bc3168389071a12e40bb82812351248e020804506de0a941798923081e39044c189311e32383a720c7c71415383e0218041008a3902491c075003201ac22583fd01c6010c02080451fa63c8c75b8e4512463ea2301ca030d961d8470787c71416260c30189b5082e0a741ae8441258d180e020806b003a011403c836f054a103c17789311cd21a04392826b231e0f043c886030ea139a61b7840f130639a478cc445034e2552788c7a51dff46c49304e6d9cda424a444c8e1111139b6314908e9cd3010c0208e690c523d2473681bb200139a60218041008e3d147fd81bb1cd1383e707868113f610f450186cb0ec2260c77f89830df610f43658041008a0a9422682f3141610443be87ab8f563c16480890f9222243c3df4e319c4238c40da8f9c9c4306bc0dd8e209c6b010c02080471e2238d40da8fa09dff4b244da4923836a073c4914e0f887a280c36587611dfe4b2c0208045054a0bcc1fe89312586010c7078f1903623c1277fc43d14061b2c3b08eff259726d44c192c9882e0a741ae92c787de45d68ba8856a58b16bc3a84eff8c52010402282a505e60ff44988eff258704ec4f14eff8086011c7078f1103623bfa960c61f23453f3e48d91fe9e3f01dc03a844b0431390678f8fcf0376390295fc433205d4af61b78449257710ec20352b9808201141a282a105dd3ad63b68eb4a5371aec39b4eb5808601141b383d9074d3ace94d80689d633ac475a86491d6502ce034929b01653a9638385610e6138ae03a8079069d37be7158041008a37bc07b8ea49c5701040228e2a9c1f010c02080471c1e18a47044e2b81e203bc71552b78e06197295ac5e50f2d232646488f7110d4ace1b783c0a5631dac345863c9187238446152af8dee192a3edc8ef0fb601a240fc893041e)) (q (ReplayFast.packedGroup 6 0x31daa1cd2e90b714d463b09350a86f1df48ff91e3255d50d63a785b886130a74184515989824562a19c899122950c616d824ea85f1064555542da85a104c20a8a94a85b2ef420f8ab6a8570c54083834e9027108c54a41e3887e0a740f1881307e550a624385aca84f1094a12c6d30f51508e0c6814aa8430a9420541c981560722454c36f1151507e8e387a6a83b170c09d941b8afe165aa0cc10b0189505e08280e8a82b1c341338660a82704f4a08c7f91005503e38686bea81b1bfc3df4ea983b23aa2a05c77108560da43d986b70819502609d838a91bf14f492688df110621da9d6c5c30afe17d43b3813b2759501e13d923ea80b1d543d35403884a4c763af931ca7df0dbc22693ef241d50062e18616a7871b349e153ff8fd21ff29fec07d06ad22a622482ab081d0d961b287d68bbb22a42ee4c3f8dfe30fa9fdc7770f754fe63b48796a7ef1b9c21687b2a7eb09a41e453f38da21ea29f8c12902d14c661ec9318a7df1aec20753ed8dce1eca9e7c76d279d4fae37f8c18a7d308d42378644a7cf1ddc9db51ad8dfe46b2931c70d24c54f9626986a2a7c704ec59153e1888a1eea9eec44527b94f7e20b8e68a7bb1bfc3de531986ce4c629edc75f0f4d4f663b887b2a7af0f2c1e153d58ed21e6a9e9c77911d14f461b8826aa79f0f643cd53cd86ce0f641d153cb85420bc29e4c2a106594f1e3b98750a78b0a8435f4be98d961b4c5f453c388e618ba9e0c24b07514efe3b6879aa77b0ffc3a853bb840e2b329dcd2030d7d0f4e41d884f07a54c7e3b9931ea76f1e8c8e387baa76b225c48953b389ba4dae386936aa7631b849d7c7730c794eb62cb93ab912e228a9d4c6d30f454e9e2e5878aa6731d8499c53a58b8a169a9d1c5c50b254e86125863ea73f0da4204539d8562102a9cdc4230ec21e9a431c8630ff604f29ccc7550ebe36aa920d24104194e5e04380830bf54e56064870125a917d62bf85f4a7271af41784c8582161442627cc4f190a10546614c4f884610746275297832217ec040822091f71f4c47d433fa52e0cfa9c8c49b00694e3e03e857aa71b0da41d24f959f2a074c77042e785ce1afa999c57f26654e2e12593898dc619129c3c7150d7d4e162bf8592a7071dfc2e187bb270344c430b537f888623829bec2a5080d4dee3af85c30f4e240c30b437d91262264474859706fa1e2a9bcc6cb26ef1d743d15375813603aa9b9c2a5233d4dc604a8870a6df063c044536d82763d320e2c80d03894dae24f852ea6d31d7c3bf85c326cf22c430b53658ea24d8e232847ca6c31c2c3e0535fa38e1eda458c8b311621f3c880910ca6bb1d8c2bf85931136225446188910c5616949adc663090e196a9acc6630b821e1a9abd1c70f494d56387865aa6a708b412653518276108c2cd87a5269f2274485534d88c212829a5d3070a7a4a9e953890aa6931e9492d83f0a68f21f444d534583324c029a1c4d30cb54d06330865b05121a8a343c5ed0d0e1e5a99fc1cd1f0d4cf62c284930bc616da99dc5911eb94ce621187a4a66f1d7c9835335840e405a999c5c50b494cc64778787265f228447852cd89a6438a348c691259911ee370847b0c79239e4738912a62b1b7c98a532d8132038a995c769252a134c3cd53298f9e23ca8fac4d723e94c9e0c985faa64b1d5c3338788907f20fc3ec5323813203aa990c667249f1b34927531f84960e8a8bbd17721ed4c7636987a4a63700b407153198eda0e9298bc8010f994c563b7863ca6270264928531181320392987c12903594c3638987c0a61718ac984c593113a2312983c6d10f454c1629e88dea6030a7498053038b8a43ca980c41d0f4a4bfe92d83f2a5fb042407452f78dca1eca97ac5cb21e54b26089821aa54f1f4c30a51f5853a10748fa52999d5e075474c52958ed21e62942c2930d3949be3ac85d10f0d493e239862aa373172c3c351af8e221f028d5c57f110f221c45285a4a30b041c07445318d7214c28bbd08b0f0a43ca8acc461094945063e587cca24f17143c350f9809e4bda059c0390165388638091b892231d948a0490580a24bd247fc06f259123f6010929491ef4a3c93748f580824612477c781249d23b637f91ae91d7015c8ac47d18daa1f42470c41d224d237e37c90f891af06f471048d580964a62469c055254d23361489284918f014c8d5400184ee000245fc18b22ed04f601d813c847b00f411e4477807e11da23ac03f08e902c601c80b0815b00e405640af807202ba0aac04b02a9054e025815282af012c0ab4151809605420a0c03b0281032e02480ca819f012406740cd8092033212dc04d04b509660268258827f00ec09f4491809e1242247c04f091d225e48288969177241445f48a19222231a448c9111141204648888109053235c41447e991ae1fa241ec8d710791fce46b87f290e7235c448486b91ae21ca00bc8ef002d209e4778826900b23bc40247fb91de1fea424c86b109120ce4358832901f21ac407489d9176227243fc8bb10fd205645d8814901b22ec40648c191c2234a457c8e111bd226647b88f4908b23dc422489391ee2262437c8f7118121a6434886e90eb21a4466486d90d2224a433c86910e921964578866907f22bc41f482b915e20aa1b2c8ff06c9210647f886c8f9723f43e547e191fa21923a4c8ed0e911f7e47587488d63) (q (ReplayFast.packedGroup 6 0x9ac01580e6aba30e6cac948d791ae37e40d98e04ab9f0bb4179810d017d57360838357062a0c4c1e055cb88862ce26cec6691b3957261c181770279571e0b695c5823205423fed23f0ffa04faae1c1030122038aacdd59b04195706022804105e556fe0c685faab7b05141d254a1810a5282addc3a52b730f0ca4ac18129291f7628580be844b08943ee5479831651da3fcc7f928f156de083831506ad56d6010806d017d56ce04880e6ab63064c26285faab5f230442e83f4ab5b01fc03e83e2ab57021404383e2aae303f4ab855a98cd2346a8e9c6c323a507be0c181ef0431569e0c4814aab4b0fc4ad1c1c3101a217a6d2c6651a59367e6cf86651b4956863328d26ab3f19a43368b12ab3b048c0a4559b902e20040a8559981ae14d29ddd3bb16b5565e14782eea6171b34239930aab2b1f940564b15962a2c7c3328b18ab27062c0a55591840e2d42430c44110c239a2ac7c4cb090152be08794aeaae31f6cab8483f907e0ceaac6c3ab0651562e0878572ab1309ac1e25587851a0942ac2c3450e65560e04280830d39560603f8222aaff04542bc53a18de21ddc3dc52398ee64e822eec4c7247105561f187830bba05528c4c7d910a64622abec6b30d6e0cb2abdc1870b6655e626285f6a4730a2491c557788c21202abac4e70a6955ce2da8750aae3206c108556f9d120e14765556d84520932ab5c10d10e155a61b783c2aacf0dd41578406aacb1914147863caac71ba41795561831a050aa79c75729e540b6732902d057e418aaafc10d022a1442642c1131909538e2e8877729c6185aaaec10526591cb639687270d7d556e0298051040555660d391ef2aaf069caaa840ea3df1d3c8f755558d7a0abc15890fcaaa7044495f555188e6541aaa7c4dd0ab24daaa73d4e711e155361468252aa971bf49af55139242248caa482852a254fde3b493f6aa931c0c3408730aa8f1b649abc42b27b11cee9ab87b68e731cec3598738aa8b1b6c2b48730aa87060c0b455418f464ca43c3553f8c961e1c24385c10b6d4cc63798669266154f638887c8aa7722844805539921222bc38e51ef8c0a13b48f755378b0a16daa9ac23f29f154ce24f85b6aa63099c1e242138fb6084aa97c6e305e154b626b8516aa5748340d386bd081d54a63368786aa4f11343e1533ba1ae4cec8795525a202494aa91c4e1221154860d39456aa3f139c297551d85160d3aa8dc1a70be120e607c833b015a1f9441c5519a9e21e1aa8bc7872a2b4cbc3255513822a0d3aa88c89911b9543e33e87030e6154363c28592aa174d8c23e84610b6d5426a8284faaa0f18ac279950590fe231289ac485099a44d2a81c4cd0909540633f879ca9ff123497c89171112145aa7ec3cb0b821e6aa7dc6f10d8e152438e54bb85360fba9bbc66306661c7a8e9c6f10eee19b48e987b897ff1b149bb86c529761ea43d1841d0ebe2ffaa75d4eb122d52ee36294bb08221ea2a7cc36922860e8c0c58144a9771b143d487a3273610943a9873d17ee2ec436286f1054a467c21e87b9122e22bca5d86630e3e0ccc60a94f784961b8c17654bba976092c60a54bba976305245dc8bb11b553d6a248914a9e719b431554f1917623ca964c191259153be17a82f1047e0a9c01a54ed883a1ea2a75c8af0e3d53a61ec919aa9cf44043db54e58ec2105c3d254e3a2621edaa70c18d0be54e8637193a0a3a7474c38e54df8ebe1e8aa6ed4d9030e05a42d883bb29ad536e22c8168a9b304ac09694d78f1e1d420adc02f0052056ca1c54d5824a52f2a69c4a50942464ca0754d1825a04ac3a854cf8122040c43880bf28c6038c433c4dd0e2a527a3fac8670fe953363878328a99700ac08281ed04c6038aa64c10503d20862a63c1870b6605a20a0c1190281531635986b90a21530e330869ca983143c28286be903f03fc40f8550a97f0dd4157840c8fff04f41e688530ffd52f60c48144a9771b8c31f54b98c1610e2a5bc7290e461afa29bc7730c8914c62988536a96b184c8794869a61a0d5a3f5c8690fd552ce22c87c4a96304542bd54af8a1615eaa56c087010617ca9fec08327f952ae0a8801104b152a69868350a94f0d5c14882930f3d52960c78222a947131c25351b18e2246c2a50c0810445116e389845b0f91527e37493c4a93b06442fc549b8e3643daa4cc08700fe15e2a4bc66508ed52560908144a927042c95f549188b208728ebc6c523ad523e1b383c0a38b059c8e2920aa91b1c3c134865ca9171ad435e82eca9130a5426987950d45521e29380e6a90b04bc3a854838e1a1972a40c3670ea151fe1168250a8fb18d4128547b8a4e129aa3cc13d001602b2a3bc123028951d61d88750a8e70ef43a854718c6e1202a37c4a30cfa15e2a36c093017d1fbe04580cd015e1f943f7546b827a50440a9546986e600d2a33c4610b7d519624f85590d41033e04580ce8fc7202c3f154638122040c072525fa202455492f54619182217448b925ea8bf1ee4a2ed12307dd516e04a9459821e02faa2bc4e70c0951561458250a3af475c3d15453851a093a922c0472489514631b8484a89f31945ea8413193951362c285b8a897225c479544991321e22a23c0f301e23f82a22c08f0199510e07f80f51d4d510601d803f007a3c82a1fc591158550f62e185cb19f550eea1d8c890ece36c2a1dc7590eb6) (ReplayFast.packedGroup 6 0x1942b87c36f115216140d5858b11ee098c01a55bd8db61c1c26e92550a5e57dcabb8510a43f1c5490f444f8556113c20754f99cce3ee4a29c0930185450e1b494f90246450ca2983a4a9f30da4a7c824f01060a34ade570d852a131c351570b8dba1cdab84c367047e5bdab83c2692dbe0f241e080312e0b06140b4570384d252341e0866307961e229bbc70f06524ddc32e57018cc61c7ab7fc2ab233d5bf606b8530adf74c8c075809b081904860908168adf3138436d92daadef0aa41318232adeb0ccc39c56f38d961d7431651f38e9e0db48f98604ade3099c11956ef89c24742b76c23f04655bae3838534add319b4a7a93a0ad970a5435154eb8de21b0c9d0866d29d5483e90786bb2d954966387948d04d2198c92c42ed8e120a841a286dd06520eac17656c592021ab4b6256e78bca5b962c29144adc70a948944def9bde2482b70c2a10dba1afab6fc21f291a5b7626384a091731b7427388b8aac70dbc20654558dd2558ca2a82f0adb700ac15195ceadb350cc9d042c788420a6419a912b058e20cc48656d78f3e188c39c52938ada4a4aa5dd4e524b64f7a209c35d082652ea6cec66d1b390f3e0b883ce8fff05dc3ff546f898651baa32c4c728c94bb602b92eca70b1d7c9c2529f823e4a7ab2ec7772cb922462e2889082b701dc0ad54ff8dfa53fa941c053250557a60bb95e8abcf03e4af355d3820e574a3f7c0ef0fdd50be209942e9027108440953258ef24c92b6ac4cb0bed5ae608696b8ad17131cb45547d851e51f2b2dc4e32cb50e3e146838eac03132cb0054f38d8653caa47c3d9291d23be37c88eeaa1f1b5ca8740cf81de033aa18c28b2861511e07a9446a8870404a214be98d8a2fa287fc77d21fd23560b688d4a55f1df495748d3850a234a45fc043117d5ace08196b2abef0244afb56d3831251daaeac1072ba95b460248ee4aaef1304abb55b3820656cab67c4592a794e2e3b9938aa69b13049a651a5898246928cac04523295b3638a80e106613b260e98ec8ad971134894568986da5a22799c1bb1e65140ea4f850305dd5b261a293caad8f499448687a6ad8b45541f7447b8d1a11ea9ecc42f27b15b0eb15865aad8310f43e456bf8d4a1aa4a2f56bd8a161cda28fc0c90e0211143df8917106a222418586af0a3d5aee26985faa4f30a4493c56b985160b6c1ac56b785160932b25c2930d4557460c595d0890311f4b258480ad6b043c06255d1aba2581ab59c09128c61c5407156b18e2a4cb2b57c08701020d5ab56c76b0c7d5aae38383568fd71fac23b56a98e0e1cd4b53c6b50a6951462669450ad4b1b7439a56a3821a598ab50c10726595a7e35d86bd0a715a760898222ad37043c285946cad3320641065697849e00cca38569588c611f241ec83d10395a4e08992bea2db0a4c8b656918142027c35f568f89de58aab46c1130af55a2e329852509455a261b58034ad0f194c35f5685821215cab41c70709ba1b6c35f5681a1fa59fe0d48034a507060c941567d861e59ee0838904acf3135c2795677a3aa1c82b3ac4c3094559ce38986be865f062410c4327865e1aec19356718cfe5232b37c91b0f7959b60648e971dc2168c76d566b848208cab34d10308c21d441ba8034accf041498856658e9a0f0ab31c09310e14cc63c085c5266159863a79556acbf1b14a72565d8eaa1ceab2dc0b92cb30a9c05156579dc243a428a90e0acab1c0c32d5653a2024be2b28c48d0cce46fa09fc119027d22b691f88ad0bbd464e29891592c56464c3868534ac9f1b5c31f43cf879e57140a854858942520c252413182625212b26c08b2c9956060419580ac9b03bc057564b8dc218fab24c4b9247d591e01f84b5247d59162628088ac871e4c09256418986149c250563f83960862b1ed23f103a083a3eec10f0fb958ee0da808d01f63accb1355dd870a577217ac61f032217ea175c2eb0d6e0bd2b1cc379079958de0c895f484234a24108563583265832b19c1b52c4958c62668480ac5f131c252562d83261e5426985f6a343042c05f413d827a468410653c786ce4f1ab15c461098211f2b14c4cb0be5589e07d84f1015d589604680aea53f05bc0e6929f02a5588e14a8088ac430414110561f82e20a040a883d12b8b214c404413f82da04fcae2561d83ce4fc2b0dc08b01de0332b0cc68b0dae1ccab0bd4d102d148f6106923d07a158561dd8750ac27131425056118122040c05f560f83e657e21d6c3ad0ea125be147917c92db25bc4b68088ac1b0a541f1560b82465762b04c019004202228ccd1990289581e09281448ff31f943fc560580fa02042fd5603801602ba8ccd19902495806286847c871f0e3c1285187872a461aaffc095012e1afaa38c4cd28e155b6141956cabfb0764a2247fd807605e425d87fcabf707dc99655f9830e4fc2afbc10310e157d6020810b0111148e29185290d7d22463bd857f0eb21e2c47888910b5157ce3aa87a4abe3119424155ef8dae3a92af6c52b0a5a1afa187c30f06321afaaf5c4ef017d57a608d83850279579e15f80b0859b00cc24d826a858b0b1435482ccabcb18d41d555e3809a57863ec95df90a60f32aeec2790799576e25384a9010200b407355d9831a05128b1c08122c5575e135802b01c5504614a828d0c7d04fea08813eabab026c18780e6a2db04548b655d38626)))) (q (q (ReplayFast.packedGroup 6 0x614c68c585d85021ffac2dc6dd05e1616637b8650b0af1104a065853b0a6615622687c4b0a71d643e2843d08b2115c6498d17158e2d54609841d03320a7497f87a6b0a30d7414e83f484931dcc12483a6a31309f48c4584f883a1e9ac26c77b0b8a15fc45288990b4a4d6c893584b88364c72b63c4172d8d61261ae916b29c9611e36188c0aba70a14ae95845887e52eac21c10501c92fa65f487a2ab171b9c1508709068a5e149e287330e6e13ac27684d12b1615cca3482ef02121d44af2832aa8d30dc4a3457ebafd62452c20c3672eb64c7c9e0803107ae0512c1fd503090a132439a583d8d724422b8fd7612e3d60ee1c88750aecf1614ad856c3808a010c1d455b18ee2520297dc58502ce06068e491b52b6216e2090c18102411f2e38187caa2a721f446186cd2ece4bea124c249048609aa410c45522a51f2e33e96c30c790d861b183610f96208411e42ed88aa0bb2c1cd503090a1324398583782165292c1ac2a10dba0d14b94444f834e113ac19c0e124a930a637f8c28b0631bc436287aa9e0b1bfc782582f82763c6ac16c70923054cbe3339325265e43fa614c6fd18515b1eb638e68a83f507c3dc52258e124892c15d0a5213216447a15829811603bc05856e18e125b82c13c4cb0bf5609626385bcb04756cc0fd5821850a0d3ac0fd6912f3d607609d8f42b0371c4c8c141e38332078ac0cc4590f8d5f962ac97e4afbf5f7c207581788021afac0ac67d0e69604e2ac84dd0a21602e0a6980ab0231324242580f88b21f22c06c42d2dc5602e1e5919aa82704640b69412b0130e8cae883a8b00f070470c5805ac0a4afabfdd7fb0c355de6b5d84d32ef1600e385865aa78b1b9c9e2580189961212bffd1612cf15ff62398592aff722bc45b57f98ede1b7c3225761808e0114322571fae3e5d82bfbc4590f855fd622c95ab82ce0802993d5ab264d5fce11a838caed315fcbb453a58afe4e92bf8d72504c647c2bf7c2ab0e120d1497092b9089222a4194826323e25b82bf6c22905dd5fae44985928b1305942c48132aa1b493c239950cafd319f4a4657e78b8a449cbe28592afcb137438386db0a5e4954abb8511017202ec07153af8dae4ebabf1d1f30ea15f862259558afbf0a9421d51f386d647cabeec70d0cb55f6eb448750afb31d7cbebc57f2ee55f5638d90b8afa71794a2657d1829a09541e456f780560dc4b7b826304561ae42739724a6ef5254a74426584ca4ddabe7c76d07b21e72be6c5c107961e72be5c6e10a215f262399678af8f1c5429a5211834e4842be2c66308de18f2be1c4b711595cf62ab973caf830da422757bf82ee165abdec4d711815eee91c8436a3eb1b4438091f4af73092c21b57b78f0e163ca7957b58cc65232bd9c05500ae1982414c6bd05dd096612c8829100d5ec6043826a911b22342a857af834e4fbabd6c22907895eae114826aaf531bbc33487790c995e9e370863ca827504c0a857a5807600fc2cd4c058cd21de43c44c018dc219025fecbfd1802498c60257a3824a0522bd0c53f2cf15e7e09881acaf3b139c90f53cd8eda4f32bcdc45527e95e660ae8194af2f035408b57958d9e18aabc9c7790c9548de0ff81fd01aa48dabc8c5932f1f22743ef578d8df22302bc5c5850ea15e2637c88ceaf0f00cc23c9712a24f1d6489357358eb25cd29d1c57f27455dde3799776af0b1c5427386beaf0711cca79578184d20f02a25c53708de512ab86c26907893fc6a46970d043d3cee7f881bb1e755dfe0f58218aefb1c54297544b8eb218fc1d38663026a512a893c77b224d5dee3ac83cb07261e2c29b88f308de225c2c9577981061a8aa25d44b0b3121964328808aeef14fc38e57758de619b436184730a7e53cc45d871caee71e04474577184aa5dbe1e583c0aedb198c91c56ed86d65bb2bb5c70b0cb95da62e28596aecf0a5c460574d8e225d32bb2c4cb08f95bb615196ecae9b1374ba645038542118c37482a12716092c28144638dc64e2c231975aaec7011402082eaaec314dc266863eaebf00b401881acaebb4e2c91c93c708ca13329d2c77b27495d6e9c59239099b133423e53c18ee64f028c0c6db23015d662149118aeaf56b48bf4faf81561b541644f2f89ae13ea726cf2f1f5e06d472657558daa2302ba9c291069d3dee7bf81d31d993b267f58ec91ef55d4671c81c11e2d5d3e1528369085210329b9c42926e5489e3799226ae9b155c29a440b8556102aba5d55523de1032ba4c66d1bc15d1e9fe972aae8b57fc05f5743837a06fc7015741ab9e024c179573f885a4872b9ec4dd243d118e23186beae770434062573988c6120ab8fc24300694466224911890db5c4cb8f847c80d301a44368550ae6f02040428218ae6b1dec2e2878aae67015c24e8034ae630a1c13553438bee55e49a15515aa2a1e226f2c6651bc95cbe19483270e2a4c42b96c18702d15cae0888218a99b09a4a66572985e258449e4572780a601441005565ac5618f42639564a897512c3c353e3a7c6321a914c40f0ea204c40d59228ae4b0ca49288330ae47098c1935565aaca1a8431e57218bee061c0c983c6ae3f5c4c04384cd2e3d47de8fb826aae3f093431f571d8d920b22b8dd1f7221f18fc8878644ae33020c1438145074d4cc63ac9330ae2f55548f7840eae2b03840ff57138c8a559412657119196) (q (ReplayFast.packedGroup 6 0x4ee638393b8af7b1b44bde58b78d9a2302c5ac19728ad230637f829d118162ce11f96daa7d34fa488e55298eae54a2c58c6fd29c562be36e84e70e0e15844878ea50a5e0d2c8be572985425ca29ecc6e727b162a629e98a922a162b61508709068a0ca28a7c0ab0daa453ac55c66911dd62a60d88618b14f182467958a5893e16fac51c5430c29628637e87be8d071bfc341589f9e863c6c0d981bf1e0e51b4708485f85420caa0e2c1c510bd2fe620a8bf8b13b5d7c25142dd859e0b7435f4c2f837238ea341c6fd185d125e3418703092e196abc8c4732f21626e24385a8b1331c34297552f854a54bac4bc3a1292a16e2c46c893311962563b98c28b12703247684c298eb230a2c48c41f311f0a6419a8faea5ff1074c27819925fd62360de9768b07b60f43e0571f854a0d3ab8ec7732e3d1f5614e841901560cd41f787d52e39622eb5f87aab113194c2df5887826a0e82c42c7152789620e8aa8e68b1034c8c772587fa38e4de21c5c13b082a0e2a91dd323247561e636e8732ab7b1c0cade53578eb211cc9ab5877ae661982bb4c7592ed161c636287a2b0d345ac9bc5841893211b2bf5c9150f7d5f9e01781aca6b7135c38e935b0a2d5c46b8888a6aef71614baad7550c0909961548264aecf5844177575589c2183aadec6d730d154662688572a9ef0a74c2953578cda5464a794377ab3a05241bb8408a6430a6c93fc4d72ea944963ac93208303059c3a5874d030123863bb92348fa31bc48ef45998ab256f21bdc8e106f616643e88d010cda449c93f88f886f723843e885992ece4494378877718b60dec3db5125a6ae16643e888e11a3253dc89255579e8656747dc5419a32a0f129abc7d10b3223845638d19261a304c14e976718b610541ae9125087a0fbc42e927f91865e0cc3b5125aa7a338cbba9876985315fcbf34749812646822ccc8e118521b9c3e88719158e343c9ab941918b604ec20a835d0b3234643bb86f1224a182ca2f8b5519a2304c150978519c615c429f8f5724fe508cb728d008b332384a0c8c5b06ba2b1c20a813b0ede1b9c3e887190eb21e0caab8d010afe17143bd874911ca212444a838d27d21662aabc76f0dce16143a8860b0f8a4d841dd95650b7d5066217860b308130a6614935791c21e0c5638d0f19261dbc36f98751a020d542e2935718b604ec3b797a31eb130a61f288e11a1e30a4218916e98532f2c56388e10dbe1dbc3c183672ece34041aa857f0b8a1dec614860b28323342614d16f11c11f46bbd98710fa21ddc4708d1319261b64aab980d117210b4bf7844b19c6304c6148b5527c2245cbf58cd109ae454abf5c60b11c1555e4708ac7179661e41b7877711c21d642159767223234043058c130afe1714668955708e65faac3ec6fd22495bd620a84191771562e05584730d9e5bd23e8c77711c227c44fa8d13158e1b643e893d918b604ec20a835d0c1649fc68085852b16517c60947d191c22b1c1f2875917961f4420c829b0d9e10c43058cd108e602acbb38d010afe17142c9889b2deb230c43e8831249e13f47d786630a765bd2c3dc70330991f465e58ac7083223843e8987998b645c4c3bc60b19a11f465e58ac70c4e0d9c3b8860b19a211cc05587d1046a0e8c1d483d7028a00c401484830186397ac38cd1324623462be2c77b24fd5deec3888e11a262b1c68786d90ede5dec649842b06de61d462d8d010276180c68c877b2f8a245497c955719c6304c2739224af8b17142bf875911262264be28598aef7238468989f513e210441f292311a32182cbbd8c5b086261dc60996e10bfa562ac3bc35d0eee517abbdcd1311c21dbc9188d190c1633443bb86d9158e1e0c1b39767085e34041aa8bcb0afe1714a0cc0ab2831512e8fb83c4a83339f4bbd94532832512c7e39013073a06bc7ad545f88821bfc14e945eaf8b5f1489358758b0a44caaabc6ff13ea27c43dc843d088a555ac39d691035944960cc8443224a1ee2c38d87111c149fe3ac857f0b8a239493f5871a2de343a1bdc66d0d861ddc3ac8917122a5edc46188990c5a0dec3c4586f90e62142bdbc66d0eee1d6448b891511862264bdb88e8b0db487c35e832cb0d746541e358698cfa1ccac29c70109ae233aa7bc44d192523864708d16a5f7038410048e1b0a61d6497d843d11c2112468c8c130eee1bfc3dc89130f9e53dc62d939b158d53de9838cd109c22b1ca0193790f461e9c5e58d0f0d8a104415291cb247253dc3928d129e0b1aec17848e1a5f6614c3ac8d190eee238421e8c9316aa2b1c22a984f1e0a304ac33c53b0a35555eaab8b54b0cb04ec9e3585f8dae18f2adcc6dd05dd553e13183c0aa571d3ca3484eb0c094f1e48388930b2d4bee3c192fb06aa4c0c68052fba78e4bec1b7952b16a911e623c846ca5f74f1c97d8c9316aa2b1c62d8435083a5b9409d94231e854bee3c1836725f62d529e3d85f11c24f1caa784452b72183c609911910ce10eaadcc777158e316c671954b2735553e47093c706de2b1c62d813b1e965744adc53c791c20dbc2c2985f0eee1d649b993c717962b1c68786d32806242448088cb22026184671860f2266553c2228c13223248641cb8d110782095487f554fa4024e84688954f1a252386649985f08862384563586384c65c92c30c6fd0f6d43fe33390fea6b3498c9ac9532b0bf) (ReplayFast.packedGroup 6 0x53d43b997f7266e1d4cca282b50f461b14ca059459592500c5e6594388221e9ac9fc449223262c61cb8d1aafef5fdc60a877713f21d4c3a6890711321124b81585da5f2613448a57f7982a1ddca7a89f90ee61db43a9874d192a09a4bfb97031a3623cc7f887cf315a612c5e657f78eee1d4c21e860719a61b449db5781898e0a3c35152778d8a537a60ad2770ee632543b994f5328a27e43e19781087a1d4c5ab930d182a0a7497f8ac8af0327e4bfb9944a4ef6514a9389f89b9f101496d9741047e47c21b1c5d1120e2404449889922aa0fdc3a3874506c6165c937985d0f15346e3a697808e571cac35f49f993f2650a589c25511d927e65898dcf1a360deca7a87731dfe32544fc93370c0e334a4fcc9f713f21bfc3bb890122021ee422297e116ad3bfe37f829d0882107477f984e9b9f373cca24d7f8e96451268dcdcf0ee6348c589877329ea346c37d877924ee325422087b912261f3c6bf52778ee62c4c68d9277087a11145ab89f913ee556293bd4f50ea61744aa087730ee248045648d1d24ee22e4ba78ce5034e62c41038b56b27700ec01f859cb27312642df4dcf962653d43b987530e96346c3bc86fb0f821c143888d1d19ca19a49988d031b9e16dc2e095409b9f1b1424399390c9535fec278ac8997b185c30a817b01fe578265dd329266d300e0648ee696271dcc60a930d162665125dfc6db24492c4e601837b327a2efc21e94f50ee611245648cbb192e613c4809101162532ee8ff89130f9e613c64a4bbfb27a53d4601837b0ee61d4c3a6993b1afe2efc88b84110f4e240488091ff1a352efe3a98cbb24021b1436886d3197a328c3848bbe9aff53d43b98b1312261f3cc2793370c0e2b6a589c7770ea64e848ff87b91b9e1ab437e8d7f09ce158490f8b9525fe2c4ac9dd93b327d650e3b98ac8b27764f4a7a8c0306f61d34c9d9943222e10443bb87532a961e9aca1c6f729ea1dcc64a86071592334c20e86d12cb964ee3b98ce50dee64f43bb87733276110c64a94f50ee61dc43a9874d26e6445c93b84110e7564ee3a9877329ea64f4601837b09ce64ec1508b572f3a63942b0848717d2242446592af0cd23472c9dc7530ee653d45ab979d2d9a158412a993b1a3964f63b98c14873f1d342b087072aea442c24c8099025207cc0d680352ace0abc1cf823298071dccc9e8c149547300cc278aa2b27b64f4c9f9943328b1dcc69159438ea653d42e895410ee6494c48987cf266e4ea4ca04bbfa3062efaca0cbcd1a3a60b4669593f8ee6346ac9ec773261a3052aa0c7790d8a19a4aa0593b8d8a5ea4c9cd53b0f455be6b7c860eb26f121c12a9858b0171d4c45288990b4e602c3c554f58ee21dcc6904a9d866a2a728c4c77729ea2382618c6f30dea30c26cfc101231136766ce8d9eb26b33e467a866d19f564ce33486651bad64b63b5992cb2634404c50592f8d161ce215dc2bb09f564b63829266b25715242bb41e1829a07829b3c75f0ba21ddc9b3530f81324c3ac94c4c50949649e04c81aca4cf1b5c345961925ba1a4439892670f3164963bb86c5276d588e2689622b2473b940e98f96b243139cc72591f8a7a44f2c8ec5430d8a185448187a2b237038490f915d0aba1292c8cc7770f6d645e09d84731e9d5fce24391b4a4130aa4bc251c5845e0f12410d1c7266d124e0b3871501c2115441082012fe64714131825f322e50e490485b9013e124c3a7832d119a0f0ac8bc19101121314c36c4cf0a61471622a91c524165b3424c82ad28d15fce070871502260444c3654ab82765fca413c49f2ac908961378224900b201441394aab22b022c065591385be5a8ab55c5ff0ea159ee083967b2d5603a2c88c7930b621d42c87c189028521b6016802b10d964363318640a70f00a403e8146a2cb0aac9c3463f81561b5c3b9867d0c7a18fc237823522c9642eb799909a5564de2c83d6b52f3964161a282eeaecf1c2415083452ece0caac7ac6db31e9613e3af984eaf0f1b84bc356eb8ac25baa0adc06f02b5605636b9814b1431dfcc5053c38ec64f0ac2cc77d30b1604e36d9812a49f1d8c92756f186e25bc21c7c22d071d640e8be808900a214c20aac17302a90df63ad837cacd3015cb3455e3807a578ac80c07f0d4563fe36d8732b1fb11cc9c245038e120d1428158fb98be34a49ec8bceb1f310f41f858f7899e15cac7ac5690e6d63ceafb9159302563c62ac852eb1bf0214c6f58ef83761fbac76c949042563ae027804b0b51636ec6d9378b1d31b7cbb0487990f21852c71c47331c553c6333912529e249bac6dc66731b5639e2c284e72a6618749b558e581c24572bffc4d72ffd638e29e967897df374c5f79239190563863b9836b2f155446361866d2a525444c6e58df80fa15d2c6ec6f30a861c72934c6ef0e39234614e87010d9a4e5426b88d0906f1c2c32e980304aa121c185851d24d220dac6dd32924dd636623786632629635e5d18669174d63566308bf7066a2edac69cd230cda34c2a35c11928d5634689098cf853a0fba913c6c7244d53e605594f8b19b107454a58cbaa662b2ac64c46108fd631e33195858dba1c24ac258c581ae045ac61c5430e4163062a486c70e4162fe378871cb17b1b1c5ee527f8dfa49fa6a6d8b71a9962ee3879182aa5b14f4a9658158e066052c5cc6d10d962b6a41ec83d0419))) (q (ReplayFast.packedGroup 6 0x4dc6258181083a18443b68aa32a0906063b6993d29ea2d745b68ca30cf64de448091010eda0604ca0d2531a4d0606c9f8b6d194619ec9bc890122021db460d86ff0f7a1edc21e877f03023422c9ec76d19361db45b68137194619ec9bc890122024f7430881e10ee2306cc82c709055646043074181826e18440c057d18eda34226c6c0e11b19541642b8c1aa8371dfc58453a9a38e1ef2651d3a9194549f636594de986f5414c714a178b86506a2aac1e7233504de3b693a9026e34d2184c4410f7904de61b876d0612345200bc4fd059212f4080855524fa223c00b8583026e166a184c76d19f619ec5b68309142d454e15282f086131db466c8b6d03c219ec3b697d10612230c9e1823508e621f43658ceb17a61bf426b86dd2f7a13ec8a98297014a641460d4309918619ec927866316da20d436581e10eda1c1c2b08bd30dba5a9419983451836454c26a8308a2a71bfcc9e915286131bfc8c785351936031c2208308afa35f4433d8b6d0d9611cc46193c305762042c9ec4291182326abe8c76d118619ec9278663278611cc43e8b6d0d9607843a98ea50dba2f4cbfb97d1159d0aee43e84d7057649fabfbc6af05755f96086946cafa31094ac5574188860fca9b5c49f314a4daca0a816524055c4635e9210a4bb1ef43dd86ad24b914ae35e852b066116b6be885aca9eb1db464d54ed8dba5d3c2149740a75348c40f048b3912e22ca6aec4730d9a35729c8d7e50b314ca61528429237549a634f8738a22311bc6c24e6d8dfe1dfc2bf93e122ce245c48a88c3316e23a49e1924f09b6136413d83609b0b15fc6c24dc989ae62dc6dfc91727b936e6736902a9b571d2c2df4d9d89ce515c0f996eb1b1b49543074d858b86164a6b2c6fd09ae51826aec53d2ffd31160a682552e2216b20f0c76d03c233ea616c665174115362a684fd01f21c82551c455030107863b881e10eda34ca0f0c67b26f2078493486f10eda240488087b70efe34240f092690de2240488087bd185a10f455181818eda0602551c76d16ba10f40f092530ee61db49ee8c1b1546349a616c1e124d219ec3b68c2d188a21ec3038cd890f71b0c239887b266d312e3b68ace988b07849348c2d0eda1dc433d8c450c0e3592622c6f10d8611cc29f84d72f425ffc43b887f2202220c47192530a2e38846f08487043e312a616c6f10cf61dcc3b68771185a245c48988c30f9e311430393791aca11cc92786630cca37843868cc18cb655dc86b4c458cf61db43b893791b1930b633d876d0ee21d4c92987b70e861dfc6228d8d1b0a35ec3038d3f08e64cdc48489071186224c92785930cc61704a4696e5185a4f745be4c458eda3114c738d08988b494c3b68d2698434de433d4b1f8e1a139c3b9876d0e96127c9b59533099e4d0241bc70d0ee61db43a59533093e178c9a048118eda33aa15cc6f10f7907860f0876d19d646bc65141e198421db45ae88370eda357466082b91946181c2288dc9163e311410380c90eda36ac5b682b90e96181c6e4867b26f2240448588110fa6500430b8dbf0b82548c2dc819703c1357633d8b6d0d961db46ae854319f62b3ca6f890324d920de41b8d5d857230de3b686071a29300e33288ee906f2db4651876d180636ac41b930d186d20de2a186f30cf61dcc3b680c9087e0a746ae8663106e36726aec6cb31ba236c3e794ed15f5300e33d8b6d0d96328c3b68c031aba1bcc2a194df1212242c44488af0fa6637430a86630cca170488880c9087e0a7428e8837090e54dc6dc5111a61a306a6aecca30eda35749868c449abb1db433d8b6d0d961d4c21f9345163d308e2a194df120644f2601cb6d0cf61b2c3b694df12161f4c89e94010a86081c58f4b6d8eda1dc469942b98ee21db469982b916d92fae338883896db1db467d487ba3ba5e8215ccca3235e49a433d8c210ee61db43a9874b0f824d8435986bb0d721bb438986990c0a4c8c88882b916da3574611866518050ae636584730a7e5e84bff887b10fa21bc48493c3249e1e9411a866508220ae4ba08beaa2231db488852698eda34b2888d1af19d5328e3b68d349883493c95587a498431db4a598d34982b19949344bb58ee61db422a8aa39fe2346a50bc90926f127e608d813d82ea04f24cac70d04ce14d429780dd272121d689087cf222119ee3b687730cf6347a42ad3292e0519ee3b98cf529ea30543bb867b0d8a537c4809101246919ee33d8c1529ea285c1bd89f90ee61d4c42a870310ea4cdc9d4899518422ed4b778aa2932b53d443a875327524cdc3b9994090eb1d4c60a8777142e0dec2e8890711321e2c93788933276242c3e9867b0ee60de443a899517d30a042e88615097a32f243acc150eee285c1bd8907113249bc331948d13f121563bb8c4110aa241c44c97b524dd215699b8be93176355a33dcc150dfe285c1bd85d129ea1ddc4fc864706f21d4c9b387b711622454489861511321f3c937878b29be0a0425e817b0d8a19ec1e6887510a9285e50b8901220230543bb8ca326b31bfc3db4ca3afee64f256dc7530e964d6250bd4f50ea62b6cca18a1695b71dccca294f4942f53d499b89f90ee61d4c56d93732e9e328c50b8a150f461b043628dcf0e06355a651c77329ea2b6c4fc87532dde1c0c3d186c51a392b6ea7a8c15266e5fdc3b9860719462b6c77f8c20afef) (q (ReplayFast.packedGroup 6 0x11245c18d28802f328c00b82378d5604dc3bb877124a61edc37f8d29327e307200bc237122e230c09b818103ca0dec355867b0ee2181c00b91251a51005e65186ab0ee2357c00b8b830892309211bc137030207941bd891711861c0c303867b0ee608dc239924f0cc6330211bcca30d561dc400b993f1849005e00b8429002e1aac09b818103ca0dec33d8771046e199c5f84237826e06040f2837b122e230c355867b0ee208dc2778c38846f1b7415295c12e9e4dcca768235278628746af87031b9d005e48a86ab026e06040f2837b0eee19ec3b88b5f002e08dc331866717da61ec5f398e70a3e2f7a11bc9171186493c3038bdc802f19ec09b8777088a1b3c88382990e3224544498917106221f446186ab030207941bd87710ea62b445008a0517e219d42e98c3908e64f0c055927f09b6136411b801697e3245c4618c4a85771dc433d813703ca06041bd86ab05761aac09b818103ca0dec33d87711872245c46189152f0644946ee98e70e1a61346e042bb988e245c4618c390d9a11ccbc193c3174e362c15d80c917e26204ba74c47922e230c62397830c0e3092651c6ab0a661dc464e4857b0fe494a355c1370cf61b2c299818103ca0dec3bb875310ae328c64b8acb26f24edc4848901087a21f488093730f6e2f3c30386ab24923352651c1370cf61b2c3bb875315b62e0a5f4c4990a5d2e0e9298be91229147e38192b70cb6095428f4857826e1ddc33d86cb0ea6215c56dc43d276d215e33d8857120e4de242bc74d03ca04dc3bb867b03020dec3a9889911da5c0c42b8a3bb0fe1eda437c7cf26f1215e37e86ff181a639c6084533826e1ddc33d87530e9a14cc43786cb1e32215cb2e890712021bdc44c91010f7610f42218b2f2e062d62437c13703ca1dc40c0837b17061ed41f28a3b08ba2b6c437867b291a198c625d24f18712b6e3b88137030207941bd8b8310de19ec56d91251873181c66d4bfd8e9616da56dc7711a5128ee3b88137030207941bd8533170621bc51d867b0ee62b6c5f486072122357c1cb8473249e41fc8568785090a132c85a4be99132470c09b867b0e9a43fcbb8932495b704dc3bb877115b614cc5c1889917d228ec3df891322422d7c60e829d07e606645684be9826e1ddc3a9874d2e052b6e3b8813703ca14cc5c1889914761ddc35686f70dfa4fec476891322420fcc5f48b9117462b6c5bf4be98dee04dc3bb87710ea61d340cc8be92e062c6a5f4c6ff154d2e0e51d891527f528fe27396ea9023135cc5b45338a66204420d98cc9477110c5af48118ee214cc5ea841915a1174e3bb86630cce34a438192b7291a095460e93e1235a245c19982bd118663fc9e18cda8a6704dc0f2867b0ee20de43a9853310221ddc5af8a01140a34bc2218b3329d65ba48e985d30baa367a476c1370b8a15fcc0548118ee214cc5af8443140a280420883e5026e06040f2837b0f6a19ec3b983790ea62b443038cdb08e6204460e845d1cda37246858ced267a1214856481188e61b3436e96e1068a0a8426a948b05e208d40529509278514ce09b87770cf61d4c365841d276e110c53c41e5826e1ddc33d81e5102214cc0f28815102121563658857181d205620e8ac29023204464745339e32240488087bb08862d420f2c8110ee22e1c65981e50ee204dc2218be10eee1eec489912122722bf20f2c771170e20446598443026e28ec51f87770cf60de43a981e51b5a2ccca7596e923a605fc25d8d9e83cb1dc409b881119662e1c0c08d990eee19ec3b9876d0dba079461c93e1122a226429988551b4e199c40a813690ab1dc43b687730cf604dc0c08d99170e204465986dd03ca30e4299877727c2245444c92b70cc620563bb87b50ea61d3422e976f0f1114ce3bb93e1122e232c14e844304aa43fc47691ad1b4e031c06483330e0635cc2b087350bba14cc26a84dd1a9907963b88137102232cc5c384430eee19ec0f2826910aa369c8e186f72fd507961508771026e204465983452dc21c2436e8b8708861ddc3a9874d0656031c973873527f6198c48a8919113220543c483cb078a05345c181e490ab095413490ff1b4d20463b88cfd026e1ddc33d8bfd26f2240488092530f6e1bfc4084181830221545f48b6d17fb04dc3bb867b0ea61b2c9bc93b7120210f4222910124a6303c3a69117316233da5f4c181026e1ddc33d83790ea617445fe927d26ce22c4483820711262264c9d926f0f1624cc5f44bfd8cf604dc2e88b3310aa18443b88bfd320a18447fd8c1d0dfe538a5fec7711a5d2cce3bb88e1286654a228fc4870a3d21560c0867b10aa244c3e7937916662db25c1c19915f92db63b88cfc9667060442a89190fa6244c3e789150cf649f409b867b11321ddc93786750ce61d4c2e8878b11261dc41bc993b140a32f242ac1370eee1dc492987b70f764f74c3086a50dda110c6478c9d10aa241ca6f4855992e2264c26926f0cc652345fe4811970664fc59941e18ee22d7a0c0c67b0ee2060448987cf16be1b2ca6f8b50830304dc3bb92530f6e1eec35286ff087a04dc3b887530e9a2d645af8b51165e2154a6f41378eda2db46518c4b03024dfc5ae875316da19ec3658ca3026e312c0c0841d10ae18440f0876d0ee253d44088d8d183520466518b6d0cf64de4480910125f22042a7ad7d10ea62db433d86cb1946) (ReplayFast.packedGroup 6 0x537c00f8753120e2264893878d079600542ee461b8d7a1aec55186db02ee007c04a85110a76186c5c195d50e5e5b447418ee70376593407b8eb297070f2c00a98ff0bbb34343b9876d0e9a1d2c0b383c50bba16fa04ac6bb0db6025405e96bc95475a0cc098fcf012a02f251dc8ed0c0e005466e801f0cf60186030924e8a6719ec365801f002a04dc3a9874b188221cc6b095f30ef2241c44c91270f0e14cc6aa4a1b9436005468681670e9604dc299801f002a1d4c51d890711321e341e5919b1546115460f4aa39476241c0b380152336112c64f829d003e059c8cd843d026e23b43a58533002a1d4c44c87870e8a28ec480915507de290e20e8ad2947730844764a1d8ea61d343a5853302ce112c9eb878c943719ec3b88137002a007c89388f30f9e286c36194df1a6d286e9bc8de6803f19ec09b8667002a34ac50d801f14390e6e21f9344803f23b400f88730cf604dc33180150736154c686926319dd287600a8cfe9437007c3b8860e940b1cc439981150ae5007e33d81370cce00546958663003e196c3818a04803f007c502c137002a1dccc6947e18ef64cca00fc7732aee138433186db0e064adc8cb801f0e6a1444134955f05a6608200fc663256e138436d9197045e015c47680150cf614ec2b4801f093a28146cd8a43046e2e2457f87e124d9281633d86cb026e0dec0c092a729bd007e3b686630e064adc2ac85670942007c2b483550ad6015c09b98ff050a02241eb91769303429480981bf1cf923b63b880151a6d224608383133041120e0f496668737135c33d847309de1b2c09b93792eea154c4848907118621f4449924f224a13ecbe48663090603ec33d93c3007a04dc92786750ce611cc00a87531122434c3c29081072e0e6c84c8f4f03822b4a448c6110b82187c2ce9007037605d4c764483802a1dcc3a595772e72120c24292bd17fa370cb2a8dbc90e7005466e880990121c2cc078b4c901319ec43986cb10121d4c3e1843d19164c346059345157d21ce3b88cda90ab214cb02929701d23ab2429d011282e3b82425c66d0dea0cd48eb4809802a549c66e47e192064de23a3c5d502721672355cf3b1cbd17660c185b88baf5b948da84c511d5174e4da89831dfe24c22a9c5c5057511d63a588370ac24daa15dc473266e4d3c9c242118cce545a0f2c2c90799019ebc18061a5564cda00bc7070a5d005633d8137002e079410882bb002a1ddc51d86fd0dfe337cb9e8c0e802b04dc108867b0eee005437e8a3a802b04dc108867b002a61fc4704015842219ec9bc81370eee084448091010f6e1bfc35687bb12161f4c4838899121220c446182bb03ca13bc00b81cb0cf61dc41bc875300c200546cb8c331b1a35b200ac015274d018609b87770f6e1bfc15d8017181e337c4f189e7092633c200ac2c9002a019c02d80610bb232f2164c67504f25bca00ac6cb079a212c426885110a61f84411884110e6111c2a987872de618ac2eb803d08ea002400a87d9047a106c2e9861901fa03dc16445d3820203ec16445538ce61e1430a861701fe154a15dc137042219ec36581e509de1ddc1bc8753057623843db86fd0ba60dec0c094df26ce241c4588615113203fc3c5878702f619cc33a83cd30de154a2e9c60703c9113eaef8808857719ecc3f8210846f13848ad910884231dc409b8cfd0422342c2e281e50eda181c1aa90f284231dc467e81e5002e04dc3b686072a4606045688197034e06848798c9d2bb2581495f8f5d202e06f45519147183907963b882bb19fa19ec00b81370ee60de43a9823719da1bf40f28d0b0b8a15fcb288b331a5234bc381985c83cb33f466d84730396167cb728167236a55dc7c485c103ca0dec30f861d200a432407f816f0422055a11bc7710576005c11b85d3193a33f466d8a07140604dc33d874b089e342c0b38493314a3074694844125ae3e74892444f8ee20aec67e867b19b611cc36681370eee1d4c2e2857f16664c2c69786670e0e4d74694423785761dc466d8a071406005c3a582b5046e515cbf0945315a2327421b80ab0832399211bc7710576005c09b87770e9a33b437e91db19da1bf415a8cdb046e4c842278c9c8ba7069cba7897f13025f82299c5c122890aee09b867b0d96005c29981a70576597420885f085771bf437f82ba8a671d4c33d81370a66215c00b87770e9a174c22a928f0d564cdc4838901113223b488097030f6e27ec68286fd0926339a355c4550e9a335468d826927ea087c1e5920b029a121c4488cce8ba714cc2e98c0b19163bfc55f45d38ea619ec09b88570d961ddc3b89337276e241c480843d11da44043db86fd0dfe303460b8c1131ce183a299c67b0ea6323c299881510a914ce00b81370eee1dc43a9874d0e9611545c18cf72e0609a49fa8bb511e2482c6ce910119e24be466f423799b630745ea823719d90aee3a6874b089e069ca2b8c0c846f0a6493f41e58eee1bf43db89151232224c44c87d3327649bc3c591130ce619d450d8cbc830317441bd40178d5614cc09b818103ca0dec33d87710ea6005c3a385d3046e64fc15d42378ea61dc433d813703ca06041bd85330d56005c11b87479986238433697b72312245c48a87471186224ca868607194d174e3b980170eda1a643558533026e19ec3b885d3198619b487b45d3802e08dc15d86ab0ee2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c11e41e18a6611d400a885108ae04dc1cb81e106f619ec2a8801508b211341b18015246219ec365875316b632641cd8acc86c7005422c8137072e0dec33d806706c617563038b4c86c704dc1cb837b087a005422684570e02032409b867b0cda1b2c1cb83790ea64de442591d71212241c19c88c31126226423894f30c5a00fc1b182250baa23cc3a1952886c7232c41a867b026e0e5c03380152f520c2c1b186071011089602682248aa315449188067183114ce23a801510a2115c22c844d026e0e5c0f0837b0a6619ec09b839700ce154433d86cb0ea6181c6458b4d07362afa2a8c607181514ce00a9231235e33a223ac015026e0e5c0f0837b0cf61dc42998a071406342c694923108ea34bc6769775187114ce33d81370cce191c00a839703c20dec3b9876d0ee2342c91886990c0e186c61c847321a90d8e64b829d182d078600a87c5002a10f4226845908ae14cc0f08815168e2cbc33d8137072e193c365927d121221f4c71855106f21d4c1b181972a462d4a1b1c29d26020d8a238c4710ce618aa299c8550cf604dc1cb85330c9e00548d787c10e16339a42ac67b026e14cc1cb927d12161f4c32780150ba218542a1923126c23492299c01508ae116409b83970ba218443b687710a66144c60e80c91ff62152299c0150ee214ca41bcb7f0c9e2de240ac0150f1b46bc5a7455190e62da2299d1af19d90e5e3a98b6d0f1a20dc2998cdf12021e341cb8b6d0cf61b2c2a88c0f29ee33323c6c78d19f2214421e839716da005433d874b0e0a460414b84e10c0a065c9bc890122aa20541f948518f8a005241bd30719991e365b681370cf619b441b86cb0f1a214448488af31ba33ca428cc2116d920de3c6867b16da1b2c00a87730eda181c9188ccd19f264d429f86f30e3a21bc46d478d8cf62db436580150ea61d2c1cb8cdf28ae54f45618197087a4c049868c0e8aa34c3400a4533a35e00521cbc397191d101692d8f18873f1dec24686f904210e5ec2a801485931014aaa401f8ef646e200ac015003e33fa0f2c6cd186e493a04ac6dd2d91007e3b8801503ca2ca409b8a3b03020dec04a87710cf600540f28de70d8614cc5d7801f040e09bc6e382c91b2263742a197fa85931dcc3b68b1f0d3220dc87a426f840e449c47d940083cb19ec9bc867b0d96025400f8015026e0de43a98909120e242c46188990fa65bcc315803d08e209bc0f28a6d0c0e372c0c0878d059232f20f2c13711da1d141cf826f0cf6007c3a989071132449c04a853303ca1bcc37a860706f6060450d8411072e223c4288550911f1bcc356867b0d9600543a98c311b1264fc68d8cad087a4b1a428c76d003e00543b98b1f0d322e9458e90f5040e20de94b90188aa300543b88d7d1b7a30f4433993f086d079609b8909115e007c33d86cb03ca6374450837a83cb04dc4768743073e007c4838899224e224c48488af1186025400a867b06f21d4c47981e514ce29345158851106e06020f2c6cb0e3e1c7408096f304ee18ac238803d00c21f6c44785510ba207943c648f38baa5efc3c64851802a1dcc3b6804f14ce2934515849f24c61c34966934083cb1b2c38f871d02025bcc13b862b2c8e21440f248ed803e1d4c09b890711321e1c0c088a18c0e09ba1cfc26f0cf604dc327860706f509be33d86cb003e1d4c48488c30c5611c4b798907113222bc4658061012a005409b83791ac621cc6b087790dde479499287870e3e1c7413785d50202578a04ac01f0cf623b4030867b11da025400a813710e63584327837b073e24049bc464f8ef2636a1cfc8a1026e005404a88731ac21de45108a1f0cf623b400f87710ea61d2c4798d5526f2242448388c311325bcc3c382350b822ff42dc84870c96193c37c86fb04aa350c613839f09ce112455196e1086d23ce893886f11e5186e3b9957730022ff204ac09511d917760cc83f4812b04dc30d846f0c0e06041bd867b0bba1af436d801f0ea61b2c50d94df12161f4c5c180950a212e0e29d86148c3700543b88d37003e19ec3a9861a954704dc3a9874b0f0e1e242e083cb312d28763bc953e8bbb177400f8015026e19ec3b887530c0e34dc50dc18106f61b2ca6f8909120e230c44988992de649bc3c682350e860f2cc4385968c371b2cc84862a8bbb1dc400a8d370c0e19ec365801f0ea6104478c8909118618ac23896f3007a242c3e989071132005409b837906f60604937878d0ef20b248c0870314ce32f2299c01f026e19ec3a98a1b14760dec0c088ed0d96537c48489071216230c44988990fa6493cb79862b32761e1c893878d046a09e423784710e860f2c2cb813507421044299861b0bba28743929180943b286c51d813706f60604476867b0d96537c48587d3003e2424461924f0ea6241c449993b1132449c3c696f304f218ac23784710f0e1d0c2cb8235079604d41d084110a66186c36d8a1d0d7e14043984a1d8eda28ec00f8771026e060447690f506aa177450d87530cf61b2ca6f890711321e1c48488c32de608d43c683cb11261d0c2cb81350742104429986db0c5611bc35c87270a220b7c50e84368bbb286c09b8a3b03021d4c476801f0cf61b2ca6f890711321e1c48488c32de608d43c683cb11261d0c2cb81350742104429986db0ef200542ee87330e0634aa2eeca3b026e0604476867b0d96) (ReplayFast.packedGroup 6 0x25144bf54f580823a024a2c0ab1289266e89587a50836266a532c9db25f227a24beca6512fa26b411d990aa9e7444c8988c3291ef0aac454836f243209a4b6688f6a9e31524a9c5025858240927b7c6c50f513dae0ec8f6e9d533e7c7548f6a98471b1461154ed8ed64e22a75c6e905dd3c3623980ab1c9d3bee7028f0d03623bea79ac17b1e6946de070969f2d99273624691b693932724a2489cca95701dc03a807900f62db2a45c367073d25ee36586d312f508463ab8210a6171d8c9855479894616fa65dccbb224d4d261ae87670da24d22a35c01506ce5e2a9a4c417269151763629200a8931dbcc745401802a0d9cb6153e3a61a282a9ebc05500a61d3c1e453c180aa014435e86b906612236b26851511194e9e14484c70cae1a729cec4c131914dfe073802d0056026c04e91972f62128a9b3cc1f26bb110c5fd5345a8460054b035289839a05bcacd527da5120832864d1c724f921363669550879b432428a90c0827f164409f4065909a0f32031c06300ca4d129abc1f9062a038a9a2d34502a5123e22f848e84b309640a85345900e21ac2475341895e48fa99ec4b3247d476e08391daa53f06c494f533983625892922c29524892be657a8af9091a2b92999c16d28d54c5e0898218a5e7106c3d2459b8afe166a978c7190d394b8e0378222a27744ec46a52d78c465a4a966c1832c39086e0f3821a8b77014c02b85baa58f142c30752c1831a133c2fc52978a165ad2947c1892d39177e0f696208bb7176c0c085dea4f7023407c80aca4db206c42781772bb9496e1778430a48f1b34a8351db862a57ea8e9c18f2efd4706082917ea37307cc99651ad82324bca8a3c2e52bed20f607e883d067536963338da4a28b1c7c8ea867aa283020c10c5137820a0cba88bc19125813c467888d30a20f063c8d150ff8b4622b2521cc9f148634da620c76318814356b04887098831b2c6205099851209aa840c183043140161038ad29bcb37946ed4f9d870a1ffa7c4c6ef0de6362279dc08100fe1a72788cc1f066a2f5a768c28b049d3ace08282189cdb187c10e4e5f89a61a726e7d6051b9b133c2bc4bf18e122fc26e5d3e31b5d372635b86bb0e6537163348ba49b8303dc0ba81bb041936b638492e29b3f00548994d9b9e963cc41808e889b33121c6c54d9782225d4a6c8c4cf24f5363633d866d2892241a6c5d25323c661626c3d7df081135f60198267094535ce35996a69abf10ec88c4d5b928a107c4d74d5589724c5a6a6c6e30cfe5ab26a0c1810f1534f6a3487509a771b443aa86692a724c1a68dc6950d2e0222661c7552a81330687790e50a2a3b9265ec5850b7d32b62c280a8911f139c4474ca38e22312e26e8538988f01cc03785f2987b1c1c02b805109ba491a61bc4d729fd30ce37e9918984f4bc480c4c25898a133c2974851a43e2144c7246738e1e09a433993c498431a0432d4bf18dba0d1493a8737018e619a4b7c04512dd160e3bc94f08b031da4899427bae22483211cc6e304825b6a054c05300ae16fa053c13b0aa2242c40681c7014e02a40e1890711262424461875f0da211cc62093c326a2167413d84bf047216042c1817d22812fb61b8875097bf1b446a44bddae9647bc3d78750976b00543a8858b2a6a00d2328d53b0ca12e0e2d18f9696db278c4f3808896d302fc06286dd2bfd2ca602b9644963f0ac48f041c5883202ac0e2913695471844289853d0ae243a219ec27d067929b6ad694a494cf106c14d8441149b1bfc3b84a3b8da610943d24a1fade218d432e4a1baa4a240247dc3c103ea0f12479c1bb1cb923b6071932d273922860e78ed0911f1c4429c487389ba5f1a437c0ab1cc12156bc5910909da54aa428c4c30949212e1ae8761258d20ee3bf87be906f0ccc193462b8f0218aa412c01509da5f6a40ac0150b0a5f8a404c335244d13f68ba83f489eb13f435384f48ee74cdc95593c28ee33c443b8874128b91dc63dc873d1e211db6c7299372d9919ee36287a48ceb1d9ca5546738cc2197423396dc8c9f0a3c127464786ea0abc207462b8df2470230dc77d0e751696275846c8aa31b4499c4533a202473a23ac4292e9e0da49e09479263d11c6b5f988b2d8a1e9222bc1811b9a170c6e2439f802a011402183a6872f0054c04426f8cc25e0432e41e185065c6209bd23116b500561cf8015235e09bc22b8137072e07842e2877b002a19ec3b8880926ae0aec9188d8a84df00549b08137072e181c1bd81e10cf61d4c1bc847103c204dc1cb80150c0e0dec3b8867b08ea46bc41b8d870cce09bc5784457826e0e5c0f085c50ef6005433d87710ea648c429993570576115a299c015246204dc1cb81e10b8a1dc43a98d3b1a82550469e439f826e0e5c0f085c50afe1dec00a867b0ea60de4299847106f60e7c15d8551114a22642d287872a52121c33198032462181c6ad45518cf614cc3a986cb120e1e8a299c01524621d4c33d8137072e07842e2839f0ee215441bd8d2f2eea181c29945518ea619ec09b839703c21714289877b08ea00543b89511174e115c385984d116a2c8410394008a671dc44398d5e88eb52cc00a44718afe1dec2e286cb24fa2424483890b1186224c45288990fa611c4c9d98eb224e5cd433a8cbc88af37741cf8d8a86c71374c78423d8cda199c692400784ee0cec41d88250fb6)) (q (ReplayFast.packedGroup 6 0xe0c71f439f806e51244fb86cf0db225fc14c82b50dfe163c00c801d105a267ca00842b056626d4220925f28c223c426a8eb506ce1afc4ff839f0e060f2c99289fa905b51244fb8a61006d148601b8521082220b4a24940109b6247415a858f00ee010c02280791c5627dc1f1823b203a0e0c78e494d808601141c083831e4524c6021804520520e1c79b491d8a42104451e482d8a421044035882d280226ba416c06b0a4200dc1bc8d5a8a4301ac2908a028f170d74a2f45218a4200dca2482b50b1e0114715899f13ee18b611d90268a4325fc01b82990dfe01dc03a807900f60d84a249401085627dc49889b50882497c41688f11d6a0d9c7d789ff073e27543bb8757079618343c5818116d900de035803714061b6429093e312e514864bf80370a4250044cf89ff06ba1ddca2f84151261148601b806b1406136e36c84d98ed21eca01bc06b006e280a1b0c06b140500de4a68973006e10b420889b5133e25fc1ae945f0eee27fa12bc3851e6100de4b9842d136a01ec36c89730ed214844a694490822010402289a505de3724331860b12fe110437f829d24be22f400e80790b1e09ac4bb80370efa297c50c924f146900de4bf84410dfe0a74a30925f117a00dca06945f122e1d041ae88cb134624744d589ad09b61364316864d04ae0d824d2c97f053a110403d86d90ed21484a2484110dfe010402382d1134a1c1cc0986bf12ee1354a3049a592fe0a7422094490dfe182c4bb946113c6517c1ae89a309ae26924f1c77d13f525de00e80790b1e09ac4bf897706ba517c3be8a5f0d9a28624bbc9a30d9a26aa290c7030d02248c4908c212a920b443cb91970c3a14842808a04929b10bc4b945d38b1e01d403c842f06ae5d8a035c97f0ba60dbc035871912ee28e44a694011d6a0e7c20883cb14ca278a4b2c045008e30024a6d45500d6253416386c50de20cd44bb8a250ba661c448488af0e4214ec88a8041008e138428886b70dc248449ee8964929b01ac36286f128aa0cd44bb8a250ba661c448488af0e4214ec88a8041008e138428886b727ba48444a6545580d61c644bb85d3147225ca95cc417131528963a9875f0eba28945194a398b1e01d4020804500f21ba4152835705dd25de4bb945513a925de4bb836f147252ac21e94011d6a0e7c9b992b8a8ab24c44cf806b12fe28e422294ab266e2424418989112aa25dc4b98a4d854a484251cc06b149a5154a7a9925147153d64ea806b266e240488082b8a8ab1d543af8a38949b275475a8a4d12261f3c99b89a70aa224ea526c2b900d525fe2c7898292ef163c4c1806b0d8a29344bb844128a925de4bb897ea9db04ecbb44977937e4cdc480915512ee293603586c5280210444da898b888229324bfc06b0d8a26ec2208a4d297610444bf45d38ba601ac362858f131626fc2208a4d29761044a0089a6a8ab52ec4cf53e3ab820a944da53df8efe1cea98ec7031841293614e8a4c8ee3106c3b8406ba95627f403585d292ef26d4924899e8ba7163c2e9406b80d60dbc4bb9401073e10a495cc411079629963af858f13fe260c4b987770dfe1b4c98e87ab120e111444c89552e6a09ec4f4497793fe267c5329337225625cc4bb82a52b8210449ed4a658eee163c4c18045008e241c480889922024f844aa827b13d2299489386d7321901ae2c7806b1202440495c898280d74cdc03589d4a5733ad44cf804725624ae4532c041008e29944fb981313aa25f445c8972a57309ec9ee8954a49311049ef406b8f4201aa4bbc6db0dba25da52fc0472562248452f5219a46a44568e3987094e3198cc5f4a63827624fa524c9370276268a4bec47312f9291e8aa910108864972513cf171eaa184c7ac406b8db601aa4cdc917115e62fa2c7c58f1d6a266a512c045008e1b84322499ba956163c9f18045008e267c3b3899b12e628944fb944925621dac32186450cfe280c4fe86c113f61084378861a944b29844b9499b933e163c9f18041003a011415092b913fa28944fb899b13aa1ba4a2a82ef08220ccc513860b1405289e36186f10082011c78c8909115e1c8429d84e10a212896022804729d9266ea558043008e11cc9b6893092fb44ac9559114928b1b5492448e98d021e5a42bc75d260d163ea558a2514e24f8c4a289ff0082011c4cd885712122404461910111c230cc2c78663291a298c5139813143211cc2a99115149251ac4d6458fa7c625144ff87771336240488087bb087a241c44c8909118628943aa885714e20ad43d097950f121e1c1e5858f11d20d6cb81839f12f928969f1899b12024404929899b12024404a828a252fd227ea512c9ff27c6266c480910111c253d43318c33120e22645198a5f144a449c90c8a469337251453886d313fe1d543d28411223250044cd5505a7c627fc47089fca9eb0114023948d14c6297c36b864094e325cc95c89fd05424f8c4a289ff0de21b1453895c108225972538d4ab128a27fc37486e313ee019c4ea4a698de21b1439d49459406251430589d494c308ec03b80750086011403c807b16da24c409d8f22947b50044cf497fa802268a4a2c94500f625fc03b807900ea2db24bfc07700f618242fd897e928b28f44a285c112ff010c023933a928b53d451e8a710eb225149f18777008a011c95c8a6911c22ccc48a8a6111321b8cc868786928b) (q (ReplayFast.packedGroup 6 0x162c2c284a8944b4ea433d47138dfa1dfc3db9131323d1c2e389870b04d5286694c81df03ae3dc250ac4ef154528463af92fe935700544d54979809e25e2505c11f2511212e20b884a8e8f1d643a34225807a0892502c6cd2f91280e35497f693ff1b74bb349fd8eba61a21cdc75f0735078600a81e09257027c49542218a7e08824fdc44526b9086e0c1821a93ef1b4c97949f18eb24e8a295c7150a550e2e3b3838a9253046c49444478212111a247c4ad091d01d6274807493d3041c9ab48f7889223da4f1c5873081276e3788c3093ab03bcc8a458986e616224e4c01527190e8e00a83a2875300541d443a5802a0e923bac0150ee927160258f96937f07a4aae49bb802a51f24dac18b031a1e7a4d7c7632b1526b63b1979093570d9cadd49a9802a450a4d3c44531250e2e1ae838a934b1d9ca0449a38ec25b1a3e5c6d70f95267e36397a0931f09f4ab8498388ca58c24bfc0152bc925ee16d96a292f303fc9a0497792ee2d7a4b9c973202d25de5a3841b165525ce85d81d71dc9204e409842508462eda4b2d1332f3d255668a837b19e525363e7912106ba44b4a72494187920f040969704927f1d9ca0e493b803206ac35c84e72fe124e60eb81df1ed924de7c685151f2124c6064922c925b49dc8e387d092570064157967e925306dcae448ab886e10ec1ff83a7802a0e9a2edc8ab0bb5247600a9168923700648d3922291a70b040dc927a91930064b11486582ee06ec93681269027204c555471f807203bc3e644478a4e03920a8c15110ca111a321c08100fe1a82316c64b1192145a2cec0190f2e4b2c14a936e8b2b0f1c9e883c28b1f1d543b08c748a33181cb08440581ee4ce21b0c4b5097a430a197c03b007237ea17dc18d26890be61ec801506de4c641d3842923290b1e37988af111214fc9ad422189ae1bcc28b415782260cba06fc27307a257140ab40b98212521a03dc6e9054e02e4177407980321d3c0549841006901de01e940680eb0ab406f80a280d7167439f8594808f0064044927905261e62022c019022a45b493c879880831b5c34596ac806f0f0c46983c4803b006402992a8803706d4af440198032522c01b8a0b003627fc00e87450ef201044fd843d0f8500761e5801b0032500420889ff00ee00743ae82211b1a27f2020c0192802104402089b50b1e260c14e8077003a10141f7401d808226d400c8047003a4e2c4fb401d80320114023801d0a6e27da00ec973003a006475a8077083625fc03b8019002a27dc4ff86d70eaa27f43d286f5066a01ac484401d80ee006402280470d8214dc4bd401b9d6a006600d8a030032275400e89730b1e260c4cf80750cc6259432182c713ed01d611089fd12fe00644cf801b0dea280c4ea87610d8a00744b98421066a451200ec58f00ea01e41108357003628e41b040198c5a276c4bf864300ee1b1c4cf87610f4614fc363870109ae01d403d82210c5a13bc2ba871f0032163c073801d00f224244808889115e1c8438e866305f61464243985330060be41358ebc85f71b1c17d985291a31d84c38462d8c5a1c7a416c6c53089190e11089fc8c5b08844fe80772a7a267c2c789830d8a10f4a5d844d13690d8621a9762844300dc72240778036280a021c57f2519006e021801b2801010e4cf801b00ee011403c837906c2010c110902f070a0f8c83e422186c20de403b80790441010e1b08379003601dc02180791e8608861f1822086c30de41b0807500f6182400d84db0ed21ecc372857b0b1e01e43738353289201144c189f713fa25cc4ea823b066a190a1b0c0750036136c2c780790ed21ecc37383530c12263c52a836112f108864a689308037088400d871f289201e403d8eb524621a8a110c01b1d6a1c7c00d858f085e38ac3168221289227fc4c189f7047a27f44b9833520f114860dd81af1c3908863e1976b0766522a00dc01b00831c7c22687c50e3d006e38f858f00ea0104022807900361164c0c882c8037255400c801b035a01dc03a860904421c7c03d860b235e15cc48d88d10a42081c4f848d18c1251242c78929128224fc49c88d1126d14860218041033238d47798e190a423e8a48dc6090f4227244e2892d137626fc10384731c6920b63e483570d661aec92d452189e2148238fc03714150f361e68ed48d9f0054a40462d8db21c1439945d38e0e1584a8f4361a892010c022833506c2293c4d4823b1e3a298c5184361a8920104023860d06c2174c11d89a712563c344d145d3808601044d589411466285409d80ab1c010d860218041008a011c71e90211e3a14840558361128114865248a1086c311cc055893a806f163c03a804500f225fc01b836106ae14844fe85d3088226d475a91e912e60cd431645d392fe00dc1b0852113fa174c4b983351d6a18b6a2489f70b1e01d403c8357008a18b44cf46438a92408a2e9c97f006e0d844fe858f00ea01e41ab80450ba65d8c8f4899f082226d4734926512360ae2290c9ff0eee148448b88af0b1e01d403c803706ae0d84a24897f0dfe01144fe89f70d8619b438f833512e6174cbb191e9133e26d4208878a8a4325fc37f93e1281a255422089b504f6477c4f4439f836a3ec2035c8af008a011cbb086430d825c0201bc06b1406148401b8077008601040228079073e104415e82c12802136c6fe899f07c6) (ReplayFast.packedGroup 6 0x566637391a105dd4a2e025803b0f9a20042f9859f11a9417626285b3030e17e2823c1912c51410640095c6a07f12d4b1d4f638c76121277dcefb1ec609fc13890469ec73bec81f827520b93bee139828104fa4102065c20d2516032a74ec1871651018e22f8062889f05b422795c698430dbc61048d79c6206fc46b4d3f9a5a15242a18d3e9bf706dc0dc8dfa9c6338c477d4e919ec63e7c0e98e9c9d1b3a440ee81d103b63a32748cea9039e0734748400d85fe0032ac5c5b12c293e960d881af1c213dae0e68e969d5b3e947b58eacaae32ce462d82071555037e0b880deaabf458c95f555d83e2505aa48c609292155661198c30a92352443e25555a212541a1cfc39f1cad55465608acd158e2b145618c2315a116962d28034aa274b7ca8955418cd228728b9c76b22e554fe2f2862489e71b1c457887d09e6636438e48c9831e044c464553b85421b8c35f477185361dc2a9ac0153075299e3698a668033014400c552b84560932a93c17902fa05fc785552585a20b84af6551f8052058c07155178a1a51b2a88c1150e5e13442ba550d82525c12a84d4d12a85541e0c885f29ed7073c7b55505805e00a415954fd8fa24ed450b54f58b8615dc3e854ef8b8664ac3e854e58afe4c2a3eac4410fa9388e77e8f9f0376388aa5ac1af1eb952ae0da81b11e1d522e083808894173c6c7838e1114163bc20e2c199040e0712a43c05300aa0f1aa40c05505120222a3ecf5d035e405a2eec2070332568c2ee5469840e078a4c7c17b131d4d6e48b82b8a05b15dc15c5025a1220e1c8184e43838206fc78b42c38ac6157404442bda05a390c15e82c31ca9390e8128e4291e723cc7198fef03823c3a479c8f3037a4d6aa2ad4b521dd2c462a4853d15d92b9e5888ad90a7e2b9aa24ce651e8206ec7fb54398232587a7e6cfb11f861c6c7e6541d9dbe275473c48bdb04a1e5a3b2c76506ba1b349278473117a541c8aa86af07dd50260bb817f1eb1501e18f92e70d7d2fd65fa8445166d4ede3bf93b6a8031c1caba53e98cc65f329f1cd1b0f3d4f4e20a878aa7a346d40b393a7078d23ce4798f38a7870dac12753b984621afa9d1c01507b21e629cec3b521154e3e2b08624a71b0a7422083f2904b13ac412536f8ed24bda9b5c36707b20e9a2d0c77b238622649e9864b0b421e1a9aec1bd1c7535063ac8d40a6b73c3c0df8e069c5f0704717535790fe13ca984c47326124f0a9a2c5c526154d0637286e71cce5ad485053398e1e0aac2248269115223dcb92809906614c96042938ea5ff0a3c14a83a6a5e7214422a86bd14c6098cb6652eba22a1f42946c35d25194a261349288a5d30a8cb354a0b8362282a95bc291051a0baa7cec11b1f3948fe01c80f9247d4aae07d9632929b105c4a652a98b0a462a951c6b50d721414aff91a0a533335c19a8c0a92770aac4548449278224ea949c76b0ea130ee3be8c3b04f62d6261dc77f0efa3412402c8a91875096637196ac801b09c440287f10196002c0068258a5131c34330849b01c2115419882ad0552446c01a81632f354a1e14583a2a50719fc93cc76b0f31499e26185272d0949863b4868112465524bd992950f2e133c0c98044a46f2254421876702760e2ca7e8596a45b4e74af898010b6d48a69b08b589adb0dec6b65223848647da901c2832f5547e638186d90d7d15962b295988d0b098434292b6a3e70a4c14292b6a317498c8fe828904ce127c38697b3231616dcc528165030e298c00c853889eb02ac43e883127d213d2790c039007a00fc01d8dfd0a1a3c82500c93f0ece28028eec6c523f21f426c8c68b0e6128062bf978e871b00e401f838c93a7179496e49b38d1648e24b8c10f0ae924be04981ac923f28044e9892f0822108c20e8425123e26744d9897106d25d3c90d81a91769274e500803900762784497875f0c0e274c3688d910f4a2764483890b11262034bd281c70afa62d26c8c6d11b2247743d2462f8d9618bc78c4a018c1228028f8d3cf086147be3849618a3db15bc1a68738a3d71b749698d1b1d4947a6a4a83a689ef00e401f84d70d8e14fc27b51e3842a085c04451bf91de478c97c4fd38dee12348df4f2f8c6e3f4a423c68b2bdd0e362a484f485970e3442382ca8c5f4aac3174d91807200fc797462f807a00fc3ae862e803300646c84d1b8032346a40ac01910292ed600c8bb4904b00644124b2980322ca269ec0191a79465e00c971697bb00645ee48558032215211bc019046d0b2600c82c8a31700649b5517d803264b24cac019132945ce00c9266a2db0064c81515b80324ee28a1c01930ed44c600c974aa25b0064c57511b803251a287ec01922b5430e00c952aa05f0064bf0502980325cca811c0192e1d408600c95589f23006491b4f8d803248a2786c01923e53b5600c92929d7b00649414eb580325a22722c0192d0138fe00c92789c7b0064b344e3580325982715c0192aa9386600c916c9b1b0064a774d5b803247ba63ac019287130c600c92e8984300649754c01803247aa5b6c01922352a8e00c92a294cb006494348cd80322332531c0192405298600c91f094bf00648f64a55803243f2527c0192315292600c917c947b00648b94035803200d2044c019011128e60f5821d0c3e4f3a51ac3fd0869124e00c84929467085493046a98d521ab49d487a29463)))) (q (q (ReplayFast.packedGroup 6 0x5ba6b8b81bb2e2157168bd95c529161c6c8e856c5a526563ab1ec1930be503c607880f71bed587ea3682e527123ceaad4cbb117aa2ef4a5d8bb6801b3f947578f71001a3f62acac3750069511650c8b66a57b4af42f951d1ac3e403a82ad00f1ec339e40dd8f56841f083cb1e95a91ec13cae38d90cc8fdb205c40c87ed0fca51142028df69e3f06bc0de8fb89e3b3fe47d381b71e353b7e37482d70d7d14862908f1e870f45ec7e696c5035e5ba21c0c3871e560e0478e4deda3a210ea505c0fd1bd90e265058edf07113d9637482f09dbf282c0d781bb1c513aae7cc8f790e363e4a74fc6e905460bba74dce9b2b2905c68399055210e3e4c76f80f302e13a567558e95039e3d9274ace9f039a3a521e9c3d319a15d861d68798a37b04348de8071008d5d2e023807106ad5d2676f8fc303b23e4ab9cc53f15e15cce18a9184ae4b45ec7e681cd2bca3e1c38d8f98a67f4cfc7d38f7103b6400ab8cc02901c95c5e72b8e830e3639e299fd33f1f7a07547b3533f83a24cfab89d30d01d15c46b888f3090d3599c7a388688bf34c942fc57119ebe1c6c7ab570f817e0ba4aff535385ce4d4ab82c015072a1e62b81c2df2e755c068bd8fcd039e3b7a7b5cfcd039e3b1a756cead1ed63a8c0e98f66ade7133c2bd56f19d4638a40658f669ed7073c7b556a3820e011a7b6c3d92d453aae7b68eab03b23e8ab75c43b1b3e10dab74cf310e363d7a7c3cf871f615b6e5b6911b0f3252041e256c9a01e3d5c0d78fc2ad8f2d342a48b54ad8b3f348bd81af1ead5b0e9f78434ad7f3cc40d78fb0a2f745ec7f24fdb84964daa1c8c39126a53cb618e89049c971d3c1e24e019fb6392c70081bf1e593f6e7ed8e2d03823c228d8d5f70e2214d48d884e901855af65438a8114fe29f49988a8a82e305c40064e4b837606f472556ad83ea57e2b53c2432b115a8e9b5836728315a761b8822f07812bae37786f315d55a4ea408321022d5a2697286049def52941e145219dee14840d88e00ad0b5a14550520f8876483ab42c43b15a22a54409833520c538960d781bb1c490e861d083a4a7872b1c2a18ac087434f0c1d0568387fa10dab40ca95066a2a82b3fc0532bf2069488d566b86ce0e92b10d56d26a60f0280ec2a314a92dd675a83a4870f407c1c3838320392d9eb108b670a7e2dd2b34cab715422aac4d18ad09d27012c7495589a61a5622ad4c20f2b5258f27a3c0871e8d599e040807d0bed598626986a11e8f020c2fb4ef9ad5e4ff42fb470b84521c2a779cdcd0a2139061708e409c6354d47a34dfb830e585a46bc8d71c6237ecc038ef29def148477b4e1f9c3e06ec77c5655968e10745af5651968e081c649564d8ea20b9c03d8eb4a3a3474421a564596b219945ab563b882a108c64e55e38ec26472acfc097017d4e4e16982e30d7d3c1635a93929dd31acc7824b158e322c52588d5e31dd12b9e38c8ae71622150c56a4b15ab3e2c52b14c4c5094d0b9e16a82e69c6f06d471b4225870a0892b12c1172c1156be1b383a68fef41043fb505b853656ba776ceed17a53e263788f88a03f407c82d83851e5920a635a88289a7f34fc68a55a9897212cc85f55a1a12633b2a9cc6c50d9262f286ec6c52a72437291ed9332e92374286ec7610cf53e0e0bd923c9d77013c02680491d753dd614582d926a61d427b4c2d906a1382636f9712807f00ec01f80391c113d1ea3f87509ca7394c7a34f61a1ba12b48654ecf83aa074c7674e93809e3a4a774cf691dd205c47854b67ac422d9a68fcf612b52347a729c0fd1ca53d1e729810101f238da6fec03b007a00e46fe4ec383aa3d1a746cb2f066a2caa616c531098a3b0a5ccc5430a92332a5cacc2d173219a45ca4e8b9d163a32616c66d18593d8633695a081cf040c04880e728c53a3e0258e8e92733a5449c8f829d871c444bcc53506c314c427284a4841f03fc107881b103a1f6c4bc83609d53012c7ba4e9b81fa3b0a746cea91d1a3a6c0ef8f60ac3b0c3c1a85595ab2a3b0aaf1c1752c39565608095e28197022c0e981270196206419a9594819f022c01c87db019e1f9c19a80ac8e3f03b42bd8e52819f1c7c3f680ce9eeb013c0268f749d1f01340248e8eac4701541428088a9173f9476381d31ef13e1e7f281cd1ef13b4e309907494332864769900303a63e1a79ad5271e693da60bb817502da3da2748c05129150306b0480c09d173a3474881d703aa3a2a86fd62321e212cc86f5623897a12bc8734fe19d8e1fbc72b4e539fc203dc07f8e529fc338b407d8fe09be337c475380ef1c5958862a4854316c53ff675589391ff9587e76f81d31f2558760bd816f1dd5511e12783a6a887014408180889d87511ca218ec29be303dc0788df084930f148ca867f049145163628755228957ee1b5836d1d6a57ce814846cabdf4a645e14eed866a306a742cf131dda074c742498781b2045a4bac987066a25d2af4c70f2f6557967e1900f039a3e4a1e9c53f19c50cee1e9833aabc703cc75555dfabbe2f0c29f8bc4abbf1c6419a92990a7e3032260c05709820222aeec5470a9e33427b2c1d31ec957560ba820cab930afc5e64e9380923a4a6f6c0f301f237b2073c45b01cd571e19b9240ab8b3e640e98ee6ab83074c777401d87aa007299ec04f267956ee5e583351825568e04f832aab371b8c31ec76b0c79) (q (ReplayFast.packedGroup 6 0x13a4b2c4213848e0962107c3a104a507360959016825b0424996412b9f9607347cb40bda542513a034c2fb235e4c3438c80bd1df21c649b0821300d2061c71b87c529b602f4b3080312c025ab498695b32a7258a474d812b2e2245ec171803b02ea0ed41df8efb1d76083c3088354825702f403482131c6e1f14b5687192a724d84b308386817b084c03481871c6e1f14a6d80312c0204ac0968029005e5ab421e930d2b661c64a9c93612c524a4ca6c8f6d002a1da43c994b330aa0efc75d85f9021a02f4a188357288209b4a5686112cd257ac16945f9a8a20b8e8bd8fcd2e023dac38d8ee285a7437c78e8df11e3e3892034c2e30e32084c2fc82d30a1e1414a3893610a1652ccae18c2d2c5213bc0868e372d720d5c790826d05260a4458894ad0c223a4c8e890df00d137c603496c885c7084c169850f0bf21414a3893610a1652ccae18c2d2aa10b4e10985f91be21c6408680c5017e0b8c16980972ce63be26f8c5f90e32084c6f887c10d66084c2fc970309b2183aa38d221061a59ca6f8c5ef261a04341ab82911be117e671b94b304261c64a3895df0bf24d8438c95c528c65acc08195c32a7a0c7ca60946d2cc25c92ae2d3610e325984ae255dfa8e252cc10993610e32577ca678c2d0bf3142c2fc55df8e32084ca9c94b328c64d84aa8d62928a12df66608b7ca8e346bc10980e70f8a38dca5987192a7251c4aef95c52aa1577e3c78131125e56a620185ff29ad554610994b30e3246bca9c9361235e58a40739450aa73142c7545471a35e084c0738e3726c258a4a598ead28a333045a7536fad7e3f9271bc21302160644a5982189be34c342f68e372c46330e3a683c490d35d240b840f5886e10d417283a680d3330403480ff01ea3aba306c2410c8912aea3681fa84271c6430682130956061c3e091af0bee132c6f844ab8e321834434936f29661c6430693612cc20d54b3384ab0c3a330c8d796bd26225c92661c60d06aa1874a59871926c2084cb30974d19854fbe15184368957187443742138e32183443491af0e32183410984cf2cce15d2109d1af2966084c30696672e25084e9b78e530c1a4d8438c8c2d2c524fbc0c396d50f8a0ed401f83bf1d760d54b3085f70c2245ecb88886f1df612ac0ba8212a7df4d8430687192cc24d84616936f29661834661c86f2b8a5af25becb7f16fa330c5bc536fa96618340c89667043149e617582bd152917e6267861d0bf121beb74917a8c1b183498c87c10c1a46bc38c886f1be246a61ec936b08cb54d42328b48a08f385c0dd8ef09edb061c823486f8c1a4c3438c886f1ed24daa437c60d0f821aec35993610e32615443785ed1eda182421b5047a9a2536a7b6c01505de0e4c122824b0d3a1e62437c60d10de37ae2ff86ce90df52b4623860d002a4d8430793d91e1a52cc6fd83d91eda5a9c1d3460d8c1a1c648d787c110de37c4265930d27fa181c2f94b49ab1e51c493c4b3183ee4c8a306c86f0f822cc435d86b30c1a0bc49b78719235e2d2498694b32646235cb424b3190de181c3e086bb0d661834178886f26de1f1438c91af1be246a45a4930d2aa252cc7008b311d19183638c91af0f8221bc6f88deb261a46bc3e2904727de458c3068434a7df46bc98694b301d1411e22980e90c0e458a6f8c6b90d66144430e93489bd721bc28387c523521c648d787c110de2d246f590471d59282e5058df0a693458c6e64deb8f8a46a443790471bd546a60c394db006204b409596c4a08f1f141fe8ef38c1610d26f5c719235e1f044378b4903f6132c35d86b326c24fbc21a84310c1a0bbc53c85f3070e18dcac14b498d721acc30f9163208e3bca598cdeb2ea23fda437c7c5169221bc38c91af261a52ccb5693612c525abc9fe85f30e324c343e291db235e3aa48d48197087a5144c2a8609166210f4a9c8deb156e2afc5618ad126922aaa6f5d449037e06f4ae08deaaa733fdc71c8f17201a07047804b3199822cc2a28c6091469483e0de8e10a3530644b954ea98c3a15c2437d6c30f8a2d24b5687c10d761acc9b091af2c524c343c18719241e1e543c78b1110de1ecc1fe843105de5144147870b007e3aa430484590ae24c8c72995391d92522c13e87190ae24744aee91a8aa7346bc38c857116ce05c2437d20f2d861f145a487c10d761acc8d7930d087a1c6451a860f05e218742ff953929ae100c7d18e0125de204cad495df10de57babb1c17502de3bc2259c4b909664312907cb490f8a483c3b485ff2ec1483eb6187c516921f0435d86b3087a4c3451a82f12a72183c30e917b2dd2483c7d156c396921f140f58e6c9dc7073c7714f1382ea38960bd8f36969338943e086b90e961812598cb6316622cec5a48b7f0d8e52ea712c7c10d721aec8d787c51c4a17bc30f8f1311ae18142c6874f29b61034b6194b32e665d2e7568a78ad871f0435987b30d761f1421e930d05e254e47d1cad115562a84a5d8ab69e27389430496c29e032afc742c53f1581389e4178e1f9f4a389c0dd8f069c07387c0d881af1c0538de2f785ed2e9538968d787190ae2458c986860f292252cc6fd80e91d5a2d9c53c8e0b9c163c047128fa29c1738dc71281b11c1538de71b8f129be73a1480681bb1be5565eacb8088a03f4ee43a84f7b883210745ea4e159ef63fe21c0c381203d37ce70a81d31be5) (ReplayFast.packedGroup 6 0xbd450581cb1b9e58142bd850709ca14242fd806f09ba144cadf859f0eea003c2c282370a4a407a0b7d3152762190421c8241046d033e0058e2500221c646e781cb099e58142bd85070bf6061c037926305ea56fca57859f0a4e36acbd380cf02de182c23b407780ee3dc223bc50709ca142411b81a727de148a0b7ce1f00ee384a067cb15019d00467128719099e002cb02857b0bf6061c03780831b9e0bd4adf94af0022141c28484ef09ba498c289929f02de4ec43208cbd0a4a1afc173952a82df2e540b790188023133c2bd8011026714a428384e50a12137429189050136219c8b282a9186200d4218836d0265117e5058fe10fda1fba067d0791f3240647af80fd1ed5004ea368012819b06d47e640b1ab8a3702045d8d71755002e00592d71c49002e005901680c71da4a3a92948017002c0588062801f03340078e5720de41ac0458ec6819b3a0c87390d901163b9a007c03f096609fc067800f02ea38447a78e890117123c04587f50199003eb6887db001e1f343f88859019a123c76b40cfada23d4c73a812b1dba05d4067416f9d063d7cc778ee681631c642f48e25295e002c2d995970b3e13bc28390e5016243dc83b84b304fe03f4027803f0f9a1f5c42c884102de435a202c40504eb1f9440c8dc084b739c40dd8f4e82df117ca4b849082573d4c0dd8e74816316c478980af8f2651d2031c60f29a64a52009c0bf012e4422005d5970bd21c642cf8063001645ec7b894af0e3e141c0098077865e012c71d8f1b20323f94803816d11aa09fc07c8d548017018c38c8e250e3e002c009c1cb253e004628491c50a5202642918447080216fc3a5981e8017389438c80630e3e1424283863d0bd252bcacb85eb0b3e02bc005816f00963cc472b907920d6235407b81bb0972201c902807725160de481382750756410a005c5090a0e18f42f495970bd6167c07e816f09de1c64a57800b1d063d7c0dd95de801703f40b7804b0e3252bc283803f09de09fc09587e91c223d3c25c87d90fae1f3441587e5108220040a9800b0022004c05895e708ee0ad419a8f230cca465412d8f288fd305bc02588d50376201cb248e708e3f5bcc2b8860f021216143b487b12ec216fc09893bd04021494c39412b81fa05bc38c94af09de141c09595df1c2104ae13f80fd02de235494588010972205c0938e70815f565cbb18e171ef203dcacb87191f32411c13f80af103a049a057c0390fe64cf47c780af0ae2499c289961b1d3102be3f4803909de141c0578f8b00065922031d5970bd617a42cf80631ee2073438c917b295e04ac7168f9b1e12235440188070fca1fcc4358e1d01da282c38f8dcd0a0e144c2938fdd091e3f7a70ed63309de5bcc2b881090a2657f4753412b9f4e38ec07c832f1c763c6c80c88d502da09fc401880725164cf43f284b9201658ccb47900680c704ac38c85e91c4a52bc2cf92a101da03dc07e8a0b1b9a15ec70b8e1d0a26149c283811f1ca2018c72752a1ab2e1c642f48e25295e387c2cf958f254213bcacc52a1aaa24a840b795df841a571640b881910021f94b018152ab335bcc08481faab2f5c14a11558f9c3e29e2950cf672ec64a82aacd10b0ae1554670b927d1c514a8620287e52d3149f60b7811f24fa054a896d12d11aa1524950528191aa4a04b195539a54a14c2969c5b10b6611b4a38529fb246405a930d46b14693f0688d83c2944b3f040e890b292831bc451247798e9e250207dc4af01f508463bc8210a3cf0a148f34f3582ea3cd2896c0f7253d1596383856493c71b64930414182da050248dc7952c6911e626f847886c71c1c1b148158bca54da385ccad1029084e34982128c7f0a0c38544e589ca278a317d4871235029e36a863e808b18bc053403d899e0112003c03d000d1536363854ca04711248114f9188aa3e42446c18d233118b637c862c81f703ec4464d3b8dde34ea81ed2d322593f6674082bf2079074e7ec8f7703a63b02a6dca7d151a2a0caf18a76a9a70ec4c88549b81123ad497f4257a04e481412b905ea6cf4d9c4fd843f193d51c602985b11a7938deaff8e36a8cf16c4ad8544f83a229e29e3c2a529d549060ff83b503f515062a0924082bf057c0fd526d9eae421c81c926d2ba91ea63d4875f278d510629885b303f54b163b586930f314a86940840493074a843cc869313064b122c3d58f2aee161c2df5431a6c658ac2df43fb822615e212cc0510a4e148c2df83fb0e9e30c41518258a6675e5ca40832888cb11941d3874f28ce3ad275dcf5d1d76422a0afc15f0b6661b42fd52c5aaee16fa0d1c1a308020ffcaac94d6a5431d2c88185bea40b3de49998f30849311541b3824926d5474633f9787094547160848dcca1bf566421850a7a58a14c27b6d19b086127564ea88d49ed7235440088172ba9275640188070fca1fccc14833513a93cae7f28eaf01e60032616cfe51e363fb46168f709e3b1e6494a8ef9802a10d2771d0d91e5641aa76fd4d3045e52123f6d6f10fda08323f7ceaf0fde38ea75dc385207938de76f88709c4b43bca4d90769be33b943f78e80985b09f42274b9988aa55f22fcd4632b865844afb84dd310916ae85997d520cd13a608b959686870d0c1a0808887a707fc1dd81fa85c7418c853871b213d0b4e3bf87b7240a16aa159cb9907a509668e282b284a7))) (q (ReplayFast.packedGroup 6 0xde461640bb81421434048969b00161e54b05800d03961e3c2f5878309a6167c06885850c165e2c2df96eb013e0ad405d9481149209b474d8b111d1e05c406f80d311aa201cb2390d681bf3bc47be8f8b1ee63ddc25a822481a30284282850f0122002c3ca960b162200340e585eb0f06134c38c8051288607dc08195f704da1a2414782890f8a0ad416b81a30c1632f421a83791c6e57b438b82f701a23de4798905f02320f3a068c0fd0676422a050c091001a002c3c784d30e32028406f860f0ae216140d081a50c025e2c3d885bf2862034206fc0a10a0e14040058091001a1e3c269871901be4714a4c8579040201b42c2860b034a5e2cb418a35271657ec34e40f78caa1c5a06fc5070a0214243c7858503420694bc585bf01a314949dc80788143002c048960b001a1e3c2f584d30142037c30785850342069c0d286012f1632b43d885bf2862034407b82b3201d03de1598f6081bf003404880cf8c16069465680ce81a73cdc06f8f28819f582c00587950b0a13840d396eb086a1ba4232851081430244b05800d00161e3c2f584d30142183c2c281a1034e0694300978b195a1ec42df9431019e0346c6280790932526c4b7823124b502863ca960b0bd6134c05080cfa78643ba050c4dd318a45b414789830a221ec437488aa8123003405080912c2207ea048c00b09a602843c7800d0bd61434287809081430284446800d0e32548cacc8e0b22160aca05bc1fd03f6471406e80e104b1028600681cb0e32167ca919599221607ec5739611002102462828090813f0a3c1728390812307f40fd80510206024471b83252b661394b6d409b9622072c2cf809b1fca38ec07c80d08137026c7bc8e571f6203dc93e409b81fa027c04d820c813f03f47788f671c2e09d4b19409b902e200446a81532b8a047c6fc407b9ca60044068820d102e206440087e500f63bc4ae28e1080f723547b392ab1c2d0036005878f0822003403d823702de183c01680a10132027c0d585852f161ec435f809b001e562ca399467064e10c4177828f28fe19fc058c973168e2ce45b08b5910c22cba04dc585195a17ac26985bf0ca65a2c25184e92f0a4a7c746809a80f7002c3c7807b00a616c4bc5860509da430a04dd6c720e501ee0068719111a556488580770566579203bcb672d9229e2008ce531f26403c93e8fc2801b002c3c7879509a61c64058800d0a12004434e807b046e5a4432a865300ee16c489986cf1de501ee00685eb00220064283850100161e3c03d85b10b6611b4069407b839a00340058011111a167c277871909a652bc2f580191416034404d85211bea411c74089d51eb90046005878f111a003428487190f2a0a3ca4c8011046e01ecb488525016e16c489980cba6d610c205bc28900ef392c2df4011801a141c38c94990016144c03f80710f1e2234280850909a652bc277879500ee04cc5058b110712004204dc5eb003207343ca8b111416167c06580d080ef16cc96980772d3e028a03bc52301364b4a006c00b0f1e17ac269800d016e045a006c00b0f1e2234147800d0b6201dc11b93bd00f64daca5c407780161e3c00685b30b620a3c03f8071111a02c4277975528ce5364ac591330ea210c41b8807b14be4b4c28680cf01ca25cc03b400d80161e3c006811702df024c11b41178c165dea006c00b0f1e22343ca828f1e420a24344826d016213bc2698117001a08dc2c3802d0142531429a82f4801b394c58883890019045e005878f022e026411b4117816201fc08b815faef6161c3d88510822f137497240d19e3638ec7d392811ee1033e067853080ef01dc80b40cf89ba14bca628715263658c2006ce8f1d5a394c434800d0a82004205bc23701260902058c6e100161a4c3c785eb09a602c428694430c8a0b9486a80b7046e033c2d885b308f2034a067c00b0f1e02c434984d30bd61b84286864505ca435405b82370a16510c75680cf01a25142067c2fb14f221cc746936e81631b84005867f0d261e3c3ca85eb09a61c6405880530b6216cc007808908f2033c00c855b01a608dcac5969128e60c9c38b40d38b625d54a33913328e2596c21840cf8bd6014c044811728e2034c06740b180161a4c2f580b100324a7c00586930bd602c400c8a0b0dc21e3c28386450a76134c33f815f05f6198c0b78389046e00b417ac4a3197905be2088aeb0b0a182ca9a8a8d21ba29da058c00b09a6057c17d869309de1e3c3ca85eb0b3e394c12080b12bca0e249e140b182de02c2120c2370132589211bc131046d02c65888e53150629f42a1900f1eae39e40588f9282bf002c34985eb09a6057c00c855b01124a7c4ac415f80161a4c3ca85eb09a6090417d81cd09de006c26e86e10a2218dc79086930b3e05bc0af42418f1e17ac269916d0262045c0698237835a0ffcbc5416f9ca60e220afcb111ca624944938a8304ae49b4044854f130e571c53a40d18f1e134c2d7953523a1032e50590771d023e5c0658ee4819f16c4ac5947117da034404d87170c5d01de7ae8e81080a3f2a00dcb11065e403c7f28f1b1fda38ec7d38f71255609f402587e7207e1fec803801b1e5d0046756845e801f562c3e2400b8016389426795bf0e3252bc2cf96051b9e0bd42fd857b00de061c284850709ca00440e580cf02be08041fe816f00ee182c38c84cf295e) (q (ReplayFast.packedGroup 6 0x1ebc099978b195a16143ca800b0bd617a406f82fb2aa600440a9946b2e063dd403d897316ce047a03dc3f900f610c20a9d46b195a002c2f585e9008e1ebc06f95530e3256acbc5858507f210c41a183d30c0204c40d28bed236a390481487168267182c023411f9cf2403c7ab908710ca40e208bcb452b962cda06fc0512d45011e08b80df0016011c008977b2d421c5408f852f1c8216bcb75411f89ba183a08bc0df022e1c6400580110a6213142d985af093e1264b7582e105be0b6430784dd10e614449fe8587304e440c24082130f2a165208bd2612ef5028624c8034808f037c008800b0e32554c05095392e4e041c070835727fa5abc1a88291052617ec1688107022e011c3cc81f30e9a103a050c00b0e320284adb82930522037c07083512d5e4ff40fc85fb022f1e64a928daa8143002caa980df0022510451a83fd002a037c00885310932015c005955301425102081c3192309037e2c2977b01be1f1407ec6cf1469037e30780cf00165dec98985852dd6034c27080df1c8225ccbbd960b019e002c989991300221704a6284cb01fa1c3c8d28cc116fa25742f58343235210ea07ec4cb2ef6582c067800b2626644c06980110e3217049fe8f6906a21c5c2fd8d4d2aee46a466094db16e62cec01e982e81bf0ff422e9683062e460a069c19124d5034634d960524ae17ea067c60f09c2483405dd46b086901e6362898a808f17a42f58ef9008d00f67ae81bb1d0100460058719099e52c4abf84dd00221b9401e85291c82587201ec7190016133cabf94b109ba004403c81150176133c04d803d0bf502ee038805722ba0d5a048c30d062e1afa03cc69b310a4ff2008c0790e32002c267957f01760244a5884dd0822004402885270a5236ac01e85fb0e32390434d40118e32133cabf953d25922864a5884dd019e14ec008403d8bd600f2008c011066602dc5af40cf893e1c3429c40798e32002c267957f0176024406780e127fa01e42fd40cfa5ae080205dd77b0e32002c26794b12afe5a0c51a960b05b202ec43393fc8177133c9b585fa816f1b14b3b8f6e80f30454267805100f1024600584cf022a014c0c38e3f1c32024494a85fa81371da42fd40918122002c267818700a60454b118e191c7e17ec9598f1c812316cc2d887190016133ca58957f09ba02448d7816708ba0ff4baa4091862a457203dc34308b901e62938dab008d01de3a683c080231bc43778ba4801b413417e83011d81002e00681910016134c38c859f2d761e543c7888d00224b5ca498223043a01fc08281cb03ce07ac09880770c1e50c43d885850c025e2c0d285bf00f608b403c90290b2a0bdc1598f57283a44ec7c9407b8c8a4f4203bc011001600340c896bb043a079ca4992d7019d0046006821d0022175a00dc36f1ed90046005800d03225aec3c7879509a64a0c344977b044601b400895550b0a5e2c35e882509da2f74a3f90de8023006c005800d03225aec277821d0396088c082806d29264b5c34487952506223426987192766057c35c84df09c601dc2d78c311982530c6f88229002220a47ec8bc480ef1e3c69e401b801a059c10e40139e9639bc0da8fbc80230e7c798400d8022003400587190026134cb0296bb2ef251b4a8b91792cc6020c0c386e10c8a0b5c350874b31125302009c011001a002c26987192d76020c0c386a10026006c30787af0f62161411b85bf0ca65a4200dc7190016003426996bb01061a840c3806f2ef2581430586e1197a161427092a90ca61274a3785111bda5bac319964c80271c64005800d09a65aec04186a1030e01bcbbc80110026183c3d787b10b0a18040d2978b0b7e50c4afd865326a61912009c00d0e32002c26996bb01061a840c397790022069c3708cbd09c206840d2865320521afcc7082a32971004638c800b09a6004ca578011001a56fcb5d8187299e3ab403b87190016003426996bb01061a840098011030e533ca578ead2c0a143c2828e370ca61c34a2840138022002c269800d2b7e5aec0c38013003601dcaf2807b0a92255203dd5e500f634541bd8d4680f7150c8858cca80371c6426996bb030e064c0b597792b7e13bc00d81cd0b3e02ec03d4077a21601da009c7190016003426996bb01061a84bbc96050022373cb7991fd0e1a1b840098f2d2319004e00687191b9e5814b79800b09a65aec04186a10e1a519462540118016003438c801109a65814b5d80130106061c28785050d4238dc387870d304500460b3800b09a60034adf96bb0122064c0b581cb0e32167c7d38fe51e363fb471d8f711c1e235413e804b0136201c277923f264a151c00840918e32002c00684d32d76020c350819302ce56fc04880fd016e4c9465e849f0712072c38c859f013600442a4853f1ada34fa05bc09101fa003400584d32d76059c0c995bf09de0e2404d4091801a1c6400584d32d76064cbbc8167039656fc2cf85211ef2095c7d88e571e6218c405b912d20e500360068167012102eea5a8fca814310d4bc5836b21f9027e08496f28123002c3c784d30e320244050809f0c1e514ca1885850c021ec416b961f2d0e16fa04fc0a10a1e1434048800b0f2a582c588800d03961e3c38c80bb01a21614bc585bf013e19149d38f2a81a30284048960b001a072c00587950bd6134c0289443051e0a2430581a3086a) (ReplayFast.packedGroup 6 0x3c00d85eb0bd216146cf8cad01a7033c21d403d801e00f4065c76930e900f6007801b001600f49dd80d3202d02ee2c28d9f087500f60d3977a801f00f400d85e9017646bc3b480cb001e1614c1e85bf26c26272065c5eb0bd21da406f94912fe900f600d85eb0bd200f405d876901be445c0b780cb06960d141a680cf08ba582402982371d162562065c01b01761da417d978b02a6032a0b7c03d003617ac2f4816f034732b4067416f85f605ba0b5c34706920222099c437019f0d2c1a68088807b002c0678769007a5e2c698835b0c16090201ec00b19f2006c2f585e9007a32b41a182e0807b068c00d85eb0bd2033c3b480df05f6002c208835102e246f421795532f160d6c1e9819719322b34630813b007a5692067c00b19f21044005801b019e34bc2f585e90266068c9ed8c991202291c4b4946b068610ca099c0cf001611740d18171217502a65a584411669011e0058d128037011cc2a801a808f006c05d8769235e17a42c2983d26c252cc007975f28f1006e0238cf302661da42c29133046202a409986d90ed209d4bc580470bd610440f1801b16a2323c5618cdf28d2303a099c0470152170405d8cf30b0a367c5a88cfd1586315c103830d0c2d011e2c2816b0ed244cc0238231015205ac36c876904ea5e2c1ad8923082209645aa8ac71a22324c0998ce284b33464023c16b0ed2161489985eb046205ac36c87692f1602a40f1801b008e09b49b3825880371c2439987370f2a1a5c00c9275064e0ef400d4259846202a40b5804703c61b643b4827504da08743058411062e09645604317840e3ffa12ccab7157e0964550426d8ed25e2c1ad86d91246182c2f585e9082225641368b4d168e2d6429e831708822cbca35908f0e1210c40448737021249d218bc77d09ae1bf48ff888b122e244c063932122422cacc679275165d011e0b587690b0a44cc02342758e0e442cb488236808f08c4054816b0bd217ac36c860b008d078e3b4978b0c1611741dc946b211e1c24218961928fe27fa023c923082209d45698d2b16c2327c103804703c6348c8f78c1e82d7183c054816b16aa345c68c8585046210442e084e1062e324c6cf8bbf18b610ec5638c132dde04ec22287031a2247fc48a891311261f3c0358f1908de4ac468743178886447c0cc8ac682d705ac30742598a7a135c0649395111622143a298d082d70c5c11880a902d6161420884e11f9e09646cf8bbf08765bbc381832f27b6240488093dd24a6305a197c5851b3e0bec054821d18ca3fecc178ad084b310442e0825927b624044858a470fa6185c1038ab684b3104464e8ced1ff62b4421b81e3305a30720b5c41116be183c9ed89012202170436d816b24a614ec12c8b58862f161405d8d9f18ce02a45b0821d05f62b4c103982e84db1b645a7895904d909d65078274815309ec054430d92064e6a17ec70901aa4f2217ac6b909da20a43ee873685c351ac21842938da2262a12cc7030d021cd212bc3df011102a611885eb0bd20a4c05d86d90ed2248c05489e719e633dc37b860b2f16333412c825719be33d426b853d0d9a0b8417a8ccd09ae33dc3be86632fe618b2170c35b191e279c208843105c22f1a054c23101761b6449182fb0ed20a4c2f585e901522b1c4fa8d110dee182cbc58cd104b2095c67198011a1e135c366847305fa10bc9b68c5a85fb0d6c64989f5082210c45e582e19e1a065c82d40a9846202ec17d85eb0bd2161430580a904ae6004170816f085e09646658ac119ca645c62a42598db21c1c273856504b10b8605d860b0bd208c43b4978b04ae1b6449182fb05261044289816f085e0b8417ac7391b921e64c7b810f071e0bba170d80105ea144cbc5835b0bd2198c3ca869702ce46d42eb848722ae065c17096e110ba63e42ca42f59916313455b991719290b8637e8889119654b49578cd482df05bc2184293846217ac2f48d19141e327c05d86d9124634ac30582571a46011c13accef04db1c1c7d482599a361cca023ccff19ba11cc36686f90a7a0794bff80470cc60a74ac28c1e84af4ac40b39430808f337467f8bd7008e0a6c6ae8d2284931bdc30d4241882233e464c8acd1a262d6c66b8443277606640e295a517a204ec2178c6084630beca35800b159a33e4630822d82763d72112c67f2b3505be0b3816e84274eec80b41a3801634c20b8cc99088230620b7c3d927460924a74416ba54e4f6a0afd4031e322f32099c77d30f9034654f8ab515c625f458b40478ed61b5c0239411258902c63658bcc80f700acbf34063888a301a023c0410ed64ac41c89364802333145d4843f1891002e03191af00c6011c00587190f620044068807b05a25e12008c00b0bd617a402387af01be1ec4aa9806300221c64208815f214e14c47b483510e9e127c24c842f085a04cc23e8645250a5d8495280b082bf1c54273830f2ae9054e145839080c7018c023871900160344217932728460b6416f87b10f5e554c008813302a64734c0082b3219a403c7ab9087207243c43148f61070a2ac20a9c4d32d76592c0c394310c89047e972830e80f74ff4b5785fa80c7002c023807b0bd617a43d780df2aa60044099858500c65d84100944521dd01ee2f480470f621ebc005871902665e2c03d930d26c21f14c1e8f69250a0fe4322847d2c5646d4baf407b808e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c7c2c6949523320f140379325132a560a50cc77f27a6316a4ffd883246d27ce94492f285fb1c2422a834524ea0bf4070970b2a3256124f7c6db24aa63cc1b149d586ba261a4dcc6692289266e3bf85338a6624024c9c6c50eaa1bc439d431992aa0c6404893cf1305263e3b09848930f1d7c2bf916b309d260e21a90a89253520cbee8267093643f2493c76b2a0102460488354924b0aacb8f423184621cda481c437289123567d28e0e91a707049ae48b38e120d14b8548ab9e863fe40d78fb8911b10b4a1042d181c20b42428c6f1187d1eb620e86c50f591486add8d1286870acc68943199a2e107464942d18e2a0d0c9e4412ba4ca24347b74091812201a49188d1281232b1ca569163188e0c64290955f01220b4426d812b0e0e515c27389e31c82162c428834e82570c64aaf8521188e458c04882d10db2182cc7b95492c52136cb8182fb02550c3e71194ab1c6606bc70342d18c1e5d5436d84e105f60b4439387070e121c9442c8e3f09961444ad9924085a313848c08e2b05a210dc9b888d685a30b449c988d681230c64290955f0342069444685ff0c0222ac36c84db0ed252b48b1932b0be6061c4598091061e0802459c34f1c821c943cc412b9a02338c688848d02564022446c1a72c1617fc68b8cf3192610743678435303a316a434c435086e0dac11f83a686332b1c290955f0632458ca56835706b244fc0c394950be6134c434876927da0b7c7134869a27e5d5430788590bfa1ba41da830f03fd0c66290955f22c652b41ab835906321da437388688633458ca56835906ae183cc5d918310ce58a418c93491982338a434c5ff0c025aac048830f0402061c95e967e8a431484434955f0b82006c2f98187032607ec446860b252a198c34588b316022bdc56c94e5161d22ceaaf88690a42006c2f9818703f622343059611031a389a446cac7003617cc0c6860f1f9e389cafb982d2b6520bea3e8fca8a432b1c8b188b310d2182cb798d13111a27cc4f7955f03960e1c26987950be6061c0fd96110a42382caee882f131e380a459cd011a32345c689892d19e521a656388692c16458caaf860b28da0962455c769295a458c62381930be62ca4b5584cb06e21692450c8852891222ea069123271921a6563960b2abe222c2ff81a710d1222e8548f5d037a405a442ce43241e38e21bac0332d6d08ce1578375046521ce130948290d7324c68c8441182521a6367843490cb1ad435c873090c34be48e3984e90b31d2c3cc47d98fb24182420d57d246520ae140844e8a1f143cb8780c48a1f143c71b40cdae220334b8b481d8d6a1ae42709744900f48c498694a68ba335ac2e88d7a9007521c7e040ef81e203bc75747fb85661fea400cf6f27b62e123fdcce90a7a335a3facd1f1a3a08f469647f39ae2172c6b547f18fde3dbc67e85c31a151fb63f785430e89186e30d87ec8fdf33e42e18d068fdb35142e88d508fd34adc175839907c51f9ea9d82a12b191f7613e88388fb7515480b47d99b7240acae48e5c8d1b1a3c34680888f9b08ac768419d800600140ce44c989925a523a2ccdf0b863382047c08d011e37da39ad01103a242d238fd0771d023d74854908b12524ffc46945d7949e52121b0c3610bae5aa21b0c7070a6a5aa434083608dcb1a0484c40959dd20bac04a86dd30f225fc1d582292b7a47da370d69d00691b3629796b10a611a6e1b883c28cab330c3cd417f82e605e40bf8eea8c93111c319c02d2c8118be8318ecd05fe4122316c62d03a22282316cfbb03ae3a82314c7910ea1186e2e585c31a9518367d38eaf03ba400a170c4e7203a0b822fdd0bb03aa3e5a2f5d5c11d0d17a678683a48baf131c29845af8f3e1e6c3b595028b0f1b8c306456b806600da27ec76106ba13f22b3c5c31611156e57d85cb15e9106e55d8b2108362a6a121c6310486512a2a7c7152a75151e6278ab31642105c55d454193360ae2282c10f28d9138e040990089bf1d7c63b406384d20f1a008c063002112ce88d9530893f1d7c3ae876118e5124688c8aa0891f410440b4481888a2a82068c0d115fd11e626484c308d902c636980b08843106c2108aa888ef1d549f344658eee539c3c4445f954e2fe460444579a1e33cc2398cd0887f0a341f14433a87a33c42e88d08880b50b4a178bb687f31744a7943e1882a3152021c35d199a010c66943df86ce0f64a0c93cc87a722cc30a43cf88ae36542e585c31b610ee62118c5a873f1d7c39d4397a68e166a12bc3e104ad0e464098ad117aa107c632438987123dec5de842519390e2655b8a9508362b421bdc74b0f2d0d3668d8796869715ac2b3808886770a8c01a432f847e0e5a18bcd1717961094563430d846a0102170c6dd240d09d635a86b90e6d025eafb80c32d6a025c29a426da70230ca12ccf5d1d0206ec80b4241a92a389a11bcfcb1d0206d47ae40a998d62f642098ca080c702a4221806284631c0c0f1c01b24d1068e221841322464fea0b7d0e521ee192482c40bb9d863bba01ec7070a71006e26984cf0e71003e2f585e90036003c3b4803d034661d4170400f801e006c2f585e9007a02ec4fa80ce817700f491880bb0bd217ac00d800f007a10dc208834505b2033c4c9804114b226e452e8f4514a1054e932966e8197014402b8530808f099c01a403d808e003e00780cb007a) (ReplayFast.packedGroup 6 0x140c1a284352e5111c6a4697e90cc63104681439f883a333c3688cf10ebe1e94484870919c227b437e91731a064c8462098c71791010e09c860700860e7c20e8cff0ebe337436887a5120e224c44c8d3513e25da4893855308de04ec3318d23275e319a1cfc709083a4b7c22a839f0da211c43af857f0f4a242448385a109ae192c31592b125ba45cc01397648c57232c6e986f90c564c8412a98ad1799192e368875f0f4a242443e8473188225149a886632b0a4e8c5dd45a18afe28b46c491730f02360c9468c41052631c2238c7091aea29146d491730df2368c78c890911964c8447798c717c50e7e20e8d431a9e28846b0857f22e61e046ac8f191212241c465928d11de0a4c63640438272181c021877f083a11c437e85a10da259741cf8cfa8b4310741f58cd888e3332c20e93f3120e22644498cdf19d6154cbb4813b19ca192c62a43eb9866471ca0240438efe107430380430da2168437e84710ebe15fc3d2890912024404c5097bd07d62392238c6fd09ae1b4496f845508e21e94484932111122fc45e345a18da2107466f875f0f4a241c38489df25be339c8b997d919ca0d746208c550527198c9d140438efe1c2420e8ccb0dfa33342bf89d725be115466a9173091a334c52c8f1918a6010c48341398272304430381391a1a10741498eff1a8904e609c85a08c971b5cc4a42c786ba297209cc1390c0e0b1c66e8cff0ebe47d22d0cc0d183e4be448987cf309e303a163c701053a10743bf844128be497c3a089010f4d04e6677841d1dfe262c3688676820352cc0808d0d0202342c080813919223414683841d0efa1b1437b839f19e1040616381011a6d122e1ec86cf27464f3c1b3858b05f659ac9b592ff086e2d249c58e5e8203024409c82c71a62327c430848b083a04042d085cf121221f446598ab180623bc6ec866324722fcc8ec86071acd173e20e984f0cf61d546d845a18f021b14a1d87a51212232cc558c891b6215fc4c7448b883a04043628de30eaa1e94484890710fa224c44c8da90ef6171489389f12ed254a4331846f0276374c6418bef276247646b041018d8a3e246c48a2b1452363c3c087550cd245143d28909120e232c45788990b425ea4325871d180a1e1c1ae8273091604042e795e090c333bc695848d0f0210743628cff0afe613c4c789091196300c477866310c24e8c3b58c7e90c34e8c3cb84352c524272163c2c71a5e024409c82c710c123069e782fb263111e667e843518ca426c09d84792b4e3d02430cced25f2245c4448d29091a088461c473fad2a1812163c2c7027202444a68c970e7e32a469692f9091a245445287e1195d1cfe64b8c8d25f212348df89170cd22224110860719490b1e4ea8139058e218223cd629095243ec2538a3108f21892163cf89058d19de3038d38858f1074362898b0efe0b1c97c873b12261f3c5ff845508e31d7c39f8a9b19ee0ce62468a58858f1dfc163845519be1d7c2bf87ad1212241c67388cb2ee60d6c1ae8fa118aa00541ec948f2c0e26ac12a83a7086e47941258ce4858f1074362898b181904e604881391a1a342c6838c910d8a10744c58cf10f5a242445782c70c0e333a163cc1119c2523429f8a70827302441638d370272327a112d7bb2cd504e65218225141a28246988cef1a6a1bcc3aa867b120e224c44c8cff2e6a449cbb482810cc619dc09c813b291a578419c8c1e844b34c46778cff0f5a242443e860719ba476429f899f17ae281423782251a450b1e0488471193a34bc67692f9122e181c66d86c709ae0b1c460870f183911c623889d59932323464792f90ebe4452238c471129b10743bf88610d8a1bc4b2e873b19f61d044c3486199f221846744471812211c44ea841d087a11044a692f912261f3c54f875f0eba303cb388cf4929b253460649d5883a1dfc4ea8a8325f2244c3e78607309e4fcc6a44a839ade3bfc3678c2b0b165b7a4eac41d0d8a1bc48e787ab12261d0489087cf225d2536134948e88e310d420e877f13aa10f423898a112261f3c4a68607309e4fcc6344471883a11c24eac41d0efe275454192f912261f3c54d8a9fb09e19ec67c4a9b8ebe1d8462b4a8399be3154b38857f06ba27f46724471950611c41ae8c5495071d7c3b08c6e93ab1dfc541844117ee27546074a83883a424253ac41d0d8a473c4c589130f9e2ffa2a2d34f2ed10ce62a28339016d297609d97c494b31e04a478c4529d10246a5980908b5b16b4315488b8882222a048c091158d29461b78d86949f0534a144a478856546a50cd7310791214627684eb10a12656225858110d74f5c71a4851a78200d2048c0910a43112c18cc1a72ab64082159d6111c4d024664980911a3102a63b1884c81230c643058d0112aa02a40488319056647c426d42b381520c6417e93d90efe316c9e98c12815334044aa83190c1602449e7852119e60c643b480a908625bd462d813b19a22f2c8b880ab1a1e59c4bd182b3320e3812339c70f058f1b1c163452186321b9c05482a12f0a19cc159cd1319a2338c68882b3186d02a64aa8d010632182c18c809118261dfc428886b0f7e265429093cf053a244c890891710625bd40548e691f5e2ee24cac7690dce286421795b1263216342c585ff292a53548cc899503f601bc9fe95b31b192656273842f06ce0f64be795b12632)) (q (ReplayFast.packedGroup 6 0x7a4b0882f125de3932187c61f0c0e085c9d184350f3e1e5c3a5874d0ed6515c0f581e703d251b41e495750a625cc41148ee922b23dec3ec428780860244080828683ff07fc0fe94950a320c3a1cfd46d2b3a23ca143d29104ba11e431282fb091610d4143807f07b60e7c31285ed0c0e28cc3cc88590e9a515ca3688fb2c460fb64378d2e850f1894303929101962a8c143839f8f1e342c60e8cfd18ca15fc20a89fe850f020403e80d72dfa052caba8d732326129435d863d005a00cc12895cf25de0d440618e0084bb1c34bd9825d0aba0a1c8f1839e850f18743449483050e1e7a1cfc25d0ac6155c2ae861d09ce1c34bd98b6d073e249c044848502ba06541f680dd0a4e505452a844f0bfe11b21f6c1fb279e567212ec4e70e1a5eccaba852f01ba126c24a844f04ba478c1f6425d8d120974a41444fa1fa29521f6c70d2aea035cbd9839f154618921cfc68910e505c63bf93d28203010cb678171193e0244021810102e21584bce8d0d012211e420e85d30c0e121c69a875519ba33fc36887a5120e22943f041718086024408085610196113c0b880e13066487c2b58eb107da0e7c2438455251211c42958c970f4e095437b865082e311e41cf83ed0396174c303848719164c1c4838893114a22646478c910afe326cb9a85c5197605c4bb4444f889e04022b5c56101c235cc0658a3306c2157c0b5444f808602442b0979d089d11e651f80d70ba615840658a331a3647ac39c9753069e60843cc8859010e47cca42874d1b3a15aa227c44f18223bfc678444f8c0e1074227877f0396174c24384790b9e4fcc4838893114a226460d8c0f0b8a32ecbb497350afe05c60b885a88b9f302c23cc41d13163bfc3688ccc889f15840658707146647ac21b80971cce4664a248f43042e06d468d8fb91d4a07a46b94171827620aa080c10102e10fb63bb877f196d0e7e3af8755196108963a6835b0cea4e220b8cc9f19321bc4362817112261f3c3d1875f191d05c68ef8c908203010c0488101073e05c41128ddf1b8636bc6968781309e0b1c4c38907190e0d6c44988992ed25cd48938135079636941d3966b2f723752112cd350b9e241c44c8893044a34320b8c3ed1a5a1ddc0b8973d1a0e1ddc20e81cb19f2349466b857f0b8a613c3688cbb32421ea448382c70cd6121c45288990b52113cb9a43ed883a0fb43bb899287db1074362898b1836342420e973d1ede240488089091196241c22a877f239e139c67d8d2719b21db4bec82a107da10dca7c8bd2873f02440218101073e343469885cf1a6a241c4498899044b33fc89397352ed2198cc6983cb026a04ec1128c66873f168438684791832181c1cf4479883a072c362898b18221074362898b17fe241c44c88a511261dfc6078c1b0afe171489397352ed2198c33c813b0cb6113cc4d439f883a262c77f8bde8203010c080809084c315fc3c0898e820304041308d0d091633fc2818d311536319c2bf86c530910986130841d09ce33c46828d070ebe1eb477f86ef0efa1b143d58909182210f4465973d2f3a646c3b680310542516c24581490c42240a130c41d09ce098438a979d3236158c0168031091623d40a48621086a5122130c26118323bfc67c42618efe1074362898b181e1d7c2bf984909162fda080c41d0b4204046868d0700f23042080c4e70b421c34bd9841d073e34c460f8cff0d8a1bd4c278909120222bc8aa82610202035c3a5868716da1e643cd868915450e7e3bf839f02e330640b88478873f1dfc20e86c514ea262c21e8c0f130e0d6c1ae8fa117ee46641cf426189ce1c34bd995750a7214ec2b184c30e3a2db433194830f3e098455145a1abd24a22281c77f0f0234aa23cceff14ea33e21cfd31926d60b9c21b4101a8ae1b3c0cb985118cd010e08098190202010c04842ed843e293c9fa404380860e7c1768cc9197232ac23c8cc7195632cc97c8915114a1f84243848d043e325a23cc607194e32e437e8cb30afe135c4e7870908aa4b7c64b9173091a32fc52c876308e6314420c917117810bb60218d370086342c021839f05da33b422a92f9122a229444c8cfd1a664e943f09735029a424c1e5806288331c2436e83452b0a1cdc331853b248d0bb6303870908aa10645258d531b2645cc6db82ed27464f3c36786630b8215f498542ed9b6e31ec21a82ed22e22f9a20cd2df19da1bf467e95a11a5215fc52c8c65082a11e21cfc043193a010c69b8d0b0a0630e46768683183a1dfc26b9857122e2454c5b889327a631942d08419073e33f22d0c77f27a63194c2b891509ae245cc5b88cb08820a742778d6526421b0431585a0873f2f546998d21073e4e2a315c0151132229444990a90c5610dc32592391852198c4778de08cef4d8c39f464b9bae374424687e08c571c0cc2687cb1bad16866d08be12472198c33e88ef1b4d140e3038ced19b6342c26b86830efe3074c2b8503122e10547bd98b718ca26cc69045038efe135c14e844130ae1e2c48b8835119662dc6b286c11bde140c9d1866311de1a2c6e84503990210d463e848d25624d3484d44718e121044c1a8388873f11bc4f840438086324464f860719163234647813990424be2021c04302723434303839f083a115466786d119e21d7c3d28909118633c43848ce11a121bf42388d05224a4c846818bc90dae) (q (ReplayFast.packedGroup 6 0x58ec23d441f927e4eac8af4171812e0c3c33c81710cd6107c2eb89151226224c3e7893f273633f22ebd25325f2339a20fc66b0a06327c1ae865082e319e4b1d8171012e0c3c20f8ce11a1a342c37e92df291a341c331854321b9107e04b8171061e175c33a8ced25f22454449841e8ceb4b7c33a45d7861e175c69b467982e20aac90846758ec24e6c97589012ca633a2335cd0d1a16341450d939a82e3025c187867902e234346088c91088219aa0b8c1710cea4e6a0b8cd37183a05c464e4675920e24044499101127e19d467f467986de112c0d38d868ceb1dfc97c87b70dfe303204bd6cf012d19ae6858c91134630422e7cccd01562f1a202d42d080a313223dc61106aa10cc852438b912624fa04bc097061e18441aa8363886643ca0e4c75525d5025e04b838b03921b6c2ac8c3d09ba50041b1859901ba1dac23d97870d163b7c22741c9812e0e2c0e485cf061d18ae38384dd09b639047e745cf8ab25e7445c8363090e173c6788c1119223bfc3058d0a8b9f1dfc335915f1146229444b8915127e1eec5fb84411899107e49f8cfc8717025c26e838b0b9e31645e48cf1083e04ec305843b2aae3d0c0cb94232b264b2c30245cf812e182c04b838b0392342c6838c590d8a293464892b910ce30421c5c0970c160e2c1c8843b21510e2e04b860b061e07243bf809710ce0e2c48091010fa24fac3db438b8efe0e2c21a866b215219d4627927718c90e2e30881a72a420a943a5874f081a5e8c2088237105e1fc4a4990f285971b5c6c84097861e0724165809685c358ec626841d18c90b2e38384e70c960b2c20986d909b6316435f89e31a0a1df417084e70c565b8464893d318210b2e273864b0e0e104c36c84db0d7e0b2c170c431034e38aa165c70713c6139c32586d90d7e136c3d0877f056a18acb708e41054e0a8c33598792c3260fc1708663034217fc2d2848722be229c45188cb112e4abc49f98fa812f0724187838b0b9e1da44ca8431012e333c6838c590a922f240558c9105361b24678942d06ba04ec3b391710faa0b2c9a08d03182208d42d0992122b2191204bc4310c2219e438a99212f3a025c26193252d1a052c450438b89ce072418785cf0ed262143158679192231646678d07182233c420a86f108820a743c5813b0ece497c3a18843112a23641c5859727d253ea33cc77f0cd619d463094ef18a519d63bf813b127e1d9c44a94fd22023264c2b8c188cd70a24647462b854a069ca90842d0e9e10322e7c30f082718443074205840a3134632841d2151081621a963b21510726273862b061e283c68685cf03921b6438384db0d7e10c42008e2a8393319c1878d0d0c56173c67f893f113e203c44a9155113620c409d8bd7083e34c44ca8c9f0c160d7414d841319ba0fd421e988f0392065c60f82052e29173e5eb8c671a6e173c8954651940233fa315c62b149a327c633835d082a34343b4830f0c22139c67f9885127e307c44a889f053a455442483ef07ea0e2c21e8197079618143a78fa10f364cac2f9464b80a2015c01e462b98ce0c3c69b8d0d0baf4e6c2e7c907112624fc67f447988f234da2d4c46909511416a3685052cce18922b5ce591e663f9a2abc35120ed14ae01984a48a334d8c94944b388760d447889064891715fc9a844798846319a023d7dd2906126c02342ed86de0bb21f6c42318b10e7e9bb936a872f1b445e1430f8a42004a168d425280a4fcc5ed415f82be33d2159c4f121ad0a2660793d318ad0a1e19a8c1084bb56740fad46d03e9004e0098609012107fe2398397140904069ec8bc880870a7422094608027040464e80432d9e004a0fbcff91cce06c47dc41f5b13e234ca2440138086004c04881f52e7a158c2d080e10e2a157447e80bf08aa648402b862125f652540ae82d1086e3deca2441f580865e74009c091002618840218091002607d40808561252207dc69b8d331a5234bc334825c83ef158494885570ac607dc0ff86631a6e09766858d3319fa0a1c69741ff8e1a5ecca4197dd12520efc29381fa83ef07fc2ff86cf04b9004e0fa8091008604040fb82b3042a4a440098a3f207a07c421b8f7b2129004e1879291073e515c3a5858b29aa0a2400983ed0a3211c6b1785308513181c187839f28ae15f43a592cf2aea35cc29886ed2aca121c1448dc71bd235a46f38db31bca4d146ed4289a5a21ee448a88990fea0a221f6c607002642f428c8d730a6255943fa439f83d642ea187c215042e139c065870d2aea14bc06e81f103da126c24a880323c60a542eb42b38122010c08081f503ee1892144d4371b7637848938da6850f5b6489341f78c3e032c14381f70c0e0a220fbcf4709ce1c1c51f85d3184a0374c948033059a29540fb972085130a1c14494570b160becc9482b30a610a267a3966706ae5984a36960b07d90a1e27380cb0e1a4d0caba852f02ba064c06e849b0966113a0fac091050e18840488043050e04040fa425d886a0e7a0fac4e70aba155c2b1856104ba4a4430e93cf086a07d4a2b92cb16da014492041f5a94e4f3c282839f2b3a38040fa81f725de3ba429c8057094a2db4019879f21321952143c043012204041439291042a085c27380cb04ba11e430f94a70c0e0c3c9e784352b4e11c4524962f07b60a2401680330caa4b3452a44718a5e14c435986bb03e2) (ReplayFast.packedGroup 6 0x13323d5c8ab0fc21f5478d468781d64e1c074459d870a001a281c7370e721c0c34f44bf89ce503a100c00b00d107de3f881f681371f9cab64097812e080434384bf012e1a1c04d800f2dc9026e2818687012e026c100827b294a0414089876909b2136c97b93ed1ae61fca25fc5e5042e059c2de84bf0b72015c45e859c8d0f025c04d820114da187cb7242018fb218243d594230fb2026c04b87cb02ce09ec3ef800f0f26136c46b93ed25ee10142c281a1034a32b41d68bed0d0e08048e283430fd91f7e04d93270f551f2e993800f0f261f2c9f692f728a512aeb0884aa8fb3025c13d82e1086a1eaca1187de8f7f39f43ec90128f575b9404b45018f7e43b223dc4351141094e06e82528137203c04b81670a0611ec04d81eb0a0247243a785bf03d647241b983712aa607a4ac08167034a601481487f71732165204dc09708f60bf4a50850310aa5b940c8809a84b7096c803447b812e059c23d87ab04b211ec04b850310421fdc30586e728a5208623d80970a06182cb72960528d91eae3d595610b7111ee04b8821221611ea410c09702b6389a407c6090a051fee2f293d48fef1da426c800f0f351fce202834321411fc63f88c2f1f4d1fc60d981bf1c51140e04b8503012e09ec10247df8fbe3fe23f7d69b11411fb679e8e6103763fca3f0cf1f036e3e9a3efcf5d01e306f485440ef81e203bc71d47d983763d6a3eac1b31e0d1f2e3d986b522111efe38d90f48f5b149438b47ab8e965e8a182c00d20d2410c1828ec68f5306ec73d47a78d6e4a6a3c5c7071ae61cda25bc4b1096e43123c0cfc7036239f2117c22f2fd915ae32b909888b715acba1845b1fcd1db6a1a83c48e8b015c23090fc8e7f391c79281bb1fa90b5e16b82e90d7d1a267768d2c8d0f00d461899388143032c05085308cfb16f402b8c74897f1d2c2dc43e182120f8225cc67d097e43ac25c90c68d071a0c6ff81b11de91a0e0dd81af1c3519f625d867c82f73cd4a93817a87c3149c1f042e38cd60b8a0bdcfe902ee05ec78a467d896a12f48684675896212dc85f44bf896e12fc865466bae2206f48bd441f883e3fd22d6cfef1f6a06bc79c450384f610d223dc16708f607f2280c167286a4722024c04d00923ae223dc16708aa608a22dce2f1e15107e79f81bb1cc50d0e3fd834282b7052c0a4942302b50f86261857886bf0a943738ee91e0a1afa181d0a30b463dfa0a0c7f702810bf603692e2858b010416c961882e31e044e640f38e9e15f42468781114a470c2d64097861e0d7cc0c861106be03cc0b8809719c234341f08d0909b60a242088d0505fa4fdc1e98bc90efa1bf462c84d70a7a493436a80ab10ee220488088832f1220cc3df851b052e0c0c21e80c7182249cc384833306620b14ab6823b0082340a17ec2891a0a1df426d841118b21b6464884310f1630443848345278a1cdc28082fc87c303cc686809719c205c43c1843329e60f4e3058cce8717182c2b887da86bf05c4305830f01e6341c04b8ce10a8618442b890ee82a306d47e340f386be03cc0a8830f02e2315c2e1860b2462314c630806914290d7e079830f0c2205c404b835f0ed2524430592310ae21f6cbd180691eba04ec67c435f8c220d54a1e860b246215c43fd90e881e70d7c0798c6702a20c3c0b88c570efe170c1c58c610512182c62f8c53091a46ac982438b8a8653d21afc30f02a203cc6338c630dfa30cc48a8893114a22646338c631342267462b875929c61f846c28209041612b433542898e06278a079c151061e05c41af80f3051224fc44a910107161dfc61998a1083e326c2208487091a306c10f8d26871704ec64f8d3506ba5f12144c43319fe33eca7983e081e705c4187815101e6182c49f889522024be449f8893116a647c66e40f382e20d7c67f8c8f0efe4f4c3058c8f061e05443bf828902e2184466680f319f2136c17e843086bf0c3c0a8817106be182c2e5973f0cfa4be4a798915071633321afc151061e0d7c69a847b19f50d7e187815102e2025c1af83d30db24fdca89860b0a06116c49f841f1136123443e8bcf249a33521e9c1a70c160f4a23dc47b25f10f4e30887fb0cea0f4a33eccff19ba2f5c49f934724990f4e1e98ccd071a2f1a33ac88d087a0f4c67f902d19f10d7e3b485c10b8633fc1af93f711d2182c22dcbc719ee237c666435f8dfa170c3f787ed0fa2245c43e88af06be0f863058ccc86bf135c92686c7318213e45e38333014a1b9c2169152858f170c3f94151812e0d7c0a897af191a315467582c719bd0d7e0a8809702e2116c606876918aa5ebc3e28c8d19be10f41f0857f13fd054604b830f18aa072c677877f0e8a337c2bf8767127e04ec20f93ad112a224c44e94fd090e440445a8ce90f6e1eec2eb8617263a1bfc1048ceb0fbe0b1c1af815087a7170c1e94171a96605c462c81710cea3192335d1270cd65cd233ac171012e19d418746798412578233acc6718aa4be448a89131232224c3e787d326f2317433a8c610cf2318c3aa85cb07d6315c30b81bd142d19e69588c571536444233acc2318ad19ae14095e08ca310748ee447ba76a24fa1c6c53d10f249320a9c44102a6633a079c7d112321f4c48b88af111221f437e838d29f6267c11092d5244e444c92684b9009e09fc07985cd107d0f4e1e9893e82e305c41878679086a)))) (q (q (ReplayFast.packedGroup 6 0x6b422491192eb21044168890b101a17ec0e149e3a92a20ba474c611061e189447485a5b1be1692474c611061e18942ae8563279e2db44d088790f3e4b2c949819528ae4fc412e9583086a28d447b812d12e523665c68d2d26062e123efcb85171a34b4a768b408fb3389c3d583a705ca5ad2324c12d253d071e308830f16c218940e398df0c220c3c2d2c9e3039a525454d447b93c64f3cc6f85a50aea13443cf87970e96133430288d9103a11ea2d2d3cf022a04240878ead0c1a235c0b49617076a10ec01780290f3e26ec4148a54899b18149738eac838f18441878b610c4a158c2ae8611061e23a427381c714e2515c0e6847d0e961d3c2c6949502d21eac713818508225844b5a850f05ca0ba407a84290e1a13349c487d91a3e309a0e3d69b0bfe071cbaf847d0b4a525409488a1035a10d404c80152c2a25ca2d2c07b253e192404c85a5024609620e3c1c7292a09620e3c197253e4cb488c8449082228ac483890b1126203412c81351342071c4f893730fbd23a631285630aba2db49659457032e1e6c3b593cf08f223a466e4195878a0654a404a9b82d2389c014945893c71ea49f8929e8f530424988454593c615143d49012952f2b8c5918b271a762c72548c6c5317d2a363428ed48cfb059433e48d18de21bdc6ee44dfb0e2234426f4a8b8f6e494c3bf8b04950f2a14a6f499393262a2a45ac7a3116a4e62542c6c50da22b72541c75f158529f63db873d30e129de246900894eb61c49838b6a89172dc45d78b9317122d14368848a94e300b401984eb14a929460a4814b00622942536c1292a6e05a252ec4e72ef92946042847c93ab2ff4c3a443f958610fc55f933712024404289cacf18662b0221fcac3157e144c3af86d1266e242448388cb1132161456789d5240210f421f8880940b514c5024a4f91562afc425d3372a962b02354d2b131722b0c3af8a5111024f3c5278aaf15721aa44254a51a79e0dbc6c3843d158a293e3af93b694671b4c3688a96884310845498417152128c678c87a50ec22ac2516d40527b64fcc6a54a2ba80a4fcc6b34a29afde357a21fc6f70b0a51acc3a836f2a6e16e450e8775090e058433186d730b2190412a843f078128866768601244a4c8c60e89a701920ff47664a19877e4ba2504cb4f16be0fac5ae4a05ac22030c0628ead005201f40b4489f913e2d42500cb2b084a2d7a4ffc663197527e62228c1a93e333fcbb48d0c93c72eb45c485c51725275e13882772035057e5a88b4f02be2d5c59584d7128b242443e894493ab632c56049cf8de24ea47b74687a92a1a1c75649cd8c220c3a2f5c5eb1e2d26ae3a7845d06420f1208fd185020e047a4d1c9c908f238524d0d49502960524ace807d00521634a2b80e51d5915165b88bad17262e242a29336933f3e54808499d8de218b49af88f49327228c3348a86930f220456949679e9642bca1f90b68fb334b46e18c871b5e1f649a794ec92c310dc1c48e1492b733ec09d8c62929b21246e28bac927f51749d08ba092532cdc59e8eff165909fe13f883e9207139cbe348fda42e2b0247dca791d5a56dcb924045812e259c5d38b8516d621845a08045172d23a667f8a0d11d2319a47ad8710ebe2d42171c8a12fca0b8a474c0451a45239647292f912b62dcc5b18b3b008a2dda472cb3f16ca25845c080451715237e53e8a7715022a3454792f9238e234246cc3b514a10e1e1c388d38f565c0c7134287850e2f2245ed1d52eed22d6c38875f0eaa2bea455c77728351fc6b0887f11c2902ee05d8f16914f245448988930f9e20045a18b91175653b45c3462d8eee1dfc5c7447189ce515c29a8d730b161aec238460d8c1a18b47ff48a395162a0453d8a7f19762a3244fcb5d0b8a2d4a424ccdd175a2d445d78cbb172519fe33187b923fe1dfc582867f1091094e273825314a9220653c8443156d212656b8af516160184581482b901e2a0453f8a8d15121cfe3bf875f30611aae6b98470809322043318547158620ac424867f242e2b24578806115a900fe01f86ab083e1cfc02482732f85226e6ad8f0d0869225e2ff93bc9093244c3e78849110761c4468875f1559220637886fd15d921e63a6879a8c631ad435982d728a61bac21d86311e1a0e9a439cb5f10c3108c59c484990922b82419cb7110662e223fdc7fb14f521562208ab690932bf459086c7122e244c45787cf0e3a4cdcb9c4843a42e47fc41d8d7688e312fc2384833973a31045d747fb94fe2a145468a8910f629f23fbd1330f22195227ec41709f9010e37f804282a71bfc0a943cf8c220f3a0d7c1af13f11f363fd87f689ff188c96444c989fe1322167c2cf0f99176e1b48bb486230c44b49417d82fa176a415c2e1159520862c690228ee31b4c3b847638ec64c2213cc2791f39203eb2a8a7881830434060400f8bca003a402c00f295905e60bc85e08f7b111453c415fa6f2057a3ddc7bd0dfe1eec3bf925310090bfe1c982ee83a70bfc0e947f380e601b42bd47f1825224ba3f6c2db2a391f86011806f0289001e15f800682a339f40a88f5a8fbf2fcc0558d668fb334b4a028de68fab00bc0a2478188661e02395c7250e5519d625d86748f031e0480945d18a0e183a163c2c70ba1183630681d703a23a8a3e5cee905d63c148e582508c8b28641e144cd8c861a6405f8645005a) (q (ReplayFast.packedGroup 6 0x60f430298df0e96585a07ed1af261a4bf4ba5408b803a48c404585ff0c0e1894b4d803f003a4d8407e8159289a043c4c98a8882b35d7c9b091af2cea637c536410f8c4a00748d7819481fb5d7c9b091af0f8a1f04986810f0d9e1ea4b3a98df146a54dc5368ee901fa0e2409c8a8081fb522c7748e150842106c54e845e807f189400e803f01fa48c430398df0f821ae4302874b2c0e20ba07ec607007e189400e923101f904e6181909a81fb17fcb4d98df28ee03f43e2410f822a201a045d855003900fe8d7801d807e0074568403f807e1844b72830e807f0074568801d16be07fc312801d027200fc303808b0b0a096c2b6810f28d605642dc950b005a5d7c0b089651daa1dd434786d70c82091c1c88a2084b71614c6f810f2d361ea4a3b897324c22282087c10f0999022e303853b0ac2161488592a92d3623441618b6f170e2eac5d3808b17461d64363825b0e390b0e885845b292a2284a359537146a149c4b9425b91ba470c44c8a1c83ff00fc00e8d3321e6342c2e28cfc807f18940ff93cf02b6181c40a97d3098600fc174856f05e900febe981610c0e2054b15862509864f3c0ad859f0f0618442b085632216149c1618b6d2d3621e43cf92c502f64e9c4b78e19007d07fe00e86250a76181c9e782d116de2e1c5c88b430ece04ec12d8b7f03fe2e6c3b597a31eb9096e00e862505a22e1c3038b6f279e15742b18b6d10f24b2c2d7929328ae2e6cb4d959d04b50b4631293cf0c0e2684168843f0ade15b496e8b6d30221e7c39487232e8a336c1e88cfc887f4f3c4d098df08f50b4631293cf134215742b18b6d25960b44a2b425b88e6096a1e8c25b08e6348212ed32d253d04e669b801d82725b9409c8625003a144c09c8625003a15a412e853307a210fcb1589d48a6715a42b0853b15e62b8c57f86d10ebe4c1c484887d2cf211bca35815b2675097609c8625003a0974289c159097f5d7c538425d8272189400e85690ada15bc2c283d128d661d40ac950b0b721dd453881610dae3b543468641048e10ec12e43d18c4a00742b781390ada5f4c17acb6d02c24f8a0acc5850ac215b4a9b85b90946058454641398c4a00742b485610c22056417a830f07a204e456190f30b8a2b1209ccb0915be2bec09c8aee87a32c3457f8b2715c61dec2e2857f0aa64cdc58b89070dae224c44c837d1852005455a42f582b2189400e85690ac20bd41e88a4f15850f465868aff26062c9a17ac1590c4a00742b4856107a20bd42898e272ba212fa289d61113c63ab225fce27292a1334756933f25fa11244d543d182b2189400e85690ac25a6c1e88545097e104450443d1803a18942b087a90bfe5a6c94f8973292a03f607e88a0867f09f419f83d0897f227c4c042f5913e43ca0cac7a9253d0566312801d0ad215b42b7853b279e06540ac8b6d205e4b7443c879f156e198c68d8fa1157e2aac5618ac9087a105c3b24159832a4f3c00e86250ad215842b6856f0a762db496e85af10f21e7c33187290e46346c34084bf094e0bd40ac86a885eb14ec96e879f0cc612fc96585af0d521c8c3948601035206aca5b92db08da1b820cad3cf003a18942b4856d0ade18441878b6d10f21e7c39487231a362da40ca843502b207da0cac79f0e461ca439792cb0f360654898860508760bd44bf810f0fed0656300981704b9043ea4a810e82b35674c3981590329122e97e8325280d071e0e3848a89bf2b9456a8c4115d112fe57f8af3162e2b8c3af847309ae491a00ec607003901265b6879e803b007425f8a85009222d4480910128d6056ca9b962b09be144c99d8afe89bf189400e84bf0092161454288b51202440429d9533152e494c5654049803a161425f8a850c4a14ec40a97d3098658aca4a946b2dce14cc2ba810909be169421a888112ce58541da87530f3e4804024982b1585169654291330ea61dac3d187fb120225cc880843d11f914ce00e97d30c4a12fc0b0946b102a130c2c285632a66515c1618b6d2d3621e43cf92c529024a1414783c1146a49e226fca8515c62c8c57f8af309be21ec3798909162e22bc3b5871d0cc64ad225fc01d0c4a1614a35815b05a2043a22dc5bd0a4e4a7a174c97104b100fe1e08a0b146a0bac22d8391007d071e5ce8b7108e62e22087ce270c0a043cacf401d8c0e00720e1ca871585007600e8a8515a62b340e381c31169071e56693cf1106070e4809101008b1f44562401d8c4a184418781c703860114316801d11b2637c299843d097e0ba48cb44bfacaa2822174d69b28ee2214504401d8c4a184418781c7038601142ae85630b4a515c3a7858d003a163c43088a7029229d471387ab120e5ad4a2d82e9086a224c20784bf0fbe10f449f401d8fb2389c3d580bf2d6a516c17282e9005610a41d39785097e007422e86448fb318b4a4a95d1233610f45ad85338a6623d22d2c6252d3617fc367959d04b10116308830f0386071c312804531be4f3c430814b10022404880882f10c2065cb4d85ff11ca228494983ff08690116308830f0386071c312853b0aba158c9e78b6d10c221e43cf92cb1002198ca2b92931212065c02288af1521070e308830f0c4a16944748611061e18940e189a1105e2684168d69b04b1070e31285630aba0d9c0e181cd292a00743ec41c3ad3609640cb8135292a048c94f8099265a) (ReplayFast.packedGroup 6 0x5e008861d01a2599c06080110c3a181c06884bf01ee0bec7a396670f421c244598961026646cc0e6860101324c4400b911b2e1a64a2099cf472cce0d9c1d283a9032658b4abc82f50e72174c127802b24a103de7a396670f4210dc21a86dd11665d6c22e8231233659ec0c994012af20304a2840f197522124bda894c81cf55d4298870d325103460c393f102d217dc017802909a6219452a40c184ba0732058cdaf1b86358cc7e8dd48023004481780b1003a179400889cd296618743038acd01822b4c5508ac5038621544cd40c1af3a3c04877401181a202c400e85ef0bda179430e85c10f42181c17d801130aa039c3ca879307b20f6c89996170bfe4d8c2c59197226210f41d9841108765214acd865f01820e1c47d40c18182240488087bb02bd039ec2a813315a604cc17d80e701e261541b787830f4211e425980f726fa44c4450907d1e865ab4ad496111f0242ac4d194388267170417d80e701e21e8437881331542220c3de89071202224c880867f0f721e643a1873d0efe1dac57a8b032ffa2b5a099c2fb06de1e8407b91310bfe535c17140f785f6039cc2a836f087604cc152919714e20e1c71394d729ba18c4b0885fd078a1afc35580f682bf0b446d740f1959a1e8441790171eba03c4099d3f101f728d4ab440e786de00549d1843f26d6585c9418242802302c400e85ef05f6181c06885e50b821e8425f976501ce1e541ec8435002246bc3e287c100d210f435986b90a8e071c31e849f02bd0046303845d00220c1a073c5ef05f6181c2f285c10f4203ec0998435060e46bc3e287c100d210f435c8547038e039c0af875f1709071e5528a85157652ec559415f80d2039c59a8b4b16d647d45bd40e781ce5ab49918e1481cf235c30280e70e961082099c01506ce4e8c0e388c12c2e4bfc22e886926c2562207dc7b508ba071c008c0110d8a42ec3da888126ce24a45a392b9165d00463d084350f6a1174008854721290346058801d261a17bc2f685e50c3a170430382fb02be04cc07d879507b2523467f82d10d8a034455e8b0d156a098458e40fba61a1e8407d830799fe2b4c068cd0d19ba034463342d19b862c8c6b180d1190d057e2248821115244cc9f887932ad104ce17d930d0f4212fc16887950f260f64a468435325229740998307158504ce3d084350ebe04ccc3889012202057c46f83078f5622842ff809312c9057e37887d11086057c44042d18f4203ec21a82d115860b843d588a10fe22d42168c7a1086a1d7c099987112024404168880f1e860c1c440882a860f04ec59c42d18fa22b140afc7a1086a0fb43d587f1114104ce3d084350a8e42a207dc01506ce4e8c0e388c12c2e03d40af40dfa9ae21ba068c57f0ebe61942a840c1893e1e9436886cb1aad02c600e85ef01621a049d185e5263a037caa487390d0a17b47488d732c2600c40a387032a8a1b7406080d10f4210ec409902f02d238544508a7881bf1874024c56f0ada0122068c0b11242095438186812a8a45cc98e87a1003a18742f285ed0bde1f04aa487390d821b74199816b11220e24a00961324e229c425f8197139a1b3c51880d11212240455086ff106a455442a938d060e0a6454940b18f42184400e861d0bca17b42f780b103962734168816b019e037c1be9629062213bc8cc81332426112cab580fb073e480ca4740fb819e1e8406988131d9a399484f80fb213504ce067813307123b3484f8ff721363d04257851502ea207a188c0b1205e00742f682d10bde179405889cd24620dd206fc10701be224418881f916da330a1bac0cf02d61e8409988c107a24ac402083752ec90f4651987a1071228c406889011542440437f8a8a85a302c4303902f003a18742f685ef01621ce434b83d104ea346c2b287950bca273491887390cc664bc3d387a1233262e416886dd08b6117c4608ab715422b4c2208fa288bf10d44349099291d116e21e845b11823e8a22dc43510d20d9c84c80f5078a07e427442d1b1721e8421b8389118228c426f8abf156e2b2455082d115a50f463d387390e1222cc7c88455266663d4a29437d8e0e25e2188c10701be22445b68076838f0054b0b94e882bf0c441e240b1803a17bc2f685e50c3a181c1e8816b02be0dbc1be80b10a324ac2058c16b230a58a4067919924621e84c00843f0876204c898914d0c024fc42ff8e15226611b43c981c71876200c3d09231233210fc067881302d6461421d913127e238540e380b1093e2b6a0e3c1c7151d10fe1b7801507b20be4b0b83c486fb174c1be8a3e8843585c756415f8bde17b4067816b2462179425f976532524ac42e987a1071210dc22e815f26ce42421e8d19924621e8439c8275325e198c34b878f0f2a346cb0b80ed16220f442ca845d087a56a41b79131078a4bb420886e505f2005c015843b093e03acb858ead0dda20cc61d941e87a31ce43ca878307a2106e224956887a322cc17b87190f4210dc1c49063067a41ea1bec4a52d4229c20afca7902be2d32181c6dd231d0bd636b868d0e610ba65318be900690b464088908858722ccb7092e724e9096e23a8c78848f30c46cf41ff86fa241a0cacbf126422a520acd1cf281a306200ec6090039043e8b789a9281503f63f787aa81170ddc450401d803a52cc00e9231011600fc312801d01fa46bc3e086b90c0e))) (q (ReplayFast.packedGroup 6 0x9402a805100e2008c9b98359064e0032011c02100da01cc2bc8023126a0bf43f98569012e10ec43391fb06ae074c4a540238042009449a806f00da0154011805100e20bf407e814726e65bfc1a9800da0ee00344ba8996804b14ec010806d00e6009c14a85790fe6014c01080cb09ba015cc728197087a069c656860b004224d40128a6f1396265c53585759dfe28da012c9350ad200942ba8a7313a2266452286c50ebe4c022bac9350aea28bc5208651138115d649a94f51386263477f8a4a80a7008414a806d00e615e429d856900de015c028805300e225a45aa888f12da15d44af85bd29ea258a14ac5950027009c3088935034e004c30e8294804f009c31082fd004d16562b489588aeb01bc0398cad0be515a62ba806f00da58fa010c02100de01b4b1f85690c22008449a805700a6165431185bd061e16944b145958ad2015c0288eb10ae733044ef456985fa0086010805700a21c1c27385388043015c0298cbd004218442ba8935061e2562010c0210aea24d43f08cad004a311c2b487be8043008430395b4804301b4039806f00e243542ca85750ae6009c01085f700da009cb4d95170fc2015c0288cad188e0cec4f345f7926a25745118989034e3bfc4de457580a2014c94f4573a462283a013c05100a607ec2b9402581222d52010ca07004600940108027035a01b403782190ae701440298ead12b1009e30482fd0c1232b4623809100e6182c036805100a607ec300864b0ae61f6a012c935004a551c04b4025aa8e009430595b4804b24d431685f700de008c0a3806d04320094013807100e6603412685750c0217fc304860b0c9611f445085732ff20ffc200873923f21a7ca6b87db13e918b62fb806f004624d40a3806d04320084446862c8bef01bc0118935028e01b410c80210bee136c9fb83fd0c5b21c471345f780de0154029807107c6177e1b783c48b771b0c60a45a580ae014c2bdd0f3170643922bbc5770f6d0d5e036807100e61c9c2bd83570af1165615083450e124b820e9c05500a2014c772907703a625622bac06d00e224942ba834e818b1c24062457580aa01443848330826723843bb81328adf3afc28a90528ad3279c2e189ec8acf09040e642af8de6630a01ed10b035606a427387070dae1afc8b2892b055e1264174812d007915962c292928ac704bcaca81ac8aaf3b1428a90708a8f2b3c699841d193514ae26e852a8a8b005475a87508a671ba415186be8197014402b80cb19461fca295c6e90d7d146634485568a2706042b345058ece5f5a274c2e109bf0f6c56844cd8dfe20ea1edc2e107b6133212ec6fd01920972266c2e11555131eb1494a30f2d12ce2738a3f0e0e59f448744af90ba245c92e44a39ffa3b3c49c42618ed20984bc5449fb02e61ca247c6d922b503c6756949501e111eea6885b12e59108626d86d90d164b7434884212529099692c8269043e1c3c13282ad093a450c88d816527e911e6ab983c886af219c1ab445fac0a003c8b143e18212499c1f085270db64dfa22dc48f2ba910fe263856b0cae14aa210c00f2c79105e0c185de87db0bac7748f050fcd0f6e20b8ab687a324dc74b43cd8c2642221d8c3550fb50e5e04b8aaa86eb1b649124247a8d6025a024c0490bca091c6bf92b480931794123879f073e063c024972b0e7101262f28247256a1d2c2dd8048848f181c4e98695090a0dd434b86810bca2054be9858511d60e5c09483b1094600b401981ad0c120074a4a82471d7a060c241874904a244ccb958dad06de1e443d386e5078228d4c2d82bd26762f845d988130c5d0ec6be983750ac254fc51f8183020a346a1cfc3750bca00721cbc3750d2a1a5c34085e523c64e3c31288ff1da90df61d885b886eb179414a433b879a40042c8965686570cac568410d821a1fb2195c41715550c4642a8abd08822b4a183c7150e1e4692171c5e500d10b4695d9616852b014c96c42618e9e1d343e087c50d660eb43e6425d8a3622246df424385f60e920e7d3a326324f3c34a94e0838f003c9e740638e1e09a432e866100c60a5426388cd031e2924082832683871bbc4dc419382e23352023d7dd00ae011a0afc7550eee60c2099d43324dd03de153833a81e33c5c74381cf1e0502c603f932c802f005c8d78011003a01a49b092312c5202c45c68b7b24562e7a058d30d2cce03c200bc017003a0044b3380b101e203dc5b040f1a02e0304afc972d1f96547c0e78ee48163181c00b80110f4202c407880f7933a2d6a058c017003a004480b861d21de181c07b84bf01625d9486b81332c1657e42828f971d0209640ea84f1150a11dc56f4133a02e599c7e581cd039e55ecb968ee514ba5c62058cf470b821e8452184bf215228b421b8435120e5d6c44993e50162523468f90f681ef22a422495f90bf5005e00b801c81a31b4c1cb40c58f4e0caa00bc61d00221e84b3380170c0e0bec06880f7026603148988505265a2284a008a7b14fe2a3c455884a818b0becb3387a102be03a406286dd169e3304b1496130e0613ac8c740c59e8e599c062834f08761ce4331962d1146466c1fe8e2682bf0dbc7a396670e0e28fc2e988b901c62414abc843b00561b5c1eb944682671e84008861d002e03dc0689667018103de45988212dd6446200bc61d00221e8430380d1097e03dc00b880f2151) (q (ReplayFast.packedGroup 6 0x1f863c793bd086d19f6014802f0cf91f7e22e87152e1a0f144bc83212bad1f6622884b68c571b3c21843db8f4210d41ed90a88b330cac85444e589b6003c96e87690db21394315859889cb1c1cc1c84e72216139435f9817026203dc21847b595c20adc59044b786a2011483b41e983d20872256c015075a59aa21cc4b721a612b487140bd887202f23acc0e90e0e24123a6c58b08d90a1e1438d068b5b07ac7594471a21611c20dbc1b70b5915d6214857488d30d9c234429580de0a52385c7b50dc10f6e3d083da8dff025c43946f383e64c3a358c61d0e990bb622482ec8b7b062c3f44493892616f2349c9fb17ea110459646918e9e17fc20440bd817a42a22f4c01529aa17a2339cf7f1f6e076c848464f8dae59f4c0a46378626461228bc529280e19fc29144f9801e1e6a267c10503da4202263c07f228112c6b1c956c80db01b4be5436d86da0e8a257c22b05aa193a147c28f0c6e5a5a248c4cf0c46541a1fac3132d410f9e0b6803b009612c487f41b7836e06cc0de8efc877334642228443182622a464943318772345a095c0150e165e2c0cb835b02560fd2132c1ab0ac5079604e8604808b5a04566404380862b4456081e504ca01142f284d71d0a0cc2132c4ef0086183a0f2c26515a5011653c8ac104ca010c26b8e8515a60974550804507ce2c2a022ce851582099456984d70de6011448b8913111222bc3e7851715224cdc243866303c90f9e26b92f9186e097448b8b1b0ce62a82198c6f30662242448b8a7c86631bcc4448517090e54da132d36115960994560804315860cc459286690eb21bcc36397772662237458591c311321614aa043319d0a099469d8ace86131b1c45e933684cb010c56884ef0086183c198930d0f8a557455087c10d6618841718e8515822b0c9b084d70ebe2b2c37f8ac90ed61a443cb879b0d260ed4317944d14f2131c56280c9091a3b62021cac11d0a010c1328ac90c122b1c26b86f309e622dc56181810c290ade74284ef0e320a7e24e90ee84cb5dd4561404380862b3a0f2d35515f1010e02180db8c122b1a021c7d90ed22b0426b86f31d0a13bc38c86110ae2010c56480db15a613cc3ef8917156e494c1848acb2ce22a8206dc6110ed252443d982010fb5010e30887d90ed22b0402187b304024fe433181e51585010e3ec87691582135c3798e8515a6099455b80db05360a7414f8043056e0f9c9ad40db8d8e1ac4561404395a6135c3638ab700862a8414b829b053e0adc48b84af25f2494c21e8881158a036c56542b789ae1b1c43e88af09f253ec5f582ae84cb135c37986c70fbe21f4457984704ca13e4157842d056e2a52132c26509222a523efc91725f261d4562449189ae1bcc44488af0dde3884550426584ca0a6424847d995821b9c54a87d915a6099414d8299156e2a843d8911884cb135c37986c724fe441448b88db25f20ae49298809158a10f41328aca8fb31b9c38c94a9261a1a3eb409076893b15c4754874c86630b8c00e40db8e1e09a410f868f0662127406d83cc88d31b3ca46821f0d1e168423496dc8f77163401a47678e2247ea3b2cac1091a2b2a3a6c62100391d0e21784da8e7b0d1415095b88e5f508cad386248e5342a47ae81c11d011c9e3aa85cb26950a560d582948e470324560455ba7b2025a289c9550a26156a0dbcf9f036e3c3a390c131125d1c76304821c8bbb0a7420a835d0bb905f6309817c8d6311cc9ab86b08dff199442646ef915e21f436384f90e42029419993ca8dc34d9c9568b608d87097c42f46a9a322480c1794027804e3faa34fc8a502e1071e0e384da8d1f059cbcd468d8f4e18c46e446898b0a181430e82748d0b07cc094836f22665e2c1a9816900fa46e233fc6bb0d6e0424482426584ca2a8232ed72d2bf219462c6945686131bfc184403da6ee4c62006c00d0079158e00685628a8b00342a2464b801a45ca132c00d04c9018e0068062891f003424740f7801a03da174c00d05d10bd600682f4897f003425f4011801a004200bc00d002d00fe006803e803b003400e4641801a226a31ec00d14e1094e00682528bd300342f44631801a2322227c00d089d18be00691e2869b00341a64257801a095a1a5c00d069505ae006816a819f003406740d3801a034a316c00d16e917de00692448bb700348f545bd801a27ca2d2c00d1255165600696368af3003468d4575801a176a2b9c00d104915a60068d3c8a6700348cb4493801a124a26ec00d22f90fce0069130879b003488d4359801a5c721abc00d18410d4e006882085fb00347c642c9801a3c3214ac00d1c89088e00695f483a700347154147801a356a065c00d186102de0068c00811300345514073801a2992038c00d119901be0068a6080db003452f4057801a295201ac00d00690156006808880a70034164918080a33b4c8384027879a4212012d0b50c2642ca011c433133d008600a978a80270034273852b0a660a5c15383f3032e2952006c057001a01442988572801b003401082950c161fca006c5950026008403680730af20034011802514de272c5358569004225a449a8057324215d44cb402580da009c012806f04465c9a013c02100da01cc2bc800d0046009429d8569126a01bc02a805100e225ac4b689510d8a1bc420e898b016e20dc4a540238042032a006c06d0042) (ReplayFast.packedGroup 6 0x11bcc2f801505c22ce21afc89511264404483910c866f167c34592b1108e0c14237934d169e170498e8b5116b24e149d58170860b03143cf430196c22d7c9758b5a85d71044b2a89c90dfd04be1d289c9074204bc36b987285c304ec53c4267a85656dc18a86dd2cf5052e1b8954e81db03b404b871c81db052c04b82192e6e131c11180b12e5603b2128c9f91a6903b6845823720ee0414b68811301da025c13e8e8100723b9473690f304ce43bca0484bb087628d415a82512175099e07d90a884a30c0441f422fa86a0f0a09fc0971cd9034e04b82190162034c736879b0f3e1dac91893611e7503ee1c8806505c1034e04b80b101a61da412840d38296025c10c8113020a5cdc263822301625cac11780d31cda21e43cf92cb0b5e180494980fb1e7604fc53681290ca64e9c1e08a3504ce06b4ad1845c84cf4b6c03286ea827f1e7c43c865507865c349d3826708ba1d3414a40fb812e1e7c10e84c700921a04966865501f604fc1af40fb81f60baa128ce6d0f35034e04b80d2845f025cb9b8205898e088c11b40b1812e5cdc26382230162564c11b41798e9e0df2058c097098e0f8c10e820505d60ff43e283ff0802643cb95821902260acc3c1810501da5cdc111871d087602c417e87930ed61e441288dfd05de53acabe84850972184483b96d1045e366c1828ee30a020cdc2c88178860b025c6e5933b217611145c240b1840a025cb9584c707c65cdc1118219020a044c10e82b3321e0bac1ff83fd0e3a10ec0198e6d0c0e17fc23e86292e4602c4117ce25267630d2058c033060a08bc1db82671ae65f4c25480b085d7182421a4205812e0bac10e860904090bae04b972b098e0f8cb9b822305d50e3e746907686bf0e4485442eb85ba42a4032839085bb17fc2c042b3818a246c39c41c1ae225c5c0e090a884df0a94ab180650e925b8c0f580d38c0e0872058ccc1084d027e8bb8e251a5901961378065054a3d941af951b07e606a404f972d0bca183a04fc26f2a360fcc736960b0bfe0d7c1528f6530b601941598a79253e02c420194d701a60b7404f8e24856709bca8d83f31cda582c450429f8c3e0042137c26f1e0a3ba41f382b3054a54bc175838f080e10348e981050a6a07acb9b88bf00ca616c7b283d92b0e00cc23f829e884f4cec2bd8d6a856701943cf826f05660074175823506be54bc33187db1a2e642c68742b384de0194152985b1eca3c147748879259610346cf85af056614d488c89be8567569c14fd33b199a0a7c1598e8084df0194137879f05d654bc15283e702260e3c264840687db112c53c43e7854a3d941af83ec84df0a947b2835f0c1e0a947b2985b003a1344358968c80cb0f9c175952f00ca05dc1d591690bbd05deba785ff1b3d01961f382a530b63ba4a9782eb056a27241d5826f0d323bec3fa9077215242347418f5f084e03e40e081770ff20192213d0a907063d7a1f6c01d0c1d0f9e152952f05d6616c77483e7054a0e3c20383b304dd0f9e152985b2a5e0bac1c7840d080e4adc7828ee90d320f9c0c781eb22320f8c4df80151cda07ac1da973723a6044c29a92c325da33042bd8e251af10f9ea9782a505d60e3c203840d076a16f47828ee9243a44644508a79253e0304991812d010256b4297801528d64bb21e8c7db158d09c608c8270875f1b6c288437baace01ea1b0c601093d0d3635b86bb069a1004450434daa0a61ca012c0251ffd0b7610e901704b24eec563427190c6109a058d3732ace0fb405887ca82e7041c88c932c82ab0704555413f8dba22cc354413996ae2d7c5a88c411699031600e8049018a158409c8111020a0d8209cc7070ac2063c2bc821910ca487c16e40c5803a063cae880490c4203142bc821906f61ce443281cb052205540b98605259a069c56283d9086a13a47a090a31efe04e409f84c1212d05ce3b4834c82ab01244e640c5803a044410b8105018a012400e86210e721a04a519450818b055400e8111020a18841d780c50e721e4410b804905a21e0c340891f294603b491895d10ada3a4c33186112cae0f4480081730b4617842f6855707ce09c42b745eda0da436c8288271097622b22f0c6f9091a23bc76d91c303be245441d45a39a1a24c460f456d803a044431087390f22085c02482d10d02528c2bd8ce082ab007408881050c420ebc06287390f22085c02482d10d02247ca51992f01da01fc918818f2ba2181c308856d02aa15ec6bb415582aa310cb368dbc82ab3a4c3c1965707a2400408c81730bda0f641d695f1067619d42f081550b4641b413890508bdb269c60b43af803a18840888739042e012434094a3020a042c1d7456d99822de21d7c739075e18a43c882d1325e1e9c91883d907660eac42095b90bfe103c218840502724244339870b17250bce36e82f28993474c206416b8ada181ca88816b0bde1e7a16ec7390e621b746cb411580820a349589619059604542b684c90e5a095c16e952a819f182406740d380222b42067c6070c3e00440698cdb0092187c00892310c3a17b42f785c10bb6033c36e992f0e72248c33187e11a1633f42bf930b1ba23f4c6c047e19b66371ca728dda81a7187c0088ad10bde187430382fb0c3e00442f685c100922734069973b140a64bc39c8b9117362dbc5c3866329c9034e4508e270bfe1f8439c86cf01a5))))) (q (q (q (ReplayFast.packedGroup 6 0x345a6801316be1b445a8875f014e2d5c239811516ba1dd40338b5b023a198c3338b590e0604e45b082e10eee4c1c3b98b531212240411a9263092e21f4880865b169e49c426b86fd2f16233c27d87b9052e280c0528b2b0e7a0bcc38593bd0c8104e60538b57022a2d7408e8667245104760098b5f014e2d5c5a8800d00c22d3208ac00d169a2d440538b5708e62d540098b5f0ebe04540248b530afe0474331930b0272493c2e088c5018a22742cd8a79026a0baa08ec01316be2d5408a829f060904560068b4d16a2029c5ab801316be2d6c08a887b169d045608a8b2f16b61bd40068b4d16a2029c5ab847300262d7c3af895712a646bc5b0933700c21dcc48489071202198c33786712c8a21f445788932202498c2a68b530afe1dfc15d859b13fa473c2e38227023a0dfc2208364822b00345a68b51014e2d5c239801316be1d7c08a8b3912fa2cac0ac82a10e121b7420c84d50d7d04560068b4d16a2029c5ab847300262d7c3af8115169e135c0b58419165629e44a28a3a82d700345a68b51014e2d5c0098b5f10f62d6a08ac0a716ae2d440098b5f001a2d3408a816b16b6018447b964482d72d542b088b3165605ac1a3834901124f3a0b5c0a7001a004c5af87390cc60f8c09c411596aa1c54053811502b20d142b0970a82b32d5c0098b5f001a2d345a88b5b00c2198ca469644822b029c5ab8b5100262d7c0068b4d12ee0a4c62040a796aa004c5af8159002a029c5a381bd044a04545ad816b169e46bc2738b610a9e1bc45958771087a08b6a35836707b20b441e1416b837a04545ad801316be00345a68b5102d648e4331830882d700345a684d7168e004c5af86d116a21d7c595829b13ee2424bc6967116b1045636b87090d16211c08a961902d61cc2112cb5502b2029c5a381bd16a2004c5af875f045a2cac11289f709ba0124423890116c21b845a99931169d08b6006975c844b2d6c59780a7168e2d440098b5f0ebe00345a68b2b12ee27dc4848831311e29e20decb5100262d7c3af800d28d62d4c170930d24625d741c740a782b200545a8801316be1d7c0068b4d12a611d453c8b2b140228ec484890710fa20c44658893037a2d741128b2f0532623c88e8faf16b608d413b86d7014e14dcb2784f516b211bc33186fb0e8e5e4cbde90f8844b005411241bd94f200345a8801316be1d7c5958a3b121220c45008b4d037a089459741bd8532623c88e830d16b505665aa822d0ed605640de822586a644ca0dec01309d2260a0acca79165e1dac0de8b6116722d440098b5f0ebe00345a6855102761bfc4848907120220c44498845220245549248b4730ea2d4c3bf859b08de4ac45ad8159311e10f459582a5044a161c17e422d96aa06f45b08b5100262d7c3af800d169a2d743bb9307120244041169359165d08b60068b5100262d7c5a6875f037a4c1c480910116c22d743bb8a790dfe42a421a8a29246a2d6a0dec00d00262d7c5a6936116b21f043888705169e2d6c29f8d3b16ba1dac17187c50f360ed4be9801714f202c60c780b080270cdc5a8801316a6170c0068b4d037a2d6ca778b6100d228543c641bd96a2004c5a985c30c220df40de87070db22d445a9857f001a2d34325855f16ae60e4239930b219e198cb1e9294837b2d7405ec35525e9004e009800d169a0df42c294570db21c1cb48918b16b22d4405e84e516ba160c5ab876f12c902f66cf84bf0a89004e0068b4d16a229e45ad854928d62ce409d801302b618447ab91af0ae1004e5a88a7928d62ce409d800d169a2d6c2a4861116c2056c00986df0ede02f42b88f54817b29e488592a909ce2d6409880bd165e459438a9872817b1df49e99875168d004e5a8813b001a2d345ab8473245a3d3a006c60b017a2d84009860716aa2d445af8a79001a2d3c09b8b530b0a367c0ad822d167104de3af93690efe4be41af8913142e1f3c0de93da801b02f45b08b5f16a21d7c009813725522d643be800d24322d6a006c4e1177e00349c8413796be02f45b084e100262d445a9892d16b61c1c2ac8303177e49549c8864f13dd02f63058b5f09c2004c05e91090b0a367c53c87c51672108c1fe90a8817b181c5aa8b510c162d7c0098137169e2d4c61180bc826f1d9c9188b5b08a204da1c7cb5b026f0d441c740bd8c062d6a009c013026e004c5ad8b5107b6182c5af8b61168e29e477f8b2f305a51ac05e43db96a2181c5aa8b5316c21dfc0098b5b0c162d7c3af835f0602361417088a508de457c958848716ae4c74365880f16b204ae37b93de80272d440098b6102562d4c496860b16bd04aea35860b07b62d7a009c60716a2004c3058b5f0d8a2d1c2709109032e203c1f384fd02562ce21f3c29b053a2cacc0d8b2e8027182c5aa8b530b8601a45af875f24ee308c4838b4f1126285c09a801312ee29e410e8437083e4a5c8d8401396be49dc6118b4f0e2224048aa8b47101e5b0400943e3884a29e21becb4f16a21b649188b6106fa136c3b482890c12182c5ac8b55169a1df41d08b530f9a5e2c0bcc00f02f10e862bf9305091a170c443437da4622d845a88b5d0c162d341fc83378c122d52180c907122a4432170cb5d0b3e0b841aa92f516a90b865af82e116ba2d5c2a985d485c30c045b0877f0b3e2d7c19b8b5d06be2d443038b4d113e27fc2bf85932ed2) (ReplayFast.packedGroup 6 0x81c78d40a986f218240208097043a003499a837900821da4bd1860919e604ec3b486090c1644d422b8f4c808318243b4860b157e02f45698ac715860104560832d09ae14f456684db05122b2c3be83a1158a003c3cb92dd0cc602a456440418c12182c5618abf017a2b4c563837909ce05e4562857f0efe53bc2e18acd0db2136c38386bf00822b244d6876306ba08ec55b93f7152901060209619058a08acb5b41798c122b0c3b4860b157e2b1c954978b09ca2b2c5668549069e2b2436f916f02f21f321a7c665249e22ec2dd42ff887a1f1205ec06b0c120de405e82ff159e326c04b800d03323454103841506ba256c2ee95a5183610f491042ff8c121da4a48860b235e5e8c0d18097001a09841689231068615c414b8131125e4c349918df2852f382c2fc8e94834746bc305832d030348c456640bd86f202f40c0876904c20b448d7845127ee182c304821d001a48c43e287c1140a0d441a185710d66268417f84d9008a225c7054181817a0034304806b1a2a2b3c1038379043a256c4d08f1a817b01ac1bc809708a62b3c3e393f70fb101ae1bc806b017a5b3c9188097159a036e305832c817b036c1bc806b012e2b4c05e860b157e16148da8ac307f22b0488592a90932069456585690b060a5a05ec0db00d60de404b8609158a1e0c05e40db86f201ac04b80da80d71e0c3048955034606041a7806a866b0cd45fd43658c12182c8d78571068640321a7c60b235e0cb214bc76f1591068e0c08acd246201aa0c0c36500190476304921480d701ac08e900500d62b4c08e806b0c1208741bc8cff134260ba08ecb6100d700341a7806b06f2182410e84050862047454a81a3156d04761038ff680d70034304821d266a1d6c0c08777069e22049fd891511321e1c33189132242224c48b88c3023a2adc1ae8ac3052e0e0c305806b157e11bc488931515910a5e373877728be0fbc55082972f0a2b041fc860b157d0606006860903022b0c1b2c609043a4cd21a7c00d0c12087499a834e823b0034304821d266a1ddc3048365110204749fd4365801a1ddc3048ac31a8223c48808364869f00343bb8ac306ca245444c837d24de2b1433198750ede2b243368667159a0d3c565851f25522b021bec6090f06167c05e4365a7c20d5e929834f95424ce45654349a1160ed40e643478bc65cdc00e4345856e333219bd75701da060cab4432d856e2afa193c71906a21a3a117c183045d0c4634580cf06090c3615b8ade86130d9c23486cf043e09a423c8778860700bc014813100ad0bfe7c38b3129150bf6b9b84c70d410bd601a80cb2be50bce08284832d11093e2fd9016841f093c3ea820e85d706942a242e3843a1f6a170c6bb0c7e574c17742cf86d247a2165c4c328f50ace35d86b305fe0bc214cd00d1cee41540df8298856316c4367415982b2003214cd187213d01460288fe285274c640b1815d02890a4630086be8503060448a891911321f4c9378d410c2a185c25e82810a9619e2145c00b06a909dea358354847b569c4d04075a41201d402b423590a21812113c4ed00690896c3595ae82db01a400e4159944a4032086c217021a0564112403b82da00ea086c10d06d2085c3d3840d0e72582c1d2946b2c59056610b810d06d21ce49e7879504850436086822706d2085c0ac840d0d760b2c16795d107450566086822706d20564aa382172c161894a3b807d136a249439296f9233d089e086836902b20054113960b081a24941ab9666844f085c112c01d02731f6c4aa410d86d20ea41d2822508125d3c20681390556043446b83b51d5a0fb2112c3690752056410b8015044a4dcc8cf96ff069e1aec167810d01020b2ca87920306ae5c8400e88a107a108961b483a523b60ed41d48379223204344508f971eba4a7ca094217aa36085c1b4800d044a44641138973253e0ed409089c8844f0424996867f08190896089917f02ae2722011d2e7021248943ac40138046004a10bc01530e906f6158803482d74a7c006415985224a1a09cc28b2855047648a88991a822b0a08ac3892151010e0c7804306ce2b4c08a888107b2085c09c93d902b22b3c56887550239056691c85f72715047656788551542220421e83cb159205647f8823d023a2b2a0acc85515420a8421e8345315a533412a932f159504e608a8139014b0e24052413995a604541e5804307b20f544408217159e215455084691596056409c8ac882b300540c786df0c42056488783930f65056638482f4823b1bdc3bb95150f12121c47c88cb0c9a095490591b7023904e637b87570cce119208ac43d031e045418c972a822b41dc5698139022a2a8209cc33315a6010c00a843d07965bfc2158393027245fc99c810507b236b45668ad1064e55f4b8d8d1f159e1d548c44139887a0c62052c4372151010e0528139055610f40c785212e5645fcbab9339022604141598acd065a55f435c871500862b0455f8c85234a330209ccaa115a6029408ac5210f790296052831115410296569818f156e045456680a70e121b6405287692c1a492c39941158d62045208ec7651589045655b80a715560454218942d21510456440843d0542182c55f82b701c25b342d0853104aa366456540a7886a1662052c6d90d621ecc45984308077012c01d91ac8123091c048400d801a019c009841280cf)) (q (ReplayFast.packedGroup 6 0x2b1c09c82892a8e1d0c6888c9317961df48b34139802600f4304800d0c16043c68c8ce30dfa334426b804118b60d0c689813917961b9c217921704ba245c3778c1282731824009803d001a182c098810f1a322b1c6718cd10ed2453c43b910122aa628489c8d0130ea324a087c13104c21da416894910c16182400680410026043c62d93d9158e48c41a185711a2601a49ea95d1052e514c14c41318c1225543058013026204e4304843306aa08740069011040e2b045678ac3158a2afc3bd83a126c22b2a09cc60908660d5410e800d202240141038116826318244aa860b0082004c087946b00ea31546318c5307f2315a08bcac1159e2b0c1fc8abe821f182410e860b001a004c9188365017b081c19693ba816b1174384808b0bfa15ca045c3030d7e61cc15682a900ad01be3b4978a807b02f401e8041155500f605a808b07e610f4ab3860b301a514c89480bd06ee00f436c806f244a182410e834c817b003401e80b5011610f41f980130db2559c03792252646182410e84db12aa51ac3048355086640440eb8ee08117182410e80b5007a136c4aa9231087a004c02086e1097e022c00a830928d612a41aa800d028a0f3c8029010811702f408b403d8c12022c17f8013016a182c1a18571087a087409c813102920d5401e810e8263182410e843d16aa255456383b90ed200f4ace8131125e22820a4c609043a004c1c541398c120874009860b068615c4a35810f82d64032045c0b507e610f4ab38609043a182c88c980d096e043ca29808a816b10f400981490e96063405a86b902721f2437040b58c12087421e80b5029206342c2860912aa0d543bc858b0b1a004c30587b10f8a1f6c370849d04c61c248ce8034831b1d2c44b8532829318240a4843d0f8a1b8400680130a664c8c0c5c21d12e505ae30480412ae1052605a843d261a05ac0a4800c82d7004c304853307fe24ec1ba821d12aa182c3d785712f160ec20a4c0410d9e02f20a2c609043a110c4408c97191a3244b288a76817b02f403a40b5887a004c30487690f8a02d43708139060600340a28605043a259430587b106c2026438485710686128c168947509f10516370843d002615f43a785852e0e0514677843d1a1a34ac03a848d0df229620a2c43d088601046468c91189a325c37e833882731af435c84ed09d6618c1e688510b1a1d4205ac43d05ba14ca03ac04118cd004e273804102721ec400980750856459421698170e0e0d44c6a907680eb139c8d780b50272004c2ff80750dc26214315407589ce46bc05a81390f5e004c2ff80750082182410e95b12ae23ffa009c139002602d488587af05a2182410e81cd016a003203ac6cf2266062c21840138c120514885835512aa04e43d787b1016a08748d7860b09ce1f6c03a86bf0a461c1c9929617002501d63ed81d328b601d422e86e1217501d62738074828b182409c87af0f6202d410e860b09ce17fc0a2845f06aa0a2c95481492d220d840188568829318241aa85c10dda1c1c38a96f31a5a3494366848720ba209c10880c1172d05163048955016a08748d7860b0fb6052499281450e1a1c543d6852914da05aa0c5d88508b90526383814582721ebc27380b50f620c0c1b041398c1202d410e860b027206344aa81452b3a582ca3b80150c121ecc3ed86d9264905161f981490c12442c09c9495016a08748d7860b0ca205140c582c9037a4cfc00641bd80fa020c042860908ba1f7c1e293250636098c2474149827219440a4418d82721da4bd183d927aa04e430495d92c160634b21836d27b245bc88594ad041d04e60de80b50bf207d426d87690272182c2738609060608ac25f892f2216458cb7980e6837b06f430480b5043a22820fac1bd0272182405a821d0c160d54b0281f5221506f609c80410c122aac1718276827301040de82c50272182405a821d01f906f609c8609016a087407e8609037a0104a358aaa8273182405a821d027217e4450829305c70104162d31915550a4e05a860905c625520dbc7bd15a504e630480b5043a04e448180b5235e010498c8aab036e1174115c5810bfe0fca0dbc7690c12087411586e1036e1c84479422b8d22160205ac22b00820e5c00a860b09ce1824a3586cf06ce0f642c6858b092602d416282930f624f3c995845f2de60bec2f980e726d64aec06e83c506b24652149c3d906ce00549e6829304860f7c1e286df124e488a162c6090db21c1c0e7864b0d7e4e8c9e784af04770bec9b540b580820e5c11586cf0bfe162c1ec860b09ce1b9c21798b304a60a4c2f4844f016a12aa115c041072e51ac304835506c625520dec51321e505e65238396818751ac1cb40bd88863132055c647037a103a054c7d124a63412035c60919c6337ca778ce0808301ac02086091a2a030c5674041817a0de43048041012e003405486df22de104405581791a32324cc53835d0332110c1f8885b108a26941e592830f9a34442828d0082f3010430480c386f2025c10e9335001902ae3b4804101524fdc36f860906f2025c10e860b10da030c0558cf32b22173c71d40ab86f21da405493f70c1608ac0208609012e0874006813b047602ac0bc8bca847704ec305860906f2025c006817919a102ae020813b06f21da405493f70c1608ac36f886d018602ac706422b94a205240178e0882f3) (q (ReplayFast.packedGroup 6 0x65406293bf0515036e17c83110c0e158455f8ac901b6176c36e82150965036e0fa8a9501b62b0c98c897d15550be600881d6832b135c36887a5121224049188889220253dc56998a115421bf421e819484a353c49834079959e306c03c82f9001a045c36282ff30aa34d41288309082210a4631876112810c261b782a5022e42a4206921b084606a42ba8c6285ff045c64d839b19f501e660d94b3012e0be49948c9b050e34d403c811685f31c6428c42f18c920732171c2c52646103a16ec0f304ba42a2144c289029242a20b2c0310052059440141d99f963e5c0ec8ee4858b0aac9ba42af8f3618c43cb42ada6f261c46da42a98c262b1a14dc7bb0a8904569c181bc8027004c08a40fb802603ea053c013014d0a6600987b4852f004c1984293802628a2145c01306550a2600984e8850f004c2a3403f802600fa140c0130ba109fe00992c684db004c434426180260c5a12ec013072103d600980f48477004c91e423580265a0a115c0131b0d089e0098a348443004cbaa42118026290a107c0132ef5082e00992ee8413004c69041f5802610da0f7c013183907960098a5683af004c56841d380262b820e7c013128d071e0098d28838b004c67641bd8026342a0d1c0131a6d064e0098d2e831b004c6324179802633f20b8c0130ee905ae07c929c8293004c21a41458026183a087c8d714f102de99f81cb292a1834a6788d7016e043c9cf87c52176072c4c3413182ca161430296f70469049646380eb0b0a0792087c60d0396533c99f949511ae004c195839128422ada05bd0911f6e07447fb401b87b2043c11f81252cd610a400d86cf016e05149188130828b005495d94e88263117409896e0816f043c00d836702ba3e8422a8459016d006e00d93ce826311ac2c682268037043c1ec81252cd60b6400d85f2824b043c1ce81ce821f08ec9e740b786ce0f641e289b30dba0054122810f24061b94381931d0f3a0494b3582f905aa0b6422e96a525ae38c435f83e1016e07ea092c4c529c104760098388822f004c699410f86e25eb2085d855002652cc986861f0f821aec3599361235e48c4c1e946b146a5cdcba380a525860bc408581ee82030d7447340f3802610ea06dc72f297a005409240c38a6216cc94f40bd81da179c2ec40b595aa0adc57640a580260292054c0131922107468540758026025c21a84df215101be19a8bbc80d7145c24540418e2214aa01ec36b065d004e020801301b601ac03a83d300d601d401e80970202004c035807519c201bc05e803d012e010406182b5249a21dc43f910111c602a49138469050d010603580c30082341ca358c6080d7030c0358acd00de02d408792f9122a229407980c300d600f404b86fd0efe02f464c83d906ce33e42e181710bea457c2bb8d25029a145423483c516263062079c10f132a00f205ac06b0186004c674406b8c16167c037801300d602f42a180f300de1dfc91a89190fa6245c457888910fa1bc4009832d016a135c8a5924d29de088427b922729f613cc1058209009e122413f8e21308e33d205ac03d00820e5c05a8c8a81e701bc05e877f246a245c457887d122a030c01e80130c16045c364832d012e0474157924d253211a422a86cf01e6335208ec06f0026182c2cf806a822f182c2cf806f0026045c035c06b1995045e061860b002618241a1832d00de02f43bf923512321f4c48b88af10fa53d4c518619199a27844f285cd0b92082c363922729f662a48a8827f037e222a087c10f0c1202f42cf801306aa0b1c879410f81861824009860b0ae202f4087853d21dd043e30480130186182c2b880bd0b3e0d5430d834321d9030e05e806f007a004c02080c30512182c1cb81c7021e332c6668ccf19aa4be42e1869f1229043e009860900de02f40618041007a0e5c0e384db085e1044144810f022e337c6708ac1178a175c14d8917135e108467241178a7a135c08e871329fe33da061c041021e02f4037803d00261824061811713ba31544ec8ceb19be33843bb8ac10c16332c14085d730ae11a46064117817a010403780c3086604c408b8bd329e6182c5e141178082182403780bd0186045c0a2843306aa10bc30590a302923334a798cfa8293052466c87131a11052661994f304da2454c468cce822f01bc05e80130c16045a0a2c041072e00f2061c0c3007904c605e806f0026182c098413982e22b2a098c433022e0e3466c8ccd199e30cc48a88a530f6064a08ec4d70dfa2b145e4914f05361b548b0410f80de0104087811d1936004c64680bd191e0fe43058c8a823b004c020810f191a313405e806f0c16071c6478c8b0e263242087c179007902f601e8609017901be304806f007a02f60488ac680df01bc0d18ad2816b291c01e4075848e00f2037c60b00de52cc01e406f99fe004c6778cdd007a025ca358d0d0b86156c1c68bd6807b00f409c860b001a004c05e811c807b043c00981390262182c00680410f42136c1448411007a0ad4217842d31f6315462980751556315c626877d30fa0e841ad806f18b100f609c810f0c16003401e80b515a601d466e8bd72a8e071464f40b582620a2400981390c16010401e80b518a62aac62f91ff2202315443b924d176d02d601e90bb021e04c4aa386d90ed202d209cc10f0262182400680410026316c68c8ce30dfa) (ReplayFast.packedGroup 6 0x13406b81032b6639244e2805900b6072c0f98fab0362083440c87e502ce02e2094c05900be05f205cc04d01ae040cad98e49009e4144001934d209e589c82986330171040e02689c5020607b47eb81f31f56072c094809700b2016c106814b902e202c0ce4129820627140f997c106f201340fc904b03da3f5c7d581cb00b206bc4db8f2707d241241b383950781040e1178103009a3f5c0cd904b01ae518c72481b31f5606c4a274103809a3f5c0cd904b01ae518c724804f20a227141f282ab02060ca4183904f023e3eac09487a9298e414ca62801d20ae184c121411f8362052a081c3e5009a066c82580d7023e4c4c08186b51f56102c0aa814a83371124026822f01ae518c72489c503361bcc7d5419b809a066c7eb422f899e27120aac1b102aa3922114c3b71389086e7df90831ea209e481a41d19c4e007a0e7c05900b6419c83f90b51cd640c485c85ab057e1e1419f412b938a16d42d9801d0156009cab986cf123a04ac5139033070a184c81d409f8e721e7c04f419b836224ca071c10503da2c7c071415585ae57da0a5c05900b607440cd92430419051e04c812903e6559c17493f100fa44648dc40d7938a0134027815501ae54f488592a903e65254a6781470212149c358821b1ea239cc80481bb1292362c4a14147938a035c88581f302aa533c27394952a7a013c0a38f510d9a29748588e73020a09240dd9008828f271406b910b03e608cc1fa822f02aa073ca679495013204a495485852a7a14b424c85b305d2367c0a385a506f6532c11495732bda104400e87530d820794012814b04921efc82a86132066001c4a784451361092653c8481129108ce1178155039e035c88589c503e6013402790510932051c1e0422f82aa073c06b910b0132271409481f30b0a139c026804f076e51d4828946b0a5a149c24c82e90b4a0dec11995ed05ce18e4aa641cf81ae442c0d9c6f3138906564db898508822832095c6931361035e0aa89c501ae54f41de83b709ce52540ca94cf03664b349f886f300fa1a148dc8753267244648b284110d8209640e78949127a04ac4a141e594a6296c12481e4800f016402d805f1c723f8c81980071fa106ce2999457003e1d2ca848e26832b139ca4a81f301ba0c6402b801f04520e9c04b40d782aa139c4e2804d009e4144293905301ae41240ca81f303da0c647d58fd70366007a06bc04d009e4144293905302aa14b427389c5292a06540f981ed01ae0c647eb801f0a1e1a0a0cac04d138a52547938779299e181472492cd2c1e3f5c00e90570c2606ec563415589ce2714026804f03f208bc09083bb076a0efc79390510a4e414c12884492b8639240aa83fd01c23eac2678dfb036a3f5c00e82a920ad0556793904520920e940ca815484a327140fc822f077e2714090804d1e4e533c00f86f31c9206d47d5424389e2284a117d10b138a07e402683bb2f160efc0b0891d1e4e533c2d68e491fae06ec49942158ec2597439d877d26722c620efd33b051e3aea0cacf27070641220a3c265028d060685d8ee503be3e5a03ac61f00e9042e3e2810b089a007a03ac21d2abe60141ec827b00e904460898110800303e416080390001044608881050f15054e2c28a3f0966442c04c86d702e22592069c0b1045e034a09cc6b90d7a16fc2dc85e322ae35f450f4115900a4e5a070c0150e96089c30240db8c22025ca35830e81a303cc85440018fae05ac4118000803f007c56240ab94b6264422089c6813b00ac04e82e7049901860e5821d041e01844aa80150396036a030c0ab01a20184103820f082214cc2268cff26f63432055c0d1002a0da405581a281b70b440e640d180c2081c10780d101b604540bc40db888a22a40f740d1840e0da4ba7801501a2509c480910127ba51ac06d93691152303a06dc8a9182103465e393692f162f22030d74f082203444548061154103461b4801515a602ae3a8858d0b161134055406183ae4f7448987cf27b6509454c40418ebe0d7c2cb401f80822adc0eb8ad300c22a8400f8a671529007e0308aa1156e075c0208ad30efe615c489912124922aac3e7891511324de456492390cc6034456380db25d6007c56689b3159d036e12581d7156e1d043aa8153159e10449e640d183ae2a0c0eb804115a61dfc0308aa1156e615c48987cf260e181c55f406180c22b1c06880a50302029c56740d180822b4c0eb8acd01b602943e8871509ce527ca9d8913157e2b243e7885680c30104569877f03ae2adc0688acd0d8a036c38a84e7158615fc052949f2a762afc56482bb00c2263c2e0866315565234be78d1e81b72b340208ad303ae2adc560832d25f2244c3e7965f1556036c54a984b1585036e97c8917119662ec56591bf1806036a068c0a700822b4c0eb8acf027228fc273860701c25b8444080d108ed04e60208acf15a62b0497c8915114a2b0cc3d85c5027106060eb982d05422afc9178727158101060c08041158e46bc022c60706590106986859f00d2010497a8ace8083075c55b94b314f22a844168aab002a167c03487970cc61b3c55086f50e32075c362858d0b162b0c3af8c2304a2475c5608abf0082011206dd76d1591010607b8040814f029406d8ab7014e005400d93cf06ce0f6427c824281b7075c06d831100922b143038ab715822afc564875d053e)))) (q (q (ReplayFast.packedGroup 6 0x169c08c9369116244f407f92f9026e040409e405d9932016c290800c80b7072c027c02d0c220874109402d80ba341c032805b009e34c40c9875f0afe1dfc5668301114a019c01682ed1a49019e02d8d3103261a9436986cb0f6e2f4468e891308ea1f3c9cd8c6080cb019c60c404f9932016c698805d009e064c3af844300ca007c20e819910ea244c41d86ad0d4a45d4ba0406780ce0a741f2804f00b634c4222805d0326284400f406780b634c402e804f00ce32d49ee89130f9e2c1c0c9875f14762f94156939b04b5019e02d8d31009e111426689130f9e344c3038cd7266e064a032c05d1a0d017e1b38015045a4e8c36783d9279e1174a6e83c50b1a134c17d970d03c23f6c34e405da8d62b34630813b02b63d7202dcacd261a3064c2a8c99053a1f1421e804f1422064a02cc1cb06924c8c9ce929e80a352cc698404f959a019c06d8d12809b072c11e404b81d23ab2016c19314361e8a013ce151d920e0c2f5402583e60fd200cc5e501a60072004c68d30b5001e0e594cf041e001c004933e800f072ca67820f000e00260908e26800f072c0a28221299e138431e858d0e9e1d2c004800700321afc0fa814908ba4d848d782e12e660acc1e2401981ee07d2004c1450dd207d2003c32501150016284806a8003533c2088001226e07da000d1370822533c04c81232c1606b400e86010bfe0004096844705020aac2368563080e476c10b80fa8003026409181ad226e1044a678005000e03ecb7f8000800f0264091841102e606b2002d137299e476c2088099024606b4032960b003a1f6c1304003a3b60192000d5c3000a23b403f807d0212041c00680b72646000489495690d76051a000d53d016e0264032956707ca000c0048379233e0da435d86bd028e14bc00380010732228405d801909022b4a00cce6b1ffe419c7c28175058209c2000c00706f202dc1d482bd02462ec45eb803505d211141668461179239ac7ff906721663e1481890ad029e06fc4eb84b500010026a9e80b700ca559c12682bd22522ec45eb8bb70d76050c2228147204a02ea002c005016e0032002c0052b864c8cc9381230012228400f400986e600bc9548644800f3dfc84881d51fed0016ae186f3016e52540874003938a035c026804b000604a4a0b83bf000a02dc4ab4005809a271402580d700060efc075802b01d201fc13587c3077a4dd4094840f118e505c00485c1009e001400385b5216200740554007809a271402580d700060efc075802b01d201fc13587c325fa505c0948159077a4dd420788c7003200242e0863728c61b3c2db856b0cb2027409581ce800b01344e2804b01ae000c1df80eb005603a403f826b0f864bf4a0b812902b20ef49ba840f118e006400485c1009e184c01290090b6a196409586cf0139000e00c80090b82013406b804b0c6e518c4e282f7063a0c8c1908269261a098c001816102ca00140729843019600d408485b708ce00b402c91192266367c35f841102861d4c04d86c1000e00740f280270b8201443098a271cee016c81b4059836600b600189c5009a0c840258130800b013419089c50006012c04c813080070134134825f138a0c8417b801901ae012c31b9463000a000c02e804f024201640168029013212a4aa18e2720da3d4473990830fba1ffc10d82b506f2588202cc9c50096048406b946301ca610c03e93f11152074200cc22900990026025804d01ae271405c83bf077a0edc0639169001216ccb149707118d002602589c5009e3d448418019001211ec3a84019809e035c02594631ce606d40dd8fbf09064022004c04f01ae012ca318e73138a061c0268009000a000c02c805f00ba1ffc1c29035050655b41d58019056a189c31d90db015a430427887ea818f271405c9169009a27141db908901ae012ca318e7b0c6e41d41df80b9000a000c02c805d018e3d6406a87ff070a40ecab682b5107202b417b87e50252505c42988191f8a1cd4aea40d581ae012ca3180d480b7016402d805f057e167206ac7bf0906054205cc0150096013406b89c5009e0efc1de83b7017255cc46382690b521b3a05cc01521c2469c158972c8097012c06a804d06260bdc4e281ed00b2016c02783b702ba059c12f8269017240247f18feb1d3a29241659011202a45ec08140b9817201340258323063a5304b0840b9938a01340258313076e0bdc0f981cb00b2016c02e804f01723efc739908320da06c4106883d10360ad415f884f096240d205cc1cb138a07cc02580d5009a0edc0ae825f062609a40b382f701ae3a7452482cb0b52047c7d980b91cb5047e0e5805900ba047c05c8fc91f8a1b3c3c280971f05047e02c805b1cf639dc73f8e550e36040e3c2833c8173016c0d8814b024d012e4e281f903e6072c02680d700b20174025804f2b66040c1db8167017242c47dd8e6b20fe576c32b81b11f061f0c85c898513ba27ac50687850e020b4a05cc9c50206035cad981f30172013c7df8e73130a047c22094b31419040e06b89c503f207b402790091ffe02e60fc81672bb61f0c18c8194809b035c4e28103009a07b4a0b404d809a3f5c05c804d138a035c08181291f564bf409288c6825307cc9914125809a3f5c06b81032b6639240d889c5009e41442d990570b3e414c09281cb003a04a2092c0d70206065c09289c48173) (q (ReplayFast.packedGroup 6 0x293400296fb011601e4072800d0c0e007451e85ff2bb24a7cb0a88a102e202fc31a812881430dbc1528057081a486c01f8449149a0014b7d808b00f203940bb97572e6e131c09f80ed03061ac43038291234209bc07486a901f61db42538cc102de339a02bc177149a00fc22480050116089c02b80ed0312131cb9b80790c7a181c23e86b1046e4a8c17282df01c24e240d94057801a1a1c71386b10c0e007416f81cd0196015a045c005007e1124526800d02ee087406080a1215101e6526800d02ee01e410e808b016a030e85480c1a66a030205ac07902ee022c526821d000a00fc224800d0143089c343882e811701e4c2a8005007e11244ed843d149a00345508ac7065a2b4cb7782b901a2245c41a88891582032404585430d5e1a9c28e830b0a82121c12a86630cbd01e6002803f089229340068177014201e41fe8b3101664a7cb56801c80f3181c19686b10e5e003431e8079016a00740e6856711a6015a05ad55d2e6e128466081c480f31ac42c7801730e25574b9b81bb120e43bc25090771132330403c8ce10e36449c66f40b3837609ba050c005007e6154526836f02ee056cbc581710c0e16141b7978b08920d1c050860109d613b42c48035143204e2050c6e30b0a038430291cb243608e451e81a901a23d8c17a4005807e29341b7800509ce181c059978b22161ac40708171000606a40d58239014102ce1528147000a139c01f8449149a0dbc0bb80412eae06ec13780e10d6254241e28e25087e62640da4041801a007432e8040800b00140618a4d043a0ec44aa4005828a00fc526800d043a112417883bf076a05dc8b480c3056a13bcb7780050a0e142c29296d106aa03bc05a8241087205ec74083491f5a09cc05940c3841e293410e803f001a05dc1fe90a900064a7c0609169016a5a6c06187da81830a5c56340b5807e293410e800d00064a7c1da83fd215205dc450908b15560e0c7ae400387fa533c001403f949a00340bb80b5007e08740af824f299e45a412c403f807e045c0bb815b31ce058406082f7016a0dbc152840f149a00340a386b112e6533c99696a1024e21ba01fc161016a0dbc152840f149a062cafc803e831705845268175849e00320b0c0b5149a05dc19b4117949a03040068117088a42ea0afc18b0019045e526836f01820bdc17180b5001a05dc08b89732eae03b40b083c2822f61540d1817730aa02d469a8d0d0ef6319c67f939b0b8a15fc0ff40c182be03040f7811702be03041529129082205dc2c78c1b028e1ddc534411782be03040f782a52252104460683eb183503061529129082229340bb80c10b1e4ce40c9867b1202440447099408183045c5269339023e24ec2a7823b0181045ec2a8a4d02ee05d499c8353022e3e240c681c5038e1d6c6198669122e24548df88cb113228740de4175949a05d20afd855183e61540d198551a6a05dc1528a4d30aa163c894841103261b143d2890911964ce41b7840f1a56070cbd486690666095487b81272e5d02d6152912908220dbc2079855149a05dc0d580b502be0754550415f85ee06dc075814715a6075c0af8ace816b61540bb82a52252293405a41d59556064c56981d70de21b1410a40b5882200344b9821d217606dc55081930c42181c48182b7016a066c18683eb15c5030606090f6836703940d94041acce01020e8c9cd003d04ce04b80a5037a068c08b85cb1666082491c8663026605e20acc1592aea1c340804195830603b20a5d0bb03ba3b92096c4710f2d001e00694cf000e235a065c61d0c0e0e7c2c285b3032a18141df83871c4e1ae440e8661024d015eb96802f0052015c05f814b2cce53741c3406f801a04b40e8844b019601bc83b41d188aa00320e7d46b003d04b61f280a480a714e4096852e805b014c016405f8e32017a004c0090059054e0a9802c8223044401640a7814e00b20dfd2310059006e00d802c816b1c6405a41bb8e325d1a0dac71905f906ce281802c83630c4401641af8d1a00b20d6c3af00590316062802c825f04bc016410d821a00b20cec3050059008e011802c819f033c016419b8e320a620ccd5b900590656344802c83270a4c016417d896600b2024c049005905d6161802c82e722cc01641658e5600b20aec231005905663c5802c82ab1e9c016414f8e320fea04ac0950059052e13a802c82931c642714147a45e00b20a1c34b005904f60f1802c826f1c648f341318e323cea095c5d3005904a68f6802c824f1c643214125afde00b2091c7192d95048651f802c823f22e40164119adae00b2087c7192b990426396802c820f1c64a4441038e32082a080c7190d4103fe340802c81f71c9401640f78e0e00b2074c7030059039636e802c81af1b5c01640d58d2e00b2069c6950059034638c871681971c641a840c78e321a8a060c7190d3102f62b0802c81731cdc01640ad8e7200b2029c70700a60c62055c44b10d61b3a029c05302890276a358585017a0e7a04dc36f0455022e2a1851a80d7204c0684067847e3a7a032c623055d01762ff805680b70d0436140518d6209fa027c4eb0e9901060e580c0805b33e4027802d048e2b32016cd0700a200b42e1857f00ba016c0c9875f26d21dfc02088b1060244f445280ff22be169c243806519d2648460c8eff08b501962e1857f0efe01043af8301114a) (ReplayFast.packedGroup 6 0x1a401d879a808b009c0208017000a4b340018483001a011430387492da606041fe8728808b000c0224041802e000c0e889cd30aa0c64a8d8607056e066c1a2843d08222b8c3af8940807700142ff83ac806f005c00880231bd6001200bc02728d6008ca3586070006005cbe94027804e0e7c0238027804e05b40df40278022009c01b8003000a4c4400e80cf2ccd009e01b8003004e0014991803b22320264020403b804e00dc00280990076010603d975f05360a2201dc0030c0e0cb4013800507fe000c01b87a9003a4c4498994630bfe582c06f9666804f009c00180db0086007c15b860703fa0fcc66781d3199a2b8c21e84110e7d00de01d8037001900ee013804303f500e611a83fd02e6117201bd29f004f004400295f90039000e0018037007200ec02980410376009c4df84c72e6e1ac40ac8e2480731c54029803b006e009c273803901020214043855d184a1b34524801d2e56389201cc03b000600dc01386b11206297406c805708920a24baf80a50072129202bc00d0d62015c30f92cd22fe131c03183c702020fd404f4057803a583c12740538006011ea3580228077010c0134037804e010c01b801d02220864013804300760b7401380f70006010c01d8037003a5b4c041818f008e054c966817d01ae04bc1fe8224808f0a240fa812e806f009c01b804381b6069c02b40378242009c00181532cce4cb405e812b013217fc0be80d71e8e05c401b83150c3e0034abd824e806f04f424d85630ea1009e88580050023036c290801e8007010c001800501b60be2001c00300b24e8a001c053019e17fc02180110d6217bc1cf8289034e4fc40d481ab00b2582c1b79133008e1e4cb32841b078a000c0308eab050a043c01b803301cd000e113800d05122aac1938003004d0166021839f00a61e3c2f78deb0512069cb0b800d0bfe535c201824e80a70074021c043051251ac00f80db00b20012021c043034e0c64a9081f10e961ac430f812c8087010c029809d03ad014e00285ff0c3e010c263973706de4b3436781d701621e7c029805b0255010e14f806b00ca00148d784c72e6e014c1ee91c101624c5caba8aab00861c343b08acb28ba2b4a029c36f09ce1e7c965929325e24aa447b870d259a016c029406b80ca00ec0354065800a51ac02cd2cd000a5b4c00a97d3235e139c36794e926320194181858b07fa08d4c9380592f9e117415086aa80c301e40bc80db000a5674030807280f3036c002959d05120534058836f2ad20f140c6841b01da089c4df807d024202cc09b956d02060e02039c00d000a05342f594cf029a02ec11388a080c304ec0c6405b878a106c21f405989220644a6480e6807703940be4039ae1200e404c829a80730a8438798bb2dbe087ca46849500b6118c063402b8b160a6a011c02b0511005e0ca832c800b005c01c8183292a5cdc2638223046e001c00b8023021600e42678183262e5cdc01d83b5087a5caca4a80050b82181c31e83f300c210440eb8ad315862afc4e786d1024211dc560809f159e0cec02496dc80770a240e7801700725254b9b81830409008e01c9495004600eca67823680773f2c0a5800c8047005c01c8fcb001a015c011814a807300e40068fcb1f2e076c85d4039807207640064039802e533c89b8237002e131c1338fcb002e533c740808d000a470489b817f138a170400386b120ee027c7ae8f970236422c13e80f9007217048778f5d09761ff40b5803b056a077a02bc1cf051100160028017098e5cdc003800d21e613fc03a80890bca01cc08280570f1e54240ec40579c4a0462002d0f3002e064410c81052e6e131c03980750b2a3f2c00681d900b2525402b800501e61c7a030c6070ced012e04d8288804722a40714017800e007400680230c1a3ab402b828907e6001c30386b101e204d402580f3002e197400294dd019e0e1c0cd4057830e015a02cc1870512015e00a82b12c2d012e00680231d5a001c15885e50057001416e4023804652540254023800e007401580230512003415881cc8047001c358802b000e54fc002804b003a0ac41b785b301e6008c206402b8096015c0158289299e003402c94bf016e235c1dd83b51556103435b86bb063e0a94482825d00fe09347a440598512001c0798005054a478400e80cf2e5a537401489e91c49015e3588006805700340e68007003a00546fd4007805618142c68585001a015c0b4805900ae00ac302858d0b0a05a40c29495043a1d3c31e8289003e59acad7800703ea09b407a82d5014600d202cc6050e960fcc03080f32576001202bc21d00970734006403fa8d60a22015c4e10289008e35d86bd058a0aac33f852e800b00fc224805715420014526800d0e460dbc1528059081a015c0bb8aab00f2001401f8449149a00341f2808f0d0e008cad683b50095008e1b782a5081a0394224800d07ca022ca67973301d6008c0cc802b015a26ecc3a88c70399022e0458ea2811f2aacbab955d043a3a8c04581570e5d022e15a956f1d123adc08d82e505b237dc047907724f61f8c0cf4059807e112402b8aa102ee2aac0028a4d001a0ff459880592eae643c8548ac101923a241c18eca80b305dcace803f000a112459883fd00ae2a840bb8aab149a003402c90a907061c8c744405781420dbc1528057081a06a490d803f0892))) (q (ReplayFast.packedGroup 6 0x2c001800f000a0ff4214800d009a002410e800d12e6533c12c400f85124f3c00d820100bd002e004946b0512002c00283fd0031002ea35828900120874007800d00160ff4224910b028a001c34396c900a2389a005c2890b0a007c0d58009043a00344b99537088e008c0a240098006148404b800b2942091c0049507279d00260058097002a535404b86cf048e024400595812942004c00481f506ce00c400b83a704da0b6412580c7005a52840668253029d005ea50949d072601c4a5288290566044c08285350bfe49c40a88cc1058d002e005882f012e00240fa801700160d9c07a801d2dda005404980270042058ca3a858b0069009e049801500560eb2010c09706ce0f2200ec367002a0ecc1db96ab03f9005e12c800b801637ac04b400b8012025c009802712aa0084005946b028a142c3c0400b80164b02009c02f0026025c004852103ea00a40f58367002e07d4ac094a1006606248d18223003900ce11b8031b06e03d2017c013012e002429081f5005207ac1b38113251e529407a8236805300a4ac094a1005e044ca52919a805f53a4017801d220e466a00ec0e5003900bec1b919a80530394ac094a102ce3af40c1801b2346088c00ec155229206ca009c5210012025c0fa8013002f51ac00d4013801207d404b895500260e74010814500a2138400b82a705460174367401781ca04241774013812e09dc00489550fb607d404b80172b5e0914bcc80130fb5005e04b83d707aa004e0a181448013025c00993190006005c004801d12a900260148003012e0d9c00983a5294201c400481af2375002604b836700260e9400183d707520a34a50822300e200a400480a48053005c001809706ce004c1d483a5051a0f5c98c951b12aa0294125801d294201c4a5282230246044c0e0401d81fa1f6a00bc09706ce004c1d483a500ea005ca8d80a501fa42a4450824b05b6041c3354017812e0d9c00983a500ea0ea4146931921521eac450810d01fa04744bd80e504960572009c0130c220c3c17d867d297a0072009c097002e004ca8d89552152091ca598211050e02a40e481328027004c04b810d012e009c85482fb050e255497a946b0151009e04b801785f64f3a009c0270d6e46ec00b80e50025005e01386b723760624947802923465284ac08223012e0d9c46090a900264c7c0638017005b07ac2aa402783124a3c0149495004d00a60c494a12b02088c8d1809707b216f405296d30be1009e0e58097004e468ca509581044601541b390a9233601bc0f5931f002e23040a44027a94256048d18223012e466c22580b91dd20292010c2fb0fb5007e367804a800f007c008853b000e025c01093cf0a76007c0038011012e009c6f584c505f600840088097041e0b2431e822122c658f4b098859005a0e9423880dd0051009e17d801f000e004404b8027005e143402787ab0bfe0baa017c01105f6007c450802785f614ec00f80070042004404b845f004e132c12b802d00221b3c04b402d8e9e162c5a483a6804f001c29d801f0042004404b811508be0bec00a804f004e1d3c2ff8fcb07b21e641d384d300aa061c0fd914711a900a62ff80210022025c0e584e100ba00a4299974f10e201bc0d640298022025c1ec826c804f004404b82eb04410086008809712aa09dc3ed4007803e14ec00389550fb6011c1aa4007800e003400f853b00420a2401183fd004b030c0084023800e17fc144836f252644ccace8175004601dc1d58289001a25cc16e94cf004a4f1a011c175000e06a40d580af2a1a1f6ca9b8cf31c7a4cea010cdeb000d007e0108011043a025c00f81eb03e2088429084e1014a596c02e803d2dda0ecc136401f8042004410e809706f2007ca509507039614ec01192cd03d2009c7cb8f5d26760502013d193269a15ec6608ce08047087418c80a52942004404b95810592008c08284171ded008e1108011012e1384101965b030601748d1822300cd008610e84e1297a00a4018802f089d007e29d801f2dca087200fc01f08be4afa00fc0750b0a0044270821d221206940d0809703ce0bec31692bf300a524c00a80330b7e1d1481481ad00da04c43cc40179f9a06e4b8b401183ae00440018ac6802300b400686110046007c0108011023e2b04003812524762a82008c02d0046007c013801112261f3c54a86d3002d00b60118ac50046007c0108003005a00dc0138a9515824be448987cf225602ac55540378046293400f40238b0a00dc3678022806f2b0c2c280270042029c6cf827b001a0dbc0c9856515422b2486493dc804f00840df8ad28043075c0108ac5004e24b456140278042007cc2a8ad28043075c0108ad30d8a009c48987cf002d009e01f827b00210086362930d30aa1f14c1e8aa105122adc21e8021032e0a741ad83f724ca243400bd4df1585004600693dd06ad000e0138003002e187c0088049018a067496580d301aa18bc006800505e64b3401b8a39030100de0088017004e187c0ce80d30092000c07f84a7018a03543178005259a181c3a486010362540c02786b1037e0a2414a85a502ca1a6c32a8039012a0b72008c023004e005c0df8011008600342ff96d30006120c358946b259a060401c84ac80230014011946b0021005e0208017008a00dc144805f0149005e0228289002a010401b80170f8a) (q (ReplayFast.packedGroup 2 0x3f41039453000e403a007c0010012000c10e800b001a001411a89732bee0962000c00b000203cc1ca81f500120e741678003043a00340028235049d000600494950006087400690a900024a7a005c003001e002c004821d004a0032007c6cf0bfe0024002400b8006002c004800d043a4cd44aa400b8012) (ReplayFast.packedGroup 0 0x220024002800f00020024001821d0016003485482611142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37836 : (runProg 6 (evenMask 217) (s37836,get4 s37836 0) p37836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6707 := (m.poolC false [46, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h91 h96 h106 h109 h111 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u49 := (R (R (R (R Z6705 u47 47) u64 64) u111 111) u128 128)
  have u113 := (R (R (R (R Z6706 u47 47) u64 64) u111 111) u128 128)
  have u61 := (R (R (R (R Z6707 u47 47) u64 64) u111 111) u128 128)
  have u110 := (R (R (R (R (R Z7850 u46 46) u47 47) u64 64) u111 111) u128 128)
  have good : Claims4 f s37836 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,Z7459,(R u1 Z4 1)⟩,⟨(R Z756 u111 111),(R (R Z4461 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1481,Z5226,Z1481,Z1481⟩,⟨(R u110 (R u109 Z2330 109) 110),Z6736,(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩⟩,⟨⟨(R u68 Z170 68),Z3679,(R (R Z7711 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u4 Z990 4),(R Z4742 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1762 u106 106),Z5410,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2697,(R (R (R (R Z6882 u47 47) u64 64) u111 111) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u4 Z353 4),Z3873,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1137,(R Z4869 u78 78),Z1137,Z1137⟩,⟨(R u110 Z1952 110),(R (R Z5618 u32 32) u96 96),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u53 Z2822 53),Z7062,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4184,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1299,(R Z5012 u106 106),Z1299,Z1299⟩,⟨(R u57 Z2091 57),Z5741,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3013 57),(R (R Z7256 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3488,Z7504,(R u65 Z24 65)⟩,⟨(R Z809 u96 96),Z4512,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1518,Z5252,Z1518,Z1518⟩,⟨(R u110 Z2495 110),Z6769,(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨(R u65 Z219 65),Z3716,(R (R Z7758 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1813,Z5525,Z1813,Z1813⟩,⟨Z2717,(R (R Z6929 u47 47) u111 111),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3923 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1172,(R Z4899 u78 78),Z1172,Z1172⟩,⟨Z2004,(R (R Z5641 u32 32) u96 96),Z2004,Z2004⟩,⟨(R Z2883 u64 64),Z7087,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4263 u32 32) u96 96),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1335,Z5048,Z1335,Z1335⟩,⟨Z2191,(R Z5777 u106 106),Z2191,Z2191⟩,⟨Z3158,Z7299,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3555,Z7576,(R u68 (R u65 Z62 65) 68)⟩,⟨Z897,(R Z4584 u106 106),Z897,Z897⟩,⟨Z1568,Z5299,Z1568,Z1568⟩,⟨(R Z2609 u113 113),Z6797,(R Z2609 u113 113),(R Z2609 u113 113)⟩⟩,⟨⟨Z277,Z3778,(R (R Z7800 u47 47) u111 111),Z277⟩,⟨Z1090,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1090,Z1090⟩,⟨(R u68 Z1848 68),Z5581,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,(R (R Z6970 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z464,(R Z4026 u78 78),Z464,Z464⟩,⟨Z1209,Z4948,Z1209,Z1209⟩,⟨Z2036,Z5661,Z2036,Z2036⟩,⟨(R u57 Z2918 57),(R (R Z7134 u47 47) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z669,(R Z4384 u106 106),Z669,Z669⟩,⟨(R (R u91 Z1389 91) u123 123),Z5113,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2242,Z5812,Z2242,Z2242⟩,⟨(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R (R Z7385 u47 47) u111 111),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3596,Z7643,(R u4 Z149 4)⟩,⟨(R u91 Z952 91),Z4686,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u65 Z1689 65),(R (R Z5348 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2665 u113 113) u123 123),Z6842,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨Z327,Z3830,(R (R Z7824 u47 47) u111 111),Z327⟩,⟨Z1117,(R Z4847 u78 78),Z1117,Z1117⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5599 u32 32) u96 96),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2785 117),(R (R Z7028 u47 47) u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4087,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u57 Z1253 57),(R (R Z4990 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2064,Z5701,Z2064,Z2064⟩,⟨(R u57 Z2953 57),Z7173,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z727 u47 47),(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z727 u47 47),(R Z727 u47 47)⟩,⟨Z1436,(R Z5155 u106 106),Z1436,Z1436⟩,⟨Z2268,Z5866,Z2268,Z2268⟩,⟨Z3359,Z7428,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3428,(R (R Z7471 u47 47) u111 111),(R u1 Z11 1)⟩,⟨Z771,(R (R Z4465 u32 32) u96 96),Z771,Z771⟩,⟨(R Z1496 u125 125),Z5233,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u110 (R u109 Z2377 109) 110),Z6740,(R u110 (R u109 Z2377 109) 110),(R u110 (R u109 Z2377 109) 110)⟩⟩,⟨⟨(R u68 Z174 68),Z3684,(R (R Z7724 u47 47) u111 111),(R u68 Z174 68)⟩,⟨(R u68 Z1006 68),(R Z4747 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1770,Z5416,Z1770,Z1770⟩,⟨Z2701,(R (R Z6900 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z367 68),Z3877,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1153,(R Z4873 u78 78),Z1153,Z1153⟩,⟨(R u110 Z1964 110),(R (R Z5622 u32 32) u96 96),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u117 Z2836 117),Z7070,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4212,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1310,(R Z5020 u106 106),Z1310,Z1310⟩,⟨(R u121 Z2125 121),Z5746,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3074 u64 64),(R (R Z7269 u47 47) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,(R (R Z7521 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),Z4549,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1531,Z5261,Z1531,Z1531⟩,⟨Z2576,(R (R Z6778 u64 64) u128 128),Z2576,Z2576⟩⟩,⟨⟨Z243,Z3725,(R (R (R (R Z7767 u47 47) u64 64) u111 111) u128 128),Z243⟩,⟨(R u117 Z1062 117),(R Z4785 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1817,Z5538,Z1817,Z1817⟩,⟨(R u53 Z2725 53),Z6937,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3982 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1177,(R Z4903 u78 78),Z1177,Z1177⟩,⟨Z2013,(R (R Z5645 u32 32) u96 96),Z2013,Z2013⟩,⟨Z2897,(R (R Z7106 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u109 Z644 109),Z4286,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1339,Z5053,Z1339,Z1339⟩,⟨Z2213,(R Z5782 u106 106),Z2213,Z2213⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z7319 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3570,(R (R Z7594 u47 47) u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨Z905,Z4602,Z905,Z905⟩,⟨(R u91 Z1590 91),Z5309,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2623,(R (R Z6815 u47 47) u111 111),Z2623,Z2623⟩⟩,⟨⟨Z301,Z3787,(R (R Z7805 u47 47) u111 111),Z301⟩,⟨Z1100,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1100,Z1100⟩,⟨(R u68 Z1857 68),Z5586,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2757 53),(R (R Z6989 u47 47) u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4047 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1218,Z4968,Z1218,Z1218⟩,⟨Z2044,(R Z5668 u106 106),Z2044,Z2044⟩,⟨(R (R u57 (R Z2929 u49 49) 57) u61 61),Z7143,(R (R u57 (R Z2929 u49 49) 57) u61 61),(R (R u57 (R Z2929 u49 49) 57) u61 61)⟩⟩,⟨⟨(R Z678 u46 46),Z4398,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5118 u32 32) u96 96),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2247,Z5847,Z2247,Z2247⟩,⟨(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R Z7395 u47 47) u111 111),(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3613,(R (R Z7659 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u91 Z961 91),Z4714,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1700 65),(R Z5353 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,Z6848,Z2671,Z2671⟩⟩,⟨⟨Z332,Z3837,(R (R Z7834 u47 47) u111 111),Z332⟩,⟨Z1122,(R Z4853 u78 78),Z1122,Z1122⟩,⟨(R u117 Z1913 117),(R (R Z5604 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2789 117),Z7038,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z541,Z4108,Z541,Z541⟩,⟨(R u121 Z1268 121),Z4997,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2070,Z5707,Z2070,Z2070⟩,⟨(R u121 Z2973 121),Z7191,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z733,(R (R Z4434 u32 32) u96 96),Z733,Z733⟩,⟨Z1450,Z5179,Z1450,Z1450⟩,⟨Z2276,Z5872,Z2276,Z2276⟩,⟨Z3376,Z7439,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3460,(R (R Z7480 u47 47) u111 111),(R u1 Z15 1)⟩,⟨(R Z783 u32 32),(R Z4474 u106 106),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1500,(R (R Z5238 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2454,(R (R Z6747 u64 64) u128 128),Z2454,Z2454⟩⟩,⟨⟨(R u65 Z202 65),Z3692,(R (R Z7738 u47 47) u111 111),(R u65 Z202 65)⟩,⟨(R u68 Z1013 68),(R Z4752 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1789,(R (R Z5512 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2706,Z6908,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z377 68),Z3881,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1160,(R Z4885 u78 78),Z1160,Z1160⟩,⟨Z1973,(R (R Z5633 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u117 Z2846 117),Z7074,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4227,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1319,Z5027,Z1319,Z1319⟩,⟨Z2151,Z5752,Z2151,Z2151⟩,⟨Z3093,(R (R Z7280 u47 47) u111 111),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R (R Z7536 u47 47) u111 111),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z4562 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5267,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2599,Z6783,Z2599,Z2599⟩⟩,⟨⟨Z251,Z3758,(R (R Z7779 u47 47) u111 111),Z251⟩,⟨(R u117 Z1069 117),(R Z4793 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1827 4),(R Z5548 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R u53 (R Z2736 u49 49) 53) u61 61),Z6946,(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1181,Z4926,Z1181,Z1181⟩,⟨(R Z2025 u111 111),(R (R Z5649 u32 32) u96 96),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2906 u128 128),(R (R Z7117 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z654,Z4311,Z654,Z654⟩,⟨(R u91 Z1370 91),(R (R Z5060 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2219,(R Z5787 u106 106),Z2219,Z2219⟩,⟨(R u110 Z3204 110),(R (R Z7342 u64 64) u128 128),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3585,(R (R Z7615 u47 47) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z914,Z4652,Z914,Z914⟩,⟨Z1594,Z5338,Z1594,Z1594⟩,⟨(R Z2639 u49 49),Z6822,(R Z2639 u49 49),(R Z2639 u49 49)⟩⟩,⟨⟨Z310,Z3803,Z7810,Z310⟩,⟨Z1104,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1104,Z1104⟩,⟨(R u68 Z1863 68),(R (R Z5591 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2761 53),(R (R Z7006 u47 47) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z514 u27 27),Z4068,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1230 u96 96),(R (R (R Z4981 u32 32) u96 96) u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2052,Z5677,Z2052,Z2052⟩,⟨(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125),(R (R Z7155 u47 47) u111 111),(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125),(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125)⟩⟩,⟨⟨Z708,Z4420,Z708,Z708⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5123 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2254,Z5855,Z2254,Z2254⟩,⟨Z3333,(R (R Z7408 u47 47) u111 111),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3642,(R (R Z7675 u47 47) u111 111),(R u68 Z162 68)⟩,⟨(R u4 Z976 4),Z4722,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1726,Z5372,Z1726,Z1726⟩,⟨Z2679,(R (R Z6862 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z339 4),Z3858,(R (R Z7842 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1126,(R Z4857 u78 78),Z1126,Z1126⟩,⟨Z1937,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1937,Z1937⟩,⟨(R u53 Z2808 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4137 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5001,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2077,(R Z5714 u106 106),Z2077,Z2077⟩,⟨(R u121 Z2979 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z739,(R (R Z4442 u32 32) u96 96),Z739,Z739⟩,⟨(R Z1470 u61 61),Z5188,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2289 u106 106),Z6719,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3385,Z7445,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3470,(R (R Z7488 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R (R Z805 u78 78) u96 96),Z4494,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1508,(R (R Z5243 u32 32) u96 96),Z1508,Z1508⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6764,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z212 65),Z3710,(R (R Z7747 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u53 Z1027 53),(R (R Z4758 u78 78) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1802,(R (R Z5517 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2713,(R (R Z6916 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u1 Z389 1),Z3885,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1165,(R Z4895 u78 78),Z1165,Z1165⟩,⟨Z2000,(R (R Z5637 u32 32) u96 96),Z2000,Z2000⟩,⟨Z2859,Z7080,Z2859,Z2859⟩⟩,⟨⟨Z602,Z4252,Z602,Z602⟩,⟨Z1328,Z5044,Z1328,Z1328⟩,⟨Z2160,(R Z5772 u106 106),Z2160,Z2160⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z7292 u64 64) u128 128),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3546,(R (R Z7556 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z873,(R Z4578 u106 106),Z873,Z873⟩,⟨(R Z1551 u78 78),(R Z5275 u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2604,(R (R Z6790 u47 47) u111 111),Z2604,Z2604⟩⟩,⟨⟨Z264,Z3762,(R (R Z7794 u47 47) u111 111),Z264⟩,⟨Z1081,(R Z4817 u78 78),Z1081,Z1081⟩,⟨(R u4 Z1834 4),Z5557,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),Z6961,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z453,(R Z4006 u78 78),Z453,Z453⟩,⟨Z1192,(R (R Z4939 u32 32) u96 96),Z1192,Z1192⟩,⟨(R Z2029 u111 111),(R Z5653 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2910 u128 128),Z7128,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z660,(R (R Z4372 u32 32) u96 96),Z660,Z660⟩,⟨(R u91 Z1378 91),Z5081,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2238 u111 111) u123 123),Z5808,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7361 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3591,(R (R (R (R Z7631 u47 47) u64 64) u111 111) u128 128),(R u4 Z144 4)⟩,⟨(R Z938 u27 27),Z4668,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u91 Z1598 91),(R (R Z5343 u32 32) u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2658,Z6829,Z2658,Z2658⟩⟩,⟨⟨Z317,Z3826,(R (R Z7817 u64 64) u128 128),Z317⟩,⟨Z1113,(R Z4842 u78 78),Z1113,Z1113⟩,⟨(R u53 Z1877 53),(R (R Z5595 u32 32) u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2781 117),Z7016,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4072 u32 32) u96 96),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1234 u96 96),(R (R Z4986 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2059,Z5697,Z2059,Z2059⟩,⟨(R u57 Z2949 57),(R (R Z7164 u47 47) u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z716,(R (R Z4425 u32 32) u96 96),Z716,Z716⟩,⟨(R u91 Z1424 91),Z5131,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2261,Z5861,Z2261,Z2261⟩,⟨Z3352,(R (R Z7422 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3672,(R (R Z7687 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u4 Z984 4),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1744,Z5386,Z1744,Z1744⟩,⟨Z2684,(R (R Z6873 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z346 4),Z3862,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1130,(R (R Z4863 u78 78) u106 106),Z1130,Z1130⟩,⟨(R Z1948 u46 46),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2818 53),Z7057,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4162,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1288,Z5007,Z1288,Z1288⟩,⟨Z2081,Z5721,Z2081,Z2081⟩,⟨(R u57 Z3001 57),(R (R Z7237 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z748,(R (R Z4448 u32 32) u96 96),Z748,Z748⟩,⟨Z1474,Z5206,Z1474,Z1474⟩,⟨Z2293,Z6732,Z2293,Z2293⟩,⟨Z3413,(R (R Z7452 u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3424,(R (R Z7460 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z757 u111 111),(R (R Z4462 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1485,Z5229,Z1485,Z1485⟩,⟨(R u109 Z2339 109),Z6737,(R u109 Z2339 109),(R u109 Z2339 109)⟩⟩,⟨⟨(R u68 Z171 68),Z3680,(R (R Z7715 u47 47) u111 111),(R u68 Z171 68)⟩,⟨(R u68 Z999 68),(R Z4744 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1763 u106 106),Z5411,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2698,(R (R Z6883 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u68 Z361 68),Z3874,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1143,(R Z4870 u78 78),Z1143,Z1143⟩,⟨Z1957,(R (R Z5619 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u117 Z2833 117),(R (R Z7065 u47 47) u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4202 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1300,(R Z5016 u106 106),Z1300,Z1300⟩,⟨(R u57 Z2093 57),Z5742,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3052,Z7259,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3489,Z7506,(R u65 Z25 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4516 u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1519,Z5255,Z1519,Z1519⟩,⟨Z2498,Z6770,Z2498,Z2498⟩⟩,⟨⟨Z225,Z3718,(R (R Z7760 u47 47) u111 111),Z225⟩,⟨(R u117 Z1056 117),(R Z4778 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1814,Z5526,Z1814,Z1814⟩,⟨Z2718,(R (R Z6931 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z418 65),(R Z3974 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1174,(R Z4900 u78 78),Z1174,Z1174⟩,⟨Z2007,(R (R Z5642 u32 32) u96 96),Z2007,Z2007⟩,⟨Z2891,(R (R Z7094 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z639,Z4266,Z639,Z639⟩,⟨Z1336,Z5049,Z1336,Z1336⟩,⟨Z2198,(R Z5778 u106 106),Z2198,Z2198⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z7301,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3563,(R (R Z7577 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z899,(R Z4586 u106 106),Z899,Z899⟩,⟨Z1569,Z5306,Z1569,Z1569⟩,⟨(R Z2610 u113 113),(R (R Z6803 u47 47) u111 111),(R Z2610 u113 113),(R Z2610 u113 113)⟩⟩,⟨⟨(R Z279 u78 78),Z3780,Z7801,(R Z279 u78 78)⟩,⟨Z1093,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1093,Z1093⟩,⟨(R u68 Z1851 68),Z5582,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2754 53),Z6976,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4031 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1211,Z4950,Z1211,Z1211⟩,⟨Z2038,Z5662,Z2038,Z2038⟩,⟨(R u57 Z2921 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4388,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5115 u32 32) u96 96),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2243,Z5813,Z2243,Z2243⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z7387 u64 64) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3601,(R (R Z7649 u47 47) u111 111),(R u4 Z152 4)⟩,⟨(R u91 Z954 91),Z4694,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1692 65),(R (R Z5349 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z6843,Z2666,Z2666⟩⟩,⟨⟨Z328,Z3831,(R (R Z7826 u64 64) u128 128),Z328⟩,⟨Z1118,(R Z4848 u78 78),Z1118,Z1118⟩,⟨(R u117 Z1907 117),(R (R Z5601 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2786 117),(R (R Z7034 u47 47) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u91 Z531 91),Z4088,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u57 Z1254 57),Z4991,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2065,Z5704,Z2065,Z2065⟩,⟨(R u57 Z2954 57),Z7179,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z729 u47 47),(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R Z1446 u96 96),(R Z5156 u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2273,Z5867,Z2273,Z2273⟩,⟨Z3372,(R (R Z7431 u47 47) u111 111),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3441,(R (R Z7473 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z773,(R (R Z4466 u32 32) u96 96),Z773,Z773⟩,⟨(R Z1497 u125 125),(R (R Z5235 u32 32) u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u110 (R u109 Z2382 109) 110),Z6742,(R u110 (R u109 Z2382 109) 110),(R u110 (R u109 Z2382 109) 110)⟩⟩,⟨⟨(R u1 Z176 1),Z3686,(R (R (R (R Z7731 u47 47) u64 64) u111 111) u128 128),(R u1 Z176 1)⟩,⟨(R u68 Z1008 68),(R Z4748 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1773,(R (R Z5509 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2703,Z6901,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z371 68),Z3878,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1155,(R Z4874 u78 78),Z1155,Z1155⟩,⟨(R u110 Z1965 110),(R (R Z5623 u32 32) u96 96),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u117 Z2843 117),Z7071,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4214 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1311,Z5023,Z1311,Z1311⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5748,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z3075 u64 64),(R (R Z7271 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,Z7522,(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z4551,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1533,Z5264,Z1533,Z1533⟩,⟨(R Z2581 u49 49),Z6779,(R Z2581 u49 49),(R Z2581 u49 49)⟩⟩,⟨⟨Z248,Z3727,(R (R Z7768 u64 64) u128 128),Z248⟩,⟨(R u117 Z1064 117),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨(R u53 Z2728 53),Z6940,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3986 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1178,(R (R Z4908 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2016,(R (R Z5646 u32 32) u96 96),Z2016,Z2016⟩,⟨Z2898,Z7107,Z2898,Z2898⟩⟩,⟨⟨(R u109 Z645 109),Z4290,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1340,Z5054,Z1340,Z1340⟩,⟨(R Z2214 u47 47),(R Z5783 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7329 u47 47) u111 111),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3581,(R (R Z7602 u47 47) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨Z908,Z4616,Z908,Z908⟩,⟨(R u91 Z1591 91),Z5310,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2634 u49 49),Z6819,(R Z2634 u49 49),(R Z2634 u49 49)⟩⟩,⟨⟨Z302,Z3789,Z7806,Z302⟩,⟨Z1101,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1101,Z1101⟩,⟨(R u68 Z1859 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4056,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1221,Z4975,Z1221,Z1221⟩,⟨Z2045,(R Z5669 u106 106),Z2045,Z2045⟩,⟨(R u121 Z2933 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z705,Z4408,Z705,Z705⟩,⟨Z1394,(R (R Z5120 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2248,Z5849,Z2248,Z2248⟩,⟨Z3317,(R (R (R (R Z7396 u47 47) u64 64) u111 111) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3620,(R (R Z7666 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z966,Z4716,Z966,Z966⟩,⟨(R u65 Z1703 65),Z5356,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2675,(R (R Z6853 u47 47) u111 111),Z2675,Z2675⟩⟩,⟨⟨Z333,Z3840,Z7835,Z333⟩,⟨Z1123,(R Z4854 u78 78),Z1123,Z1123⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5605 u32 32) u96 96),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2805,Z7042,Z2805,Z2805⟩⟩,⟨⟨Z546,Z4116,Z546,Z546⟩,⟨(R u121 Z1270 121),Z4998,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2072,(R Z5708 u106 106),Z2072,Z2072⟩,⟨(R u121 Z2974 121),Z7193,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z734,(R (R Z4435 u32 32) u96 96),Z734,Z734⟩,⟨Z1458,Z5184,Z1458,Z1458⟩,⟨Z2278,Z6713,Z2278,Z2278⟩,⟨Z3380,(R (R Z7441 u47 47) u111 111),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3462,(R (R Z7482 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R Z784 u32 32),Z4487,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1505,(R (R Z5240 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2472,Z6749,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z206 65),Z3696,Z7739,(R u65 Z206 65)⟩,⟨(R u68 Z1015 68),(R Z4754 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1796,(R (R Z5514 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2707,Z6910,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z378 68),Z3882,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1161,(R Z4889 u78 78),Z1161,Z1161⟩,⟨Z1977,(R (R Z5634 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2847 117),Z7076,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4228,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1325,Z5028,Z1325,Z1325⟩,⟨(R Z2157 u46 46),(R Z5759 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3094,(R (R Z7282 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,(R (R Z7538 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R Z859 u113 113),(R Z4566 u106 106),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1548 u96 96),(R Z5270 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2600,Z6784,Z2600,Z2600⟩⟩,⟨⟨Z254,Z3759,(R (R Z7784 u47 47) u111 111),Z254⟩,⟨Z1070,(R Z4795 u78 78),Z1070,Z1070⟩,⟨(R u4 Z1828 4),(R Z5549 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),Z6952,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z436,(R (R (R Z3999 u32 32) u78 78) u96 96),Z436,Z436⟩,⟨Z1182,(R Z4927 u106 106),Z1182,Z1182⟩,⟨Z2026,(R (R Z5650 u32 32) u96 96),Z2026,Z2026⟩,⟨(R Z2907 u128 128),Z7118,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z655,(R (R Z4369 u32 32) u96 96),Z655,Z655⟩,⟨(R u91 Z1372 91),(R Z5063 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2224,(R Z5788 u106 106),Z2224,Z2224⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7350 u47 47) u111 111),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3586,(R (R Z7620 u47 47) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨Z916,Z4655,Z916,Z916⟩,⟨Z1595,(R (R Z5340 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2645,Z6823,Z2645,Z2645⟩⟩,⟨⟨Z311,Z3806,(R (R Z7811 u64 64) u128 128),Z311⟩,⟨Z1105,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1105,Z1105⟩,⟨(R u68 Z1864 68),(R (R Z5592 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z515,(R (R Z4069 u32 32) u96 96),Z515,Z515⟩,⟨Z1231,(R (R Z4982 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2053,Z5678,Z2053,Z2053⟩,⟨Z2946,(R (R Z7157 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z710,(R (R Z4421 u32 32) u96 96),Z710,Z710⟩,⟨(R Z1420 u32 32),(R (R Z5124 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2256,Z5856,Z2256,Z2256⟩,⟨Z3337,(R (R Z7410 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3647,(R (R Z7677 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u4 Z978 4),Z4732,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1729,(R Z5376 u106 106),Z1729,Z1729⟩,⟨Z2680,(R (R Z6866 u47 47) u111 111),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z340 4),Z3859,(R (R (R (R Z7847 u47 47) u64 64) u111 111) u128 128),(R u4 Z340 4)⟩,⟨Z1127,(R Z4858 u78 78),Z1127,Z1127⟩,⟨(R Z1945 u46 46),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2809 53),Z7053,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4138 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5002 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2078,(R Z5715 u106 106),Z2078,Z2078⟩,⟨(R u121 Z2981 121),(R (R Z7214 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z742,(R (R Z4443 u32 32) u96 96),Z742,Z742⟩,⟨(R Z1471 u61 61),Z5191,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2290 u106 106),Z6725,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3386,Z7447,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,Z7492,(R u65 Z21 65)⟩,⟨(R Z806 u78 78),Z4507,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1509,(R (R Z5244 u32 32) u96 96),Z1509,Z1509⟩,⟨(R (R Z2480 u46 46) u64 64),Z6766,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3712,(R (R Z7751 u47 47) u111 111),(R u65 Z213 65)⟩,⟨(R u53 Z1032 53),(R Z4764 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1803,(R (R Z5518 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2714,Z6917,Z2714,Z2714⟩⟩,⟨⟨(R u1 Z392 1),Z3886,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1166,(R Z4896 u78 78),Z1166,Z1166⟩,⟨(R Z2001 u47 47),(R (R Z5638 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2878,(R (R Z7081 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z620,Z4258,Z620,Z620⟩,⟨Z1330,Z5045,Z1330,Z1330⟩,⟨(R Z2161 u46 46),(R Z5773 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3101 u123 123) u128 128),Z7295,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3547,(R (R Z7558 u47 47) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z882,(R Z4581 u106 106),Z882,Z882⟩,⟨(R (R Z1552 u78 78) u96 96),Z5280,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2606,(R (R Z6792 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨Z270,Z3763,(R (R (R (R Z7795 u47 47) u64 64) u111 111) u128 128),Z270⟩,⟨Z1082,(R Z4822 u78 78),Z1082,Z1082⟩,⟨(R u4 Z1836 4),Z5572,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),Z6964,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z459,(R (R Z4010 u78 78) u106 106),Z459,Z459⟩,⟨(R Z1203 u32 32),Z4941,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2030,Z5658,Z2030,Z2030⟩,⟨(R Z2911 u128 128),Z7129,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z663,Z4374,Z663,Z663⟩,⟨(R u91 Z1379 91),Z5087,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2239 u123 123),Z5809,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7367 u47 47) u111 111),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3593,Z7633,(R u4 Z145 4)⟩,⟨Z940,Z4671,Z940,Z940⟩,⟨Z1599,(R (R Z5345 u32 32) u96 96),Z1599,Z1599⟩,⟨(R (R Z2660 u113 113) u123 123),(R (R Z6836 u47 47) u111 111),(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨Z321,Z3827,(R (R Z7820 u47 47) u111 111),Z321⟩,⟨Z1114,(R Z4843 u78 78),Z1114,Z1114⟩,⟨(R u53 Z1881 53),(R (R Z5596 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2782 117),(R (R Z7019 u47 47) u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z523,Z4079,Z523,Z523⟩,⟨Z1235,(R (R Z4987 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2060,Z5698,Z2060,Z2060⟩,⟨(R u57 Z2950 57),(R (R Z7166 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z717,(R (R Z4426 u32 32) u96 96),Z717,Z717⟩,⟨(R u91 Z1429 91),Z5135,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2264,Z5862,Z2264,Z2264⟩,⟨Z3353,Z7424,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3674,(R (R Z7694 u47 47) u111 111),(R u68 Z167 68)⟩,⟨(R u4 Z986 4),(R Z4739 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1750,Z5388,Z1750,Z1750⟩,⟨Z2689,(R (R Z6875 u47 47) u111 111),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z347 4),Z3863,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1132,(R (R Z4865 u78 78) u106 106),Z1132,Z1132⟩,⟨(R Z1949 u46 46),(R (R (R Z5614 u32 32) u96 96) u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2819 53),Z7058,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4166,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1290,Z5008,Z1290,Z1290⟩,⟨Z2082,Z5722,Z2082,Z2082⟩,⟨(R u57 Z3002 57),(R (R Z7245 u47 47) u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4450 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1475,(R (R Z5222 u32 32) u96 96),Z1475,Z1475⟩,⟨(R Z2294 u106 106),Z6733,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3415,Z7453,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3425,(R (R Z7465 u47 47) u111 111),(R u1 Z9 1)⟩,⟨Z758,(R (R Z4463 u32 32) u96 96),Z758,Z758⟩,⟨Z1487,Z5230,Z1487,Z1487⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z6738,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩⟩,⟨⟨(R u68 Z172 68),Z3682,(R (R Z7720 u47 47) u111 111),(R u68 Z172 68)⟩,⟨(R u68 Z1002 68),(R Z4745 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1764 u106 106),Z5413,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2699,Z6895,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z365 68),Z3875,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1146,(R Z4871 u78 78),Z1146,Z1146⟩,⟨(R u110 Z1959 110),(R (R Z5620 u32 32) u96 96),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u117 Z2834 117),Z7066,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4203 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1302,(R Z5017 u106 106),Z1302,Z1302⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5744,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3072,(R (R Z7262 u47 47) u111 111),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3491,(R (R Z7509 u47 47) u111 111),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z4530,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1520,Z5256,Z1520,Z1520⟩,⟨(R (R Z2505 u111 111) u128 128),Z6773,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨Z228,Z3719,(R (R Z7762 u64 64) u128 128),Z228⟩,⟨(R u117 Z1058 117),(R Z4780 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1815,Z5529,Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z6932,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3975 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1175,(R Z4901 u78 78),Z1175,Z1175⟩,⟨Z2009,(R (R Z5643 u32 32) u96 96),Z2009,Z2009⟩,⟨Z2892,Z7097,Z2892,Z2892⟩⟩,⟨⟨(R u109 Z640 109),Z4270,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1337,Z5050,Z1337,Z1337⟩,⟨(R Z2210 u47 47),(R Z5780 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7304 u47 47) u111 111),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3566,(R (R Z7585 u47 47) u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨Z901,(R Z4588 u106 106),Z901,Z901⟩,⟨Z1573,Z5307,Z1573,Z1573⟩,⟨(R Z2611 u113 113),(R (R Z6805 u64 64) u128 128),(R Z2611 u113 113),(R Z2611 u113 113)⟩⟩,⟨⟨(R Z280 u78 78),Z3782,(R (R Z7802 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1097,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1097,Z1097⟩,⟨(R u68 Z1853 68),Z5583,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),(R (R Z6979 u47 47) u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4042 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1212,Z4951,Z1212,Z1212⟩,⟨Z2040,(R Z5663 u106 106),Z2040,Z2040⟩,⟨(R u57 Z2922 57),Z7137,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4394,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5116 u32 32) u96 96),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2245,Z5815,Z2245,Z2245⟩,⟨(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R (R Z7389 u47 47) u111 111),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3606,(R (R Z7651 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z956,Z4702,Z956,Z956⟩,⟨(R u65 Z1694 65),(R (R Z5350 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,(R (R Z6845 u47 47) u111 111),Z2667,Z2667⟩⟩,⟨⟨Z329,Z3833,(R (R (R (R Z7831 u47 47) u64 64) u111 111) u128 128),Z329⟩,⟨Z1119,(R (R Z4849 u78 78) u106 106),Z1119,Z1119⟩,⟨(R u117 Z1909 117),(R (R Z5602 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2787 117),(R (R (R (R Z7035 u47 47) u64 64) u111 111) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u91 Z535 91),Z4098,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1256 u27 27),Z4993,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2066,Z5705,Z2066,Z2066⟩,⟨(R u57 Z2955 57),Z7182,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z731 u47 47),(R (R (R Z4431 u32 32) u96 96) u106 106),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1447,Z5161,Z1447,Z1447⟩,⟨Z2274,Z5868,Z2274,Z2274⟩,⟨Z3373,(R (R Z7433 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3456,(R (R Z7476 u47 47) u111 111),(R u1 Z13 1)⟩,⟨(R Z779 u32 32),(R (R Z4467 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1498 u125 125),(R (R Z5236 u32 32) u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u110 Z2388 110),(R (R Z6745 u47 47) u111 111),(R u110 Z2388 110),(R u110 Z2388 110)⟩⟩,⟨⟨(R u1 Z180 1),Z3690,(R (R Z7732 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u68 Z1010 68),(R Z4749 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1782,(R (R Z5510 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2704,Z6902,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z372 68),Z3879,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1157,(R Z4875 u78 78),Z1157,Z1157⟩,⟨(R u110 Z1968 110),(R (R Z5624 u32 32) u96 96),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2844 117),Z7072,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4220,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1313,Z5025,Z1313,Z1313⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5750,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z3078 u64 64),(R (R Z7275 u47 47) u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3527,(R (R Z7528 u47 47) u111 111),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z4552,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1535,Z5265,Z1535,Z1535⟩,⟨(R Z2582 u49 49),Z6781,(R Z2582 u49 49),(R Z2582 u49 49)⟩⟩,⟨⟨Z249,Z3729,(R (R Z7773 u47 47) u111 111),Z249⟩,⟨(R u117 Z1065 117),(R (R Z4789 u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1822 4),Z5541,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),(R (R Z6943 u47 47) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3994 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1179,Z4921,Z1179,Z1179⟩,⟨Z2022,(R (R Z5647 u32 32) u96 96),Z2022,Z2022⟩,⟨Z2901,Z7108,Z2901,Z2901⟩⟩,⟨⟨(R Z646 u78 78),Z4294,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 Z1368 91),Z5055,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2215 u47 47),(R Z5784 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7331 u64 64) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3582,(R (R Z7604 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z911,Z4619,Z911,Z911⟩,⟨(R u91 Z1592 91),(R (R Z5327 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2635 u49 49),Z6820,(R Z2635 u49 49),(R Z2635 u49 49)⟩⟩,⟨⟨Z303,Z3800,(R (R Z7807 u64 64) u128 128),Z303⟩,⟨Z1102,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1102,Z1102⟩,⟨(R u68 Z1860 68),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R (R Z6998 u47 47) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z493,Z4058,Z493,Z493⟩,⟨Z1224,(R (R Z4979 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2046,(R Z5670 u106 106),Z2046,Z2046⟩,⟨(R u121 Z2934 121),(R (R Z7149 u47 47) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z706,Z4414,Z706,Z706⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5121 u32 32) u96 96),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2249,Z5851,Z2249,Z2249⟩,⟨Z3321,(R (R Z7397 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3633,(R (R Z7670 u47 47) u111 111),(R u68 Z160 68)⟩,⟨Z970,Z4719,Z970,Z970⟩,⟨(R Z1706 u113 113),Z5362,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2677,Z6854,Z2677,Z2677⟩⟩,⟨⟨Z334,Z3841,(R (R Z7836 u64 64) u128 128),Z334⟩,⟨Z1124,(R Z4855 u78 78),Z1124,Z1124⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5606 u32 32) u96 96),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2806,Z7047,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z548 4),Z4118,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1271 121),Z4999,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2073,(R Z5710 u106 106),Z2073,Z2073⟩,⟨(R u121 Z2976 121),Z7196,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z736,(R (R Z4436 u32 32) u96 96),Z736,Z736⟩,⟨Z1459,Z5185,Z1459,Z1459⟩,⟨Z2285,Z6716,Z2285,Z2285⟩,⟨Z3382,(R (R Z7443 u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3465,(R (R Z7486 u47 47) u111 111),(R u1 Z17 1)⟩,⟨Z791,Z4490,Z791,Z791⟩,⟨Z1506,(R (R Z5241 u32 32) u96 96),Z1506,Z1506⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6758,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3707,(R (R Z7740 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1797,(R (R Z5515 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2709,Z6911,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z379 68),Z3883,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1163,(R Z4891 u78 78),Z1163,Z1163⟩,⟨Z1984,(R (R Z5635 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u117 Z2848 117),Z7077,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z595,Z4231,Z595,Z595⟩,⟨Z1326,Z5042,Z1326,Z1326⟩,⟨(R Z2158 u46 46),(R Z5760 u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3098,(R (R Z7284 u47 47) u111 111),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R (R Z7549 u47 47) u111 111),(R u65 Z34 65)⟩,⟨Z864,(R Z4570 u106 106),Z864,Z864⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5273 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2601,Z6785,Z2601,Z2601⟩⟩,⟨⟨Z257,Z3760,(R (R Z7788 u47 47) u111 111),Z257⟩,⟨Z1076,(R Z4798 u78 78),Z1076,Z1076⟩,⟨(R u4 Z1831 4),Z5555,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z6957,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z440,(R (R (R Z4000 u32 32) u78 78) u96 96),Z440,Z440⟩,⟨Z1186,Z4933,Z1186,Z1186⟩,⟨(R Z2027 u111 111),(R (R Z5651 u32 32) u96 96),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2908,Z7123,Z2908,Z2908⟩⟩,⟨⟨Z657,(R (R Z4370 u32 32) u96 96),Z657,Z657⟩,⟨(R u91 Z1373 91),Z5067,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2230,Z5803,Z2230,Z2230⟩,⟨Z3211,Z7353,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3587,(R (R Z7622 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z917,Z4658,Z917,Z917⟩,⟨(R u91 Z1596 91),(R (R Z5341 u32 32) u96 96),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,(R (R Z6826 u47 47) u111 111),Z2646,Z2646⟩⟩,⟨⟨Z315,Z3808,(R (R Z7815 u47 47) u111 111),Z315⟩,⟨Z1107,(R Z4838 u78 78),Z1107,Z1107⟩,⟨Z1871,(R (R Z5593 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2763 53),(R (R Z7013 u47 47) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4070 u32 32) u96 96),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1232 u96 96),(R (R Z4984 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2055,Z5679,Z2055,Z2055⟩,⟨(R u57 Z2947 57),(R (R Z7160 u47 47) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z711,(R (R Z4422 u32 32) u96 96),Z711,Z711⟩,⟨(R u91 Z1422 91),(R (R Z5125 u32 32) u96 96),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2258,Z5859,Z2258,Z2258⟩,⟨Z3341,Z7413,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3651,(R (R Z7679 u47 47) u111 111),(R u68 Z164 68)⟩,⟨(R u4 Z980 4),(R Z4734 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1734,(R Z5379 u106 106),Z1734,Z1734⟩,⟨Z2681,(R (R Z6868 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z341 4),Z3860,(R (R Z7848 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1128,(R (R Z4859 u78 78) u106 106),Z1128,Z1128⟩,⟨(R Z1946 u46 46),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2810 53),Z7055,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4140 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 Z1279 121),Z5005,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2079,(R Z5716 u106 106),Z2079,Z2079⟩,⟨(R Z2998 u106 106),Z7220,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z743,(R (R Z4444 u32 32) u96 96),Z743,Z743⟩,⟨(R Z1472 u61 61),Z5194,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2291 u106 106),(R (R Z6728 u47 47) u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3390,Z7448,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,Z7501,(R u65 Z22 65)⟩,⟨(R (R Z807 u78 78) u96 96),Z4508,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1510,(R (R Z5245 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u110 Z2491 110),Z6767,(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨(R u65 Z214 65),Z3713,(R (R Z7753 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u53 Z1038 53),(R Z4766 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1805,(R (R Z5519 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2715,Z6923,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z395 1),Z3911,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1167,(R Z4897 u78 78),Z1167,Z1167⟩,⟨(R Z2002 u47 47),(R (R Z5639 u32 32) u96 96),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2880 u64 64),Z7083,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4261 u32 32) u96 96),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1331,Z5046,Z1331,Z1331⟩,⟨(R Z2162 u46 46),(R Z5774 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3102 u123 123),Z7297,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3548,(R (R (R (R Z7565 u47 47) u64 64) u111 111) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z885,(R Z4582 u106 106),Z885,Z885⟩,⟨Z1553,Z5284,Z1553,Z1553⟩,⟨(R Z2607 u113 113),Z6794,(R Z2607 u113 113),(R Z2607 u113 113)⟩⟩,⟨⟨(R Z275 u78 78),Z3775,(R (R Z7796 u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1087,(R Z4825 u78 78),Z1087,Z1087⟩,⟨(R u4 Z1837 4),Z5573,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),Z6965,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z461,(R Z4015 u78 78),Z461,Z461⟩,⟨(R Z1207 u32 32),(R Z4942 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2032,Z5659,Z2032,Z2032⟩,⟨(R u57 Z2914 57),Z7131,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z664,Z4380,Z664,Z664⟩,⟨(R u91 Z1381 91),(R (R Z5102 u32 32) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2240 u111 111) u123 123),Z5810,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7369 u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3594,Z7641,(R u4 Z146 4)⟩,⟨Z947,Z4672,Z947,Z947⟩,⟨(R Z1603 u96 96),(R (R Z5346 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2661 u113 113) u123 123),Z6839,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨Z322,Z3828,Z7821,Z322⟩,⟨Z1115,(R Z4845 u78 78),Z1115,Z1115⟩,⟨(R u117 Z1900 117),(R (R Z5597 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2783 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u91 Z525 91),Z4080,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u57 Z1242 57),(R (R Z4988 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,Z5699,Z2061,Z2061⟩,⟨(R u57 Z2951 57),(R (R (R (R Z7171 u47 47) u64 64) u111 111) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z719,(R (R Z4427 u32 32) u96 96),Z719,Z719⟩,⟨(R u91 Z1430 91),Z5136,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2266,Z5864,Z2266,Z2266⟩,⟨Z3355,Z7426,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3675,(R (R Z7696 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u4 Z987 4),(R Z4740 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1760 u106 106),Z5406,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2693,(R (R Z6877 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u4 Z351 4),Z3866,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1134,(R (R Z4866 u78 78) u106 106),Z1134,Z1134⟩,⟨(R Z1950 u46 46),(R (R (R Z5615 u32 32) u96 96) u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2820 53),Z7059,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4170,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1291,Z5009,Z1291,Z1291⟩,⟨Z2083,Z5724,Z2083,Z2083⟩,⟨(R u57 Z3010 57),(R (R Z7247 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4454 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1476,Z5224,Z1476,Z1476⟩,⟨(R u110 (R u109 Z2326 109) 110),Z6734,(R u110 (R u109 Z2326 109) 110),(R u110 (R u109 Z2326 109) 110)⟩,⟨Z3417,Z7455,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3427,(R (R Z7467 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z762,(R (R Z4464 u32 32) u96 96),Z762,Z762⟩,⟨(R Z1495 u125 125),Z5231,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u110 (R u109 Z2376 109) 110),Z6739,(R u110 (R u109 Z2376 109) 110),(R u110 (R u109 Z2376 109) 110)⟩⟩,⟨⟨(R u68 Z173 68),Z3683,(R (R Z7722 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u68 Z1004 68),(R Z4746 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1765,Z5414,Z1765,Z1765⟩,⟨Z2700,(R (R Z6898 u47 47) u111 111),Z2700,Z2700⟩⟩,⟨⟨(R u68 Z366 68),Z3876,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1151,(R Z4872 u78 78),Z1151,Z1151⟩,⟨(R u110 Z1961 110),(R (R Z5621 u32 32) u96 96),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u117 Z2835 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4204 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1305,(R Z5019 u106 106),Z1305,Z1305⟩,⟨(R u121 Z2123 121),Z5745,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3073 u64 64),(R (R Z7264 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,(R (R Z7511 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u1 Z819 1),Z4534,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1521 u32 32),Z5257,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2560,(R (R Z6776 u47 47) u111 111),Z2560,Z2560⟩⟩,⟨⟨Z237,Z3721,(R (R Z7766 u47 47) u111 111),Z237⟩,⟨(R u117 Z1059 117),(R Z4782 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1816,Z5530,Z1816,Z1816⟩,⟨(R u53 Z2724 53),Z6934,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3976 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1176,(R Z4902 u78 78),Z1176,Z1176⟩,⟨Z2010,(R (R Z5644 u32 32) u96 96),Z2010,Z2010⟩,⟨Z2895,(R (R Z7104 u47 47) u111 111),Z2895,Z2895⟩⟩,⟨⟨(R u109 Z641 109),(R Z4274 u106 106),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1338,Z5052,Z1338,Z1338⟩,⟨(R Z2212 u47 47),(R Z5781 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7306 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3568,Z7586,(R u68 (R u65 Z65 65) 68)⟩,⟨Z903,Z4598,Z903,Z903⟩,⟨(R (R Z1574 u27 27) u32 32),Z5308,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2613,Z6808,Z2613,Z2613⟩⟩,⟨⟨Z281,Z3784,Z7803,Z281⟩,⟨Z1098,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1098,Z1098⟩,⟨(R u68 Z1854 68),Z5584,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4043 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1215,(R (R Z4966 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2042,(R Z5665 u106 106),Z2042,Z2042⟩,⟨(R u57 Z2928 57),(R (R Z7142 u47 47) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4395,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R (R Z5117 u32 32) u96 96) u106 106),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2246,Z5816,Z2246,Z2246⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7391 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3611,(R (R Z7657 u47 47) u111 111),(R u4 Z156 4)⟩,⟨(R u91 Z958 91),Z4707,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1698 65),(R (R Z5351 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,(R (R Z6847 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z330,Z3835,(R (R Z7832 u64 64) u128 128),Z330⟩,⟨Z1120,(R Z4852 u78 78),Z1120,Z1120⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5603 u32 32) u96 96),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2788 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u91 Z538 91),Z4107,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4995,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2068,Z5706,Z2068,Z2068⟩,⟨(R u57 Z2956 57),(R (R Z7187 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z732,(R (R (R Z4432 u32 32) u96 96) u106 106),Z732,Z732⟩,⟨Z1449,Z5163,Z1449,Z1449⟩,⟨Z2275,Z5871,Z2275,Z2275⟩,⟨Z3375,Z7434,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3458,(R (R Z7478 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z780,(R (R Z4468 u32 32) u96 96),Z780,Z780⟩,⟨(R Z1499 u125 125),(R (R (R Z5237 u32 32) u96 96) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u110 (R (R Z2400 u78 78) u106 106) 110),Z6746,(R u110 (R (R Z2400 u78 78) u106 106) 110),(R u110 (R (R Z2400 u78 78) u106 106) 110)⟩⟩,⟨⟨(R u1 Z186 1),Z3691,Z7733,(R u1 Z186 1)⟩,⟨(R u68 Z1012 68),(R Z4750 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1787,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1787,Z1787⟩,⟨Z2705,Z6904,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z373 68),Z3880,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1158,(R Z4883 u78 78),Z1158,Z1158⟩,⟨(R u110 Z1970 110),(R (R Z5632 u32 32) u96 96),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u117 Z2845 117),Z7073,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4226,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1316,Z5026,Z1316,Z1316⟩,⟨Z2138,Z5751,Z2138,Z2138⟩,⟨Z3092,(R (R Z7277 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3530,(R (R Z7530 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z4556 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1544,Z5266,Z1544,Z1544⟩,⟨(R Z2585 u49 49),Z6782,(R Z2585 u49 49),(R Z2585 u49 49)⟩⟩,⟨⟨Z250,Z3756,(R (R Z7775 u64 64) u128 128),Z250⟩,⟨(R u117 Z1067 117),(R Z4790 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1825 4),(R Z5547 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1180,(R (R Z4924 u32 32) u96 96),Z1180,Z1180⟩,⟨(R Z2024 u111 111),(R (R Z5648 u32 32) u96 96),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2904,Z7109,Z2904,Z2904⟩⟩,⟨⟨Z653,Z4306,Z653,Z653⟩,⟨(R u91 Z1369 91),Z5056,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2217,(R Z5785 u106 106),Z2217,Z2217⟩,⟨(R u110 Z3203 110),Z7334,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3583,(R (R Z7609 u47 47) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z913,Z4650,Z913,Z913⟩,⟨Z1593,Z5336,Z1593,Z1593⟩,⟨(R Z2637 u49 49),Z6821,(R Z2637 u49 49),(R Z2637 u49 49)⟩⟩,⟨⟨Z304,Z3801,(R (R Z7809 u47 47) u111 111),Z304⟩,⟨Z1103,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1103,Z1103⟩,⟨(R u68 Z1862 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2760 53),Z7003,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z500,Z4059,Z500,Z500⟩,⟨(R Z1229 u96 96),(R (R Z4980 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2047,(R Z5671 u106 106),Z2047,Z2047⟩,⟨(R u121 Z2944 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z707,Z4416,Z707,Z707⟩,⟨(R Z1418 u27 27),(R (R Z5122 u32 32) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2252,Z5853,Z2252,Z2252⟩,⟨Z3331,Z7402,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3641,(R (R Z7672 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u4 Z973 4),Z4720,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1712,(R Z5363 u106 106),Z1712,Z1712⟩,⟨Z2678,(R (R Z6855 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z335 4),Z3854,(R (R (R (R Z7841 u47 47) u64 64) u111 111) u128 128),(R u4 Z335 4)⟩,⟨Z1125,(R Z4856 u78 78),Z1125,Z1125⟩,⟨Z1924,(R (R Z5607 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2807 53),(R (R Z7050 u47 47) u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4120,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5000,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2076,(R Z5713 u106 106),Z2076,Z2076⟩,⟨(R u121 Z2977 121),(R (R Z7199 u47 47) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z737,(R (R Z4441 u32 32) u96 96),Z737,Z737⟩,⟨(R Z1469 u61 61),Z5186,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2287,Z6717,Z2287,Z2287⟩,⟨Z3384,Z7444,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3469,(R (R (R (R Z7487 u47 47) u64 64) u111 111) u128 128),(R u1 Z18 1)⟩,⟨Z793,Z4492,Z793,Z793⟩,⟨Z1507,(R (R Z5242 u32 32) u96 96),Z1507,Z1507⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6763 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3708,(R (R Z7745 u47 47) u111 111),(R u65 Z208 65)⟩,⟨Z1023,(R Z4756 u78 78),Z1023,Z1023⟩,⟨Z1799,(R (R Z5516 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2710,(R (R Z6914 u47 47) u111 111),Z2710,Z2710⟩⟩,⟨⟨Z384,Z3884,Z384,Z384⟩,⟨Z1164,(R Z4893 u78 78),Z1164,Z1164⟩,⟨(R Z1998 u47 47),(R (R Z5636 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2857,(R (R Z7079 u47 47) u111 111),Z2857,Z2857⟩⟩,⟨⟨Z599,Z4240,Z599,Z599⟩,⟨Z1327,Z5043,Z1327,Z1327⟩,⟨(R Z2159 u46 46),(R Z5770 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3099 u123 123) u128 128),(R (R (R (R Z7291 u47 47) u64 64) u111 111) u128 128),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3542,(R (R Z7554 u47 47) u111 111),Z35⟩,⟨Z871,(R Z4576 u106 106),Z871,Z871⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5274 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2602,Z6787,Z2602,Z2602⟩⟩,⟨⟨Z258,Z3761,(R (R Z7790 u64 64) u128 128),Z258⟩,⟨Z1079,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1079,Z1079⟩,⟨(R u4 Z1833 4),Z5556,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z444,(R Z4002 u78 78),Z444,Z444⟩,⟨Z1189,Z4938,Z1189,Z1189⟩,⟨(R Z2028 u111 111),(R (R Z5652 u32 32) u96 96),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2909 u128 128),(R (R Z7127 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z658,(R (R Z4371 u32 32) u96 96),Z658,Z658⟩,⟨(R u91 Z1375 91),(R (R Z5075 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2236 u111 111) u123 123),Z5805,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7359 u47 47) u111 111),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3589,(R (R Z7624 u47 47) u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨Z924,Z4667,Z924,Z924⟩,⟨(R u91 Z1597 91),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2649,(R (R Z6828 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z316,Z3823,(R (R (R (R Z7816 u47 47) u64 64) u111 111) u128 128),Z316⟩,⟨Z1110,(R Z4840 u78 78),Z1110,Z1110⟩,⟨(R u53 Z1874 53),(R (R Z5594 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2780 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4071 u32 32) u96 96),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1233 u96 96),(R (R Z4985 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2058,Z5694,Z2058,Z2058⟩,⟨(R u57 Z2948 57),(R (R Z7162 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z713,(R (R Z4424 u32 32) u96 96),Z713,Z713⟩,⟨(R u91 Z1423 91),(R (R Z5126 u32 32) u96 96),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2259,Z5860,Z2259,Z2259⟩,⟨Z3351,(R (R Z7420 u47 47) u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3671,(R (R (R (R Z7686 u47 47) u64 64) u111 111) u128 128),(R u68 Z165 68)⟩,⟨(R u4 Z982 4),(R Z4735 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1735,(R Z5381 u106 106),Z1735,Z1735⟩,⟨Z2683,(R (R Z6871 u47 47) u111 111),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z345 4),Z3861,(R (R (R (R Z7852 u47 47) u64 64) u111 111) u128 128),(R u4 Z345 4)⟩,⟨Z1129,(R (R Z4861 u78 78) u106 106),Z1129,Z1129⟩,⟨Z1947,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1947,Z1947⟩,⟨(R u53 Z2817 53),Z7056,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4142,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1280 121),Z5006,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2080,Z5720,Z2080,Z2080⟩,⟨(R u57 Z3000 57),(R (R Z7226 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z745,(R (R Z4446 u32 32) u96 96),Z745,Z745⟩,⟨(R Z1473 u61 61),(R (R Z5195 u32 32) u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2292 u106 106),(R (R Z6730 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3412,(R (R Z7450 u47 47) u111 111),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3475,Z7502,(R u65 Z23 65)⟩,⟨(R (R Z808 u78 78) u96 96),Z4510,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1517,(R (R Z5246 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u110 Z2493 110),Z6768,(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨(R u65 Z218 65),Z3715,(R (R Z7756 u47 47) u111 111),(R u65 Z218 65)⟩,⟨(R u53 Z1043 53),(R Z4767 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1808,(R (R Z5520 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2716,Z6926,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3922 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1169,(R Z4898 u78 78),Z1169,Z1169⟩,⟨(R Z2003 u47 47),(R (R Z5640 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2881 u64 64),Z7086,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z624 u45 45),(R (R Z4262 u32 32) u96 96),(R Z624 u45 45),(R Z624 u45 45)⟩,⟨Z1332,Z5047,Z1332,Z1332⟩,⟨Z2189,(R Z5776 u106 106),Z2189,Z2189⟩,⟨(R (R Z3103 u123 123) u128 128),Z7298,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3550,Z7567,(R u4 (R u1 Z39 1) 4)⟩,⟨Z895,(R Z4583 u106 106),Z895,Z895⟩,⟨Z1567,Z5294,Z1567,Z1567⟩,⟨(R Z2608 u113 113),Z6795,(R Z2608 u113 113),(R Z2608 u113 113)⟩⟩,⟨⟨(R Z276 u78 78),Z3776,Z7797,(R Z276 u78 78)⟩,⟨Z1088,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1088,Z1088⟩,⟨(R u4 Z1838 4),Z5575,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z6968 u47 47) u111 111),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨Z462,(R Z4022 u78 78),Z462,Z462⟩,⟨(R Z1208 u32 32),Z4943,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2033,Z5660,Z2033,Z2033⟩,⟨(R u57 Z2917 57),Z7132,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z666,(R Z4382 u106 106),Z666,Z666⟩,⟨(R u91 Z1384 91),Z5109,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2241 u111 111) u123 123),Z5811,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7380 u47 47) u111 111),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3595,(R (R Z7642 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u91 Z948 91),Z4674,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u1 Z1663 1),(R (R Z5347 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2663 u113 113) u123 123),Z6840,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩⟩,⟨⟨Z323,Z3829,(R (R Z7822 u64 64) u128 128),Z323⟩,⟨Z1116,(R Z4846 u78 78),Z1116,Z1116⟩,⟨(R u117 Z1903 117),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z526,(R Z4084 u106 106),Z526,Z526⟩,⟨(R u57 Z1245 57),(R (R Z4989 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2062,Z5700,Z2062,Z2062⟩,⟨(R u57 Z2952 57),(R (R Z7172 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z722,(R (R Z4428 u32 32) u96 96),Z722,Z722⟩,⟨Z1435,Z5146,Z1435,Z1435⟩,⟨Z2267,Z5865,Z2267,Z2267⟩,⟨Z3357,Z7427,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3677,(R (R Z7702 u47 47) u111 111),(R u68 Z169 68)⟩,⟨(R u4 Z989 4),(R (R Z4741 u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1761,Z5407,Z1761,Z1761⟩,⟨Z2694,(R (R Z6881 u47 47) u111 111),Z2694,Z2694⟩⟩,⟨⟨(R u4 Z352 4),Z3868,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1135,(R (R Z4867 u78 78) u106 106),Z1135,Z1135⟩,⟨Z1951,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1951,Z1951⟩,⟨(R u53 Z2821 53),Z7060,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4182,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1296,Z5010,Z1296,Z1296⟩,⟨(R u57 Z2086 57),Z5738,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3011 57),(R (R Z7254 u47 47) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4458 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1479,(R Z5225 u106 106),Z1479,Z1479⟩,⟨(R u110 (R u109 Z2328 109) 110),Z6735,(R u110 (R u109 Z2328 109) 110),(R u110 (R u109 Z2328 109) 110)⟩,⟨Z3418,(R (R Z7458 u47 47) u111 111),Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37836 ok37836)
