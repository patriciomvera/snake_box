import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s13046 : Store4 := (node (node (node (node (node (lf 155659) (lf 68723570860085) (lf 811091) (lf 138552827412566)) (node (lf 5570207763) (lf 14698537163) (lf 1711436586065756268) (lf 1022413883174158368)) (node (lf 1318945) (lf 991321) (lf 3375445) (lf 5903597691702104670220)) (node (lf 1433647) (lf 909421) (lf 1523770) (lf 1433647))) (node (node (lf 1812045835) (lf 69823216705583) (lf 2007157) (lf 9371927887421373104206)) (node (lf 98966248267922) (lf 122609573945547) (lf 9445881521099734106302) (lf 1022431475628900388)) (node (lf 1026915284316102818) (lf 16913219788) (lf 3490145) (lf 1153040261929697302)) (node (lf 11879702673) (lf 1958059) (lf 138552290541646) (lf 11879702673))) (node (node (lf 1171471) (lf 125358017413317) (lf 8121147495) (lf 1022435872064864268)) (node (lf 5973155865) (lf 14698602707) (lf 3244301) (lf 1022439173552586808)) (node (lf 11879653541) (lf 122610177982670) (lf 3408249) (lf 1153040265822011472)) (node (lf 33538661720085) (lf 16980484325) (lf 119858310889516) (lf 33538661720085))) (node (node (lf 5436088337) (lf 14027399367) (lf 13872496543863466033208) (lf 1130525562193559572)) (node (lf 120409073868947) (lf 122610110881943) (lf 3260709) (lf 1022435875822960708)) (node (lf 12550758539) (lf 1859747) (lf 3473791) (lf 12550758539)) (node (lf 1116994424494424216) (lf 17114718415) (lf 138550545711156) (lf 1116994424494424216)))) (node (node (node (lf 1597587) (lf 12685107381) (lf 2007219) (lf 138553095848026)) (node (lf 12013707411) (lf 8043708269824413548682) (lf 17249050813) (lf 1022431475360464928)) (node (lf 11208532131) (lf 136354006221000) (lf 3408215) (lf 1153011673955860492)) (node (lf 97318524510351) (lf 909411) (lf 1753174) (lf 97318524510351))) (node (node (lf 10403045515) (lf 17047216314) (lf 8389566565) (lf 9298185953719744233562)) (node (lf 10201784466) (lf 8781587041621250719886) (lf 17249067261) (lf 1022420480646676518)) (node (lf 95668787273890) (lf 8523604059) (lf 3457381) (lf 1153040262600785952)) (node (lf 434227) (lf 2056363) (lf 139652339056726) (lf 434227))) (node (node (lf 96216999387275) (lf 963883583378350274) (lf 8523800663) (lf 1022413881966198798)) (node (lf 14563877015) (lf 14698569875) (lf 3244303) (lf 1022431477239513148)) (node (lf 1450153) (lf 6376071201) (lf 3187075) (lf 1450153)) (node (lf 9002839869819446395028) (lf 15906480301) (lf 7896125292435443646508) (lf 9002839869819446395028))) (node (node (lf 11879456911) (lf 1646789) (lf 17249018041) (lf 1022418280549646358)) (node (lf 1269909) (lf 135804653068487) (lf 3309873) (lf 1022435876628267088)) (node (lf 33538393350157) (lf 15369543845) (lf 113261241024556) (lf 33538393350157)) (node (lf 105016045559987) (lf 1941681) (lf 119859250413626) (lf 105016045559987)))) (node (node (node (lf 1253521) (lf 12685058221) (lf 2023603) (lf 139653278580836)) (node (lf 14161207443) (lf 14027432139) (lf 14093884496544902529086) (lf 1022439171941974048)) (node (lf 55528894341157) (lf 136354006106264) (lf 3391835) (lf 1153024868095590412)) (node (lf 8781442908838841073806) (lf 109412288176133264657432618) (lf 2031736) (lf 8781442908838841073806))) (node (node (lf 13624369291) (lf 14161600707) (lf 7852564533) (lf 9372081023002843512934)) (node (lf 2214797335) (lf 14027448525) (lf 3416479) (lf 1022431476434206768)) (node (lf 3288670247) (lf 52232909938767) (lf 3285391) (lf 7969840206738331500580)) (node (lf 12148170899) (lf 7315693645) (lf 139653278580836) (lf 12148170899))) (node (node (lf 1187857) (lf 1646665) (lf 17114800375) (lf 1022407285298987028)) (node (lf 14563942553) (lf 1761367) (lf 3277077) (lf 1130525564877914172)) (node (lf 3959791659) (lf 193520355442720) (lf 3416479) (lf 3959791659)) (node (lf 8120639541) (lf 8523735119) (lf 9298122878036193493036) (lf 8120639541))) (node (node (lf 14026940557) (lf 5302231115) (lf 1024123) (lf 1022420479841370138)) (node (lf 1319061) (lf 9076798002144061571222) (lf 3359035) (lf 140752723771472)) (node (lf 97318390243469) (lf 1892581) (lf 136350985551916) (lf 97318390243469)) (node (lf 105015911211163) (lf 17248690353) (lf 119860458373196) (lf 105015911211163)))) (node (node (node (lf 1646745) (lf 1135011022429913260) (lf 1859795) (lf 9298140910026889052236)) (node (lf 1220629) (lf 8707800064226900869260) (lf 141304358953151) (lf 1022408385884373028)) (node (lf 125905692565667) (lf 9224371956382669815962) (lf 3318163) (lf 1153035863748902932)) (node (lf 1369121227842846736) (lf 1941707) (lf 126457528238156) (lf 1369121227842846736))) (node (node (lf 13758472331) (lf 6778593349) (lf 16980549861) (lf 1022420478901846028)) (node (lf 3825410069) (lf 941365585509941392) (lf 3227913) (lf 1022424879901212728)) (node (lf 11342766245) (lf 140202699612375) (lf 3424627) (lf 1153035866164822072)) (node (lf 33538930286629) (lf 7315497005) (lf 8043591158634331406380) (lf 33538930286629))) (node (node (lf 2214731789) (lf 5436416069) (lf 16577781975) (lf 1022431474555158548)) (node (lf 14698111123) (lf 103367511432038939215151174) (lf 3244315) (lf 1022431477373730878)) (node (lf 12550774955) (lf 843875) (lf 3359103) (lf 12550774955)) (node (lf 101716906541208) (lf 1958095) (lf 102266661453876) (lf 101716906541208))) (node (node (lf 1204243) (lf 13758980291) (lf 2072827) (lf 1022435873004388378)) (node (lf 1220749) (lf 1777753) (lf 3375437) (lf 140751984681048)) (node (lf 8707655931444491223180) (lf 2040037) (lf 139649654702126) (lf 8707655931444491223180)) (node (lf 9224218816401005428890) (lf 958547) (lf 119860592590926) (lf 9224218816401005428890))))) (node (node (node (node (lf 286739) (lf 68723570860077) (lf 111830139851395718072385586) (lf 125358956118106)) (node (lf 1812127763) (lf 13893197963) (lf 14020088513050675347516) (lf 1022418281220735008)) (node (lf 158331889188880) (lf 8120901705) (lf 3424597) (lf 6493893502061884063756)) (node (lf 34637904994343) (lf 893027) (lf 112162668904506) (lf 34637904994343))) (node (node (lf 1812062219) (lf 8523341871) (lf 8389599349) (lf 9371972923417646891086)) (node (lf 1237015) (lf 122609573945543) (lf 9445881521099197104318) (lf 1022435873675477028)) (node (lf 1026919682362613922) (lf 1826911) (lf 3514795) (lf 1153022670414479392)) (node (lf 11879686313) (lf 1859787) (lf 139651802185806) (lf 11879686313))) (node (node (lf 1215997189231337482) (lf 1630279) (lf 8121147479) (lf 1022439170599796748)) (node (lf 10268893333) (lf 14430134467) (lf 3260685) (lf 1130525564609478712)) (node (lf 12416524453) (lf 139652943790294) (lf 3424633) (lf 1153043564356943952)) (node (lf 101716973625493) (lf 15906676941) (lf 125355869110316) (lf 101716973625493))) (node (node (lf 5436219409) (lf 14564270279) (lf 16712130777) (lf 140752723279892)) (node (lf 120409073868939) (lf 119311441649815) (lf 3440941) (lf 1022439174357893188)) (node (lf 1417261) (lf 13134604257418382426180) (lf 3506559) (lf 1417261)) (node (lf 1531963) (lf 17114718383) (lf 139650057355316) (lf 1531963)))) (node (node (node (lf 1597603) (lf 12685107373) (lf 2056439) (lf 139652607492186)) (node (lf 14161191059) (lf 1679437) (lf 9445872513900345131196) (lf 1130517866417356832)) (node (lf 12013838499) (lf 119311374549144) (lf 3424599) (lf 7969786150348663422988)) (node (lf 105015240155279) (lf 909387) (lf 1785946) (lf 105015240155279))) (node (node (lf 11476787339) (lf 17047216302) (lf 1024117) (lf 9371972930014716657754)) (node (lf 14362542231) (lf 8781650092566125297806) (lf 17249067257) (lf 1022424878693253158)) (node (lf 126455112851618) (lf 6376054863) (lf 3506533) (lf 1153043561135718432)) (node (lf 483379) (lf 1663147) (lf 139652607492186) (lf 483379))) (node (node (lf 113811198713999) (lf 1035941177416278210) (lf 1040503) (lf 1022424877082640398)) (node (lf 12416393365) (lf 981902380672499858) (lf 3178773) (lf 1130517868296405052)) (node (lf 1515689) (lf 6376005665) (lf 3219847) (lf 1515689)) (node (lf 9002857884217955877012) (lf 8523735143) (lf 9150503889449974857772) (lf 9002857884217955877012))) (node (node (lf 14026940559) (lf 14564335817) (lf 141303956054201) (lf 1022424877619511318)) (node (lf 12684845197) (lf 135804653068439) (lf 3408183) (lf 1130522267685158992)) (node (lf 33538124849165) (lf 9003074083391570215076) (lf 117659287601196) (lf 33538124849165)) (node (lf 105016045559979) (lf 2105553) (lf 126456320278586) (lf 105016045559979)))) (node (node (node (lf 1384593) (lf 139100905971885) (lf 2056419) (lf 138553901154406)) (node (lf 12013756563) (lf 13758980237) (lf 14093884496544902398014) (lf 1130525562998865952)) (node (lf 10773132750418941878306) (lf 12765696389844703002698) (lf 3440987) (lf 6493974567954688507918)) (node (lf 8781505959783715651726) (lf 1958125) (lf 2064508) (lf 8781505959783715651726))) (node (node (lf 7453250302387237781643) (lf 14161633475) (lf 958517) (lf 124807724097604)) (node (lf 3825410071) (lf 14027448465) (lf 3514795) (lf 140752723509296)) (node (lf 3288670245) (lf 69825364451415) (lf 3482023) (lf 1153024869706203172)) (node (lf 12550824099) (lf 7315693613) (lf 139654889193596) (lf 12550824099))) (node (node (lf 1140973581) (lf 4899528773) (lf 16712130775) (lf 1022418280415428628)) (node (lf 14564139161) (lf 52232775720983) (lf 3293461) (lf 140752723607612)) (node (lf 3959808043) (lf 193520355377184) (lf 3441021) (lf 3959808043)) (node (lf 11511308765289616048152) (lf 8523735087) (lf 9371927868729675431980) (lf 11511308765289616048152))) (node (node (lf 11879587985) (lf 6107537483) (lf 1040507) (lf 1022424877887946778)) (node (lf 12684894349) (lf 9076770979996205891734) (lf 3391803) (lf 140754334384208)) (node (lf 103915728511117) (lf 2040039) (lf 139649520484396) (lf 103915728511117)) (node (lf 9224227824150620029098) (lf 1153052362329948336) (lf 138552156323916) (lf 9224227824150620029098)))) (node (node (node (lf 1646761) (lf 1564735) (lf 1859763) (lf 8043744299713359953998)) (node (lf 1243022086067363858) (lf 1695823) (lf 141304358756543) (lf 1022418281489170468)) (node (lf 125906229436579) (lf 1794253) (lf 3375457) (lf 1153040261795479572)) (node (lf 1369121227708629008) (lf 1941675) (lf 138552156323916) (lf 1369121227708629008))) (node (node (lf 11611021453) (lf 6778626117) (lf 16980549813) (lf 1022424876948422668)) (node (lf 5972893717) (lf 712787) (lf 3260681) (lf 1022431476971077688)) (node (lf 11879653543) (lf 140202699612367) (lf 3506547) (lf 1153040264211398712)) (node (lf 33538930286613) (lf 2072813) (lf 9371756731943835041836) (lf 33538930286613))) (node (node (lf 3288473613) (lf 5973286981) (lf 2039929) (lf 1130517865612050452)) (node (lf 12550627467) (lf 122610110882003) (lf 3211553) (lf 1022439173955239998)) (node (lf 11611234443) (lf 1876195) (lf 3383707) (lf 11611234443)) (node (lf 136351858458792) (lf 1958063) (lf 112162266251316) (lf 136351858458792))) (node (node (lf 1543675923) (lf 14698520779) (lf 2089211) (lf 1130525562596212762)) (node (lf 1548437) (lf 729175) (lf 3457357) (lf 140752723837016)) (node (lf 8707709976289488486540) (lf 2040009) (lf 102266661453876) (lf 8707709976289488486540)) (node (lf 9224227823600260169882) (lf 958515) (lf 138552290541646) (lf 9224227823600260169882))))) (node (node (node (node (lf 1204363) (lf 68723570810925) (lf 2023669) (lf 126458467762266)) (node (lf 10134659219) (lf 14698504387) (lf 1711436586065756220) (lf 1022420480244023328)) (node (lf 10805772432) (lf 136903762043081) (lf 3473749) (lf 6493974566855176880140)) (node (lf 26941189316623) (lf 893003) (lf 1671244) (lf 26941189316623))) (node (node (lf 9597722763) (lf 140200551866543) (lf 991349) (lf 9372081009808703979598)) (node (lf 1252047977019793426) (lf 122609573945487) (lf 9408965512754617893054) (lf 1022439172210409508)) (node (lf 1026919682631049378) (lf 6376087639) (lf 3375461) (lf 1153024869437767712)) (node (lf 11879686289) (lf 1859755) (lf 119861129461846) (lf 11879686289))) (node (node (lf 1216014781417381898) (lf 56630687948871) (lf 991351) (lf 1130525561656688652)) (node (lf 10805780631) (lf 14430134419) (lf 3162383) (lf 140752723574840)) (node (lf 1384613) (lf 139652943790286) (lf 3449251) (lf 1153043564893814872)) (node (lf 9002857885867424759972) (lf 15906676909) (lf 138550008840236) (lf 9002857885867424759972))) (node (node (lf 9731956877) (lf 1646791) (lf 16712114393) (lf 1022405086409916438)) (node (lf 981886983751221386) (lf 122609976631495) (lf 3457327) (lf 140752723673156)) (node (lf 33538393350181) (lf 13134604257418382426148) (lf 1409068) (lf 33538393350181)) (node (lf 34638710399003) (lf 16040714415) (lf 9371927873127721943092) (lf 34638710399003)))) (node (node (node (lf 106663500726410) (lf 139100906021037) (lf 2023651) (lf 136354743648356)) (node (lf 10403111059) (lf 44535388872717) (lf 2089087) (lf 1022435873407041568)) (node (lf 12013854883) (lf 136354006220952) (lf 3490135) (lf 1153018271025725452)) (node (lf 131404458762415) (lf 909355) (lf 1867876) (lf 131404458762415))) (node (node (lf 13624270987) (lf 13356277955) (lf 8389566517) (lf 9372081016405773746266)) (node (lf 14362534034) (lf 1712209) (lf 17249050873) (lf 1022420481317765168)) (node (lf 1384489) (lf 8523604055) (lf 3457383) (lf 7969786163542802956324)) (node (lf 12550840499) (lf 9224444023323630321834) (lf 126459138850916) (lf 12550840499))) (node (node (lf 95667176464522) (lf 1035945575462789314) (lf 7986798679) (lf 1022431474152505358)) (node (lf 14563877013) (lf 5973254165) (lf 3195157) (lf 1022435875286089788)) (node (lf 1400875) (lf 5973352481) (lf 3375485) (lf 1400875)) (node (lf 3825524759) (lf 7449927759) (lf 7896134299634698403884) (lf 3825524759))) (node (node (lf 10805715085) (lf 1712329) (lf 16711884985) (lf 1130517865746268182)) (node (lf 1269901) (lf 9076798002144061571270) (lf 3227961) (lf 1022439175163199568)) (node (lf 90673421238059478307651620) (lf 108203214782563297027211302) (lf 119858310889516) (lf 90673421238059478307651620)) (node (lf 103916399648939) (lf 2105521) (lf 138550948364346) (lf 103916399648939)))) (node (node (node (lf 1646737) (lf 16980091061) (lf 2056403) (lf 139653412798566)) (node (lf 14161240211) (lf 14027432077) (lf 115457101795695841518534718) (lf 140752723378208)) (node (lf 10773348927599102173218) (lf 14967070931) (lf 3473755) (lf 8191075026037589147668)) (node (lf 1450033) (lf 1941731) (lf 2080894) (lf 1450033))) (node (node (lf 1206988890464952330) (lf 8338874188302428700867) (lf 16980582645) (lf 1022405085738827788)) (node (lf 5972893719) (lf 14027432137) (lf 3383707) (lf 140754334122032)) (node (lf 3825541157) (lf 69825364451407) (lf 3359091) (lf 7969840213335401267248)) (node (lf 12550824083) (lf 8389501005) (lf 98967589650476) (lf 12550824083))) (node (node (lf 2214731791) (lf 5436416071) (lf 17114783975) (lf 1022420479438716948)) (node (lf 1270064574753816586) (lf 48934106488855) (lf 3211543) (lf 140754334220348)) (node (lf 11745468587) (lf 1859683) (lf 3473789) (lf 11745468587)) (node (lf 136901614280873) (lf 7449731119) (lf 9298276000423524368428) (lf 136901614280873))) (node (node (lf 14027071633) (lf 6107553867) (lf 1007707) (lf 1022431474957811738)) (node (lf 1319053) (lf 9076798002144061472918) (lf 3440955) (lf 1022439175700070488)) (node (lf 6936768500368374268044) (lf 1892553) (lf 1425454) (lf 6936768500368374268044)) (node (lf 9224227824150620029082) (lf 974965) (lf 139651667968076) (lf 9224227824150620029082)))) (node (node (node (lf 109962438312080) (lf 4228341807) (lf 1728691) (lf 9371909873022863589454)) (node (lf 12147925139) (lf 44535523106831) (lf 140204310257855) (lf 1022420480512458788)) (node (lf 99517413531813) (lf 2072795) (lf 3408225) (lf 1153009475603660822)) (node (lf 11879702701) (lf 1958115) (lf 139651667968076) (lf 11879702701))) (node (node (lf 13758734477) (lf 125907840311491) (lf 16443547829) (lf 1022431474018287628)) (node (lf 3825475609) (lf 745555) (lf 3293449) (lf 1130517868027969592)) (node (lf 12416524455) (lf 140202699579599) (lf 3252619) (lf 1153035866433257532)) (node (lf 31339638464533) (lf 1941709) (lf 102266124582956) (lf 31339638464533))) (node (node (lf 5435957261) (lf 5973352521) (lf 1693419988264583256) (lf 1022435872601735188)) (node (lf 14698111115) (lf 122610110881991) (lf 3244321) (lf 1022425980218163268)) (node (lf 12550791339) (lf 1892579) (lf 3408255) (lf 12550791339)) (node (lf 136351858458776) (lf 17114718439) (lf 119858847760436) (lf 136351858458776))) (node (node (lf 1812111379) (lf 13758980235) (lf 2056411) (lf 140752723329050)) (node (lf 1548429) (lf 8120901719) (lf 3490125) (lf 140752723886174)) (node (lf 8707709974640019669132) (lf 2039977) (lf 1474612) (lf 8707709974640019669132)) (node (lf 1548349) (lf 974931) (lf 139651802185806) (lf 1548349))))) (node (node (node (node (lf 1597579) (lf 103916399665325) (lf 2007267) (lf 136354072559706)) (node (lf 10403094675) (lf 14698504331) (lf 1711436586065690684) (lf 1022424878290599968)) (node (lf 2617548835) (lf 136903762043033) (lf 3490133) (lf 7969732107153134878732)) (node (lf 91277957943850287122169894) (lf 892971) (lf 1687630) (lf 91277957943850287122169894))) (node (node (lf 10403029131) (lf 12819316910) (lf 8121131061) (lf 9371927891819419615318)) (node (lf 118207768879251) (lf 8781650092566125297862) (lf 141304359002361) (lf 140752723410980)) (node (lf 6912598055) (lf 6376087631) (lf 3424613) (lf 1153035864554209312)) (node (lf 797232803100295312) (lf 2056395) (lf 136353804124246) (lf 797232803100295312))) (node (node (lf 9961593105863934074890) (lf 127008023109831) (lf 8523800679) (lf 140752723214348)) (node (lf 12416393367) (lf 14698569923) (lf 3211535) (lf 1022424880169648188)) (node (lf 12416589993) (lf 6376071249) (lf 3506553) (lf 12416589993)) (node (lf 9002857885867424759956) (lf 16980484269) (lf 139649520484396) (lf 9002857885867424759956))) (node (node (lf 10805715087) (lf 14564270277) (lf 17249018073) (lf 1022413882503069718)) (node (lf 1319067) (lf 122609976631447) (lf 3211569) (lf 1022435875957178438)) (node (lf 26941055082509) (lf 107598678076771388835266596) (lf 112161729380396) (lf 26941055082509)) (node (lf 94905178124558541550665770) (lf 1958065) (lf 9371972909123995729972) (lf 94905178124558541550665770)))) (node (node (node (lf 1188989886728962064) (lf 16980091067) (lf 2023635) (lf 138553766936676)) (node (lf 12013723795) (lf 12249124497688531386436) (lf 14093884496544902529118) (lf 1130522264463933472)) (node (lf 1351717) (lf 1117012018962432152) (lf 3359067) (lf 7969840193544191967244)) (node (lf 131403519221903) (lf 811083) (lf 1884262) (lf 131403519221903))) (node (node (lf 11476885643) (lf 14161584323) (lf 958565) (lf 9372081021903331885156)) (node (lf 1677910037) (lf 5436465229) (lf 141304291885304) (lf 1022424879364341808)) (node (lf 2751782949) (lf 8523604047) (lf 3457387) (lf 1153018272636338212)) (node (lf 12148170915) (lf 8389501029) (lf 138553766936676) (lf 12148170915))) (node (node (lf 113259362508938) (lf 1035945575865450695) (lf 974951) (lf 1022405086275698708)) (node (lf 12416458905) (lf 1531287650886631492) (lf 3227925) (lf 1022439173821022268)) (node (lf 3154485291) (lf 193520355442768) (lf 3391869) (lf 3154485291)) (node (lf 11437512784544570687526) (lf 7449927727) (lf 9150512896649229615148) (lf 11437512784544570687526))) (node (node (lf 11879456909) (lf 1777865) (lf 9445854497302812229816) (lf 1130525562327777302)) (node (lf 1548443) (lf 8191327264458147414166) (lf 3309881) (lf 1130525566220091472)) (node (lf 103915728511141) (lf 9076870067985174806694) (lf 126455380754476) (lf 103915728511141)) (node (lf 105015911276715) (lf 1712305) (lf 117661435084876) (lf 105015911276715)))) (node (node (node (lf 1384601) (lf 16980091053) (lf 2056371) (lf 139654889193596)) (node (lf 7748434236364146507923) (lf 15906480269) (lf 141304358953183) (lf 140754333990944)) (node (lf 99517413499043) (lf 14967070875) (lf 3490139) (lf 1153009475469443092)) (node (lf 11215841098488869093392) (lf 2056429) (lf 113263388508236) (lf 11215841098488869093392))) (node (node (lf 1207006482650996746) (lf 1613893) (lf 16712114357) (lf 1022413881831981068)) (node (lf 2214797333) (lf 14027432081) (lf 3211529) (lf 1022420481854636088)) (node (lf 3825606697) (lf 122610245099727) (lf 3391859) (lf 1153024870511509552)) (node (lf 1482805) (lf 8389500973) (lf 7527082324569524437036) (lf 1482805))) (node (node (lf 3288473615) (lf 5973286983) (lf 17114783959) (lf 1022424877485293588)) (node (lf 12550627475) (lf 52232641372183) (lf 3227927) (lf 1022424880303865918)) (node (lf 11611234467) (lf 827491) (lf 3506557) (lf 11611234467)) (node (lf 136901614280857) (lf 2089199) (lf 119858445107246) (lf 136901614280857))) (node (node (lf 14027202705) (lf 13893214411) (lf 1007675) (lf 1130517866014703642)) (node (lf 1548449) (lf 9076798001593970114710) (lf 3473723) (lf 1130525566756962392)) (node (lf 8707709976289488486564) (lf 1892521) (lf 112161863598126) (lf 8707709976289488486564)) (node (lf 9224227824150619963546) (lf 958563) (lf 117661569302606) (lf 9224227824150619963546)))) (node (node (node (lf 1006739467) (lf 8523341883) (lf 9224480056518695862450) (lf 9298140911126400680014)) (node (lf 12147957909) (lf 100949364644900102929465358) (lf 9445881521099734106334) (lf 1022424878559035428)) (node (lf 125906229502117) (lf 2072781) (lf 3473761) (lf 1153035863883120662)) (node (lf 11879702697) (lf 2056431) (lf 126457662455886) (lf 11879702697))) (node (node (lf 918828891648401546) (lf 125357748953282) (lf 8523817079) (lf 1130517865075179532)) (node (lf 5972959257) (lf 6107619411) (lf 3195149) (lf 1022435875017654328)) (node (lf 1384615) (lf 1144036915530088654) (lf 3375481) (lf 1153040264479834172)) (node (lf 64325255864341) (lf 1941677) (lf 112161729380396) (lf 64325255864341))) (node (node (lf 3288604689) (lf 13490512069) (lf 13872496543863466033208) (lf 1022439171136667668)) (node (lf 14698373275) (lf 135804653084887) (lf 3195173) (lf 1022431477776384068)) (node (lf 12550758563) (lf 1859779) (lf 3441023) (lf 12550758563)) (node (lf 136351858360472) (lf 16040911055) (lf 125356405981236) (lf 136351858360472))) (node (node (lf 3422724115) (lf 13893198019) (lf 2056379) (lf 1022407286104293408)) (node (lf 846764701211852940) (lf 8120901719) (lf 3457359) (lf 140754334498910)) (node (lf 8707709976289488437388) (lf 1117019166727536808) (lf 126455917625396) (lf 8707709976289488437388)) (node (lf 33539064504365) (lf 974899) (lf 119861129461846) (lf 33539064504365))))))
set_option maxRecDepth 524288 in
private def p13046 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf7c3ee47f5871e0c4a3f9c3b709011fc622587d68fdf06b40fa47c183a21f023f6c4bd0a991fae00d801706211fa621187aa8fcf0eac0bd406d80da0a623c6c2770681038e07180e103e21e323f2c1ad038d1f0e10587c285b30aec16c47e388561eac3b7853c87cb0f941d647e1835a107a214c3af085212023efc1590e111f5e15e87d68fbb091c15347db886614e23ebc42b096b0e1425a83130aba1f5a3ecc45d0a8214fc28882c906261f5e1c5848e8eeb1dd4241434f869e155a282c3b105f610bc15d823b059e0a3c27d85048fab04fc09447d38a220c4a3e8c42b0f550b6617e82d88f9f08ec3db47cd805201323e5c08501511f2625885408f8f031c05447c581a60c423e1c15903f10d4617d838506a11f0622f85190a251efe10481f88f7b108c18083850a82117a3ddc15d03e51ee600784e90331156e1d8855a8f6f1dfc29e47b58ede120a3d9c3b709050e1628884b107091ec6014804e8f5f114424f47ad859e141c29547ab876a12023d2c3e10ec90d3e184834e8f2309cc189478584ea0c4a3bfc2cf0a06144a3b9c4250e9b0c0422e419b801e13a40cd4747876a1e122adc23b06c515161f0849e8a17142c16c422d845a09322a1c2fd08b914f6139874685eb11c417a443988fe10e21c2c47107090b1e23e82c68a5f11ec297453b866a1d3229ac4750f2114ce06381d88a630f243b9452388f61dfa186c47306190d8e1ab8362897b156c25e44e18a621382261c5310985135e29e84d6899f14f4267450d8a461432283c5230a0d13f629184fc872314cc1c845198a8a150a281c5450a0513a628c84e8880714ec20144bd8a6a100a007c4bd001d12de25b800e83cf11dc0f3448188e21202243c471090d12562398494862711d4189436586ae0d921b3c35706cd1e6e23d879a8a3711ec28d47a385621e923c3c3bd0f4512ce1e484b283bb11fc0ee419382aa064a249c47b09251e0623d87868ecb11ec3c0470988fe1d92250c47b0941127e23d849e894b11ec25241fb88fe07ea18cc47d063108d61af823486df0d741b741f388fe07ca0fac47f03e907de23f81f683f311fc0fc442d88e210b21b5c35b06d5122e23c848a805b05a40b2870880570134015802d07591cfe126835f0462107a39ec41f012e1ea2162c3a502c2057c20f82c3058a0032392c7250e7a0d3439f47a9874a0e8c019877a8f4f00b402747a587b209dc15547a387b20ac41f9478b87b20acc1f9454f8f16153a248c47109211e7621483af090711c4241479b88a2146a3b6c2750e8d121623884848923120c3b6849089ff14cc27f45278666123a271c47702a608740f3416d82da149c2a284e289cb139427b46278c4e003a28dc3d70941143e287855b0a360d3a294c5330a5112e629e84b9001d176629385450aa516f6063801c8aa31e742a8846e8a5b14b428a4551819e1e6a29bc5510a6e100a2a5c54b0b7a08042da454b840608142ec44cd8a961332313c4bf096d188623d86210c3b0c9419383290c39188623e847b0657186c313832b0c41186e196832f0c35152606480a88a73151429c8402898b152426247a1843e17b20d0c1a1003912fe2a584be8f3f01a400e479d81a21e6e039801c834b069400e479980d600720c9c19d07b6064a1c2c74708560e1424041dd841607723cbc1b5036609f23cac47b08aa0f74250477188ee087c186455980e60412297c52f0941142e2a2850a8a5b14cc29644f188ee087c3b844918ab213c4239849107fe079a1a8c51d06a11e4e3aa854c8f230afc19283128f1f11fc245840903e51e363bd83ac8f17154428e436d86b20db23c4c4470796123a25dc4bb001d13b629e84ec89df1464277452f882207ca1c8c52f07211e1e1eb849e8f03115c24f428588fe10740d981b5050a0c62258c4b10a9d14860ae83ac807b0f2401e44b382b2082c01ec03d02f5128e2ad850e89270f5c251430d8896124a184c4b30a410bd61db8781091d0bbe184801906190a0e17a840f05dd09fe141827f00191e1623984810eea1e0e2398447079612423bcc2770ef11e063ba84868eff12a425045178966145a3a9c33504ea0f4423983f507f2123c3a983128a231544288477d850e0a16142800c84fb09f413c800c8ea71d4c288477b86be0d8400644fb8a6613ea3bcc3c90e2d1dde23984908eeb1db42ac436d848a0db23b9c03d02f91dc60d581e6891f11cc24744f98a1e156c27c476f8a1e1db62ad854c89cb14cc27240a1810a028225dc53109751dae116824a8ed304e408481228ecf016408140898116022420f4765835a07ca3b1c411083a0bb216fc2db05be107a3b0c0cb003904ee09d813902ed1c5e23f815907590ba613d83ac85cb0ba4172841e8e2b1c5c24d87148ebf0d7423d8455083d1d760ef81d9086e072a26fc54b09bd1d6609c87588eb7033c0824759821204aa21cc15902fa03b40fc43c188f20f0421c848a8eaf0aec17d82d88eab156c278475389621572163c2c706311d2e1ab843107661d2a3a8c1ad03951d3e17d834e8e9b11cc1e88275091e0ff4189428188fa0b0419b8281063110b621683b7040a120a279c55d0aa213ca3a5c11106cd1d26157834e896b11cc2878511096a12c42a6855d09020e0424741dd82b207da0edc1dd002e076a3a3c475057a0c4a164c55b0ab10b1e16382c90019) (ReplayFast.packedGroup 6 0x204c24044a1847a08d21c3c3bf02f50dd628c87de823b080c250411780ae1902053c3bf06720b041088155033a05ec0bb803b023a045c07680f907c20a041c387a70efa064404b80a70eb20dd400e481b81de0c621f0c2c106720c6219dc33b07c1206622b88228edb0cd43b647f58a7214443fa452187a61dda274c4e90a9913d627a855f10350b0e1ed852085070bc414182c304951b5607b86d4900f037c3f74545867615123fcc2110ff12006158827705311fe60ce815500791eee10881ad02b221c4298811704f9089611287ba84cf0f1c40287f88483099c12047fd864e1db21eec2bd07b90d9e2ec83668ff70e8c20f4387835e0e1a3dfc1ad0f7d141e11d886a86630cc43b64403859e141c20147df884a150a072c42501c9150e221854281cb0d6422087ce8013002407242e9877a0ba23eec0170022069a1dcc3b907211f4e0a381a6840f081c3ef444f8026201a0e7c359089e049c0e74763828e077a119c233059515263b1854905ed1f3e23a82bd0a6d0a1e29382bf06661f4c2ae40c3877e0fca055c2870156030c0e340e384f60ef40714387883a06c43be83188463002c11883868f6f06b43e143c187760f04202848a8f1f0f1c0ac878e8eeb1dd43bb446386f6118a3cbc47f0fb9038e23f80e2858b11fc162411f8422047a1a8c32506a11dae15e87b687bb10bc3e7438787ba0e1a16ac0b910a902d605a82d48a4704bc4254269828a09a2083c12f020d13ae1ca882487870834400404780a6011a0b8c14102e10f061eb852284bf097c3b5438788aa0f0a094c1b1025109f613e879701ae07e21b5c4a90781056e0ce87fa82af1144439411f887a047c298836b02b6055c00681b1013a072a109c2130ff90da61c083871031073e29b84eb039d09a613483688f6301ac15287b08c8306143204031806200bc1d64129835e0032084c109025121ee152806b057121e61ec8277077a0eb2070c0e1001921de1da8273051d21d622b851a90e712ac3c047e188fe1f82438c7c30e2e21be06d80d70ef521b61de82770f4606260c48069005521ae138828e90d30d7c1ae8419081a0bb404ac2610495024e04a809290cf007c029803690cb0a2c42f417f837a074a0bac175073605fa1b4c36906fd218e06981de847f09a411f485990b2026a430c2670615217e010803690bb052c00e485b80ce041242cc4cd10af136c081479b89561e6a000c4bf00011e960a5837e87c30f84252418f867a1e920c4c189031e0eb216ac2d50149215603e81bd0135214604685488c83008c021463d8c7a0d34320402980521dea33cc679069a19d2412c3a510a11aee15e88248d37165410f85808ca71aec1a686be8ca3194434d86b70382194a326c0550c99214e256848a90a305f440b817a909f193c05d868c900b085c1e38407091612b4402484d837602e404d4805878e101c10b848b07da2012425c1c1020d20161ad83c7080e085c1d2841b06ba05ec0bb80f9106605140e3880506fd197605f80b70cb901960328849804a0132423c059108b008401a481786b60d8440b4843819a0c42328c8430caa06e43284843837606f434e48418d920d34366480f83b6203c0ef483f80b2018431e4001899a000237ac1c310551bb6376868d0d220d1c34446ed8dea1ba41a486ec8deb0d341a586f4907b19741a686589077177c11d85da9073095425b41e186b60d740a5837f00320782415c35b06c220aa41bc0b1014920d6206841906ba0d7c17982f10546092a419c35b06c2051409148318d0e0b34346482f854a013a416c35b06be08fa007c185001d1bee37d86f1069a1a52415c14302450376254878081b3037406c800c8fab04fc09541f3899a026a09ec13d0255028606180a0836706cc0af81f287871f541b7436b878608f41b5482980de01dc14c406d80ea01b2142c41d05090b1e1d5815f02c20b1a406c14b019e20321efc27705620f7a413c449057e12d23b7c4810ede1e12412c50f0f091f2624087c908b9208e19c84a4850f031c055428586320a1c1424821848e116417645278892149a40fc2c90f112076254848a90371ddc1c681e68fef0f5c3b245298a5214523e5c4fd0a5513be0a581de878b047c1e2817689d30b243bb446588fe1fda231c37d00390a5e2328463083d0a4e14b82930759134e0d9815f03f1065e27784d2801f003c27481968e8b0d343a2430f802e0c3a127c265049d1ece1cc83ab02ed04e606187ca807f019401f40938126107a094c1390251000604d80010069136604d87b30149011e00f804681ab020c06a80a509ae1362027c02500ca013a40cc77709e713cc0f348178282048a40ac1430241152e039875a8a8f11fc23c81ff8a9617842e281ff0bd900fe012803e8a1b14342a3481387021dda408c6d1068e1b2a407c0cb0395203623481e09017031c0ef48098f921212403c01103bd201600c81de845b097c1164107820e044a0b8c171024120060ac8805100107de0ac81f6900b10240fc47b3899a1352250c42b0f6507d60fa81f708220e84250480387620d9a400c3c7041a122a218c159041607ca1b2c11108620d921ffc3ff09291ffe21584848ffb10ec24547fb82aa05ea3fcc15507590f8e1f1822509490d9e11d83668e13082438447ef84121fba3fbc1ad058a1c2213fc27f07591f7616281f887bf)) (q (ReplayFast.packedGroup 6 0x65409880a90322077c0c180150096019c035824b0d0e1b7c36e80b71071060e06381df0d5604c42478687016e060c25b448f818e04120efc05100be077a054c0a900a2016c02b863b1092192a054c6ab0262031c0548183096e02dc0efc1050d0d060e063825110b902a6063801303be11a43724005818e1aac1ad835d0302060c3578131030a192c0548005009a0054028806700d61a1c36f80b7096e066612e86e108da1e920c1c1830dae0664247849b0dc9123e0a38157101506660c0822a8307031c355821b0332060c357848f04461652247c79b0ec5066635584e70c621abc098848f0dbe018c0cc448f87d61b9216bc1310c621aba169c2d106ba0d7c16982d70dc2123c36e44e589ca1b72324c0c5020905be20d840702de071c40b464781e61b1a320c0f50c7518c61f686e48c2b02dc04d46018a92058c01a45ff8e7e1b722f7c05500be192209fc13f07a5178e206840708de033423145d786ba0d843ea45c78032006c0ef433788d612ba069c0d308d6077a09ec35d06c204f2126c35d06be093419b824a8b83092c36e45519062193a248c3a50836124229fc4690296103420385510a7d1586137855a8abf052c1e9455b82920fd22a4c35b06c2104229fc39d072a11a41f945398c721b1c14686c88a6b18d434081670cfd14a633f868303721a12290c1fb0431144634e86ad02ce18e227bc40d080e0fac23744f386b60d840a081a5024113961ae835f05c60932248c86f03f111964208684887b03d414c44378d4e1acc0b3864688531a9c36281bd0cc505be1ad836102de10460a08120880b1a1c31d867300b202dc2024029811a00a2020c3db00810f4e13683f4853f0d8c232419384d61e62020c3bf033a064c1f98041053d0f3e2088548830f0f3c0c343818406054411083d30701108e40f854c86db11341b6431988fa1fec18c43fb857a1f6a1fac35d06b60dfa1c0c49107020fec27943818eee0fd4248421d87761df20c3c21d0702049c27281868843051409043cd84f20b0a1b6c3cd06d9009e013800c87ff029c2c04363886e10f42108301084610a42a985190a7d047613b811c847308e41b142c783e20b1a1b2c3b107fe0d920adc3bf02b510ee07e829885b3110c16c44238876164a1ffc7cb084509c621485530a06155427d82bd04761f8c43b8347059d079e23983d104e20e4427b856107fe079a17bc44b05ed10de21b85908a0b0c6c1a044f5857a0c9c3b744e380fa02dc42c40ad889602b21f4c3e907590b0e1de82c2887b10f42c6428784ea0a1a26cc2af04e21412258c53d0a520e32247c26304991206136885c850f0f44143447786521f5a22cc1a9086614da218c22b08610f960ae83e4880b189c42342c388fe0b0a174c47d05d10f061948826871b10bc4014383877a2002133c47904cd0d96217855a85770ecc1b2421f89520f020f1c20d0f1d06ae1d88422823f101406e411d85620a9a053c11d05760af405385ff063617bc2128445023e0f143d5411f814e047415d82bd0c020c742ff411d884a047c1808445023a0e0c3e4411f823e0e3408ec301084a11140d584770239047e180821f014e116c25482ef084a11140d584770df2047629b85410a7d03962888534814f06ac072821f08b21094180811f07ae20640f1822707ae206410d811d07ae1594053857c88b3039410f833908ae03742c9421f843e1652211c23b055e21aa1c4c6410a250396072858b0712108a201c3710b1d0e26212844508060e22211c425088a164c25483bb031e1df42c383010afa1f043fe438d86ae0d643a4411f888a0744100880908bd039610f80e50c161094222838d023e100e1c18481078b19042a9411f884a111415e84770356123c180821f0f9e14e42a0855308be1eac3f981d1023d0e3610f838906ae0d6431783710c610e26222842503561f3c1c4411f8c2217d42f1811f0b8d0e060d584e281cb087c305821f088a06ac18f838106e2185407283898a821dca1c0c2bd0602109410f8445035611dc30884030be90d9e03d84d8843f157c3b8821f0652162a123c3290bf1087e18e821f088a157c3bb838108b20e340d58425048e12c4211852104020e242e085d70bba05543fc83bf033a17c40bb83c50f56043c1b386028963091c2af874c848f091c212821f088a0c04258845c848f087c222855f0eee0f442fd87830c26091c27a474d8ee20ca430447498c260dc4307455f888a157c320c5190ee513d622d848d095e13d4300453f888a1172258c5410a7e12c4164864084ff0f6413f45218406108a17bc1ab08ee0ca415e82f689eb0c04212844508b606ac23b82d1065a0aec17785210ee1084e1e382128847111421180ac89e30ca43c8438d83fa1094222821f035613d428c874c86d30cbc3a440ad8356087c1b48483015a0e32274c1550321100e1ab823b08050e361b4877487130af41c440ad8a9a0e343aa84f0811f023c05643898f4e0e0c1c484e9090114862af86f90a71123e1ab87ed085111661118520848f0b0419b824705010ae613682b8823b0544101811d0f26079a1dcc47702a209c41dc42f78ee2157c29c8389091d091e22c82471042214417b47a788e214dc29c855d0aa619021bac3750a25123e23a848f0abe1fd42ae477d88760854245450b8a16157a1d0c3a102f50a7e156829e8c83) (q (ReplayFast.packedGroup 6 0xc32034c20d08fe0f6413b82b10f0e05240d3801500d220a40c387a3055220b443c81ed05c9062e1078320830f09dc4148069045a0aa20c2c7cb0e95012e02d81310c4e012a0c1c71102ce1cca0c0c42f04e105ce23a83fa82e310741e741638762141a057c42b09e900be01780ae82a711fc1f2412f86be0f3208bc3630fc904561b187e082270d8c0e2410786c6072a081c363038d02ae1b180aa81e70f6443640eb865212d2070c28d0119031e2c985810406159205ac595065e161a057c15f01c1029e053859081530d8c0e440a386020bec2d34099865e0c9c2d54043817201640218766812b096403080bd096d023602c885e810b0eac14c40818e6e1c340b5872e80ff054c0c34077835613e43fe406786c61d42028c3bb086a214a026c42b076a1ed429e4047885a17643a5403f81de0a02012c2a300cd00162068419000a0bca011c1490039001613088348007000c00283ef107d0016001806100a20e9420d835b06c2101c0b8804d008e03f435080250d9203b433a81f90046001401f81cb0cb21b640e081e50af5008e0268047004a008c3bd406786ba0d7c04a404d87de000a01fc18b0099008e20c841b0045000e02f80610832106c2f780670d6200943bd8003014603b4011c0f9012d000e333882f0006106c203840d08320c6414a803f100a0c82000c0230001019e02f80590c6d019605e86be808f0184326404582961d82014c39d072a156c1f94027815e0d9a011c35b06be08fa001c08d004d00060008657027219ac000865701d203c433986870162000432b80fb01f21b1c31d80590006211c00bc4bf10ad003e1358842800b02143bd400382c605ac0b4869f0a921aba000c00300021ae404c8137026a1abc0b7869e8007000c33580010d7207340324003800a1b7c00086b90172005c02284d100ce12dc26f800f0d3e06f416a809b0ce601e40018113004e18ec0b58022804f0d841af8026801f001436f8067002e000435c80b90052192c02284d10132106c203800f036e071c04d807d01de19ca007c001013205bc35786b901720d6c1b08769024a1aac0b1800e8053011426880010d7202e4023869f005219cc03e809b036e20ca023c04509a2000435c82d5005219ca022c00500ee001436f801700021ae405c84ba802f094412e825509ca1b82002c0010d7202e404c841b06ba101c022867300fa00140db81c9013605bc26586af098a005c3258759022e1aaa00bc06b00021ae400280990836101c0e4835d0eb21aac0e6866b002e19243434017808a19cc03e80010d7200140db80990836101c0e480b90136133426d816f00fd0016022867300fa000435c80b9008e026c26684db002e1a1c002807f8d5e017c08140178c62005c34f80450ce601f400086b90172011c04d84d109861abc03f863b02ce012a03fc6af002e1a7c022867300fa000435c80b9008e026c26884e100fe0594323407f820e01962eb86aa802f01d41ad83610246005c082404b8042016c01a404780021ae40de88330d3d011602280e70d0d011600086b901720264022805f00b20154357863b0c9605bc07587b100521944371866b05a60d9a022c0010d7202e408180010d7218cc1aa80430d3e20cc0db80010d7202641aa863300861a7c0b786af026e137427684db099a02e404d81d3010201fc2228425097214dc181854108b9010e26e84ed09b6137c26680b9026a06f404d81d30006020403f8445084a12e40898115097a0ecc292823880031b941f58000804703bc363401f82f20862002c3f10dc9000609e86ab00ee00043578131000a1a1c05b80230302061432580650086001409e86ab00021abc09880470c76007c202404380021abc09e86ab00ee04c40028687016e1b7c01181850c9606043e6801500220d3437086e508d60c42011c0470f71001600086af000a01dc25f8641003e2114025401f86b60d840b18167102a1a7a000c00509be04f43558077097e000432580230c76007c0218687006a058c2a480a90d3d010e000864b004618ec00f8005027a1aac03b80470dbe12fc05b86010d3e219c09784b909920abc02240238002192c0a3813d0d5601dc023835b06c205c4037869f025e02d40b980eb034e19cc0c0802301e61a1c05b84b90992010a05ac36106b605c434f8005099a1b1c0e080ed01ea19cc343807d0c2900060028077099a000434f80b50d0e02dc06380250ef601e407e86c70382026a063c13d0d5601dc000869f025e011c05a8687016e12e426e87670c7500060a38005097e0d6c1b0882b024205c40db81630c76000442280af0ce600a433540b5800a137c09e86ab0d3e03d431d80a981ee1b1c0b5852280ef1b7c033c05d00c218ec07a8686808f09440234005827a0012025c0e70ce5001604c86ab000a19ac05782d7009612dc03386df00ba02a431d4067800a19ac03d806709aa09ac13080770dc102a620d835b06c2018c03086af0d0e051c0b880f3019e1d72033c0050cd6135403d840d0836104c1ae840700ce1b8441a873f00ef02d436e404b84a2011c0258067829611b41e9404b84a2103420d841306ba101c3708257106a17fa023c35b06ba066436f4005898e001402586af008e031c2318762808f0d741af801500d201dc037864b0dbe18ec023829b053a1702025c0c70d560e741d2835d06be) (ReplayFast.packedGroup 6 0x2b605684530956146c0208307060a060411340ad815a0c742ca80ad063e0de40a8c2f90b160ca42c283dd0b1902b60208307060a01242ca81fd02a210ac056858082a301040bf837903fa1e842f685c50c1e0c6c0a88357076600fc2f981e70bf505fe18283070b2605fc0c0856504e615d20c0c19f034105fe2f685e908ee111c1b985ea8093068c0d240418092010423d8453025712ac28d815703d20b6c14b404980920c74020804903820c1c22982f907ae0de40bf85f90c060d9409585f082ff129c1eb83bb07e60ab406e83230a1e0af43fe87910256165a024c0490082047619c81568093010418381fd05f20f5c2558157031e0c8c02483f302fe0ab408e404982ae0b741b982db07ae12ac1bc84530a3611ec183839907360ef41df8241043208d41b182df044e06c40d787d5001a118c024819082ff0de41f9817f0c3e18a42318365056e18620bfc5a10b5e118c03b82b70b35058e1da82af03a50106020831d02c505f62cd85a106d2147c27d81ab06f216ba0b1c16303fa0be42c987ff0aae0c240be8585007e0da42c3417d8ffe1534164817d016a1e241b9858e82c701040fe861708560c6c01f85f50bfa0ed415784830aaa13ec0b181b880830104107858b008207640fe820f0c1616cc3ff854d09461ff40c040418b1616540f2830700820eec0bf858680830ca413a87fd0a2a145c0c3821b09fe0f4425683730b02163c11083590aea0f6c020812b0aca0ee42c241e58b1607660fe81d90652161c0be804d809a16120ecc7fd0a2e155c3ff85928303168c1bc817d0b6206042ce41d5850a0a5a0e3c5fb0bf2091c3f84173865e05cc304860508461ffa0b9c76d0a26145c2ab87ff0c2617842258359035205ca095c4ad077604aa0dfc29107e505fe233878b08c505f62338786829318b4317842f029105c60ea801c815f0ebc0574149857a1dfc3fe41478ea612142a684a3059214ea095c3f302530adc231411d869e1ffa023c11d0bca174c023862a823b0af416785010a06128c2a987fd0f3a188a070c2c11035035621d832081a310a441d40cf864e1aea01fc03f064102e605c8170818f09e425040c587b2047205dc3c90f7501fe1d5827c80af159c2bb85990b06166c101807e80a7015c02940b7886a03bc245406f84f61e3202fc4070836106439e405780be015a011c06f004501362c9804d0b1502161cd8084814b0c5c190409581f2060a030c41b08320182046c129020500d6328883a802f005c01a401b80360c3a041c1490f3d01ee1ca83a502f901b61cc87e680130e4c1d04007800e0022030c0970ef5016611f825680ab1ad4359841e80a7015438980530e09015602c80550e05015e02b805b0e0101762668094806f11f423c805d00da018401b834906961bac32d80f901d2098c0668321061618fc33b828b05a20b8c046866d0982020c26b8836806f0184036805d006e0a343778661069a1bdc131846710850186036805d006e0a3423d847900c201ec377834d066e1bda03dc34906961bac131846b0f89018603680610d860d2c35e406180da00dc146806106960d2414d86ea80c301840368037051a1bbc1a686f708ce0bba030c06d016e017416880bb0dde01841a686f705c619bc03d80a50da206ec42c40a580f602dc07e80ef0c8a19ec01080a501aa009c26a81bf097e03843b581c681770b4423e847906920d2c37582e30cda04ac01384d5037612fc36580fd01de18fc33b832100b22192036c037051a1a2c14d817e80bb017401b829b051901761d3839f054e00dc20a840b05da188434986ef069a1bda01bc06d08fa11ec128806d03ca031c062829d0dee0a2c07380f101ea03dc33d86610c8a204403e80bb00ba008401b84c1099e213404d86c3036e033c0a381d8818f11f41d3839708f210f419040c581a22182036c0c70daa11e423d84af051e031420a840b074e0e5c14d82ed06e6118c12f806d053b11f423c8320818f03c406380f5018a156414e40c781ea07f41d483970a9605ec23f8479018d051e0fe84170286051c0838546853b07f41d4839702f6105c0818546853711ec23c8467095d0a3e14780c5882a102c06280d105e10a3e1d3839f10b60aaa0f2c6ef08fa11ec20a840b074e0e7c128828f05e2034442d81e4851f031442d86ef08fa11ec1d3839f03cb0aac04cc1e50132168a146c6f30d2e0d2c37f41b5893612ba0c1c39507460a620bfc693068e1a3a0b8c13502fd02060da8170805b0204016818284ff0c9c17f850f0661053e1db814f08e209d41ea827f072214542aa878507f21fca13fc40107ee1dba03ac0cf00ea1202139c3b70701084e2548212845f0c84165823301f208bc14c412b80f620da086c10d025509c61a6871884c31c8c39d834d0e7106160d5823b0309097621784330bcd095e3a2874284ab059c387425184a216ac19285a884a30cb419485a4847f0d2c1a4874083cf0cbc0f342398c3a0caa0f2c32f048d077e210811283a70d4c2a78486802300440ec41cd83a2111422f41cb857a09cc11d838d0962072c295834709fa0a3a0e5c23b0f5a0e320e4c145029602a20dcc3790c2105d60b281b90b69051e0a3814302e9071e02e885e838b07e4269841b036a09fa0e0c4a7031d066622581870a2e0ca423982bd06260e2c1c7849508b215720c3c3290ac6)))) (q (q (ReplayFast.packedGroup 6 0xfbc01f8395091600141b0835f0046033419080d900b5008e016840707de0014137803f072a122c0ca8001046e0d740248181004612440ff853900ad010e24881fe805b0014233803f002e0e941ca804300960a540bd841b06b60d84203848b0842044c01680e900c900b620d8113072a0e940bd8651005a16d2032c1f900c707fc3694043800a119c021405f80020d6c04c405d8206049401a404786b600d2021c043007e0e54203848b000a11b400083a508360d6c1ca836101d207e407c817b0842044c0ff869d0d5a18e40b38098808700fc002800108360d6c2368103106600d201fc0fb000a119c002805f007e09ac1ce80430f5e03bc07e805d008e0a942824043802e064420d80a900020d6c021831f01a1010e00b800500be00fc0c880fd01de1654239826b000208dc1d1841906aa0174031881b06420e0c09b804280c7011c152831b067d017e00b800508ce018c077805e80c70e741ca816f07e5017e00b800508ce016a02ec40d08260c2c064805e80b7000434a86f10d4e198c33e86c5026a017416a404b800a119c010c39d072a0fca00bc46d000b00140748016800b001427b802080670e941ca8177018214442da4021800a008420d81031066194400b8001046e0e8c1ad8395032500860778017800a13dc0028407081a11bc1f6818b074a012c002806506b60e541b0806308ca00cc0bd819f08420044344868301c21a02008c679002200840b58016806703e4019404b81f600ce0028407081a11bc01983eb00e2016a001c003009501c6203840d000a0fb4237406b8316000c41e8679002201f404d84cd096e04d4329405b800a106c08188330ca2061c031804b907a138c33c4033800a13dc0c88005030e116c000883d0cf2004416686bf05aa065c05c4005800a03a42348005034a03e437a80fb00f60e9420d81f901960e54203848b07de04f400f8033013a07fa019c48100d61ea200fc0010d9a19c405f86390d3a1ab4354825b02ce012a008c6a3069a1a82002c469000a0e5405b835b034a0fbc00280ed074a0e541b080ef02f61084369841b020e0232002c01f00a2007c0d2840d0912052c136820f063a004406e8033056616f4002825104521a6c36d403390d200ca008c01f063e069424483ef04da085407e887b00220694206814b04da104c15985bd00bd004600880bc803f007c07f81a500e211a420d83a503f2069413686d30106033a00fc1a507de11a400f405380061a0402d8634803f0694136814b003e0c6c15b87870b7a00141a08033873a06aa00fc40d080e0694136819102961acc33180fd03120e8c20c83a508360c8418c824d10f60594019805300c204f40d087a90262007c03c84b7036e07ca0d5c7af04721bf2052c0a501da03ca06ac001046e0e8c1ca80d4834b11a437d41a1841214ca0cfc63d0c69018e001868900c61a0200fc3a5072a20ac00f416582ca00020c9c0ed053220ea05fc685017e1b32060c41b020e0e941ca817703fd019606080650d1906461ad836110660844210418b8002096412d86e8831319744274187800208dc2a840d589120352099c41b06b60d84402848903bd030606080bf0d0504c609981310d3106161dd881c817b0e741ca82b907e502ce1ce8395030902c6058868301661992058c0b1017a19a20c2c55f07e5058e0c282ff0b9217440b185cc830b17542e781630b95060e180859082ff0bac173811482fb0f9c1f4417388f60f5c1de81bf075905c60fb849b078505b62be81d10b2105a61ec83ad05420fca0b2c25304b61b9a0a8c34110ea0d12036c38304ee08b402040138b760ca42dc4009900a05641e3800900da0eb2008c0130021053e17e82d90a1a11820a4c427039904de30d8335066617da097c5dd03a2181a095c363010611ba094c3b302221e1c0ca816d057501a61dd8435095a01441b9806881870f6c0ce80c281c304dc0b480e081e7000411b8182811b15942c982050af9001e08b80070119016602c80f281c3018c0cd405980b20382079c0590e51025e26981ef02c2025c0064037852a00dc14940e18e560d1c39340cf8afa164c1008580815b02b439882550e6902b6056870b02d61cb2056c16902ca1c1a04cc5c3047616fa041c1d702e1007615b82b5003901061ec82b100821e1a040c0a70b0101360de81670b6d011e135887a807f011c18e8047007e0e7420c841b08260e5420380fb091203bc07e8081060e114c182815705c20132040c047063e020401f40438d4a190c32f86c100861a42040c59506b60542023c305007e0e8c1838453008e03841708467073a106420d8413072a101c07d80ef01fa01361be873d0106064c1f94047860a00fc41683a3072a0c1c190812901a901060c482a8807f00fc10780ac807f0de417c80ad00820c6c01f804706720dcc191820b08a60b0408a81fd0b2a05f43ff854d05921e242bf856f0b5a167c0c28598808f02b406f82c108fe0752020c0ad08fe114c09580ad03fa011c020832305b6013423f887903da0a5a020c047015a010423f80f30315011e02080ad04120c1418381fd06e605cc0a4820903160de41b980fd01de0c1410581fd068a0be412e8047046e0204125812f013216ac2d985730b46053c2bc4081810207ec04282ad0b56033c2d14173830208aa0a4c173038d011e02381490c49) (ReplayFast.packedGroup 6 0x1c741a6871e803b1c6c0138720802706b41b1801308ae0b14021401387ae1e1c1de83f304da0adc01880130926146c3ca81f50a5e103c127801d0f4a031c017815080270f5c3c383bd07e609b415b8031035a0d8c00980330ebe093c00e80450f4a031c02181f1012d00760d681030226051404f801c80670f5c3c383bd07e609b415b8031081e1e0418a8032806306b41b1847b08a2055c014812b003e0c541a04015835a0d8c1de801508a2055c014806f062a01b200ac1ad044a0ef400a84d30f6e07e43ee805307561d8c1b881130282069c1348828802b00d40d68363077a0f5c23d81f101c6005c13c801508aa1d7c01282ca802b11ec1eb83bd03e2005c13c8031035a089405d87dd0ec6040c0898087028200340d3811b002a0dfa01ac79b0926201c019c3bd08f60d04037803d006a082423d802b02be09941eb80330f0e0ef40388455093a010407681f480e306b41b1847b0e7e0dc4029406d88f611440ab84ab06e60d041bd873f0079006e00d886280d718340e885de80c709c438d40478416011c0ac85310636018c0198119063e019202cc7af00b101962c685930b0e02bc2c540598eca0bbc02c40638416011c25981b302b214c408583d7031a10c2023c20b00fe0564259847f008d018608f818480bf0eec254877c80bb08ac0ee405b842e014202bc4490a4e0ccc15f850a809301242c5405582b2082c3e180ed070d00661df801880a71f7420887630225013e0ad819d07b60efc02784e90ed204ec1b8810c809b03a43df404b8412045a024c58f0092161c2c4836d0a5a0cc2024c58f024e15d2000c00102fd011e000817c808700040b94041800201b201fc00102d100de0008036807b000402040398002054a01ac001058500ce000877880630004018402d80020ba2015c00110f100a60008114804b00040494023800200aa010c0010111007e00082de8033000438b401780020eb2009c08f015500461068170801f022c117400588fe0712001c42f039500061ca84070002000c07d801900060fbc00080f90025000e00080f1001e00040018005072a101c01180fb09160fac376400f800203c4008801307d6003a009c41b080e1064001840d000203a418c80f30641003e00883a5072a000407d817b06c20d6c2108005092203a41ce841b01660fcc089813f001e007a008c0f900030e5420380130002004407b80188023009400080130006103420c841b080e0fbc07980e7002d00060098021002203d41ca840709162014000841b06b60d84210803307d6041c32880f31075004601083a5072a00940bd801308360d6c1b08421020e00441f5880d008600b2012c0f50025008607b80138006004c002856107de1bb200bc3190641004e008800300020e9420d835b072a0d841f58013092200840bd80f30842041c012841b06c20d6c1d2839502f6108408380168043004c001840d08320e9420d835b06c2101c076831900421084402803d06410086009835b0002106c0838021063e009601980348043004c20d8107074a0e540bb8003092200441f5801783fe1a14367834b0d91004e00883eb00060e8c20c881b01a900460108011072a101c002840d08320e9420d855f07a6040c0a281770d4e015436981750d8900460018021000a0e8c20c841b0abe0f4c0e48145103603f41d2839502f20e74206849f0dfa10a421b80128007000c1f78011000601cc08283ed002d00661f6848a8023000c002856107da1bea001c00301f600641ca8407091603c407c8053063e03a4402800500020d6c1b0842107d60094099883b014214a4058802308ca00440cf4025800a032c2774019800603c400180050032008e13788428033000c00c8491074a0e5407c817b01d2001420d835b06c21084011855f027e044c00fc1ff003d008e1ce839507e6000411b8095074a0e5407c817b06c20d6c21080e9000a0e8c257832100be0f8405180ac803303ec001c005000609bc3f583f4800700041d2841b06b60e541b08003004a124401480f502f6006418f803300b900661d2839502f600641b083a5072a05ec1ad841b020604941f580228053000c000841b06b60d840148805063e017400180290067201400c402983120094001841b07d60294014810310661944035818680530d6c002835d0b8e1e92012c003092200141ad80b3073a0e541f983d3028a194420d8103080e122c0008033052a20ea001c02509120e9420d839507d6035418b80fd01ee06440bc8003015200141d2841b036a1482001c191000a0fac000823707460e5421d81fd064610341ce81e1036a12bc0db88190676000c1d2839502f20014346853502c500961ce839507e6009407e80f700a600140c4839d072a0fcc1e98145025a059435984370335008e0ff802c8033001420d835b06c2108408381e0802f001400c8028800b008c2338039000a03c400b841b020603d42758491072a101c2458062804700e427b80228073001403a8023802e106c011800501e2040c07a80f3000220cc023402d8836040c27580f3000208dc35686550d3a18e429c804d0d6d008e002853f002a1d6a00bc0f7000b0014233802d002e0014137803f0046106c0818113019a13ca011c02d002e0fbc1ca8005000208dc1d1802310520a642f18463019200e40768060804700b440b8407002e)) (q (ReplayFast.packedGroup 5 0x261de847f04ee00241ec802b003201a40a685650b2610ac1e08595000212ac1bc857d011a04a42c6400b8b16162419280150b22109400b858704ee0f6400c8565001e00042be800b0952164c00887f28017000413b83bd08fe00f4121816d0015005e2c4858b06ea1ff200ac581002a005c25580a6802f0c6c00a8017063e164c215858907ae11ec1de858b064a0d441c281010a1214742a0874f055a01640378341007a150c12185910eae0dcc226858e802f0c7c18d80150b02029c0ab8379067a019200ac5810b2a0c7c2c9842b0029003e2c485950b160d0c0078287048603142c3401586360bdc2c54013863e164a008c5530a320bfc0a4400f85f61124194875700ae14241c580e4801b0f4412280568017110c00540038762000a005c425029d001e34d820b041211fc00581fd0b1616542c985650afa0ca4111844b028e15d417a858702ba0f2c015858f000e0dcc2c8400b841e1a6a004c27700710016005848d042e0f1c004815502b60044006800f01da0012007c217033a0f6c13387b302aa013c02a4009801e002c246821708f2004402e80ed07da0022008c05b0101003e005848d0456016c0f180808017016c10b83c708f21654254821f07ae084c18e818506d6018418f84090646076c00782270022006421c805501b6039c074810f0346048c0058289031e0a84177803104c21c9403581bb025e12c42ed400f82aa06740ad80c3007e00ec15c400d82b21c240d6822b033a0152003c58508b61fa42a9851903060522000c001001a126c24b8029062a003c38483410562001a007c209053d003600084ab077a0f5c23d800d07c6004c00a844f0b8e008c3d1800f0036005c141401b8fd6034a00bc00109560054006847b07c60dc41eb83bd094a005c22780230f4612a4032400f87ae00342528017077a0f8c23d80010956005422780230f46171c01484a9035a0d8c007823104920dbc1bb81090412203a00bc2c70059003e1de8029089e1d6c00e801b00461e8c00b815903e207ac3e980a301fe070c00780ad055a15ac2b4857104fe15b200bc02906c6005c01287be803b0ef422780230f4600dc1638048802b00341eb84a5000212a423d801500520d8c1de804b0042005c16383eb001d005e1de802d0466005a00ac00d035a0d8c162804d0095004e0068029027202443e3804a801b000424c87090002004c24c800782be058410388070fde082407480d7000e03b4033800d010a050c11e812080270fac000c209035a0d8c0db83d708f60894009801505a21fdc43a845700021e5c191801f01761f742ac83ef01d200c400e8027005d00c60318714805f) (q (ReplayFast.packedGroup 4 0x140008585064a0f741bc858c80170024003858f000a000c2c9842b0016162c15e800d001e1652006c44701d5002e00480070b1e001400085850006164c2158281023a165406f869b0e8d002600280010b0a161c00483790b1a01dc26c858b023a1622004c0070b1e000c2c980010b0a165405a84230fa1001e1b9800580021614002823b0b1a164400384410805001e2c88003000216142c983c50fd1001600085850006164c2c887e90aa61464281818308560b3c1fe87728007001c2c880050b2a000c1b5820f07fd001e1bc8002800b123400284ad00a2087418e857d0b16001c0cc4005800216142c88009087e0af41c484f0800700042c2858d000615f410a831d0b1600142ca832907ba01440c140058006017c2be40038b1a00142b280010b0a04440018009863a162a000c31b0012002c00680010b0e003e19e815680030054006858b0ffa145c2ab831f0b2600042be842d008e1592006c58b0b2a0c7c2c9844b08ed002e004858b057a00542c88183084a002c2ca8329087e1f62005c0010afa002c19e85870ffa011c28b85650aae10b4009400b8b2200042be83d708ae109415e847507c6129406e816d0aea086c2c984450352073c3de858f064e0f7c2c340098b120bec2c58015001600242c3834102ae0dcc2ca800d0b1d) (ReplayFast.packedGroup 1 0x216140018593000a001c2c7800900161624006858b001e16543e8832d0845003e22884ab0a890036005858905f6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13046 : (runProg 6 (evenMask 217) (s13046,get4 s13046 0) p13046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h79 h91 h96 h106 h110 h112 h116 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4069 u15 15) u32 32) u79 79) u96 96)
  have u66 := (R (R (R (R Z4070 u15 15) u32 32) u79 79) u96 96)
  have u3 := (R (R (R (R Z4071 u15 15) u32 32) u79 79) u96 96)
  have u67 := (R (R (R (R Z4072 u15 15) u32 32) u79 79) u96 96)
  have u27 := (R (R (R (R (R Z4953 u15 15) u32 32) u79 79) u91 91) u96 96)
  have u42 := (R (R (R (R (R Z4981 u15 15) u32 32) u79 79) u96 96) u106 106)
  have u48 := (R (R (R (R (R Z4984 u15 15) u32 32) u79 79) u96 96) u112 112)
  have good : Claims4 f s13046 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1507,(R u57 Z2926 57),(R (R Z5623 u32 32) u96 96)⟩,⟨(R u1 Z396 1),(R u117 Z1911 117),(R (R Z3179 u46 46) u64 64),Z6302⟩,⟨Z758,(R u48 (R u42 Z2254 42) 48),Z3707,Z6716⟩,⟨Z1129,(R u53 Z2721 53),(R (R (R (R Z4966 u15 15) u32 32) u79 79) u96 96),Z1129⟩⟩,⟨⟨(R u1 Z180 1),Z1568,Z2946,Z5731⟩,⟨(R (R Z490 u66 66) u106 106),Z2005,Z3259,Z6378⟩,⟨(R Z913 u66 66),(R (R u110 (R Z2395 u106 106) 110) u112 112),Z3762,(R Z7286 u64 64)⟩,⟨(R u120 Z1218 120),(R u117 Z2745 117),(R (R Z5010 u15 15) u79 79),(R u120 Z1218 120)⟩⟩,⟨⟨Z281,(R (R Z1764 u66 66) u106 106),(R u57 Z3001 57),Z6010⟩,⟨(R u4 Z566 4),(R u121 Z2121 121),Z3375,Z6522⟩,⟨(R u68 Z1008 68),(R (R Z2449 u79 79) u112 112),Z3859,(R Z7836 u64 64)⟩,⟨Z1305,(R u117 Z2784 117),(R (R Z5119 u32 32) u96 96),Z1305⟩⟩,⟨⟨(R u4 Z352 4),(R u68 Z1851 68),(R Z3076 u52 52),Z6160⟩,⟨Z644,Z2222,Z3493,Z6610⟩,⟨(R u117 Z1069 117),(R u121 (R u117 Z2551 117) 121),Z3884,(R u117 Z1069 117)⟩,⟨(R Z1446 u96 96),(R u117 Z2846 117),(R (R Z5350 u32 32) u96 96),(R Z1446 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u78 Z1532 78),(R u121 Z2934 121),(R (R Z5630 u32 32) u96 96)⟩,⟨(R u65 Z421 65),Z1919,(R u110 Z3200 110),Z6326⟩,⟨(R u65 Z840 65),(R (R Z2289 u106 106) u112 112),Z3718,(R Z6805 u64 64)⟩,⟨Z1158,(R u53 Z2726 53),(R (R (R (R Z4982 u15 15) u32 32) u79 79) u96 96),Z1158⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z1602 u79 79) u91 91) u96 96),(R u57 Z2951 57),Z5826⟩,⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z2026,(R u120 Z3292 120),Z6410⟩,⟨(R (R Z964 u67 67) u91 91),(R u48 Z2404 48),Z3780,(R Z7482 u64 64)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u117 Z2750 117),(R (R Z5028 u15 15) u79 79),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z310,(R Z1813 u67 67),(R u57 Z3011 57),Z6054⟩,⟨(R u68 Z581 68),(R u121 Z2128 121),Z3385,Z6546⟩,⟨(R u116 (R u68 Z1015 68) 116),(R u48 Z2461 48),Z3866,(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1338,(R u117 Z2789 117),Z5129,Z1338⟩⟩,⟨⟨(R u68 Z366 68),(R u116 (R u68 Z1860 68) 116),(R u116 Z3096 116),Z6190⟩,⟨(R u110 (R u78 Z685 78) 110),Z2232,Z3550,Z6654⟩,⟨Z1090,(R u116 Z2602 116),(R (R Z4910 u15 15) u79 79),Z1090⟩,⟨Z1474,(R u120 (R u116 Z2898 116) 120),(R (R Z5513 u32 32) u96 96),Z1474⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R u78 Z1543 78),(R u121 Z2938 121),(R (R Z5642 u32 32) u96 96)⟩,⟨(R u65 Z428 65),(R u110 Z1952 110),(R Z3233 u64 64),Z6338⟩,⟨Z882,(R (R Z2294 u106 106) u112 112),Z3735,(R Z6847 u64 64)⟩,⟨Z1178,(R u53 Z2736 53),(R (R (R (R Z4988 u15 15) u32 32) u79 79) u96 96),Z1178⟩⟩,⟨⟨(R u65 Z219 65),(R u65 Z1700 65),(R u57 Z2955 57),Z5868⟩,⟨(R u4 Z551 4),(R u120 Z2059 120),Z3331,Z6470⟩,⟨(R u4 Z976 4),Z2412,Z3823,Z7526⟩,⟨(R u121 Z1271 121),(R u53 Z2759 53),(R (R Z5046 u15 15) u79 79),(R u121 Z1271 121)⟩⟩,⟨⟨Z334,Z1818,(R u121 Z3026 121),Z6114⟩,⟨(R u68 Z590 68),Z2189,Z3417,Z6560⟩,⟨(R u53 Z1032 53),(R (R u48 (R Z2477 u46 46) 48) u64 64),Z3875,(R u53 Z1032 53)⟩,⟨(R u27 Z1398 27),(R u53 Z2820 53),Z5163,(R u27 Z1398 27)⟩⟩,⟨⟨(R u68 Z373 68),(R u53 Z1874 53),(R u57 (R u53 Z3110 53) 57),Z6254⟩,⟨(R u110 (R u78 Z691 78) 110),Z2238,Z3589,(R Z6670 u64 64)⟩,⟨Z1114,(R u120 (R u116 Z2693 116) 120),(R (R Z4918 u15 15) u79 79),Z1114⟩,⟨Z1487,(R u120 Z2905 120),(R (R Z5590 u32 32) u96 96),Z1487⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z1548 u96 96),(R u121 Z2942 121),Z5685⟩,⟨Z440,Z1973,Z3244,Z6350⟩,⟨Z897,Z2347,Z3756,(R Z7162 u64 64)⟩,⟨(R (R Z1207 u32 32) u56 56),(R u117 Z2740 117),(R (R Z4997 u15 15) u79 79),(R (R Z1207 u32 32) u56 56)⟩⟩,⟨⟨(R u78 Z263 78),(R u42 Z1726 42),(R u121 Z2977 121),Z5990⟩,⟨(R u4 Z560 4),(R Z2078 u112 112),Z3353,Z6502⟩,⟨(R u68 Z999 68),Z2439,Z3837,(R Z7722 u64 64)⟩,⟨Z1299,(R u53 Z2763 53),Z5080,Z1299⟩⟩,⟨⟨(R u4 Z345 4),(R u4 Z1831 4),(R u121 Z3039 121),Z6146⟩,⟨(R u78 Z632 78),Z2210,Z3445,Z6578⟩,⟨(R u117 Z1058 117),(R u57 (R u53 Z2518 53) 57),Z3880,(R u117 Z1058 117)⟩,⟨(R (R Z1441 u91 91) u96 96),(R u120 (R u117 Z2835 117) 120),(R (R Z5327 u32 32) u96 96),(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨Z387,(R u117 Z1903 117),(R u121 (R u117 Z3136 117) 121),Z6274⟩,⟨(R u110 (R u78 Z696 78) 110),Z2242,Z3671,(R Z6685 u64 64)⟩,⟨Z1125,(R u120 (R u116 Z2703 116) 120),(R (R Z4936 u15 15) u79 79),Z1125⟩,⟨Z1498,(R u57 Z2917 57),(R (R Z5600 u32 32) u96 96),Z1498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1509,(R u57 Z2929 57),(R (R Z5626 u32 32) u96 96)⟩,⟨(R u1 Z398 1),(R u117 Z1913 117),(R Z3180 u64 64),Z6306⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R u42 Z2256 42),Z3710,Z6719⟩,⟨Z1134,(R u53 Z2722 53),(R (R Z4967 u15 15) u79 79),Z1134⟩⟩,⟨⟨(R u1 Z186 1),(R u27 Z1571 27),(R u57 Z2947 57),Z5742⟩,⟨Z493,Z2008,Z3261,Z6382⟩,⟨(R Z914 u66 66),Z2401,Z3763,(R Z7443 u64 64)⟩,⟨(R u120 Z1221 120),(R u117 Z2747 117),(R (R Z5011 u15 15) u79 79),(R u120 Z1221 120)⟩⟩,⟨⟨(R (R Z302 u3 3) u15 15),Z1765,(R u57 Z3002 57),Z6018⟩,⟨(R u68 Z574 68),(R u121 Z2123 121),Z3376,Z6524⟩,⟨(R u68 Z1010 68),(R (R Z2450 u79 79) u112 112),Z3860,(R Z7841 u64 64)⟩,⟨Z1328,(R u117 Z2785 117),(R (R Z5121 u32 32) u96 96),Z1328⟩⟩,⟨⟨(R u4 Z353 4),(R u68 Z1853 68),(R u116 Z3086 116),(R Z6166 u64 64)⟩,⟨Z645,Z2224,Z3530,Z6618⟩,⟨Z1076,(R Z2581 u52 52),Z3885,Z1076⟩,⟨Z1447,(R u117 Z2847 117),(R (R Z5351 u32 32) u96 96),Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u78 Z1534 78),(R u121 Z2935 121),(R (R Z5631 u32 32) u96 96)⟩,⟨(R u65 Z422 65),Z1924,Z3206,Z6328⟩,⟨(R u65 Z845 65),(R (R Z2290 u106 106) u112 112),Z3719,Z6824⟩,⟨Z1163,(R u53 Z2728 53),(R (R (R (R Z4983 u15 15) u32 32) u79 79) u96 96),Z1163⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z1604 u79 79) u91 91) u96 96),(R u57 (R u42 Z2952 42) 57),Z5827⟩,⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z2027,(R u120 Z3295 120),Z6418⟩,⟨(R (R Z967 u67 67) u91 91),(R u48 Z2406 48),Z3782,(R Z7487 u64 64)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u117 Z2751 117),(R (R Z5035 u15 15) u79 79),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z317,(R Z1814 u67 67),(R u57 (R u27 Z3012 27) 57),Z6070⟩,⟨(R u68 Z586 68),(R Z2131 u106 106),Z3412,Z6548⟩,⟨(R u116 (R u68 Z1016 68) 116),(R u48 Z2463 48),Z3868,(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1339,(R u53 Z2817 53),Z5135,Z1339⟩⟩,⟨⟨(R u68 Z367 68),(R u68 Z1862 68),Z3097,Z6202⟩,⟨(R u78 Z686 78),Z2234,Z3574,Z6656⟩,⟨Z1093,Z2611,(R (R Z4912 u15 15) u79 79),Z1093⟩,⟨Z1475,(R u120 (R u116 Z2902 116) 120),(R (R Z5516 u32 32) u96 96),Z1475⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z1544,(R u121 Z2939 121),(R (R Z5645 u32 32) u96 96)⟩,⟨(R u65 Z430 65),(R u110 Z1959 110),(R Z3234 u64 64),Z6340⟩,⟨(R Z885 u2 2),(R Z2316 u46 46),Z3737,Z6934⟩,⟨Z1179,(R u117 Z2737 117),(R (R (R (R Z4989 u15 15) u32 32) u79 79) u96 96),Z1179⟩⟩,⟨⟨Z225,(R u65 Z1703 65),(R u57 (R u42 Z2956 42) 57),Z5923⟩,⟨(R u4 Z554 4),(R u120 Z2066 120),Z3337,(R Z6490 u64 64)⟩,⟨(R u4 Z982 4),Z2413,Z3830,(R Z7530 u64 64)⟩,⟨(R u121 Z1279 121),(R u53 Z2760 53),(R (R Z5056 u15 15) u79 79),(R u121 Z1279 121)⟩⟩,⟨⟨(R u4 Z335 4),(R u4 Z1822 4),(R u121 Z3028 121),Z6126⟩,⟨(R u68 Z592 68),Z2196,Z3418,(R Z6566 u64 64)⟩,⟨(R u53 Z1038 53),(R (R u48 (R Z2478 u46 46) 48) u64 64),Z3876,(R u53 Z1038 53)⟩,⟨(R Z1420 u32 32),(R u53 Z2821 53),Z5171,(R Z1420 u32 32)⟩⟩,⟨⟨(R u68 Z377 68),(R u53 Z1879 53),(R u57 (R u53 Z3116 53) 57),Z6262⟩,⟨(R u78 Z692 78),Z2239,Z3591,(R Z6672 u64 64)⟩,⟨Z1116,(R u120 (R u116 Z2697 116) 120),(R (R Z4920 u15 15) u79 79),Z1116⟩,⟨Z1495,(R u120 Z2909 120),(R (R Z5596 u32 32) u96 96),Z1495⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z1553,(R u121 Z2943 121),Z5717⟩,⟨(R (R Z461 u2 2) u14 14),Z1977,Z3247,Z6358⟩,⟨Z899,(R u110 (R u78 Z2383 78) 110),Z3758,(R Z7166 u64 64)⟩,⟨(R (R Z1208 u32 32) u56 56),(R u117 Z2741 117),(R (R Z5000 u15 15) u79 79),(R (R Z1208 u32 32) u56 56)⟩⟩,⟨⟨(R u78 Z268 78),(R u42 Z1729 42),(R u121 Z2979 121),Z5998⟩,⟨(R u4 Z561 4),(R u57 (R u42 Z2086 42) 57),Z3355,Z6510⟩,⟨(R u68 Z1002 68),Z2441,Z3840,(R Z7726 u64 64)⟩,⟨Z1300,(R u120 (R u117 Z2781 117) 120),Z5087,Z1300⟩⟩,⟨⟨(R u4 Z346 4),(R u4 Z1833 4),Z3052,Z6148⟩,⟨(R u78 Z633 78),Z2216,Z3470,Z6590⟩,⟨(R u117 Z1059 117),(R u121 (R u117 Z2538 117) 121),Z3881,(R u117 Z1059 117)⟩,⟨(R (R Z1442 u91 91) u96 96),(R u120 (R u117 Z2836 117) 120),(R (R Z5340 u32 32) u96 96),(R (R Z1442 u91 91) u96 96)⟩⟩,⟨⟨(R u1 Z389 1),(R u117 Z1905 117),(R u121 (R u117 Z3142 117) 121),Z6284⟩,⟨(R u110 (R u78 Z697 78) 110),(R u48 (R u42 Z2243 42) 48),Z3675,(R Z6686 u64 64)⟩,⟨Z1126,(R u120 (R u116 Z2709 116) 120),(R (R Z4938 u15 15) u79 79),Z1126⟩,⟨Z1499,(R u57 Z2918 57),(R (R Z5606 u32 32) u96 96),Z1499⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1518,(R u121 Z2930 121),(R (R Z5627 u32 32) u96 96)⟩,⟨(R u65 Z415 65),(R u117 Z1914 117),(R (R Z3181 u46 46) u64 64),Z6310⟩,⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z2276,Z3712,Z6781⟩,⟨Z1135,(R u53 Z2724 53),(R (R (R (R Z4979 u15 15) u32 32) u79 79) u96 96),Z1135⟩⟩,⟨⟨(R u65 Z202 65),Z1594,(R u57 (R u42 Z2949 42) 57),Z5752⟩,⟨(R (R Z515 u3 3) u15 15),Z2012,Z3263,Z6390⟩,⟨(R Z915 u66 66),(R u48 Z2402 48),Z3775,(R Z7452 u64 64)⟩,⟨(R u120 Z1224 120),(R u117 Z2748 117),(R (R Z5021 u15 15) u79 79),(R u120 Z1224 120)⟩⟩,⟨⟨(R (R Z303 u3 3) u15 15),Z1782,(R u57 (R u27 Z3003 27) 57),Z6020⟩,⟨(R u68 Z577 68),(R u121 Z2125 121),Z3382,(R Z6530 u64 64)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R (R Z2451 u79 79) u112 112),Z3861,(R Z7847 u64 64)⟩,⟨Z1336,(R u117 Z2786 117),(R (R Z5125 u32 32) u96 96),Z1336⟩⟩,⟨⟨(R u68 Z361 68),(R u116 (R u68 Z1854 68) 116),(R u116 Z3092 116),Z6174⟩,⟨(R Z651 u79 79),Z2226,Z3540,(R Z6626 u64 64)⟩,⟨Z1087,(R Z2582 u52 52),(R (R (R (R Z4908 u15 15) u32 32) u79 79) u96 96),Z1087⟩,⟨Z1450,(R u117 Z2848 117),Z5396,Z1450⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z1535,(R u121 Z2936 121),(R (R Z5640 u32 32) u96 96)⟩,⟨(R u65 Z424 65),Z1937,Z3211,Z6330⟩,⟨(R u65 Z851 65),(R (R Z2291 u106 106) u112 112),Z3722,(R Z6828 u64 64)⟩,⟨Z1164,(R u53 Z2729 53),(R (R (R (R Z4985 u15 15) u32 32) u79 79) u96 96),Z1164⟩⟩,⟨⟨(R u65 Z214 65),(R u65 Z1689 65),(R u57 Z2953 57),Z5837⟩,⟨(R (R (R Z545 u67 67) u79 79) u91 91),Z2030,(R u120 Z3301 120),Z6454⟩,⟨Z970,(R u48 Z2407 48),Z3789,Z7507⟩,⟨(R u121 Z1268 121),(R u117 Z2752 117),(R (R Z5042 u15 15) u79 79),(R u121 Z1268 121)⟩⟩,⟨⟨(R (R Z328 u67 67) u79 79),(R Z1815 u67 67),(R u57 Z3013 57),Z6078⟩,⟨(R u68 Z587 68),(R u42 Z2151 42),Z3413,Z6550⟩,⟨Z1023,(R u48 Z2472 48),Z3873,Z1023⟩,⟨(R u27 Z1349 27),(R u53 Z2818 53),Z5139,(R u27 Z1349 27)⟩⟩,⟨⟨(R u68 Z371 68),(R u116 (R u68 Z1863 68) 116),(R u116 Z3098 116),Z6212⟩,⟨(R u110 (R u78 Z687 78) 110),Z2236,Z3583,Z6662⟩,⟨Z1098,Z2639,(R (R Z4913 u15 15) u79 79),Z1098⟩,⟨Z1478,(R u120 (R u116 Z2903 116) 120),(R (R Z5519 u32 32) u96 96),Z1478⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R u78 Z1545 78),(R u121 Z2940 121),(R (R Z5646 u32 32) u96 96)⟩,⟨(R u65 Z431 65),(R u110 Z1965 110),Z3237,(R Z6346 u64 64)⟩,⟨(R Z888 u2 2),(R u110 Z2322 110),Z3738,Z7079⟩,⟨Z1182,(R u117 Z2738 117),(R (R (R (R Z4990 u15 15) u32 32) u79 79) u96 96),Z1182⟩⟩,⟨⟨(R (R Z249 u2 2) u14 14),Z1706,(R u121 Z2973 121),Z5970⟩,⟨(R u4 Z555 4),(R u120 Z2068 120),Z3341,(R Z6492 u64 64)⟩,⟨(R u4 Z984 4),Z2415,Z3833,Z7647⟩,⟨(R u121 Z1280 121),(R u53 Z2761 53),(R (R Z5075 u32 32) u96 96),(R u121 Z1280 121)⟩⟩,⟨⟨(R u4 Z339 4),(R u4 Z1825 4),(R u121 Z3036 121),Z6130⟩,⟨(R (R Z621 u14 14) u15 15),Z2198,Z3424,(R Z6568 u64 64)⟩,⟨(R u117 Z1053 117),Z2507,Z3877,(R u117 Z1053 117)⟩,⟨Z1435,(R u53 Z2822 53),Z5190,Z1435⟩⟩,⟨⟨(R u68 Z378 68),(R u53 Z1885 53),(R u57 (R u53 Z3122 53) 57),Z6270⟩,⟨(R u110 (R u78 Z693 78) 110),Z2240,Z3593,Z6678⟩,⟨Z1123,(R u120 (R u116 Z2698 116) 120),(R (R (R (R Z4924 u15 15) u32 32) u79 79) u96 96),Z1123⟩,⟨Z1496,(R u57 Z2914 57),(R (R Z5597 u32 32) u96 96),Z1496⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R u27 Z1564 27),(R u121 Z2944 121),Z5724⟩,⟨(R u78 Z472 78),Z1984,Z3256,Z6362⟩,⟨Z901,(R u110 (R u78 Z2384 78) 110),Z3759,(R Z7201 u64 64)⟩,⟨(R u120 Z1212 120),(R u117 Z2742 117),(R (R Z5001 u15 15) u79 79),(R u120 Z1212 120)⟩⟩,⟨⟨(R u78 Z274 78),Z1744,(R u121 Z2981 121),Z6006⟩,⟨(R u4 Z563 4),(R u57 (R u42 Z2089 42) 57),Z3357,Z6512⟩,⟨(R u68 Z1004 68),Z2444,Z3854,(R Z7758 u64 64)⟩,⟨Z1302,(R u120 (R u117 Z2782 117) 120),(R (R Z5102 u32 32) u96 96),Z1302⟩⟩,⟨⟨(R u4 Z347 4),(R u4 Z1836 4),(R (R Z3073 u52 52) u64 64),Z6150⟩,⟨(R u78 Z634 78),Z2220,Z3471,Z6602⟩,⟨(R u117 Z1064 117),(R u121 (R u117 Z2544 117) 121),Z3882,(R u117 Z1064 117)⟩,⟨(R (R Z1443 u91 91) u96 96),(R u117 Z2843 117),(R (R Z5344 u32 32) u96 96),(R (R Z1443 u91 91) u96 96)⟩⟩,⟨⟨(R u1 Z392 1),(R u117 Z1907 117),(R u121 (R u117 Z3148 117) 121),(R Z6290 u64 64)⟩,⟨(R u110 (R u78 Z698 78) 110),(R u42 Z2245 42),Z3677,(R Z6706 u64 64)⟩,⟨Z1127,(R u120 (R u116 Z2710 116) 120),(R (R (R (R Z4939 u15 15) u32 32) u79 79) u96 96),Z1127⟩,⟨Z1500,(R u57 Z2921 57),(R (R Z5607 u32 32) u96 96),Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z1531,(R u121 Z2932 121),(R (R Z5629 u32 32) u96 96)⟩,⟨(R u65 Z418 65),(R u117 Z1917 117),(R (R Z3182 u46 46) u64 64),Z6318⟩,⟨(R u1 Z814 1),Z2278,Z3713,Z6801⟩,⟨Z1151,(R u53 Z2725 53),(R (R (R (R Z4980 u15 15) u32 32) u79 79) u96 96),Z1151⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z1600 u79 79) u91 91) u96 96),(R u57 Z2950 57),Z5795⟩,⟨Z523,Z2024,Z3291,(R Z6398 u64 64)⟩,⟨(R u27 Z935 27),(R u48 Z2403 48),Z3778,(R Z7478 u64 64)⟩,⟨(R Z1229 u96 96),(R u117 Z2749 117),(R (R Z5026 u15 15) u79 79),(R Z1229 u96 96)⟩⟩,⟨⟨(R Z304 u3 3),Z1808,(R u57 Z3010 57),(R Z6026 u64 64)⟩,⟨(R u68 Z580 68),(R u121 Z2126 121),Z3384,Z6538⟩,⟨(R u68 Z1013 68),(R u48 Z2459 48),Z3863,(R u68 Z1013 68)⟩,⟨Z1337,(R u117 Z2788 117),(R (R Z5126 u32 32) u96 96),Z1337⟩⟩,⟨⟨(R u68 Z365 68),(R u68 Z1859 68),(R u116 Z3095 116),Z6186⟩,⟨(R u110 (R u78 Z682 78) 110),Z2228,Z3546,Z6634⟩,⟨Z1088,Z2585,(R (R Z4909 u15 15) u79 79),Z1088⟩,⟨Z1469,(R u120 (R u116 Z2892 116) 120),Z5407,Z1469⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R u78 Z1536 78),(R u121 Z2937 121),(R (R Z5641 u32 32) u96 96)⟩,⟨(R u65 Z427 65),(R Z1945 u46 46),(R Z3232 u64 64),Z6332⟩,⟨Z864,(R Z2293 u112 112),Z3733,Z6843⟩,⟨Z1165,(R u53 Z2731 53),(R (R (R (R Z4986 u15 15) u32 32) u79 79) u96 96),Z1165⟩⟩,⟨⟨(R u65 Z218 65),(R u65 Z1694 65),(R u57 (R u42 Z2954 42) 57),Z5862⟩,⟨(R u4 Z548 4),(R u48 Z2032 48),(R (R Z3313 u96 96) u112 112),Z6462⟩,⟨(R u4 Z973 4),(R u48 Z2409 48),Z3806,(R Z7511 u64 64)⟩,⟨(R u121 Z1270 121),(R u53 Z2758 53),(R (R Z5045 u15 15) u79 79),(R u121 Z1270 121)⟩⟩,⟨⟨(R (R Z329 u67 67) u79 79),(R Z1816 u67 67),(R u57 (R u27 Z3014 27) 57),Z6110⟩,⟨(R u68 Z589 68),(R (R u42 Z2157 42) u46 46),Z3415,Z6558⟩,⟨(R u53 Z1027 53),(R (R u48 (R Z2475 u46 46) 48) u64 64),Z3874,(R u53 Z1027 53)⟩,⟨(R u27 Z1363 27),(R u53 Z2819 53),Z5145,(R u27 Z1363 27)⟩⟩,⟨⟨(R u68 Z372 68),(R u116 (R u68 Z1864 68) 116),Z3101,Z6224⟩,⟨(R u110 (R u78 Z688 78) 110),Z2237,Z3586,Z6664⟩,⟨Z1113,Z2665,(R (R Z4916 u15 15) u79 79),Z1113⟩,⟨Z1484,(R u120 (R u116 Z2904 116) 120),(R (R Z5589 u32 32) u96 96),Z1484⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R u78 Z1546 78),(R u121 Z2941 121),(R (R Z5652 u32 32) u96 96)⟩,⟨Z436,(R u110 Z1970 110),Z3243,(R Z6348 u64 64)⟩,⟨Z895,(R u110 Z2325 110),Z3739,(R Z7081 u64 64)⟩,⟨(R Z1205 u56 56),(R u117 Z2739 117),(R (R Z4991 u15 15) u79 79),(R Z1205 u56 56)⟩⟩,⟨⟨(R (R Z250 u2 2) u14 14),Z1712,(R u121 Z2976 121),Z5982⟩,⟨(R u4 Z557 4),(R u120 Z2072 120),Z3352,Z6494⟩,⟨(R u4 Z987 4),Z2438,Z3835,(R Z7651 u64 64)⟩,⟨Z1288,(R u53 Z2762 53),Z5076,Z1288⟩⟩,⟨⟨(R u4 Z340 4),(R u4 Z1827 4),(R u121 Z3037 121),Z6138⟩,⟨(R u78 Z631 78),Z2207,Z3425,Z6570⟩,⟨(R u117 Z1056 117),(R u57 (R u53 Z2512 53) 57),Z3878,(R u117 Z1056 117)⟩,⟨Z1436,(R u120 (R u117 Z2834 117) 120),(R (R Z5239 u32 32) u96 96),Z1436⟩⟩,⟨⟨(R u68 Z379 68),(R u117 Z1900 117),(R u57 (R u53 Z3123 53) 57),Z6272⟩,⟨(R u110 (R u78 Z694 78) 110),Z2241,Z3594,Z6680⟩,⟨Z1124,(R u120 (R u116 Z2699 116) 120),(R (R Z4925 u15 15) u79 79),Z1124⟩,⟨Z1497,(R u57 Z2916 57),(R (R Z5599 u32 32) u96 96),Z1497⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R u27 Z1566 27),(R u121 Z2945 121),Z5730⟩,⟨(R u78 Z478 78),Z2001,Z3258,Z6370⟩,⟨Z908,(R u110 (R u78 Z2394 78) 110),Z3761,(R Z7282 u64 64)⟩,⟨(R u120 Z1215 120),(R u117 Z2743 117),(R (R Z5007 u15 15) u79 79),(R u120 Z1215 120)⟩⟩,⟨⟨(R Z277 u66 66),(R (R Z1762 u66 66) u106 106),(R u57 Z3000 57),Z6008⟩,⟨(R u4 Z564 4),(R u57 Z2095 57),Z3373,Z6514⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z2448 u112 112),Z3858,(R Z7762 u64 64)⟩,⟨Z1304,(R u120 (R u117 Z2783 117) 120),(R (R Z5115 u32 32) u96 96),Z1304⟩⟩,⟨⟨(R u4 Z351 4),(R u68 Z1848 68),(R Z3075 u64 64),Z6158⟩,⟨(R u78 Z635 78),Z2221,Z3489,Z6606⟩,⟨(R u117 Z1067 117),(R u121 (R u117 Z2550 117) 121),Z3883,(R u117 Z1067 117)⟩,⟨(R (R Z1445 u91 91) u96 96),(R u117 Z2844 117),(R (R Z5346 u32 32) u96 96),(R (R Z1445 u91 91) u96 96)⟩⟩,⟨⟨(R u1 Z395 1),(R u117 Z1909 117),(R u121 (R u117 Z3149 117) 121),Z6294⟩,⟨(R u78 Z699 78),(R u48 Z2248 48),Z3684,(R Z6708 u64 64)⟩,⟨Z1128,(R u116 Z2716 116),(R (R Z4947 u15 15) u79 79),Z1128⟩,⟨Z1505,(R u57 Z2922 57),(R (R Z5617 u32 32) u96 96),Z1505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13046 ok13046)
