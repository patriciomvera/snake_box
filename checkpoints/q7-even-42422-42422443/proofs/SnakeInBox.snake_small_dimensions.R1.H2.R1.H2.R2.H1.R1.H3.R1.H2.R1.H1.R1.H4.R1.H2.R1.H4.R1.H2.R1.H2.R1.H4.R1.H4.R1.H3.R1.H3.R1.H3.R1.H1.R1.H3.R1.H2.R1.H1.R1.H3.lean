import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s24833 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 819749699241558060) (lf 90119) (lf 90119)) (node (lf 8486322024707362447494) (lf 1135024762163740702) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638143177) (lf 6493929530858903093260) (lf 15638143177) (lf 15638143177)) (lf 8389599349)) (node (node (lf 42334217805837) (lf 16107044869) (lf 42334217805837) (lf 42334217805837)) (node (lf 797232803100295312) (lf 12080332852) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134467) (lf 7674566188674247294990) (lf 14430134467) (lf 14430134467)) (lf 3383707)) (node (node (lf 46732801187861) (lf 102258473943068) (lf 46732801187861) (lf 46732801187861)) (node (lf 855785096552530070) (lf 136353133035596) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12765696388194831515674) (lf 6789095455934860443670) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3547567)) (node (node (lf 10478020867438799962132) (lf 139646433181724) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 69823216607263) (lf 1117004865827717196) (lf 69823216607263) (lf 69823216607263)) (node (lf 132506789404841) (lf 8560226083593100328986) (lf 132506789404841) (lf 132506789404841)) (lf 3424627))) (node (node (node (lf 1597587) (lf 1144008872412823596) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 100067101294636) (lf 11879653541) (lf 11879653541)) (node (lf 14027432133) (lf 6936696424625011425292) (lf 14027432133) (lf 14027432133)) (lf 7986798647)) (node (node (lf 81605370723237347941498886) (lf 963882479369502796) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170915) (lf 112162400469046) (lf 12148170915) (lf 12148170915)) (node (lf 14564368533) (lf 5903633724897170210836) (lf 14564368533) (lf 14564368533)) (lf 3178773)) (node (node (lf 118207768879251) (lf 1116988373152940060) (lf 118207768879251) (lf 118207768879251)) (node (lf 1116994424628740264) (lf 131955623329876) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 17047404750) (lf 8560027923010472411158) (lf 17047404750) (lf 17047404750)) (lf 3457359)) (node (node (lf 10551816850382935736334) (lf 11677319198) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 55530505150531) (lf 9298276023513268551766) (lf 55530505150531) (lf 55530505150531)) (node (lf 811083) (lf 6936804522011184791584) (lf 811083) (lf 811083)) (lf 3506559))) (node (node (node (lf 1237127) (lf 963869285229969460) (lf 1237127) (lf 1237127)) (node (lf 11068316686594672508940) (lf 9150503889449974857772) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114912858267791) (lf 7969930265536739541004) (lf 114912858267791) (lf 114912858267791)) (lf 1024123)) (node (node (lf 2214731789) (lf 1026937272199315540) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025196665124454420) (lf 112162668904506) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 972895731106496662) (lf 6051252713483388846100) (lf 972895731106496662) (lf 972895731106496662)) (lf 3178785)) (node (node (lf 5973155865) (lf 1144016568389681180) (lf 5973155865) (lf 5973155865)) (node (lf 104466222637210) (lf 16643981402) (lf 104466222637210) (lf 104466222637210)) (node (lf 57731139018789) (lf 7674737329858134196246) (lf 57731139018789) (lf 57731139018789)) (lf 3227993)) (node (node (lf 11208532131) (lf 1008908577555300382) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 792710506875322380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523751535) (lf 6936768496512700645414) (lf 8523751535) (lf 8523751535)) (lf 1089564))) (node (node (node (lf 1384593) (lf 13825515598) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169870) (lf 117659421818926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085573265) (lf 7305586271203111387150) (lf 123709085573265) (lf 123709085573265)) (lf 8523817057)) (node (node (lf 7674638256168252850316) (lf 131950321729626) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930775) (lf 9150548933142830039098) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043081) (lf 7969786154746709934100) (lf 136903762043081) (lf 136903762043081)) (lf 3424565)) (node (node (lf 102264984453258) (lf 1035940071326973980) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021037) (lf 138553901154406) (lf 139100906021037) (lf 139100906021037)) (node (lf 127558852591782) (lf 6936768489915630878746) (lf 127558852591782) (lf 127558852591782)) (lf 3408231)) (node (node (lf 8412526037914533249156) (lf 963882476215304222) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 6493893502061884063756) (lf 7047028807) (lf 7047028807)) (node (lf 13577312605488242360368) (lf 8560226106682844512324) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 102263641554974)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828890909671468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 138546787336222) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 5903651734897633214476) (lf 6107537483) (lf 6107537483)) (lf 8389566549)) (node (node (lf 81000834017453136398098436) (lf 16644087928) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1080961229026295952) (lf 136351522422836) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48933972369429) (lf 8560027918612425900046) (lf 48933972369429) (lf 48933972369429)) (lf 3260681)) (node (node (lf 83418980840616371656237060) (lf 125351036698652) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279136309) (lf 117661569302606) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980287693) (lf 7305604289999667413014) (lf 16980287693) (lf 16980287693)) (lf 3342661)) (node (node (lf 18144022454287) (lf 1035953265466703900) (lf 18144022454287) (lf 18144022454287)) (node (lf 140200551866543) (lf 9372081008709192351820) (lf 140200551866543) (lf 140200551866543)) (node (lf 136904835899593) (lf 6936714450018637217824) (lf 136904835899593) (lf 136904835899593)) (lf 3449251))) (node (node (node (lf 172037) (lf 11678048302) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 112161729380396) (lf 15637815465) (lf 15637815465)) (node (lf 14027432077) (lf 8560009903114404757516) (lf 14027432077) (lf 14027432077)) (lf 66528440164409)) (node (node (lf 113811198713999) (lf 1026932874152804428) (lf 113811198713999) (lf 113811198713999)) (node (lf 12282388627) (lf 12214550582) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 7674521155976508391444) (lf 48934106488855) (lf 48934106488855)) (lf 3293461)) (node (node (lf 963870386017198214) (lf 1080962874132037660) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1116994424494424216) (lf 14362034262) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510288929) (lf 6936768487716607623190) (lf 6510288929) (lf 6510288929)) (lf 3260753)) (node (node (lf 10625473221738958618640) (lf 927840484519739422) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 97926681079912863791333380) (lf 1144050653250650202) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1974501) (lf 7969840204539308245024) (lf 1974501) (lf 1974501)) (lf 3309953))) (node (node (node (lf 335897) (lf 1116991672560844852) (lf 335897) (lf 335897)) (node (lf 103915728511117) (lf 1144008871808548908) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 6493920524759159963662) (lf 1712209) (lf 1712209)) (lf 2072701)) (node (node (lf 5436088337) (lf 1117009264746889300) (lf 5436088337) (lf 5436088337)) (node (lf 103915996995733) (lf 12482986042) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769431) (lf 7010483405318030360596) (lf 66526963769431) (lf 66526963769431)) (lf 3260709)) (node (node (lf 14563877015) (lf 14362001436) (lf 14563877015) (lf 14563877015)) (node (lf 33539064504365) (lf 126458870415456) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638241477) (lf 6493974574551758274586) (lf 15638241477) (lf 15638241477)) (lf 3359067)) (node (node (lf 1351717) (lf 13825064990) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 792716004433461270) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927759) (lf 6936804530807277813808) (lf 7449927759) (lf 7449927759)) (lf 116557158711324))) (node (node (node (lf 1646761) (lf 14228185172) (lf 1646761) (lf 1646761)) (node (lf 105015240155279) (lf 126455514972206) (lf 105015240155279) (lf 105015240155279)) (node (lf 8855378520966094717072) (lf 6789095451536813932558) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8389533793)) (node (node (lf 3422724115) (lf 1080987064797626464) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 9298167921729048674362) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762026649) (lf 7010609506107596963860) (lf 136903762026649) (lf 136903762026649)) (lf 3227961)) (node (node (lf 102264984453258) (lf 1144026463994478620) (lf 102264984453258) (lf 102264984453258)) (node (lf 138551150198956) (lf 138555109113976) (lf 138551150198956) (lf 138551150198956)) (node (lf 66527500755045) (lf 8560081968405024210970) (lf 66527500755045) (lf 66527500755045)) (lf 3309929)) (node (node (lf 30239724216359) (lf 1080976068271767582) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973352521) (lf 5903624713299868942348) (lf 5973352521) (lf 5973352521)) (lf 958563) (lf 112159246352414)))) (node (node (node (node (lf 1597573) (lf 94566926204972) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 1135039055815114782) (lf 3825541157) (lf 3825541157)) (node (lf 6107521035) (lf 7010456379322219577356) (lf 6107521035) (lf 6107521035)) (lf 7852433461)) (node (node (lf 7527046280383705464964) (lf 16912523388) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 9298122882434240004148) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623764) (lf 6936768483318561112078) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3244301)) (node (node (lf 954846693886673028) (lf 139646432690204) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11511308765289616048152) (lf 126457662455886) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16913170636) (lf 6936696430122569564182) (lf 16913170636) (lf 16913170636)) (lf 3342663)) (node (node (lf 34636831121423) (lf 1117019159478976540) (lf 34636831121423) (lf 34636831121423)) (node (lf 139650796044462) (lf 8855401042256591503444) (lf 139650796044462) (lf 139650796044462)) (node (lf 9150666052579048063176) (lf 8560036935707285307424) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391869))) (node (node (node (lf 1220741) (lf 95666437832750) (lf 1220741) (lf 1220741)) (node (lf 3959808043) (lf 11543461932) (lf 3959808043) (lf 3959808043)) (node (lf 1679501) (lf 6936768482219049484300) (lf 1679501) (lf 1679501)) (lf 8120901689)) (node (node (lf 7600842263877932630150) (lf 1117004866700378188) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 131953610063926) (lf 1482805) (lf 1482805)) (node (lf 14564384979) (lf 6493947549655459119124) (lf 14564384979) (lf 14564384979)) (lf 3227927)) (node (node (lf 2214797335) (lf 1116992771199516700) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550600218) (lf 131955757547606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843361) (lf 7969786155846221561878) (lf 1843361) (lf 1843361)) (lf 3473749)) (node (node (lf 10625756950164750401552) (lf 1116991671687872542) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125908377247941) (lf 9298240002412830916708) (lf 125908377247941) (lf 125908377247941)) (node (lf 2072805) (lf 8560226086891635212320) (lf 2072805) (lf 2072805)) (lf 94566925828124))) (node (node (node (lf 1253511) (lf 100064618561590) (lf 1253511) (lf 1253511)) (node (lf 846773498580074636) (lf 9372080991117006307372) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 62128917192783) (lf 5682272792713718054926) (lf 62128917192783) (lf 62128917192783)) (lf 2089087)) (node (node (lf 11879456911) (lf 1026938371710943318) (lf 11879456911) (lf 11879456911)) (node (lf 103915996881045) (lf 131953878499386) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048106303450790821912) (lf 8560009907512451268628) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3457325)) (node (node (lf 12416458905) (lf 15435874332) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860077) (lf 139653010145376) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 7231844337501482516506) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 55528894308389) (lf 15033171998) (lf 55528894308389) (lf 55528894308389)) (node (lf 7896134315035445444742) (lf 846773495223779376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 7674692308155511570480) (lf 7449731119) (lf 7449731119)) (lf 125353251864604))) (node (node (node (lf 1812045835) (lf 1089626) (lf 1812045835) (lf 1812045835)) (node (lf 104465417232526) (lf 139649654702126) (lf 104465417232526) (lf 104465417232526)) (node (lf 1728595) (lf 7305604285601620901902) (lf 1728595) (lf 1728595)) (lf 1729451534196801632)) (node (node (lf 12013707411) (lf 1117018060839911524) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 113263388508236) (lf 101717107957927) (lf 101717107957927)) (node (lf 8265118743802991411352) (lf 7674701299961603538964) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3359035)) (node (node (lf 15944730714125) (lf 1135020364117164060) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148511) (lf 8855365009061525962828) (lf 34638576148511) (lf 34638576148511)) (node (lf 62129454227529) (lf 7231970438291049119770) (lf 62129454227529) (lf 62129454227529)) (lf 3457387)) (node (node (lf 88859811084653856798556166) (lf 963883575726948382) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 6936642381429482881036) (lf 14027399367) (lf 14027399367)) (lf 974931) (lf 9060433950)))) (node (node (node (node (lf 1204363) (lf 1035922481355735084) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 6862999537914772619308) (lf 11342766245) (lf 11342766245)) (node (lf 1495239061920104516) (lf 6051252709085342334988) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 8523800679)) (node (node (lf 43432789811215) (lf 927853682350473292) (lf 43432789811215) (lf 43432789811215)) (node (lf 3959840803) (lf 9372080995515052818484) (lf 3959840803) (lf 3959840803)) (node (lf 119311307530389) (lf 7969822180245194080270) (lf 119311307530389) (lf 119311307530389)) (lf 3211535)) (node (node (lf 47832447049751) (lf 1035922479140667420) (lf 47832447049751) (lf 47832447049751)) (node (lf 136901614297241) (lf 117661971955796) (lf 136901614297241) (lf 136901614297241)) (node (lf 17114521807) (lf 7674566193072293806102) (lf 17114521807) (lf 17114521807)) (lf 3490125)) (node (node (lf 34636696838159) (lf 1144052852273938460) (lf 34636696838159) (lf 34636696838159)) (node (lf 13356277955) (lf 8855446078252865290324) (lf 13356277955) (lf 13356277955)) (node (lf 9150666052579047833768) (lf 7231916398394055458848) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3506557))) (node (node (node (lf 188423) (lf 12080685108) (lf 188423) (lf 188423)) (node (lf 33538393350181) (lf 131952938975276) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920481182758551566) (lf 7674692288364302270476) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16712007864)) (node (node (lf 1140973581) (lf 113258623877198) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 9371864823832450269238) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 7305604288900155785236) (lf 119311441649815) (lf 119311441649815)) (lf 3375389)) (node (node (lf 3825410069) (lf 1008908577555300380) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559963) (lf 15033172058) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101206689) (lf 7674692293861860409366) (lf 15101206689) (lf 15101206689)) (lf 3473751)) (node (node (lf 15033704592) (lf 954863182198259742) (lf 15033704592) (lf 15033704592)) (node (lf 8412670172895966150788) (lf 9298240003512342544486) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2072749) (lf 7231916400593078714404) (lf 2072749) (lf 2072749)) (lf 98965106622492))) (node (node (node (lf 1253509) (lf 1144016568994218042) (lf 1253509) (lf 1253509)) (node (lf 34637904994319) (lf 102266258800686) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901350691461298454544) (lf 6789077437138304417806) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8523849849)) (node (node (lf 14026940557) (lf 125353386082394) (lf 14026940557) (lf 14026940557)) (node (lf 846776247694688404) (lf 9150503897146556252218) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 136903762043093) (lf 7674584206371291693076) (lf 136903762043093) (lf 136903762043093)) (lf 3506479)) (node (node (lf 32437673631771) (lf 17046683676) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810909) (lf 138553766936676) (lf 68723570810909) (lf 68723570810909)) (node (lf 108203214782563297027211302) (lf 8560009910810986151962) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375461)) (node (node (lf 99517413499043) (lf 16643981342) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 5534662810227242549260) (lf 1646665) (lf 1646665)) (node (lf 7584161873) (lf 7969930285327948841008) (lf 7584161873) (lf 7584161873)) (lf 94567060045854))) (node (node (node (lf 10403045515) (lf 15301640197) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914660876304) (lf 112162266251316) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107619411) (lf 6936696425724523053070) (lf 6107619411) (lf 6107619411)) (lf 3416479)) (node (node (lf 14161207443) (lf 1144046255808168048) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 123158993305676) (lf 101717107859607) (lf 101717107859607)) (node (lf 9150593986187708924056) (lf 8560226080294565445652) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3506491)) (node (node (lf 33537319477269) (lf 123151745499164) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216705567) (lf 8855401037858544992332) (lf 69823216705567) (lf 69823216705567)) (node (lf 132506789404901) (lf 8560136011600552755226) (lf 132506789404901) (lf 132506789404901)) (lf 3457393)) (node (node (lf 127005875364007) (lf 1080977167783411742) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270277) (lf 8559955859918876213260) (lf 14564270277) (lf 14564270277)) (lf 679987) (lf 139646903238686))))) (node (node (node (node (node (lf 548871) (lf 11543085061) (lf 548871) (lf 548871)) (node (lf 8486322024707295297670) (lf 1144031961552699422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262142083443769540) (lf 7305586270103599759372) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8121131109)) (node (node (lf 80999653353768227677749252) (lf 16107217008) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080961229026328744) (lf 123157382692916) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134419) (lf 7969714093854136991758) (lf 14430134419) (lf 14430134419)) (lf 3178761)) (node (node (lf 83417800140907063963435012) (lf 245788) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 828762948696850582) (lf 138552156323916) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101239501) (lf 6936669408524805292054) (lf 15101239501) (lf 15101239501)) (lf 3178821)) (node (node (lf 10478020867438799962124) (lf 1026943867054456860) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11732696719070564040734) (lf 1135019264605634636) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 136904835915977) (lf 6125057710773940551712) (lf 136904835915977) (lf 136904835915977)) (lf 3473779))) (node (node (node (lf 1597603) (lf 810743599364210734) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 102266124582956) (lf 12416524453) (lf 12416524453)) (node (lf 14027432133) (lf 7231844329804901122060) (lf 14027432133) (lf 14027432133)) (lf 7986667575)) (node (node (lf 81605370723245044590043142) (lf 112159112249420) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12148170899) (lf 113261912113206) (lf 12148170899) (lf 12148170899)) (node (lf 14295802005) (lf 6493929535256949604372) (lf 14295802005) (lf 14295802005)) (lf 3195157)) (node (node (lf 118209782145171) (lf 12080021532) (lf 118209782145171) (lf 118209782145171)) (node (lf 1116994424628740248) (lf 136353669906516) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1843297) (lf 6494001593950499291158) (lf 1843297) (lf 1843297)) (lf 3490127)) (node (node (lf 18144022470681) (lf 918829986595848222) (lf 18144022470681) (lf 18144022470681)) (node (lf 46734412161093) (lf 1080989262411497562) (lf 46734412161093) (lf 46734412161093)) (node (lf 811051) (lf 7010609512704666730528) (lf 811051) (lf 811051)) (lf 3539327))) (node (node (node (lf 1368199) (lf 98964972716084) (lf 1368199) (lf 1368199)) (node (lf 11068316684945203691532) (lf 9371864818334892130348) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027448463) (lf 5534689832924518449166) (lf 14027448463) (lf 14027448463)) (lf 1040507)) (node (node (lf 3288473613) (lf 1035944471454072916) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447603) (lf 113262180548666) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777753) (lf 6493974571253223391252) (lf 1777753) (lf 1777753)) (lf 3211553)) (node (node (lf 10268893333) (lf 13690830876) (lf 10268893333) (lf 10268893333)) (node (lf 103366643826842) (lf 16912449626) (lf 103366643826842) (lf 103366643826842)) (node (lf 13134604255219359170628) (lf 7969930271034297679894) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3277145)) (node (node (lf 12013838499) (lf 1135009369000722462) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 693635713119502356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 7231952430489609371686) (lf 7584211023) (lf 7584211023)) (lf 1105948))) (node (node (node (lf 1646737) (lf 13825531982) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122137102) (lf 11677679662) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178595473) (lf 7674521152677973508110) (lf 132505178595473) (lf 132505178595473)) (lf 8523751521)) (node (node (lf 1204243) (lf 131948912263175) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 9298122885732774887482) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043033) (lf 8560081965106489327636) (lf 136903762043033) (lf 136903762043033)) (lf 3424567)) (node (node (lf 10403070090) (lf 1080976068271767580) (lf 10403070090) (lf 10403070090)) (node (lf 103916332548268) (lf 136355548954736) (lf 103916332548268) (lf 103916332548268)) (node (lf 15503769766) (lf 7231916395095520575514) (lf 15503769766) (lf 15503769766)) (lf 3424615)) (node (node (lf 8412526040113556504708) (lf 112156226453534) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416069) (lf 7674485122781442850828) (lf 5436416069) (lf 5436416069)) (node (lf 16175145137) (lf 8560262135479863541828) (lf 16175145137) (lf 16175145137)) (lf 245765)))) (node (node (node (node (lf 1138821) (lf 954857687928700972) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 139646433181726) (lf 3825541159) (lf 3825541159)) (node (lf 5167996939) (lf 6493947545257412608012) (lf 5167996939) (lf 5167996939)) (lf 8389566517)) (node (node (lf 112711552835723) (lf 16643981319) (lf 112711552835723) (lf 112711552835723)) (node (lf 1080961228892078224) (lf 138550545711156) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48933972254741) (lf 6936723447322287325198) (lf 48933972254741) (lf 48933972254741)) (lf 3293449)) (node (node (lf 117110136283283) (lf 131948911771676) (lf 117110136283283) (lf 117110136283283)) (node (lf 11511025036863824265240) (lf 13825163342) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15034122444) (lf 7674539171474529533974) (lf 15034122444) (lf 15034122444)) (lf 3162439)) (node (node (lf 34636831121435) (lf 1080989262411497500) (lf 34636831121435) (lf 34636831121435)) (node (lf 140200551833775) (lf 8855392031758801862734) (lf 140200551833775) (lf 140200551833775)) (node (lf 136904835899561) (lf 7674584212968361459744) (lf 136904835899561) (lf 136904835899561)) (lf 3187075))) (node (node (node (lf 303109) (lf 918829990421299246) (lf 303109) (lf 303109)) (node (lf 15637881001) (lf 113261241024556) (lf 15637881001) (lf 15637881001)) (node (lf 14027432077) (lf 6493992581253686394892) (lf 14027432077) (lf 14027432077)) (lf 8121131097)) (node (node (lf 113811198697611) (lf 1035940073407561804) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550824099) (lf 123157516910646) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788998) (lf 7969669061156398088212) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3326229)) (node (node (lf 963870385950048390) (lf 1144013269854748700) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1531963) (lf 123159664394326) (lf 1531963) (lf 1531963)) (node (lf 6510223393) (lf 7010555464011580047382) (lf 6510223393) (lf 6510223393)) (lf 3342673)) (node (node (lf 87046200935750735069642768) (lf 963869282075574302) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926681115941660810297348) (lf 1144052852273938522) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2072817) (lf 8560136014899087638560) (lf 2072817) (lf 2072817)) (lf 3342721))) (node (node (node (lf 598057) (lf 1144013270459334708) (lf 598057) (lf 598057)) (node (lf 12685025453) (lf 9298167914032467279916) (lf 12685025453) (lf 12685025453)) (node (lf 44535523156041) (lf 6936642382528994508814) (lf 44535523156041) (lf 44535523156041)) (lf 8389566525)) (node (node (lf 5436219409) (lf 1144030862511161428) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 123157785346106) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769429) (lf 7231844334202947633172) (lf 66526963769429) (lf 66526963769429)) (lf 3162407)) (node (node (lf 10805780629) (lf 737308) (lf 10805780629) (lf 10805780629)) (node (lf 33539064504349) (lf 131956428636256) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241445) (lf 6789122479731647971354) (lf 15638241445) (lf 15638241445)) (lf 3391835)) (node (node (lf 29140078338083) (lf 14227767326) (lf 29140078338083) (lf 29140078338083)) (node (lf 127007486173379) (lf 792718203456716826) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927727) (lf 7010609521500759752752) (lf 7449927727) (lf 7449927727)) (lf 117656670355484))) (node (node (node (lf 7379454317793767374980) (lf 14362386518) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105872015) (lf 131953073193006) (lf 105015105872015) (lf 105015105872015)) (node (lf 8855446076609906966672) (lf 6936669404126758780942) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8121098337)) (node (node (lf 1812127763) (lf 1080987064931844192) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407757334) (lf 9298185936127558189114) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136904298930377) (lf 7674692292762348781588) (lf 136904298930377) (lf 136904298930377)) (lf 3277113)) (node (node (lf 18143888236565) (lf 1008919572671741980) (lf 18143888236565) (lf 18143888236565)) (node (lf 138551150149804) (lf 139654620758136) (lf 138551150149804) (lf 138551150149804)) (node (lf 66528037642343) (lf 6936804518712649908250) (lf 66528037642343) (lf 66528037642343)) (lf 3359083)) (node (node (lf 56628540153895) (lf 1117004865827602462) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047094345) (lf 6051198665889813790732) (lf 7047094345) (lf 7047094345)) (lf 958547) (lf 113258757996574)))) (node (node (node (node (lf 1138823) (lf 94567060422700) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 1135043453861691422) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 7674539165976971395084) (lf 1679437) (lf 1679437)) (lf 8523817079)) (node (node (lf 918828891447050372) (lf 16912539772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959873587) (lf 1135006070466101300) (lf 3959873587) (lf 3959873587)) (node (lf 12544308434414017740820) (lf 7010555459613533536270) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3260685)) (node (node (lf 954862087049461892) (lf 11543085084) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107974297) (lf 131955220676686) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101255887) (lf 7010483406417541988374) (lf 15101255887) (lf 15101255887)) (lf 3375437)) (node (node (lf 17044242358287) (lf 1135033558256893980) (lf 17044242358287) (lf 17044242358287)) (node (lf 139650796011694) (lf 9298122900026426048596) (lf 139650796011694) (lf 139650796011694)) (node (lf 9150666052579048063144) (lf 6789194540624220913696) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3416479))) (node (node (node (lf 1351813) (lf 1008901982968873006) (lf 1351813) (lf 1351813)) (node (lf 3154468875) (lf 123156845821996) (lf 3154468875) (lf 3154468875)) (node (lf 1695823) (lf 7231916387398939181068) (lf 1695823) (lf 1695823)) (lf 66527500640313)) (node (node (lf 927837190414786694) (lf 1117004866834595916) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 33538930286629) (lf 136351656640566) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 6789095454835348815892) (lf 119311441748119) (lf 119311441748119)) (lf 3277079)) (node (node (lf 3825410071) (lf 1135007169977434140) (lf 3825410071) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 136353804124246) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272273) (lf 8560081966206000955414) (lf 15101272273) (lf 15101272273)) (lf 3490133)) (node (node (lf 10805772432) (lf 12214255646) (lf 10805772432) (lf 10805772432)) (node (lf 7822338331541218279556) (lf 9298276031209849946212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876173) (lf 6789149506826970382372) (lf 1876173) (lf 1876173)) (lf 95666437472284))) (node (node (node (lf 1384583) (lf 1026920779659116598) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 98967723868206) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 5903633721598635327502) (lf 62128917192781) (lf 62128917192781)) (lf 8523800639)) (node (node (lf 14026940559) (lf 1080981567239487574) (lf 14026940559) (lf 14026940559)) (node (lf 846777897163571364) (lf 136351925076026) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 103972048137830297584074776) (lf 6493992585651732906004) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3506477)) (node (node (lf 14563942553) (lf 16107044892) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860061) (lf 126459138850916) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731273252903) (lf 7305631313796454940698) (lf 57731273252903) (lf 57731273252903)) (lf 3539291)) (node (node (lf 55528894341157) (lf 15301640222) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 936845487771353136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974385) (lf 7969840213335401267248) (lf 1974385) (lf 1974385)) (lf 131950321729564))) (node (node (node (lf 1812062219) (lf 1106010) (lf 1812062219) (lf 1812062219)) (node (lf 104465350049934) (lf 100067638165556) (lf 104465350049934) (lf 104465350049934)) (node (lf 5839167571) (lf 7674539167076483022862) (lf 5839167571) (lf 5839167571)) (lf 3162371)) (node (node (lf 14161191059) (lf 1144039658738401380) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 116561923440716) (lf 101717107957911) (lf 101717107957911)) (node (lf 9150593986187843240088) (lf 8560145015501272629268) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3391803)) (node (node (lf 33537051025429) (lf 1080980466318344220) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823216705591) (lf 9371873843126332932172) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500738633) (lf 7305757414586021543962) (lf 66527500738633) (lf 66527500738633)) (lf 3506539)) (node (node (lf 88859811120682653817520134) (lf 113255738097694) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270279) (lf 7231790286609372577804) (lf 14564270279) (lf 14564270279)) (lf 974899) (lf 125353386082334)))) (node (node (node (node (lf 1335435) (lf 1116987274514333740) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 98967589650476) (lf 11879653543) (lf 11879653543)) (node (lf 1495239061920104460) (lf 6125039685380314759180) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 8523800663)) (node (node (lf 43433863667727) (lf 927853682484691020) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959840787) (lf 102266795671606) (lf 3959840787) (lf 3959840787)) (node (lf 14295916741) (lf 7674692289463813898254) (lf 14295916741) (lf 14295916741)) (lf 3244303)) (node (node (lf 84022336846697872777953286) (lf 1116987273641295900) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136901614280873) (lf 14227816532) (lf 136901614280873) (lf 136901614280873)) (node (lf 15034138830) (lf 7969714098252183502870) (lf 15034138830) (lf 15034138830)) (lf 3539277)) (node (node (lf 10551816850933027127318) (lf 11543085086) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 14161600707) (lf 9372062998708729348180) (lf 14161600707) (lf 14161600707)) (node (lf 9150666052578913616040) (lf 7674638256163890004000) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359103))) (node (node (node (lf 319495) (lf 12080701492) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 136350985551916) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920481182758518798) (lf 7969840193544191967244) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 16711876792)) (node (node (lf 2214731791) (lf 963886877416013908) (lf 2214731791) (lf 2214731791)) (node (lf 64324987297813) (lf 9150548930943806783542) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134471) (lf 7674539170375017906196) (lf 14430134471) (lf 14430134471)) (lf 3490077)) (node (node (lf 5972893717) (lf 1080966172666970140) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276699) (lf 15301640282) (lf 105015911276699) (lf 105015911276699)) (node (lf 827491) (lf 7674701301061115166742) (lf 827491) (lf 827491)) (lf 3490135)) (node (node (lf 123156108083344) (lf 1135007169977434142) (lf 123156108083344) (lf 123156108083344)) (node (lf 1630279) (lf 9298276032309361573990) (lf 1630279) (lf 1630279)) (node (lf 1679533) (lf 7674638258362913259556) (lf 1679533) (lf 1679533)) (lf 100064484048924))) (node (node (node (lf 1384581) (lf 13690830853) (lf 1384581) (lf 1384581)) (node (lf 34637770711055) (lf 112161863598126) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461164236816) (lf 6936651389728249266190) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8523849841)) (node (node (lf 11879587985) (lf 126452763508826) (lf 11879587985) (lf 11879587985)) (node (lf 846777897163456660) (lf 9298077849736501100602) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311441764505) (lf 6936768486617095995412) (lf 119311441764505) (lf 119311441764505)) (lf 3522863)) (node (node (lf 50029859676187) (lf 927853678659469340) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570745373) (lf 139653278580836) (lf 68723570745373) (lf 68723570745373)) (node (lf 128108608413863) (lf 6493992588950267789338) (lf 128108608413863) (lf 128108608413863)) (lf 3424613)) (node (node (lf 125906229502117) (lf 16912449566) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 5682236762817187397644) (lf 4899528773) (lf 4899528773)) (node (lf 7584161841) (lf 7674692312553558081592) (lf 7584161841) (lf 7584161841)) (lf 95666571690014))) (node (node (node (lf 84671925944459) (lf 15301910628) (lf 84671925944459) (lf 84671925944459)) (node (lf 132503030849709) (lf 113261777895476) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 7010483402019495477262) (lf 14430150867) (lf 14430150867)) (lf 3449251)) (node (node (lf 12013756563) (lf 1135043454599921784) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 125358016593996) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558312547387064394) (lf 5903651740395191353366) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3522875)) (node (node (lf 33537319477261) (lf 131948912263196) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638307647519) (lf 9298122895628379537484) (lf 34638307647519) (lf 34638307647519)) (node (lf 136904835916005) (lf 7674701303260138422298) (lf 136904835916005) (lf 136904835916005)) (lf 3482023)) (node (node (lf 6715398561535624495238) (lf 1135020364117164062) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012101) (lf 5682272791614206427148) (lf 15638012101) (lf 15638012101)) (lf 111830139851395718072385586) (lf 139647037456414))))) (node (node (node (node (node (lf 548875) (lf 11543814188) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 123151745499166) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 7674521151578461880332) (lf 5302231115) (lf 5302231115)) (lf 8121131093)) (node (node (lf 81000833945388945089052676) (lf 16107044871) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8855234388183685070992) (lf 125356405981236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 963886882651390098) (lf 8560009904213916385294) (lf 963886882651390098) (lf 963886882651390098)) (lf 3211529)) (node (node (lf 83418980732527781374738436) (lf 6040043548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855784546461073558) (lf 139651667968076) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980386005) (lf 7010456384819777716246) (lf 16980386005) (lf 16980386005)) (lf 3195205)) (node (node (lf 10478020865789331144716) (lf 1080987063388209180) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015911309487) (lf 1144026463994593356) (lf 105015911309487) (lf 105015911309487)) (node (lf 136904835915945) (lf 6493992592248802672672) (lf 136904835915945) (lf 136904835915945)) (lf 3506547))) (node (node (node (lf 7158066364012550996100) (lf 11678031918) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 8264979109117012951084) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 7674566187574735667212) (lf 114912724033677) (lf 114912724033677)) (lf 2039929)) (node (node (lf 96216999387275) (lf 112159246467148) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550856883) (lf 116560447045686) (lf 12550856883) (lf 12550856883)) (node (lf 972894631594852500) (lf 6789077440436839301140) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227925)) (node (node (lf 819738705199775878) (lf 954862082686615580) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9150418326558640242840) (lf 138552693194836) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6510288977) (lf 7305658333195195957270) (lf 6510288977) (lf 6510288977)) (lf 3178833)) (node (node (lf 18144022470673) (lf 12080021534) (lf 18144022470673) (lf 18144022470673)) (node (lf 55531042086981) (lf 1135032458745249882) (lf 55531042086981) (lf 55531042086981)) (node (lf 614443) (lf 7231970441589584003104) (lf 614443) (lf 614443)) (lf 3178881))) (node (node (node (lf 1630343) (lf 1008905281503756340) (lf 1630343) (lf 1630343)) (node (lf 11068316686594672459788) (lf 9371909854331165917228) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13893165199) (lf 5682263785514463297550) (lf 13893165199) (lf 13893165199)) (lf 1007707)) (node (node (lf 5435957261) (lf 1035944471588290644) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 116560715481146) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 6789122476433113088020) (lf 53332287348821) (lf 53332287348821)) (lf 3244321)) (node (node (lf 10805780631) (lf 13825064988) (lf 10805780631) (lf 10805780631)) (node (lf 104466155454618) (lf 17046683738) (lf 104466155454618) (lf 104466155454618)) (node (lf 13134604255219359170596) (lf 8560226081394077073430) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3293529)) (node (node (lf 12013854883) (lf 1144016568389681182) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 792714904921833492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 7674674288259443916838) (lf 7584210991) (lf 7584210991)) (lf 112159112134684))) (node (node (node (lf 1384601) (lf 14227767301) (lf 1384601) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 123156980039726) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8855446076609906966728) (lf 5903651735997144842254) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8389599345)) (node (node (lf 1543675923) (lf 139647037456474) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 1008908577555562554) (lf 65424767508503) (lf 65424767508503)) (node (lf 136904298930389) (lf 6936804515414115024916) (lf 136904298930389) (lf 136904298930389)) (lf 3473719)) (node (node (lf 12483518610) (lf 1117004865827602460) (lf 12483518610) (lf 12483518610)) (node (lf 1135011022429913260) (lf 138554572243056) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1908841) (lf 7674638252865355120666) (lf 1908841) (lf 1908841)) (lf 3457383)) (node (node (lf 8412526040113757855876) (lf 1008918473160097822) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286981) (lf 7969633027961332547596) (lf 5973286981) (lf 5973286981)) (node (lf 132506722107568) (lf 8560226107782356140102) (lf 132506722107568) (lf 132506722107568)) (lf 1089566)))) (node (node (node (node (lf 1204357) (lf 963864887183458348) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 1080987063388209182) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 6789095450437302304780) (lf 6107553867) (lf 6107553867)) (lf 7852564565)) (node (node (lf 774698310208405636) (lf 16644104312) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 139650057355316) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 7010510423617259749390) (lf 64327403610133) (lf 64327403610133)) (lf 3326217)) (node (node (lf 117110136316053) (lf 136347495153692) (lf 117110136316053) (lf 117110136316053)) (node (lf 94300641405253634983526424) (lf 123159127523406) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16913268948) (lf 6493974572352735019030) (lf 16913268948) (lf 16913268948)) (lf 3211591)) (node (node (lf 18144022421519) (lf 1135032458745249820) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015844192430) (lf 9298113889528636407886) (lf 105015844192430) (lf 105015844192430)) (node (lf 136905372803273) (lf 8560027928508030550048) (lf 136905372803273) (lf 136905372803273)) (lf 3219847))) (node (node (node (lf 565253) (lf 954858787440328750) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 116559775957036) (lf 3154485291) (lf 3154485291)) (node (lf 1679557) (lf 6936714439023520940044) (lf 1679557) (lf 1679557)) (lf 8121032793)) (node (node (lf 783705509597364358) (lf 1035940073541779532) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550824083) (lf 125356540198966) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713788950) (lf 8559964871516177481748) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3162391)) (node (node (lf 1253401) (lf 12214255644) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 125358687682646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843417) (lf 7231916392896497319958) (lf 1843417) (lf 1843417)) (lf 3375445)) (node (node (lf 10625756950164884652056) (lf 98962086723614) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 97926681115943860034904068) (lf 9298194966416557129828) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1974477) (lf 7674701306558673305632) (lf 1974477) (lf 1974477)) (lf 8925724700))) (node (node (node (lf 79791760605869320014184452) (lf 12214902838) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879686285) (lf 9298276000423524368428) (lf 11879686285) (lf 11879686285)) (node (lf 53331750412365) (lf 7674512145478718750734) (lf 53331750412365) (lf 53331750412365)) (lf 1711436586065756220)) (node (node (lf 9731956877) (lf 1144030862645379156) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447589) (lf 125356808634426) (lf 103916265447589) (lf 103916265447589)) (node (lf 103971162662587912732344344) (lf 7674566191972782178324) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3375405)) (node (node (lf 12416393365) (lf 15033171996) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860085) (lf 136354475212896) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108474179749) (lf 6936696432321592819738) (lf 128108474179749) (lf 128108474179749)) (lf 3440987)) (node (node (lf 55528357404707) (lf 14362001438) (lf 55528357404707) (lf 55528357404707)) (node (lf 127008023044291) (lf 936833391532834842) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735119) (lf 7231970450385677025328) (lf 8523735119) (lf 8523735119)) (lf 8926216220))) (node (node (node (lf 1138699) (lf 14362402902) (lf 1138699) (lf 1138699)) (node (lf 104465417232550) (lf 136351119769646) (lf 104465417232550) (lf 104465417232550)) (node (lf 8855446076609906933904) (lf 7010456380421731205134) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1729451534465302640)) (node (node (lf 10134659219) (lf 1135030260460388448) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 9298239979323086733370) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930329) (lf 7969840197942238478356) (lf 136904298930329) (lf 136904298930329)) (lf 3309881)) (node (node (lf 18143888236557) (lf 1080977167783411740) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 139654889193596) (lf 1564735) (lf 1564735)) (node (lf 62129454243913) (lf 7674674281662374150170) (lf 62129454243913) (lf 62129454243913)) (lf 3391851)) (node (node (lf 56628540203047) (lf 1135019264605519902) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159881) (lf 6493920523659648335884) (lf 7047159881) (lf 7047159881)) (lf 958515) (lf 116557292929054)))) (node (node (node (node (lf 1204359) (lf 1008900883457245228) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 1144052852273938462) (lf 3825606697) (lf 3825606697)) (node (lf 42336231399437) (lf 7969687071156861091852) (lf 42336231399437) (lf 42336231399437)) (lf 8121147479)) (node (node (lf 918828891648401540) (lf 17046741118) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3691405347) (lf 1144013269855060020) (lf 3691405347) (lf 3691405347)) (node (lf 14564368595) (lf 6936804512115580141582) (lf 14564368595) (lf 14564368595)) (lf 3326221)) (node (node (lf 954862087250813060) (lf 94564040146972) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 136901614297269) (lf 136353267253326) (lf 136901614297269) (lf 136901614297269)) (node (lf 17114603735) (lf 7231844335302459260950) (lf 17114603735) (lf 17114603735)) (lf 3440973)) (node (node (lf 34636696870935) (lf 1135043453861691420) (lf 34636696870935) (lf 34636696870935)) (node (lf 1144019321196298414) (lf 9371909876321398472788) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 8855486620552901755048) (lf 6936768493214165762080) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3441021))) (node (node (node (lf 1613957) (lf 1080959577006932014) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 125355869110316) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 7674638245168773726220) (lf 44535523106831) (lf 44535523106831)) (lf 136904835801273)) (node (node (lf 927837190347636870) (lf 1144026464598868044) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538930286613) (lf 138550679928886) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564384967) (lf 6936669407425293664276) (lf 14564384967) (lf 14564384967)) (lf 3293463)) (node (node (lf 5972893719) (lf 12482723868) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 138552827412566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101272225) (lf 7674674279463350894614) (lf 15101272225) (lf 15101272225)) (lf 3408215)) (node (node (lf 123156108083344) (lf 918834384642424862) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412634141899923931268) (lf 9372063007504822370404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876141) (lf 7674593222366639472676) (lf 1876141) (lf 1876141)) (lf 95666571690012))) (node (node (node (lf 1646727) (lf 12483338298) (lf 1646727) (lf 1646727)) (node (lf 34637904994343) (lf 100067235512366) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192777) (lf 6124994650483552600078) (lf 62128917192777) (lf 62128917192777)) (lf 14093884496544902529086)) (node (node (lf 10805715085) (lf 1135024762902249558) (lf 10805715085) (lf 10805715085)) (node (lf 846777897163571348) (lf 138550948364346) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 103972048137830297449857048) (lf 6789140490831622602772) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3440943)) (node (node (lf 14564139161) (lf 16643981340) (lf 14564139161) (lf 14564139161)) (node (lf 33538661785629) (lf 131956697071716) (lf 33538661785629) (lf 33538661785629)) (node (lf 108203214782563847118798918) (lf 7674566195271317061658) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3318163)) (node (node (lf 88253503491431971867082756) (lf 15435874334) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 972874283179769904) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584210993) (lf 8560136023695180660784) (lf 7584210993) (lf 7584210993)) (lf 136348368306204))) (node (node (node (lf 9597722763) (lf 15033475168) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 102266661453876) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 6493974567954688507918) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 10403111059) (lf 1080990363332509798) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 117661435084876) (lf 105015777091751) (lf 105015777091751)) (node (lf 9150562459341049888920) (lf 7305793440084505690132) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3440955)) (node (node (lf 33537051025421) (lf 1117010363385823260) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638576082975) (lf 8855392030659290234956) (lf 34638576082975) (lf 34638576082975)) (node (lf 108807751456828358694338600) (lf 7674692296060883664922) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539307)) (node (node (lf 127005875314855) (lf 1008919572671741982) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012103) (lf 7674512144379207122956) (lf 15638012103) (lf 15638012103)) (lf 811091) (lf 126452897726494)))) (node (node (node (node (lf 1597579) (lf 1116987274648551468) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 9297969755648862617644) (lf 12416524455) (lf 12416524455)) (node (lf 1495237412451287052) (lf 6493974566855176880140) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 8523800631)) (node (node (lf 81604190059559036492267526) (lf 954875280114745420) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282405043) (lf 8264979114614571089974) (lf 12282405043) (lf 12282405043)) (node (lf 14295916693) (lf 8560226076996030562318) (lf 14295916693) (lf 14295916693)) (lf 3260687)) (node (node (lf 84023517438318590189256710) (lf 1135001672419213340) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136901614280857) (lf 123159530176596) (lf 136901614280857) (lf 136901614280857)) (node (lf 17047486678) (lf 8560009908611962896406) (lf 17047486678) (lf 17047486678)) (lf 3408207)) (node (node (lf 10551816850933027127310) (lf 1116987273641295902) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 115462010077379) (lf 9298194958719975735382) (lf 115462010077379) (lf 115462010077379)) (node (lf 909387) (lf 7969786161343779700768) (lf 909387) (lf 909387)) (lf 3383707))) (node (node (node (lf 581639) (lf 918833288956182580) (lf 581639) (lf 581639)) (node (lf 33538393350157) (lf 138550008840236) (lf 33538393350157) (lf 33538393350157)) (node (lf 12322920480632667160590) (lf 7674701295563557027852) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 136904768684216)) (node (node (lf 3288473615) (lf 116557292978260) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 9298122883533751631926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134423) (lf 7969687075554907602964) (lf 14430134423) (lf 14430134423)) (lf 3522845)) (node (node (lf 3825475609) (lf 1116994970222805020) (lf 3825475609) (lf 3825475609)) (node (lf 104466222637234) (lf 15435874394) (lf 104466222637234) (lf 104466222637234)) (node (lf 843875) (lf 7305793441184017317910) (lf 843875) (lf 843875)) (lf 3178841)) (node (node (lf 123156108083344) (lf 12482723870) (lf 123156108083344) (lf 123156108083344)) (node (lf 47834058006599) (lf 9298276037806919712880) (lf 47834058006599) (lf 47834058006599)) (node (lf 1135039062795190444) (lf 7674674287159932289060) (lf 1135039062795190444) (lf 1135039062795190444)) (lf 102263507337244))) (node (node (node (lf 1646725) (lf 13691297868) (lf 1646725) (lf 1646725)) (node (lf 91276186993368266130636814) (lf 113261375242286) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 132505178595533) (lf 7010438366023221690382) (lf 132505178595533) (lf 132505178595533)) (lf 8523849825)) (node (node (lf 14027071633) (lf 126452897726554) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 8855364999165921312826) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 7231916391796985692180) (lf 136904298930391) (lf 136904298930391)) (lf 3309873)) (node (node (lf 50031738724379) (lf 112156226453532) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399665325) (lf 131956831289446) (lf 103916399665325) (lf 103916399665325)) (node (lf 15571148998) (lf 7674584209669826576410) (lf 15571148998) (lf 15571148998)) (lf 3457381)) (node (node (lf 6641602578041397330052) (lf 17046683678) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 5903597691702104670220) (lf 5436416071) (lf 5436416071)) (node (lf 62129454063665) (lf 7969930291925018607676) (lf 62129454063665) (lf 62129454063665)) (lf 100064618266654))) (node (node (node (lf 1155085) (lf 15436128358) (lf 1155085) (lf 1155085)) (node (lf 132503030849705) (lf 116560312827956) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916739) (lf 7231844330904412749838) (lf 14295916739) (lf 14295916739)) (lf 3514795)) (node (node (lf 14161240211) (lf 94560953024540) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 126457528238156) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558312547387064346) (lf 6051225692985136201750) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3309887)) (node (node (lf 33537050976269) (lf 136347495645212) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216672815) (lf 9371909871923351961676) (lf 69823216672815) (lf 69823216672815)) (node (lf 136905372803303) (lf 7674737332057157451802) (lf 136905372803303) (lf 136905372803303)) (lf 3359091)) (node (node (lf 8486285992611741450374) (lf 1080980466318344222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335817) (lf 5903633720499123699724) (lf 14564335817) (lf 14564335817)) (lf 1728691) (lf 783720902088310828))))) (node (node (node (node (node (lf 548899) (lf 11543830572) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 131948912263198) (lf 2751782949) (lf 2751782949)) (node (lf 5167996995) (lf 8559964867118130970636) (lf 5167996995) (lf 5167996995)) (lf 8389566565)) (node (node (lf 81000834017446539126980612) (lf 16107233392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080961229026328720) (lf 131953475846196) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1744981) (lf 7674584203072756809742) (lf 1744981) (lf 1744981)) (lf 3227913)) (node (node (lf 83418980840614172431630340) (lf 123151745007644) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 116562057658446) (lf 1515577) (lf 1515577)) (node (lf 16980385997) (lf 7231817313704694988822) (lf 16980385997) (lf 16980385997)) (lf 3260741)) (node (node (lf 18144022454295) (lf 1135030259721961500) (lf 18144022454295) (lf 18144022454295)) (node (lf 140200551866551) (lf 9372062994310682837068) (lf 140200551866551) (lf 140200551866551)) (node (lf 136905372803301) (lf 6789140497428692369440) (lf 136905372803301) (lf 136905372803301)) (lf 3252619))) (node (node (node (lf 106501) (lf 11677319175) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 9297996777246626889772) (lf 12416589993) (lf 12416589993)) (node (lf 1712333) (lf 7969714092754625363980) (lf 1712333) (lf 1712333)) (lf 8121147497)) (node (node (lf 113809185431691) (lf 1008918475643289676) (lf 113809185431691) (lf 113809185431691)) (node (lf 12282388643) (lf 117659958689846) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 7305586274501646270484) (lf 1761367) (lf 1761367)) (lf 3277077)) (node (node (lf 963853893275631750) (lf 1035926877187244060) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1116994424628641944) (lf 139652204838996) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332287299617) (lf 6789194535126662774806) (lf 53332287299617) (lf 53332287299617)) (lf 3244369)) (node (node (lf 53328528793629) (lf 918833285130780702) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926090784102505085681668) (lf 1144039658134208602) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13355992208999971373098) (lf 7674692299359418548256) (lf 13355992208999971373098) (lf 13355992208999971373098)) (lf 3244417))) (node (node (node (lf 335889) (lf 1026919680013271092) (lf 335889) (lf 335889)) (node (lf 11879686309) (lf 1135001672419590188) (lf 11879686309) (lf 11879686309)) (node (lf 114363102445710) (lf 5903624714399380570126) (lf 114363102445710) (lf 114363102445710)) (lf 1007675)) (node (node (lf 3288604689) (lf 1080980467727859796) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 117660227125306) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882133) (lf 6936696429023057936404) (lf 66526426882133) (lf 66526426882133)) (lf 3277089)) (node (node (lf 12416393367) (lf 14227767324) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 125359358771296) (lf 1548349) (lf 1548349)) (node (lf 13134604253569890156580) (lf 6051252716781923729434) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342681)) (node (node (lf 97867676287139) (lf 13690830878) (lf 97867676287139) (lf 97867676287139)) (node (lf 98531217821735768226848774) (lf 828743701940862996) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523735143) (lf 8560118003799113007142) (lf 8523735143) (lf 8523735143)) (lf 113258623778844))) (node (node (node (lf 1646745) (lf 14228168788) (lf 1646745) (lf 1646745)) (node (lf 105015240155303) (lf 125356003328046) (lf 105015240155303) (lf 105015240155303)) (node (lf 8265082710607389065360) (lf 6493947546356924235790) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8389599329)) (node (node (lf 1812111379) (lf 1026943869269082208) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 1135009369000984634) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762026697) (lf 7674674278363839266836) (lf 136903762026697) (lf 136903762026697)) (lf 3178809)) (node (node (lf 12483518602) (lf 1135019264605519900) (lf 12483518602) (lf 12483518602)) (node (lf 138551150198964) (lf 139654083887216) (lf 138551150198964) (lf 138551150198964)) (node (lf 62129454243941) (lf 7969786158045244817434) (lf 62129454243941) (lf 62129454243941)) (lf 3506535)) (node (node (lf 1368103) (lf 1035940071326973982) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 5682263784414951669772) (lf 7047028805) (lf 7047028805)) (node (lf 974965) (lf 8560262142076933308496) (lf 974965) (lf 974965)) (lf 1105950)))) (node (node (node (node (lf 1335429) (lf 963864887317676076) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 1117018059967332382) (lf 3288670245) (lf 3288670245)) (node (lf 6107521091) (lf 6936669403027247153164) (lf 6107521091) (lf 6107521091)) (lf 7852564533)) (node (node (lf 918813498284261508) (lf 16912449541) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691421747) (lf 9371864822732938641460) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623812) (lf 7231871352502177021966) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3195149)) (node (node (lf 810731505810817156) (lf 138546786844700) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289750265880) (lf 125358150811726) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16913268940) (lf 6789122477532624715798) (lf 16913268940) (lf 16913268940)) (lf 3260743)) (node (node (lf 34636831121431) (lf 1080990361923141660) (lf 34636831121431) (lf 34636831121431)) (node (lf 139650796044470) (lf 9298239990318203011150) (lf 139650796044470) (lf 139650796044470)) (node (lf 136905372803241) (lf 7674593220167616217120) (lf 136905372803241) (lf 136905372803241)) (lf 3375485))) (node (node (node (lf 1155205) (lf 963865986695086126) (lf 1155205) (lf 1155205)) (node (lf 3959791659) (lf 117659287601196) (lf 3959791659) (lf 3959791659)) (node (lf 13758931085) (lf 8560027917512914272268) (lf 13758931085) (lf 13758931085)) (lf 8121032761)) (node (node (lf 927820697673220230) (lf 1080976069681348684) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 6863008549520194945170) (lf 126456051843126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104419007622332438) (lf 5903651739295679725588) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211543)) (node (node (lf 1677910037) (lf 100061598367772) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 126458199326806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843409) (lf 7674638250666331865110) (lf 1843409) (lf 1843409)) (lf 3424597)) (node (node (lf 10625756950164884619280) (lf 1080962874132037662) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 117111747289283) (lf 9371981942711529554020) (lf 117111747289283) (lf 117111747289283)) (node (lf 1974445) (lf 8560145022098342395936) (lf 1974445) (lf 1974445)) (lf 9059942428))) (node (node (node (lf 1187975) (lf 918834388602028086) (lf 1187975) (lf 1187975)) (node (lf 11611185293) (lf 9372062976718496792620) (lf 11611185293) (lf 11611185293)) (node (lf 62127843434573) (lf 7969660050658608447502) (lf 62127843434573) (lf 62127843434573)) (lf 2072765)) (node (node (lf 10805715087) (lf 117656670388310) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447573) (lf 126456320278586) (lf 103916265447573) (lf 103916265447573)) (node (lf 103972048137830297584173080) (lf 7969714097152671875092) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 3440941)) (node (node (lf 14563877013) (lf 15301640220) (lf 14563877013) (lf 14563877013)) (node (lf 33539064438813) (lf 138553498501216) (lf 33539064438813) (lf 33539064438813)) (node (lf 127558718357668) (lf 7010483408616565243930) (lf 127558718357668) (lf 127558718357668)) (lf 3473755)) (node (node (lf 55528357437477) (lf 737310) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023109831) (lf 846773493613166640) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523735087) (lf 7305757426680649449520) (lf 8523735087) (lf 8523735087)) (lf 123154228576284))) (node (node (node (lf 1006739467) (lf 737285) (lf 1006739467) (lf 1006739467)) (node (lf 96768768655502) (lf 138550143057966) (lf 96768768655502) (lf 96768768655502)) (node (lf 8855446076609772716176) (lf 7231817309306648477710) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1729451534465302624)) (node (node (lf 10403094675) (lf 1035953267681312868) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 9298276008120105762874) (lf 105015777091763) (lf 105015777091763)) (node (lf 9150593986187843240136) (lf 8560136008302017871892) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3326265)) (node (node (lf 33537319477275) (lf 1117005965339246620) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638576148527) (lf 7896134317226884448332) (lf 34638576148527) (lf 34638576148527)) (node (lf 66528037642341) (lf 7010609509406131847194) (lf 66528037642341) (lf 66528037642341)) (lf 3441003)) (node (node (lf 88858040197222780681601030) (lf 1144026463994478622) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 6789068428839538032652) (lf 13490512069) (lf 13490512069)) (lf 974947) (lf 117656804573214)))) (node (node (node (node (lf 1597575) (lf 1026915281966759980) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 95669054717996) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 8559982881516640485388) (lf 44535388872717) (lf 44535388872717)) (lf 8121147447)) (node (node (lf 1171471) (lf 17046757502) (lf 1171471) (lf 1171471)) (node (lf 3691405331) (lf 9372062981116543303732) (lf 3691405331) (lf 3691405331)) (node (lf 119311307530437) (lf 7010591488410552565774) (lf 119311307530437) (lf 119311307530437)) (lf 3162383)) (node (node (lf 1237015) (lf 1008900880973791260) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 138552290541646) (lf 136901614297257) (lf 136901614297257)) (node (lf 17114603727) (lf 7305631311597431685142) (lf 17114603727) (lf 17114603727)) (lf 3457357)) (node (node (lf 34636696870927) (lf 1144050653250650140) (lf 34636696870927) (lf 34636696870927)) (node (lf 4765294659) (lf 1080980466318393428) (lf 4765294659) (lf 4765294659)) (node (lf 9150634525732254580904) (lf 7010555469509138186272) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473789))) (node (node (node (lf 122887) (lf 1116988374025961518) (lf 122887) (lf 122887)) (node (lf 24741897609229) (lf 126455380754476) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920481182758551622) (lf 6936804511016068513804) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16712007896)) (node (node (lf 1187857) (lf 954876379626373198) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 139650191573046) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384919) (lf 7010456383720266088468) (lf 14564384919) (lf 14564384919)) (lf 3326231)) (node (node (lf 2214797333) (lf 102260621656092) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559987) (lf 139652339056726) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272225) (lf 7010609507207108591638) (lf 15101272225) (lf 15101272225)) (lf 3424599)) (node (node (lf 15033704600) (lf 927841584031383582) (lf 15033704600) (lf 15033704600)) (node (lf 8412670170696942895236) (lf 9372081021903331885156) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2072781) (lf 6936768495413189017636) (lf 2072781) (lf 2072781)) (lf 98964972404764))) (node (node (node (lf 1187973) (lf 1116994971229945914) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 7527091332868290822190) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553310987325458780586000) (lf 6493929531958414721038) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2089150)) (node (node (lf 11879456909) (lf 125353251864666) (lf 11879456909) (lf 11879456909)) (node (lf 828761849185206420) (lf 139650460008506) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441764553) (lf 7231862348601457147924) (lf 119311441764553) (lf 119311441764553)) (lf 3457327)) (node (node (lf 1269787) (lf 16912449564) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 136354743648356) (lf 68723570810925) (lf 68723570810925)) (node (lf 108203214782563847118798886) (lf 7969714100451206758426) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3514795)) (node (node (lf 88255274414891845003001860) (lf 16107044894) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 846777891659677752) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856716849) (lf 7969876242132420296752) (lf 62129856716849) (lf 62129856716849)) (lf 138547391594524))) (node (node (node (lf 10403029131) (lf 15033491552) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688749) (lf 9297996781644673400884) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704933395) (lf 6789122473134578204686) (lf 5704933395) (lf 5704933395)) (lf 3227907)) (node (node (lf 12013723795) (lf 1135039056553410672) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 13690945612) (lf 105015777091735) (lf 105015777091735)) (node (lf 9150593986187843141784) (lf 8560172037099036901396) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3473723)) (node (node (lf 18143888187405) (lf 1135024762163740700) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705583) (lf 9150539935839179931724) (lf 69823216705583) (lf 69823216705583)) (node (lf 108807751488355205353373736) (lf 7969840201240773361690) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3285391)) (node (node (lf 127005338427555) (lf 1035941170838618142) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 7969660049559096819724) (lf 14027399365) (lf 14027399365)) (lf 811059) (lf 136348502523934)))) (node (node (node (node (lf 1335443) (lf 1135001673023848492) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 9371756731943835041836) (lf 15637749927) (lf 15637749927)) (node (lf 1495239061920055308) (lf 6789122472035066576908) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 7986798679)) (node (node (lf 81605370651179753903570950) (lf 954875280248963148) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550840499) (lf 9297996782744185028662) (lf 12550840499) (lf 12550840499)) (node (lf 14564368581) (lf 5682272796012252938260) (lf 14564368581) (lf 14564368581)) (lf 3293455)) (node (node (lf 84023517546404981246148614) (lf 11677319196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 833265998702641304) (lf 126458065109076) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 17047486670) (lf 6789140491931134230550) (lf 17047486670) (lf 17047486670)) (lf 3440975)) (node (node (lf 10551816850933027094542) (lf 1135001672419213342) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1613893) (lf 9298239994716249522262) (lf 1613893) (lf 1613893)) (node (lf 909355) (lf 8560081971703559094304) (lf 909355) (lf 909355)) (lf 3408255))) (node (node (node (lf 1171591) (lf 954862085975212084) (lf 1171591) (lf 1171591)) (node (lf 11068316686594672508964) (lf 139649520484396) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14027448519) (lf 8560145011103226118156) (lf 14027448519) (lf 14027448519)) (lf 136904768684216)) (node (node (lf 5435957263) (lf 1008922873689800788) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 9371981917422762115126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430036119) (lf 8559982885914686996500) (lf 14430036119) (lf 14430036119)) (lf 3522847)) (node (node (lf 5972959257) (lf 1135009369000722460) (lf 5972959257) (lf 5972959257)) (node (lf 855787295844221082) (lf 16107044954) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1876069) (lf 7674728322658879438870) (lf 1876069) (lf 1876069)) (lf 3211609)) (node (node (lf 2617548835) (lf 954865381221548062) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 9372081032898448162936) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211047) (lf 7674692301558441803812) (lf 7584211047) (lf 7584211047)) (lf 229381))) (node (node (node (lf 1253521) (lf 13691314252) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 116559910174766) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858316945) (lf 7231799294908138962958) (lf 114912858316945) (lf 114912858316945)) (lf 8523817073)) (node (node (lf 14027202705) (lf 131948912263173) (lf 14027202705) (lf 14027202705)) (node (lf 31339772796951) (lf 8855392020763685584954) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622509721) (lf 7674638249566820237332) (lf 123709622509721) (lf 123709622509721)) (lf 3375413)) (node (node (lf 50031738740763) (lf 1008918473160097820) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100906021045) (lf 136354877866086) (lf 139100906021045) (lf 139100906021045)) (node (lf 15571148966) (lf 6789194537325686030362) (lf 15571148966) (lf 15571148966)) (lf 3506533)) (node (node (lf 8412490009117514285188) (lf 927853678659469342) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 6124958620587021942796) (lf 5973286983) (lf 5973286983)) (node (lf 7583965233) (lf 7969930296323065118788) (lf 7583965233) (lf 7583965233)) (lf 102263507337246))) (node (node (node (lf 42333143965709) (lf 15436144742) (lf 42333143965709) (lf 42333143965709)) (node (lf 132503030849681) (lf 117659824472116) (lf 132503030849681) (lf 132503030849681)) (node (lf 14295916691) (lf 7305631307199385174030) (lf 14295916691) (lf 14295916691)) (lf 3547567)) (node (node (lf 1220629) (lf 98959536406556) (lf 1220629) (lf 1220629)) (node (lf 855785096552530086) (lf 131955086458956) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1558312547386998810) (lf 6493947550754970746902) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3350935)) (node (node (lf 10477894764999764770828) (lf 138546787336220) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823216672799) (lf 1080976068271882316) (lf 69823216672799) (lf 69823216672799)) (node (lf 132506789404873) (lf 7969930273233320935450) (lf 132506789404873) (lf 132506789404873)) (lf 3391859)) (node (node (lf 8486322021408760414342) (lf 1080981565829988382) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638077641) (lf 6124994649384040972300) (lf 15638077641) (lf 15638077641)) (lf 1720498) (lf 810742499852582956))))))
set_option maxRecDepth 524288 in
private def p24833 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c205ac03f0169049e0208126825701040954129808204a2059c03f016502b601f80ac815f00fc0574095805e0252092c04102490456018811483bb00cc0ee41e5806607920f0c03303c1078e01981e2876b00d41da43b3806a0eca1dcc03507710ede01a83b69ddb19047764eff86a23bf60af8e151bdd19ce33980089d070f747414efb809a040c35186849df32d94537827714790e6e1ea839b0bfd3bde5fe8ca102e233ea77ac5ff0903120424180249bbb37746d385251b51377629585291bb93a8e09d802d1d453bce6e08dc905c634a2778c03f008609ba777c5870c6d08fe0e9823e9ddb19143218baa9cef15f473b4b9d8c32186c5ce4edf86323b7a775c4d90c753ba623d84a49dcf054c0de44ed89d613b2772c149028e18ea771c6370c72055418f4ee1893617fa76fc31700d534565b083bf16690c160208043060931f663e8d150326354276ec013002a058a76dc9db169e069c4ab4ed989ce18da378c53d0b9618840f685568d031a043784ed7896618ea76ac53b0eb21b7c2a282bd0aca0c1c31c4ed39d8a32d2371c62302321e2437182e89da3396c44a46d18ef61b42767c40d1be13b3601880331c013b2e6a48cc302e230726fbc2311bed3b262be855e9d8f0e1c32b4cf388f213f2390c77b0e4130fe6798c3f02ee36ba762cccb184205c46a64ccb82d605dc6074c23806200bc01a8ccb184605c46a84ec385ea18e2751c48b1d453b0629c81bc9d7f0abc2ff4ebd8c8e08c41b7832c8d9f1d6c3c486ce9d771b5c37b47158e2a17ea75cc03100663a7614e8e9c9ca7172c31081ed1ca6098a74ec31505ad371e74e804c9b87015c02d82809b6700cc01a8db31b8e15046e1476389ba18da38fc7630f121c7a75bc2a505fd3ad632e88748ebb1dec3ae4eb389ca1292758c37f15351ca622c81af0e521ddc36346878f0e1a1c0264e8388b23a0c0264eaf93420ddc4de4ead8776111a755c75b0f121e52754c73d0d5b1e2c35644ed89da01aa753c7650e9d1dfe3c9877f0bf53a967528a23069a286a752c35106ae29d2746c1ab1d1a1ac2751ce9f020a3a8639f86a38f1a1a8a74fc3e509a93a7634786849d371b140d84e9981ca047274bc14902493a563c486e29d27183c3c0c7890f0217ea3a0c7870e813a4636086978f161a5a747c7411d1b1e1c3624e4d8c3e12ac72685548d1f1e343474e8b81ba01aa744c03f088d3a1e46c88d700d53a1626a8689809a1a243a14e838d0e1e1c393475182aa01aa0b3c61b08f213f43a887570df21e84198859f0ca905960b3801902c93a0618282ff01ea051c0934e7f8c8a0a4c0af8dfd09fa39f637d87010ea50bb631182ec8e6f1e2439b47238eae1c8a708c64702ba384273dc7010df51b9637287658ef61d92723c64706e6391a73cc64705260dc41964e77879e157273ace070f1d39ce323815f09fd39c6034828a9c9f14f47274e6f81a202ba176c11905d939b61df85549cd702041d2841c88bb11742234e6987f601aa733c47909f539963638e638d120132374c7870dd11bb63aa86ec9cc311e425647918ab6165a340c6810d991dc63b885a68cf319e43c847498f3a1d2272fc06300ce06d20dcc3cf0371397607a812a89e7131425644ef89de019c279428788fa11fc0124283850e018414145598a7a156272dc3890cad39661c586568ed71a043b585a68da71c643ab86d29bd71d446f58e0c8cfb19f43a84e578f261d2a235c46b0e95395601081628e2f1dec38b479b889e1014040841a8dd7390420e46db8dd61e6a33fc67f0db5394e2ab86d58daa39463c4876286470c8c2d34e4f877e1562726c7650ef61ce2725c0d7051139262d3874f0ef61dc2723c2930659391608c81a09c8713ec20d8e418e921e743894e3f8e921bae3ce878e8daf1dec36b430f861e013437586898eee1a2271ec39907a538ee17b831e9c73036c0de4e378086086c13381fa9c6b1a8c3c686c29c6703cc07885fe9c630a7c19e4e2f853a0c02716c031053a0aa40874e29896217fa6c8c031029a01aa6c6c55b07ea38a26c1c1c103bd10ae2d985ad0b29093e1278d91040e3632127c20d0426360a048c02f049e10ac0484e29808638a2715c0ef029a043a714c1ff00460f52713c4bb0bfd38960a881b29c470fc421f846c9c4301141fa806a9c3f0c942bd81e09b63176c2ef8db09c3b0b6418f408d805e023270dc15103753866021821b04011c2e3c5870a9c2f190470a84ff065e1d242f686810f1e193270ac6410de21be4340867d0f1e1d4427e85eb0c99384e1ba809b03393816323840902ba381434086f10e92384619985f90a01381635c87131c0a060a707c1d306aa19ea706c6430c3a0dfc32a4e0b87fe01aa704c64d0f1e1a04378877d065a168c2fd47158f021e2437a467b874a1834040853b0a8e1d6c33d86cf0e2a37e42d2841c9c0f1e74378446b8cf21e7a232c46500c611aa6fac53b0c1e37d2702c52b0835380e2db850a9c030a7c16c4dff8c860de40ac834f045e0cc26fec15f066937ee3cf86f38f261bca6fcc081048537de148832c9beb074c2a3476d8d2e1e2c39243238f261db2190c32300ca0c826f9c293066537c6322847509f537be322815f066137b63ce879a9bd719f43d04de98102060a0dcc1f90ac506de0db805f0371164e02f8065051516462c880690b25) (q (ReplayFast.packedGroup 6 0x3da4709843d1ef2068413280c907ba082413c81310db92b7e0af833295bb2e2c0af8adf1d9e2b727d6cec715613eae2868fa988f617fa7d3c15b1f4b11d427e4fa389ca18da7d0c3a50a8d2dc65bc84ff0a322dc27c4c40d0ba210f25c5c4fd09fe11d42068b8a9ef72ac47bd85150a2e3e247cfc36d0cad3e265588f890a063e6c5588b790ea61afc72d8f9e9f132e447c487530d7e396c7cd8f9f94d62cc408c81a101362c4a7bdcf7b06f6396c5354f9d8cce2d8a7bdcf7b1f37056c4a94f7b9f36396c7bd4f9b89fe103427e84791f353dee5a58a6b0ea61afc7cc819b02323dec7cdcb310a322c4a7ccc1a712a537ae14983711bd53e5e2048e729f2b026c20282650cff19fc2d34f6586a605747b24f938b4213ea7c0c60b1f013e467be84fc9e53182c7944f8f9c2a1d2a7c6c5cd1c193e2e08c84c709593e2627d84fd081a056c4b64f8782320efc2574f85828604927c1c29f068537ae3a9867d1cf61e843c2859f1c191b960af878d09fa167c6f542e78c4207b437886e505cd3e061ab864c9eff0aac0fd4f7d82be056c49d44e180ba138270fc5d11c3d2de627f84fd081211e45bc4b71881a10245b84f7b86f63d8273cc22f06a239e27bcc09b0ba209827bbc1e704c93dd6387878e9ccb39940d44f738d0e1a6a176c29305d93dc60f3856289e70464311847309e53dbe08c8e609e4b168c7924f6d82be3d925c8c47908ea2e427b5c1190c4639827b4c40d0136174421c4f6785260cba7b2ce15065d3d8e0a481289ec3103404d84ff033b067435f87529ebf08741004f5d80c201940da4f5b8b4a14027acc151064d3d5e02f846e9eab05641974f53853e0b527a8c33902c93d3e11783309e9b0a7c2ff4f4b850e17fa7a4c525074a10627a3c6110f013d161d2874f1e871d742a14f2b8aca18da1e7c3cf08f63bac26c8f2a9bd3056c6f44f418af6157279fc1c303b93cf632687330f313cee1cc83d09dff056477f4f398c0e1d3c33e875d0f32151432681c9068e0b6a39dc73b0bf53cde3018479098e399a79ac5630aba087c2cd44eb89d6160c31b40a5814a09c2799ce7d0e953cc610f81fa838b07140fd4f2f8a120ed4252814d1e5b38cc163810e9e5717fc26080f71e3d3ca61ac864c9e4f0e9c37f804c9e43180c2a144e189c201a4033806308f63b6471083fb1e413c9633e85fa9ccf0e947334f2380f202b2790c4a5098203b40924f1f828e049278ec22b0b293c6e113831e9e33103423c87610ece395c391873b0a0210f40c984ae9e2f12ac39b874c8dbb1b743424f15829a043a789c69909fd3c46148832e9e1f354c2548d569e1b01e405a4f0b9c66043a733ce671bf93c263cf8e3f9cae37f234cce3f0c9919d633a86989e0f047c35686769e0b193471f87789e070a4419a4de9834e37a2780c48f0e661d7a77fc23106a6193473a83309cff034c0594df1881a39fc6f84ed58e421d3a74cc4b509ed3a0e23c8e81881213ea73fc74f0e4210e2736c40d09f5399e247872f0e99394e0ad8e4d881213fa721c3a50a8538ee06880b29c3f08b43b84e1187320f52704c13d061d37f62048df09bef183c76a4df3807a3a0a679c6451c85332e1118e1e8f57190470447a9845e3bfa3cec53d1c991e4e2048e108f1b0dc473f478b860a3a020b3c64702cd1e2629e8e528f0f187c73647858c8e37f23c1c17919951df63238df68ef700e474c47798c8633ca3bbc6451ccd1dbe0a38e3a8663191c19845438a76150a081c0290205155629e855483af00ac0eb41d5805607521d4c02d07510e9e01683a6875700b41d54087804e021a041c0270105021601380848113009c044411f8072047a08ec0390239046e01c811a820f00a4083409d806e0272050c0370141027e01b809e814700dc05141f1807607c20f9c03b03e507be01d81ee821300a408443ad805a0eb2082c02902091d5e3238df2878700f41e143c5807a0f121e0c03d07810f1e01e83c68aaf14f42ab470f8f3a1dba383c7770e0d1b263bb86c88d271ddc349469d8eee1a72380c7770e1d00263c380088d631e1c35846a58f0e1a9235fc7010d7d1af638086bc8e771d5c39d47338eae1cca38cc7570e311aee3ab86ba8ee31dec3b8475b8ef61de2370c7890dc11cbe3c4872e8e131e243ad46ff8dfe1c223a3c6ff0e8d1cae37f872a8ed31bfc3d547118dfe1c423aac7550ed11bf63aa86fc8dbb1d5436e47758eaa1ea233ac78d0ce91c163c687048ce71e2c33946cb8f161b2a2fdc7850bf51dce3c185fa8edf1df42fd45a78eea169a346c7730b4d1a2e3b785a6809b1a3402646858d160132341c685009919de341804c801319dc00446758cea002237dc6fb0e021e8c32a474b86f2057c19785f90c860cc42d285f30b3e19543cf87930e961402196c64706590cd63238334865f191c19743338c8e0cca326c6410c991956321865489ff191427f44fb8c8a13ea27ec64509f9140632285008a8b14ec2a245478a76151a74bc0411d2d39be01f8e6e9c7b011471e4e5d808239726c1c2191b0538ae0188e2a9b1b087c6c6409181b202420fdc04303f507f602181fc83ff010c0ff42038086080a1eac04507a90f4e02283d287a301141e843d7808a0f5a100c0430401077e01981de812700bc049408f805e023a089c031022504460188110821f00c408740b1807e) (ReplayFast.packedGroup 6 0x42167ad8332a107110c7f5508182ba1ee623c84fc8f6b1edc3dc806a8f671ecc3da806aa0ff0fdc1da507d876a129283dc14d022941e61fb80d9084a11ba80fc0d9203d41de06c8466880f0e84203841c9f9f12847e750758ea639ec1975073881a13fa3c8c3f50f213aa618f832905ba1894754811e8d131a242664791843e1e42838c25b1b8141be2b18f310ab9411e3019046a0db11e4280506b885e12927b8c6991d050bae7b882ea8f0f14f43c3501d8bb210da773d01d00c63b9a834c14702513a6e3438e9aa0cf17fc719829f1e2941961518e3305b1418e152833ca0c318b4247476b8ed61b3282fc75d0e9d41762a1841920b71c643af41e5844a079282cc28f0e1d415e78a863a895b0fec1da42e98bda179c2f58e950e6e0ba42569055860e130c31d5053853a17fa828c22f0659413e0e081faa09b17f41a1504b853e412a7c3c7371f0d412e70082d3029a0442824c54d0949411e2b78542a08b03740dd4e2f862a38ba821c585038a158a74bd03f0292049c74b84b320830bf42ff503f81f203dc2ff503d80ea033481dc08d0b76023a81cc48b01ca041a81bc5630b2940d615082a7063d40ce1558342a063040c18586ed0d5140be2a981f0a05b051c10e82f9064907be36581ef04a602b22a4c027018a19da211c3fb0a92108c1da502b81ce05ac08241d183a20eaa814c3fb0b5a403a813c5a90b2d1ade38886b6a04b122c1cb83a6a047037c237502180be13da80fc42908dd3ec60328fb087af0fd41eb501d82a613da80dc06900c211b280cc3e10d0d0bfe14e82fea02f08ac20086350b35405609d80e50952047a24bc4970bfd404e24f83b2a0231d943b9500f8a920ed2806c2a905460c92805c54d076d402607d85fea00f03940825005892a17fa801ce330221400621083b29fff129c27842f385e617fa7fec43f1ff712fc1e84ff987a615e42364ff780ee023a7fac6590cc22d3a7f9c66716d93fc603780a09fdf12840884fed896a0f427f5c075019a02ba7f4c22303bd03ae0c681311fc203ac34d86b10239075e0df81d703e614fc2a885969cd300d47344fe781520e427f2c28709493f8e14987aa9fc301cc04f4dd787d20f8c6eb4cd7805200b40158cd69fbf1d542bb4e1187de38427eec1bf03a93f6e1a789229fb33f641a4834b12253f66511835512693f5e13480d105013f561ac89129ebf0bd41338f5e9fa719745b24fd1877612ba7e7c14f02293f3621a84ae9f97026c5ee4faf854a3eba7e4c2ad06853f1e35186ae9f8b01e40b14fc3819a02527e0c3810b9e195263dc19318f53efe1af8f829f7b040415f426584ca2cfa7ddc35b1f713e2e2398f8a9f7318243264fb7854a0e1c19f4fb58d261a9a7d9cd570a4a12a46aa843f1aa53ec602f82889f5f0e141a24fad881210727cdc10109253aa675484d09ecb1d2435c4f4981fa3cde242801d02c53ab61168f7884f30c5413c4b8f846237ba5aec38d0cad09961328b671eca2e3c3a687530cfa1cbc39b86bd0d7e1e845ae852d0a5e141c4a98aff02b6141459084751f5a14845988ead16c63cdc7a44ead88ea056c7568f9b15613ab623a8eac9f5b144c5898f8d0b9a2ac47cd8b630c2619541b68fad06f22b427d6c2a5067a0d1c1af8361150e2e4451c4f9b8c760c5454386110202124c1d28f498b622d525aecf6504ca2d9c28e8b5d0a3d2e3e5c78b210a122bfc7298952971f11d45c74b5d96963d242848aff12a610240ad84ff0ea619f473d87a116ba2b446ff888096bb2d743308b6296bb11ec5ae8f91854a17fa5aecab1079e38342e38b5c9e932c8423a8b8f164211d45a5874f0e2e16c45aa85b70c1a2bfc2048f491ccd3df629284189e57130c7954f7b9ec22a1a7b2cf650a5e14b45b2826516ce3dec281895315fe056c20484ff0e9a1d4c33e87370d7e1e643d08f29150e3df432c8b629efb2d9c7be8521166211e47568f6115613df62898eeb16260c547c68ab09ef709945b38b65164211d432c8b631eca14bc296895302b613f43a687530cfa1cdc35f87990f422d9c7be852116623ab45588f7b0c753ab630d837f0232068425780971d593df62898b130c763e345588f7b862a3ca45434f6596ca09945b3865d16952e46040810103092de61a5874a96e3074c307854495bb0d343be4279853a0b52132cb7915a2057c5c8826504f22dc427e851915b909965c8826516f22b4414983710ea639ec3c2822f11012e461328b7915a20a4c1b88b651eca254a5c7cf9b09f92de613282dd1ef52b762848b9084f3192456e8f7d16f1099613c8fad15622d94568815f1cb229ac1ba823104ca2c842848b7112a61d4c73d8def110b0d3c440c5b9147109960af8881110a11d427e87531cf61b742f68265162616c428c851716aa2cc45a585b7098a399c57f42658ea639ec36e85f70d7e1d3c39086d70c8a103470f826496f32dc427f8509081a2e3a36ec37504621e1213cc6dd1f5a2ac4568815f04f214b428a850316f2254c33e83530f3219347948601150e2d8c7b0c3150c7509e632b8fad15a2057c558836d071629ac1188f610a322cc423c8f910ea639ec13c4f6194d62d2c5898f991ec12e2e14e831505a509961ba82648dbb3eb45588ad10cae057c590847509fa1d4c73d836d071629ac11882799bde0d4c4a942658462057c20685d10136))) (q (ReplayFast.packedGroup 6 0x37341cb8e3319b6122c1d587030e161ab41e281eb20291db61898f410641074681f8d29040a007c01081e11b6e081c6e081ff0aa238cc66d81d122351c360aa8635064907461cb804b09520f1438686a30e0a0742230c2051baa08346e081e98aba07fa023c205003e332c6ea82131b6e38cc8858cdb03d20814189801f199637541068dc103f6084c6db90950c4a40fc694804b008e005400680210562434424180fd1ac23a3c6e983f309e243541e8852308c210cc0548dd119221764860876d08b13a3e81f8d2900960124747806307de0fc46e68dd1091640e4355874709aa149c0d98d949d1f40fc6948049008e0814071802121aa0f4421980a91922430434d86a52072041c0818dcd21e205c42178c30999742540f48625062640fc694804b00920814006801f00420fd431a911f1c66374c6e08cdb040e36dc8058dcd09163a3c2bd8ccb09da0ac481c86a10d561a5c3a38ea909a13a3e6e9903f1a52012c024804700320054006801f00420f4c1ea8433094e120426885ff088a1cf407d8c910d2e3a3a84ac1e90626081400f806702aa05340a8831d1ba6336c6ca911d223e14a46e0909521fd447e2ad81fea12b00843128019002a003400f81e1201615ec6e683d5212a12048048d60a23b07a418e8205003e3d666ea8213223907a618982051c66336c7ac81e91b293aa681f8d29008e008425383d1086642c42ff8c9101fa3a3e8608d6083d33aa46e98313040a006400a800d003e07a42408e8f1b8207fc2ad8dd50bfe084c151911da21636da747cea91ba607a4253903f1a52012c0248047004208341038dd51b6e402c6e6848b0a523a3c7a541e9862640fc6948049008e0814010911d1e961b0436186ad0d4607a403383ef064a37341589038a23b149c6e883f1087e0f420f4c02107a210cc81f8d290092011c10280e3003e42c421f8c911ba243cc293811b035e1b0434b80a304a607a4832c1fb1b813d2e0d881af02ee43846184ea9862608140aa83268627006400a800d003e008415483131b6e081c1098dc11baa3aa42ad8ef5222d3aa61898db70426375415482dd207e34a40258049040a038c6e78f4b06320c5431a8e330bfe374c66d847f09523aa480a848b0d5e3734347911c9e970c4c6db82131baa0aa400c8015001a007c7a58ef522293d2e6e782a900320054006801f1ba63d2c8325119809608141cb83c1078a0e9c2a8844d0b2e0ffc6e8506581c640fc69482dd009212a408f86af0e0a1a8c34783131b6e084c6ea82a920ca44746e683972232074602580492072122c0e8511d808e00841fd83b3082638cc2ff8cdb01fa35842178c3102e243aa832c31320c9446e6e683fb076d446683d8cdaa22f0fd41ea511582aa1004886c52d09ed0c4e1548313221a17fa889c62d09a1444622280aea21b37541068dc105ea372c16e903f1a52012410280e3003e03cc241847f01fa336c6b0819502361abc351910d1ba6442c1588315020613bc0b585371b294436024903f1a52038c08d86af0d46006488682b12072040c6e6816b221f44246ca510d840a007c885c1dd0b6a0782884c171220f30c406a8fc7885e023a189c3131f8d44160aa8635220d0c4e7198cdb05ba008415890d1062a0c4c241847f01fa402c6b08dcd220a374c883c40109e9441681f8d290092038c01090390d421ab480a811b1b9e064c1fa90b119213f1e7198cdb05520b7481f8d29040a038c00f81e10a9a17fc6e6848301fa3584882815502a2374c6ca848b02d6061c7e35105a07e34a40258049040a038c01083290af618d42c48dd307aa122c6e784a91d513a2e00a800d07ee3a2a881c3a71862104c880c0d5011d43fe1038db6a1cf439c64850fd815e324287dc413082e43e60478c30a1ef0814356870b01c6007c254811f078e0b742a881eb21eb07fc6e050f3831a062469480f51ac143c6243848b07663732877c39907de0eca876c0c5082e0212875c071010942a61ee83c09d1b04c40c38e8d02393f1e0978fc7215143a632b851ca1cf09ac6e550e59862420c64850e38d461b0c0d850e1831a437e81e8c90a1bb01d4066808ea1b7109404750d985de17fa3fdc2251c411fe63fd87f900d5435e11583289fdf03bc7f75019807a406286ac00d002a01aa869c00b002601aa868c2c50bfd433e3bf87610ab13fb61fe843f1fd9433621790129e4f00f41cb8f2689db0b140f0446188c213b2815c1372055432e07e8168a1930ff40a490c7896e13c2862c54d0769402e1fd900aa18710d404f50c183263f8285fd03f024d429e01490a6a17b00a409d83e9214d021e0378417010d42ee066808ca17300bc06a806aa16f0f640318703204a104c04750b589520472747ce8f099903e625e80f9024d42ce10882e106153fbe0a78feea16311141e850af88f613642524fc79f8e0412856c3ef088a3cea705c0df1c152f9e01683e51cc50276039809c8f071e0c5f3816f17e142ae5658373155542a6072811a9fbb0ae47ee50a79cc61a9c08250a5819a01d405650a3818201c404150a1829e128427c509f828603b4088509d8852023a84dc6830d46042284cc013009e023a84bc075016142560b580e71d45424e030805f065142460778112a11f29f454283a514f142360a180ed021d422e00c808ea11304c408e50878e0e1aca7cccf9913ad) (q (ReplayFast.packedGroup 6 0x1a4c26f4153824603ec66d8029008e008424381531ba604ec2458dcd07f60ecc20984211ba203141f486830d1e137e04280710905048e01c81231a51054e24380fb009236dc66d804b008e038c09781530c4a118631a8dc9056e040c0eac6a90dda0c420a9c12f080200a407181531b2a03040ea810305620adc6e4815521ad075601c8401008e008435086a70d5a398c0ea84611b9e0f6c1ee8dcd200237420eac52d09f1054e29b815309f103ee66d81d501f6137c61881710905137e00c801501aa023c2bc8dd30916137a2bcc40101e513be24590f109bf10bc6e641d599b6075407d44cd8c4a0c82189c0b701923fdc2148dd083ab336c18980491b6e0754241cd6101fb03f4804421787be085a0eac4811a5204bc0238019002a05c461890b901aa023404784292212054c0a88235082637446e68dd31b92375c15b90390d4e1b2438381d5000e0e9a240c01501ea35840b581711b2a30c40a290b88627018c1ec83f507fe10041fd8dcf1ba2374c6e6813b040a0c4c69442058802374c1fd8dcd07ea373c1cb83ff1ba20f6403180190952081438590a9078310cc21a90fc862700a4023801901ea35840b88c31207a023c6488413017e3c9a091c01f004200f401d83131b9e370409183f50ab60f52192d0df18610c4e01e803b1b9e447c6e041d1819205ac09b804701c6006424590a7007a00dc6e7911119210126024804ba07e34a2024c0210096373c0e88dcd00920f941f18dd306173fb46e8408782a6037486a40498096373c0e88dcd07ea336c09780390052011c00a801f06260c2c02f80b70cee1a1c3568691064a0f0c6ca90b901ba033c6188dd11922021c11a804903b90c9600c8015001a007c31a86b7222a0b7424090d106490c2e1fa812f007200a4023800d003e008471081551b92118435a86b30dda398c24b83c103c20ac4185446182a636540aa83c387ea045c0718021096a0f54858855b19223bcc879811a8783054c6ca83f5019202ec6e88c9108820f4426f8ff88627374c2a5831281f736540b583c101f635821e0c16b1ac203f42ff43138096373c0e88dcd19b604bc01c8029008e007c0f082b1054640e43538e6305aa003405b8e21003e07841fa802102a2365406480bb1ba23244868844109060f42187c019002a003400f8fe483a3006400a800d003e0084805854d050e07440f0404b99b604bc01c8029008e038c00c8015001a007c010830f0096374c04c8dcd07f6402c2a690c5090e0a1c0f082b1020e41ac35384211862398c0628dd0813312a409780390052011c0718019003e0e5c245821720720ac40f0853f07561c0c382870b0d5a02643414217895200e402380e300321a84353870b0d5a398c04cc3c1216a02dc219809921f9012e187804b19b6007c20082171b9a125c1e181e108c20a8c189449785ba045c00a800d003e02dc035815502a637247798d9505c207ec05d90e6878714fc1cb82dd025e00e408b8029008e007c33b804d0e161bfc1d483ab0826121c1e1849703fe1db47794497880215442bd83c5094e13d21e1c40105ba045c02f81551b923bcc17081ff03f6372c2a8857904d60f0c6488433086a11a46e8430f87be0f6c6e982171b99012e66d812f007200a4023804b1ba6100410b8dcd072e1adc6e484970e02013437f84cd0a7e0eac243852d09de189418744cd803e13340f047018032005400680b700d6054c6ca80c901763744271cc91088602ba24bc397080200e402380e3002a0034253811f092e1abc35985510e0a1c0473183c1016e10cc035815309be138c6ca85970182032429f8c311ba20ea420990768d6f100401c804701c6055431a90d5222a02dc2538f06899b0a8c66d804b1ba61184189c31305a9125e08f86b707890c4e1518019002a003400f8ef52209085e00f8021201615340f082a3092d012e09780e3003e008480a86af0d46012c6e6900b0a9a121c0f082b1020d012e80a86af0d4604bc02590390a7e0ac40f04205825e00e4023801907fe0fec6e88dcd0a9242dc61840479c66011a025c48b072e405484383aa808f012c0238dc9042e37541088db7003e08142a581e081e7054c85c404b808e012615182d4808f01246ea82131b6e007c102910b003e01246ea82131b6e00540068019008e0a1c8684049802a003400f8019008e0a1c18982051c66336c0248dcf223e37041038db721a21c3482481e080930054006801f0032011c1438313207e34a410280ff01e60ac43868dd30952129410283130e1a374c00a800d003e00640238287090e012c02480e30642189426885ff0e7e03ec3518d61020a40ac88740f3808e121c189903f1a52012c024820501c6006408386a10d561ab43a380f31ba612a487b90b509a210cc3128461064a017c0a880af1b2a43cc6484461802a003400f8019050e074615185fe81e7055431a9115201a3ea2023c313207e34a41028021008e373c0e882b1054611840798cdb05b2402c6e684cd1ba605543b6c635064d13361cb804b0092133481c848b0a7e1a9c38383aa81e7074415180f30bfd1336254804b009240e424586a10d4e1aac38587070e8e13342688625223111860238313003e11820f5c01901190746102801f1eb2011c6e78313207e34a40258205003e00843868dd30952074429f876d03fe37041038db72016) (ReplayFast.packedGroup 6 0x2646db854107561c1439f911283c3001c6ea80891ba60fb40248cdb008e00840f08dd11d160fdc0a88dc90c6614e421090f108de0ed426885d30a7e3f7c3a241e1800e37540448dd30092336c00c81e103e23f1c61841f1800e37540448dd302a23724319806700720fb40248cdb0052011c01080c51cc61d0c268842d21e1078601c83ed0052011c00c8fc7186203147318743036a148c31684d282ab37546e983ed003205dc0f881551862100c0318fc6812334a400c809100c60fc41f78dd11b9a43ec09180891ba6336c2458039000e37541f680490052011c00f8e630d061a9c382903903af0eb4158853f0a8207846db40fb819203ea091c0c5017e0c92048cd290072001c6ea80891ba60fb40248cdb0122129c09181558052011c00c802102d605dc0f88d611862374418984ef01f7149c34440919a52008407d80912162324487981239b2a047629881b681f7008401c80071baa02246e983ed0092336c01480470d66398c051c3d1087e42c46e880bf1921024601083d507a210cc6948039000e37540448dd307da012466d8029008e038c00f811b05ba10fc8588dd1192202fc33b86970146094c0fd855e811301240038dd519b600a402380e3003e00840918d950112373c1f980911ba203241f580fb090205dc6948c310072438433b86970d5a047408d84a705ba0f441ea84330abe07ec12980a321bd03ee0038dd5012237441f581231b2a03240448dcf07e6130c0248cdb0052011c01084b507a210cc07d8d2901ea35842228c91006e43cc7b98fe081f703246e78029008e038c0108bd1179e00e433b8e63214e1ab435381030c2242c464890f3023a046c239862309560a3c39d40918112373c0108fec8113048c6ca8049000e375466d8029008e038c00c803d07c202246e883fd03e20244694814921aa02dc80c90a70d8a121c0eb90c88123006466d81231b2a02246e881f107fa01240718015001a054c07d80b70182125c0358c31023605543578dc90d46040c15b80911b6d03ee0918d95011237440a9801919b603ec0f8c1771862036484e4153803243cc64880af8886034c05740fb807a011c0038dd507c2012466d8029024639946ca4089807a011c0038dd507c2012466d8029024636540648e630d4e406434880e30042054c033805f02aa37240f88dcd03e6429c044848701f507ce0bb81f28113048c6ca80c90092336c071801f0042040c15882b71b6e077411a808903e7433461841f199b600a401e80071baa0f84023804901921a0c382801903e1054e66d8029007a001c6ea83e1008e01240918d9501921a0c382801902a643541fc8dcd03e30e5c87d83a9007a011c0038dd507c2012466d80290192398c35380e30032007c29f85411b6e0784158810302ee40ec6184153808e001c6ea804919b600a40918d9501924064362806302a6148c0eb8f4b1a51075e29181231b2a012466d84810361054e01e8047000e37541f0804919b6048c6ca80c901c6054c6948481214e121c8634153807a011c0038dd507c2012466d8029024636540648e630d4e19dc3568483030e40ac3bd84871ffd048e29a81b681f7104c1d9408782e201c40628dc721d901260a98cda800f336c00a8087000e04dc09d8d950af2374a003c087024603ec0248db719b600a402380e3002a003410280071ba610042bc8d9503ae01ac88680b7019a03642538c911ba243cc0f8877b1a5203d425c8d611b9e01cc1ee8f73218507c635786ad0d461b0408281ab090e148c27c41d7802a15e46ca8401024600a402380e3003e05240aa8d291b920adc08186a10d4e1aa434b86ad0d961b2437683c32166373c6e581d703e20b7424b81fb1cc6094c1358c9121e6028c1de877a83e3038c6e480472061075e6e08ef303ad001e1028087024603ec66d804701c60034010830b020a1a8435386cb0e0e108c2308413085e37341f28be7204a0eb41d38dcf0a7e001c1fa8e210f22165c6e0855103e207cc12984cf1b2a02ec0648c911ba2110484b44cf828a0544779446199b603ec091808700420c2c8458423808e038c05b80d9217a3742185c4870845081604380fb009236dc66d8021040a121c1858dd30847122c6e683fb085e0eca185c625008e038c23042058c4a03ec0248db719b6011c07181050d521bb41028dd30c6a0c2a102c0fb01c6336c08286ab0e8e18940438021040a37341fd842309aa133c1ef83e9094e373c6e89117084a15ec1da4423840a37341fd8087024603ec66d804701c600842918423217a374421290790b0e0ed2211c2051b9a012407d84c3010e005405b8e69084605442948d94840b336c02480fb01c60414355874709861a9c31280870246011c00a8be71d3e108c81f8d290a5208146ca81512171108e05b8cdb1b6e006400a800d003e372416d82b7124a023c143906a8617372410bc2b70621021e66d808702a704bc02540879862054c07d8cdb01c600540068105061602dc06080c5017236546e88c9107fe021c0358dd3028a085c26f8dce842f34a40148021042e0e5c2118dcc89bf00641ecc441015d0c2e618815301f6038c66d8123008e008485383d909be104c18583e5201e3732185ccdb01f630c40a984df0826048c0718047214e0f640108dd30616404c6e6430b80420f6c1f1830b1b9d137e07181050d4e)))) (q (q (ReplayFast.packedGroup 6 0xe409880e3030e4224359800700063244357868f000201a402380211d1a148c0388dcd005a398c1ed83e71b9e375422083d30b02406a038c52300020184034844308ce104c21290eb1861013601c813101c6061c84486b3000e1abc347800100d2011c01080c91d1a149c6e980491b9a433424f8c3100e20eca024c02d07c6398a001c003000f05ac002ce3319b5000e05d80eb0866038c0c390890d661a74357868f026200e4000806100d2011c0108e8d0a46000c6e783d1096a374c2938be71ba2373421084668007148c039806100d2000c6e88467082602142148c30800701cc86140019c66011c0718019002a003466d8029000e375402480891ba60fb400280f51ac2013404c81450002374406e8e8b00d637341f8848b1b9e00f479390a7082605c487c4001800a02640a280891ba6336c000848b1b9a000c01e80371b9e32441f780cf21a9000e00c8cdb000a03d46b080990112374c000848b1b9a442402680071baa0fb40248029008e0084341868f0006018c06a90f1186201c620990ea8007336c0718019000a03d46b080990112374c000848b1b9a442402480071baa0fb4023804d0052398c353810305621a0c34786770d961a5c2438145002a003400f802100d63f1c1f78c311b9e01c40428083082608d41dc81dd1b6e0adc0e58dc9000603ec64880ad04a640bc6e082f9205a3d040ff40fb832e430a001c76f1b95000604c804d000a03d46b080071baa02246e983ed0092336c014804701c6006400f8001090205c40318c31220240f47e384131922373401b8e630d061a9c38281d7020d00060028099028a01340038dd50112374c1f6804919b6011c0718019002a00348538105007a00dc00080030d4e373c64886930e0e033c03583ef1b9a43b48814099809a001407a8d61000e37540448dd307da012466d804701c636540b580991ba2149c07d8dcd0916074475190a700be1894319803b1b92370417c832681f703d46b0816b07da011c07180fb214e00f401b8dcf192212fc85640fb8a4e00a4023801901f6018c1f78dcf078217646f940fb8a4e03d46b0816b07da00a4023802121e213bc2098c3100e20214348869520321cac6e7845708663fea04cccdb000a03d46b08d9502d601340038dd50112374c1f680490052011c071802101f630c4038811f07ee048434190a70d1e02648784121802a0034010803d006e373c648844101a60f44090806a823f013400280071baa02246e983ed0092336c02380e30042373424590a7007a373c1f88ffc81f7336c00280f51ac236540b5804d000e37540448dd307da012402380e30032036407d8dcd0916429c01e80371b9e0f6464840fb81b20812026c0b7000a0054006804d00d605146ca80c9017603048728dd0809b01340918dd0812318b426a404d80ce00640268c31016e420c64880bb1d823652026c0b70172138a002c0071baa02246e983ed0092336c02380e3004234a401c8091000a373424590a7009a129c2548dcf0147028c1f88dd1018a02fc6188c91088a3faa026c3ed0c5a0782002c0911a5200e40038dd50112374c1f6804919b600a402380e302a201346ca8005020a03ec3508dd10d5a054c3bd400587da05540a88039000a047a0aac0390052011c1fb8dd10192149c74d400587da00a4023802121e213bc20984211862374406085270a924064731870b0d221c9c3a1808508b6134c002856b0789047e24383ed02a200e4014804701c600846e783ef21de13bc2108c311ba203040f485270a92398c6e486ad0d4e1d0c08f810309a60b7415884cc82a300e4014804701c6008425384a91b9e0fbc1e880a3086610fc34390a71ba21c9c26290f10826115a026c019220e01346e783ef012234a401c80071baa02246e983ed0092336c014804701c600840f48dc902a2435405b80cf0d06429c648868f02a907a66e783ef07da00a402380e300422f445e7863303c2121c246848921e20edc29f81e9084237420f4c039018a152434286ad0eaa047c2ba857705be0b8c17285bf219d07860828ea109a101360488d290072001c6ea80891ba60fb40248cdb008e038c00c802103c2013480a86af0d5a1a8c0828fc7186215246e883f7084243c2026ccdb000e375402480891ba634a401c809103c20fb40148047003e0b740f981f1186207a464882051ba210d405f83c70e220132102c01921b507a600f80071baa0b740f980910112374c1f6804919b6038c0f48ef3099e0c7c1588feb020610cc350870b078d07a616e80070776007c0f441f1803e001c6ea82dd03e6024469480891ba6012466d820503f607c406280b91ba23244745826b02a2372c1708dc883e300e40f083ed0052011c0718019203219dc85386910e16121c1e3843303e243f2102c2dd012234a401c80071baa02246e983ed0092336c014804701c63bcc2678e8b063e374415880c51df507ce2a8855321e907c60378085082614c428541e187da00a402380e30042018c05b80d5019e40648538c3119221a440aad0f100de02662098084812334a401c80071baa02246e983ed0092336c014804701c6007c0488dcf095205546ca80991b9a078405b80d5019e037480c8677186232446e8869b0e161ab421a8ff1078e047c129855305ba419204cc0891ba612a40038dd507da012466d848b072e) (q (ReplayFast.packedGroup 6 0xd3c0aa4cf38f2a1e3c3c087491f251ce681f812a87f30fe439c4ccb86a61b2a649c15d0f0215e437a8be6985b05745f3cf5b06691dee5f3877b0f0e2aac3028b3908ea2ef45418309051e25340808c2d0dbe0afc1aa85b9146530b632287491f261c1a5f3cbe71595080610f820097cf1e1c55586170c0a274459c8bd186e20a4c32384751763057c3ce8501171f16942d087150f091dee3bd8b4e8f3b0dc4149815f0af11e1e59c894d0f0e11d45658b8f06da0e143ce8a6513a22d442e7815b0c262ec432a4bbd86be38c23c3cb39129a05745de87870b562d2c24b8bcf8b6e2be25c7c7870cae2d442d58b8e977b1e1c2d88b468aeb0d3c11785748d9f06b4181423f84ee2dc4367823e9777197c5a84bb981020e943ae87170da2390c20f85610aca11241de4bb188d613f2185c29106920c340e9830a971f197c5a549f1874a4184721498f9c0e1d623c3c787169d249622485e48f0f19643bd878716a21e761c38aca8f0f19645a8836d1cb2299459c89d10462057c7d287531cf60cc41a9894c8dab103436a477b8cb2195c5a8476f89121db62dd836a8ed71d247d247558a761d4670f874e8e8f0dd45c746ff85260b8423986ff0e691d0e0b58cec878700cc01882d88287050c1e1473b9b2e34ac0c68c928c4f14ec37b86f50eba1e0431385428dff191c37986fe8e5711ac73646ff8dfe1dfa388c15f09a11c0e1af87028e1b05f460447078c2e4162381c3891c611a5630283a51e021a5216fc47505bd169e23985a68e0330846d384171b491a9635287268d970a4c30486ca8aeb15d419946ff8b4617dc19646cb88e61b2a376c15f02b22602373c34506820a7c1b545bd8232188c7e681a08a97152c2de46d58ba21dc2365c6230f551b1602180450ac51ade30b8fe28d6b07040fe46b3805a009c20f409f813e3a440d546b19c6a06aa357c029005a124a356c15f09f11aae02f908a8d5338cc089469d8042008c75f4099889e02622fdd05b1f59123e24787330bf51a561d2904682d305b43c14001800205ac0bb8d61186201dc0b4469382ba1342348c7491c0e4212344c6bd03011a1e03380650b35110606b84408d0b13447b28184828b0514268467f8e92140233bc6f50c6714042d087808b7f0574505455784be1b542ab41d9854207620fbc4750b8a08c432384d103ee17bc2fb85788b4f131c24845798c8e1d343a987811cf6168c19a4549877e3c640eb41f7881215220e3c1f7038d15de0ac815f12fd15d62fb87708ac30204120455380ca017c14045499c9213422a2c227050114e60b98d4a8a6f0a7c1ae83428a6b0d7471844f988ea103428044ef80c2017c19344ed87120d02271cbbd176215a45dc44df8ade2eea268c475099f102428044cd82f205ec5f744bf81ae025225cc227064d125e306856f08ea0e94204854320be1402246c57b0abd12261c2906288c311846ca4483803a3952240cd4902ea3072230cc3102da358222dc54f07de0e642d983b288af392428040db81b606ca220c229051510960318e7084db09b4737827288470aac1d4834488070c9c16b43f98eca15621fbc4090b4e1dc473d874f0f250fc61d480ee87c319f427f43d980ee024a077c29f07b203bc7008fe905a90f6614f904b03be0194111811105a90f1e7868342878703b409343c18526057c23c87151ecd0ef613a85e48773181c2a241d983b2071a1dbc40d0cfe3de21d6d0330753006c00f8162874f1024789439b84ee08b43b58240864b02041aa8c2c8627159c378430f85220d2c7aa430d85220d24828430b8c1e1bdc37a875d0dc2151431782bc85ff17447ca41e18276078217cc04507350b962048cf285c3188c7c542df8c1a399a0aac29302a9081e1038fdc84c3198c7e9420586923f6a0f9c3571fa907c62218e7e8217042c18741ef844613b20f4c16d2145077618a82fe83af17243c341d581723fc203ac0752175074610c904e83970fbc79d41bf87de38f20d6c0331b05055611783730659038e15180e282a705dc672415182ba13fa0a2ce7d0665048e23586548243089c3a8411f85ea38da08dc14d2005045e06c8094820b3cd42c8409d8312027207dc1d5021103d61148e0a81d7053c80140e38542009206ec44301a6119a067c4090831028e2d2859f0e421d9421b85d90aa90266202841881133ca41478f74810b018c81040738b8a0982038c5150a2e27c2026c3511271012e1a5832e808f022c03d4007877e159c3ce4005825e401a001c4bf024d00060258001025e0012000c04d1b92000c253800100d201940038dd3221a189408b8061008e038c00c8071043e08946e08ef31b6e38cc07e81bf19b6358415b830d0dce1ab40f7811b03263242038c003009a129c000806900ca001c6e986392219013600184a7000201a403280071ba60184010821d045638cc6e08dd519b603f46b0804d1b9e15842a98071037a36540b5895080e3358466d8dd50a6a14cc6ca8dd10bca05ac2ec898e809b157c1ea40078906000c2548dcf0042000403484a707a210fc6e883e92162324421980a30072045c02380e303263f8434d86b10d0e046c0158db704460864779400380063654000806500c206ca001c48301c6061c84486ad0d82000c6488007009a37440388443018230c409881ad0a46000403080690852119a038c04d1ba2) (ReplayFast.packedGroup 6 0x15e42804bd186a6385a4bdc62317a1124e23a83a5092517ee1d285fb12f50fe61fc84ae8e2b190c14987151c8d2f1e32d8b628a93187c2a44bb38ace37823bfc77f1bf92e8e3348b4c8877171404d878708a210ea0fac5630aba41bc0fa859a96ff1d3c3908f88924b1144767877f9daa3da2091c1230ef11dce2b5856717651cc6272863a846f08dc20e470f9bfa1d3c38b8409074a3df416f470787e60f5235bc15b1e09185e04082e48c0b0a3c308877e899740fc09243bd8812020420d83e31f590af606b828a848b25cc1d285fa82ab185c1de8b2712b209145b6815515ae0af407f8101151a0a7c16c81c90b622d6c265897b0e1d132e3988758857b0ef41228b6d02aa2b5c15e84cb164e2d1423a87310c0a1cb424985b70d6d132e4ac824516da2a341aa840a857b0ef45938b4508ea191430b8605048a2db40aa8ad70c4a0b74265872d057a1cc41908a8d17ae1c1a398c749168a2c9c2db8b0509a2055c7df42bd877a185c1228b6d02aa2b5c1838773053e0b4c0e482bd0e1f16dc58242bd8e621d74593897b0579132e1de8b2708ea18141228b6d0922124c2658b510a0e1ade58283a50579185e1de8b270c0a25641228b6d02aa2b5c30b862505ba0d1c1af83210ee62a3414781011f7a1b7c5a2864508ea1c3c3548bc68a830f641a144498032017c087441f8a122c121dec24516da14145d142bd8b622d6a122c9590d6e18040aa8ad7057a0a7c2d68b050b5e28fc1ad864d0f2e1d7438b86d1048a16a45ad8973164e3ea459b8f71168909165bf8565010209142a0841d083e169422483bd0ac1091604082451bf209d42d2892508352ec623c8e6c819f0f941f480ce857b2a343b98601057a16bc51f42bd86b20a3c7c087950dc20af40e98b7f8b522d6a0aac15516fe2db43008bb1147e37044ee4bb182aa2dfc5b686650b5e2d9a5bfc15516fe2e8e5a885ab12c52e5e389874909fd2dfe0aa832d0a0a2c9a5bac0e5214d27c6204877093170d34546497b8c1a3e824b9c60d1c8507be0e181ee8113182c04446ff88124172365c40908351ade3328b66891f0d3c5b6840b8b7228fa196c32d0816199c3bd8155168a252c1a9851516523e7c365432d8c2e18142058bd1065a0a4c48189c706a6262a205c32d090e142c247840b12e6273c28a86ff1651123e247840b069e2d0c2dc8a30891f252c205c6050c2e0a4c32384750816123c0ae897b1f49123e30b86b6881711d44b986170526191c4f8848f0816253c2d8895693e30cb44f8834f14520cb42dc8b0293e30cb44a1498b88ea0516323815d0d263c940a24973865a055430b82930c8e2d145b68b0508ea16c42478b5a8ee70c24546448f8c0a14ec24783a50ee5258e3358b6691c711d4679864c8d6f18145e88902865b1adc19688e30cce16dc5a148e391c6181430b829308ea1bcc481840b9f3e102a471c6b7065a199c4b946b7931627c447186050a2a252c59489cf06a611cc1b886b691c7185c30284750de6199428a88e3139a145c4b149f182aa2d1430281550c2e11d437989dc9317141c5a186050c2e11d437989da8b471d343a987811cf6168c199497b8e9a1d4c3c08e7b0b461d5a4b9c1550b6e2db237fc3710c0a185c37f496388e60a4c32386f313923b3c3a687810a7616a44e948e393ae1bcc59f445b83a2116a22ac4551cc9237e02d80330062016419382da910b1a046fc47a385260dc47aa443b88761b6639186d88e572a1c529827714351bce1b88bb08cef0a4c75e463387320ed2313c6f31cae2f9a025c15d009515ce323822f0ee1102e0ae840a82ab055432c8b430cc22d3c1b986171c1615cc73d8e1f0f462cd42898df28ae7055432c89570cbe2d9469585af1479102e323860508ea19da203cf090ca907363958dd082ab055432f85ab110a254a0aac5b10cbe19842d585b90b6e2d2c51c85050cbe055437c867d039a2e5c4b98dd716e907360aa865f0526191c30281cd12f6262c4b184750c4d073630281550df219f437a86170526191c319860502aa1bd439786f70e2e1d7432f866116fe237c5d188e3074a19ec6e680811c8627c40e68407083a107c2b9840a9c6b06fc2604e1f9cf61e8c37c867d08f219542ce85009c172d0c0ae89569be7374458b4dd782ba39326eac15d099d1dce3b9862d1e85189e1d286268c6711d40ae86329ba7167c32a4dd18b9a19526e6c22f1b9a34aa6e7cc371b4205b46b54dcd8d0215826e4c53d20221bc2649c7650de1123e29d83a5091d1e1e13b8eac8ef71e1c1968aaa8eab026c7c4432d96720cb42d88b470c0a1d5457c82df1bfa18b47a247558b6e0cb65a7832d0ef63fd45a8838913a229946498af90cca2d2c59c84090eaa2cac6e48e3f0e691d563208519161a16a42d78ecf168e1d545194c93969e19942d68b4a865b373456582930c8e185c3bd836d0c0a16c45a3853b129a2ce423a8c92848308c41a7808104ee0cb434082409b9b2b2c3bd836d0c0a2d3c4a683530d6e11d459c4c2d9fea2d4233bc5790cee30b223bc2311b8d102e23b80cb080a102c339872508b11df6703877c940b057450242bf82020d2c15f4dcb85260cd24f8c60513e1372630b84c71edd2ec614986451761371e6d2832c9b830d4473c8da59cea19323b5cfbb02b61dac3c745a78c0a169a6c1c371061d1a5626386949a57))) (q (q (ReplayFast.packedGroup 6 0x1e563ca8f80902f205c30481bd1df6209442a85a91f0a16b443d88050f822ee442e48178c123bec2d78dc710091f3e1478c228f1704043e747158f8a040441e46ad874a3b4211bc81f0b62205a0dec237037a16e440241bd846e1ab40de885d0a0e21d433185ad110506f60de87150f1621320dec2370b6221ec0de83470f82383c1a788391d9a21523c5c1bd046e16c443d878b1d723b4a38acef310aa08bc0de82370b6221ec306853b0d5a187438a847510e13bce0de82370b6221ec7c48ed39072383c3e04237837a1e2c35688911df618242d785a9100a21ec2d6885d074a3b4441c8eb9109a371c42a8ecd068e08dc3e04dc786e60d446e34ed19f023aac6fa41bd8d5a3e2c0de850510ea198c60cc5ab110506f63c58f8b006a00c485781bd0d5a0164019805b1832139475985030bfa18ec70e834711223bec435885d10e216a47b8860710f5361e3038f7082d300c40178d871d8a331c018802f02d106f67c5878b0d5a06f4448865b0cba3b4476984e511ce16a44744ed39da21ab40de88910f1618dc43d85871df53b460de88910f1600d401890af1d72181c768850310e21f04435885d10720d647b84ed18d5a06f460cceb5112106f63568505037a198c43a41bd8f1614142848035006242bc75c805900ae3a4c41c88830b5e20140de81d310ea00bc019886b10ba21c43e084790102185c2958c1896eb00e45ba4e738afa18da3c5c6ad1dea2244739888910ba1e2c35685071de53a4e2d8887a9ce722443c58f8b111216c443d8d2b10e11e2e35688890cb222442828e7283733ebc15281b903f21e2a739c8890d5a198443a48d791c215bc46b4c238a763a4a192c1d306491ab635688950fca308c32b836d07120e2c3e08855109a0d4c1498f6d10e1385e6678c2702e2355a6c3c031005e3b4a611cc2310ea14144484c2380b2015c29181b5005e0034005805d11221f040d3850910e2058c42e815b1846302420b80811aaa20142d7846e9a2739cc2d28ade91bf057c30083a68c6718cc46f4c7b9b0e0ae46d047d78bfa12923e6c7cd0fae1f140af84091c2d1f7e6a78c7b1a251ab676886ad11291f1e83a84fc8d5b017402c805b00ae219c43886ad0f77142c2db850c8d5b195c28a851706da0e241c587df0f5a1f2c3e387bd0f761ab44bd811905d21d323efc7df1f4a1d343f2886b10aa21347c9c97b02320ba23efc15d02b61f7a619c3a5010230ca7c4c35f1d993b46768889497e32fc4663816d19693b467688f891f17016402b805b00ba219a7c4c88910aa3964196884c9f0b0d747664bb3889e2eca7bec101195d18ce14e83c287df0fbc3194a7194e23de61bc8a589eeb12642ff493b927619ac49c4dc98c4237227b9ca8b0cb22a22313c61d0526189a7b3c0c120563ed47b34e6387ba398a7b7d0e302111a0e341868f1ecf05b487540e782d6039c8534f5b8bb63d6a6c8c22b1b213d6e3178b629eb318b45b14b75825e2dd271cc3510c99052e0a58e389eab12842864eff84c23bfa7a7c14b01aa06f208bc429022d3c8e1138269063e3f5c1c68f230a6d3d2e43d8b7110091bb601f804304e516fe37685bf1221371e149822f1b8d37de7038df6864f019c03483269e8f019c034831e9e4f2d9c7938b5082ab05545b54e3d95ae38f45b6436f86de2ada4c7cb71131e0c327a2d0d30119262e4c58ad69e87087c0fe4f3b82b62d1279ac1a712b13c9e3348b6c9e4b018c03085949e33445c2234ead8cd63ab2789c22103bd08fe116823e9e132db45b3866516d52f1e32c8bc6985b3c246168b4c9e133c245b4865d16d53c267fa8ff29e0f1dec58e4f05881210345784e1f9c3e1e7a780ca6304ee28c277fcb4b0cb62d3a77dc65b11053bd632c88889de719843bd88be8f6b0d5c1ad87b49d8311ec7c84ebf89b218da2c7c58d0b1e01aa22ec045007e117275ec57d0ab921a65688ad50cca2b4a3fdc0330ff5116e2bd845a90cf219c434806a813f05dc037809e9d7716bc04a40ed81da3e12756c66316d5012e148804a9d4f0d3c7a742639d4e393a12ec2630b3e097212fc5cb04bd3aa61ad864c85db0dc41764ea3881a2ec476a843c9c3f395c839462788f2387c31383350f3e374a750c78f0e92133a74fc2910c16371a748c61b0ca9393e30f8e4e9d1f186432a4e8d88ea3d1a6f7c2311ef23aec6f74e8b86a208bc37c879902ba19342f683329cff181c3264e798a76191c117868c84bf0dbc33b81ed1d76097a73ac22503bd39be3a48ded09fe13f42ce85f10ca9393e2e48e4e9ca3044c8488fc88d170de432a43238b920efc29e868b0646394438e901d03ad05560aa8ab68807016c019803100b2100a22dc55d08b6157a734cac7065a2a9a733c1a71295399628a8b348dab191c36a4adf82be2b7c72ac5f909f9391e23c815f0a01390e28b8b068343068428046d582be103436a86f70e9e1b742fc850083431d4c35f81a09927324c3a74b7f81362dfc767467b845a05641a7867a9c7f05641994e3d86a62562705c3751dfd2ee61168bb886fb0ddc1be8a9a9be70dfc5544dd78cb2276a6e6c08104891ca609f80c90e5134ae6fe82df0e9e18b43ae897299e7122455a467b86ea0cc211bcfbb177219ec3cb8717046d2ee67dd8bb90f2d08de2d2823697730d6c5dc4be7845a0c8a36ac2310da92f5e34c8ece8af3) (ReplayFast.packedGroup 6 0x22242d481fc801b131c1a880031d72002c019803510f6153c2d4857b04be220a005c237112a3b1c11f8059001a04940018057006200cc70081b3001606f4056829f0806016c00781fb06ba00bc41288050f8221343f2827711063b2437f887d010207b45ef8c1b031a2ffa11fc003037a00c40198e0106ba370c02c8057001602b40d9823f0a2e20943e087e510c2026c63a8031005e2f840bb8c48847f000c02b8059006200cc70081b3037a0d746e188250f8221343f2887506f6069c6cb8339082907d6604805d97f606345ed4007845a0d3c2b086810ced000e003889100ba21742dd8805037a209441c83570b7608fc2b285b3037a015c02d8003051207d4003800f0066090413b887b0ace074c43e8db70abe195c1b2838703f508fe02e88390006001c448885d0b7620141ab85b3047d07f644180070cca2242058c60b069a11da02ec1fd10c2207c2e8840500ae017400181fd082611a400581bd016220e4003803100660c041858c87189a0ae415d84390e3a19e432688908617026c3f24301889e0906001888283fb08dc44a80031106131c28b866910e905a63348f9c802306440cc8d0c800720e411b889500b601640b48329098e000c2d4887a80072224001805b00ba14fc2cb81fd10aa06f4007801100ba199c76388750a2e15a483741fd837a20941a682311f3e3a7a001c5a910f6000c42a8f9f0b5e0c2c40240038b5221ec0de8059001a003c02d81fd10fa157c2ae81fb070e0a94001830083fb06f4412800f00b615440fe84f5109a0c2412045698a2a0f4227ac3871d6d131e003889082d3001c44881690b5221ec37f85af00b2015c02d805d0d5a219a0b4c6ff02d2016c2d48ee30b5e159440287091e9506ee18681d31bed05a6209800700b2015c006800b03ea3b1c2d78ea506ca131c0dd816102d21f02263c65706da001c018800b006a3acc865853102d21eb43e687bc87873b242be8ec30cad09060f68db2800f001c41c85b9100a207c32783c303ea195c1b685b7051a00c40198e010b56220c42e885504821f02003c2b1098e015c02e80070b5616dc23781bd00b616e414285b10066209443d8883100a21740e982770ee1131e02b85ab037a016c2dc8285000e20cc47487151029097e0de8825100a09dc12f449782ee05ac605448582be11e43e3425f837a209443e8855109a08c412f423f837a209443d8839100a08fc4414415806200bc765424583ea06f45ae41f5846e2252003c5ab1d2607d428385050b6208dc02b801100b6017400388cb113a231c28b8245116e11a446183d30b2a113c2b387631bca0efc45d4007846e225474981f50a0e14142d881bd00b6017428b82450b2a18dc2618415000e20ac16f8830882b226416f88b8800f016c2d8805d0a0a09142ca80570a0e145c2348e93006a174400388a311c2236c1d28bb2848b145c0de800d001e004402e86570a2a12141e885ff20de0bec2b1400788ea07d474985070b62016c02e85950c6e1d8c26182df115e228400388aa83eb3a4c2d881bd00b2015c02d805d03ea20dc3d985ab0b360914283882a848b06f42d5883510620914282882c848b15bc0188035092e09141d2817119ed07d62d585b903ea1f545b185051192016c0de8057050a206c13b84150a0e22c220ac02f006a30ca0fac1f500b2015c02d805d0a0a219a0fac237112a141c0fa83a510b907d62dc805b0b5601742d8859b0a0e121c02c80350a2a13d40fa88d7082a233a0fac47503ea1f4c3e286950f9507d602e848700b213d40fa84c711a62284406856f1b9907d602d805d0b62166c01a8de303ea15bc2b488f4882b131c6f143f78c8a0fda0fac5b1037a003c008805d0a2e14541e885ab03e908de20a823711211bfe2d6885c846f08dc60c437d869e074c442830c846f06f441284151122198c32f86ff046e16e44448875100a141c7c48eb910ba2154426837d0f820a4c12046ff8ba606f402b805b051108de33187150b72198c20a8031006a08dc3ff88150a0a141c307880b0f62202408083a519ba176c2ef86ff10211c562d885d300ae00c40178033006a017413b871511ce21140e98c2b1b72334c3c5846f114e105c6dd478b8a121e2c45f47158b6200bc01a85050a0e1c543ca81d3107e1edc619883c8f2b00c401788470fa22304454810101022fb238ac031005e00cc01a8c2b1b72334c38a80810f2a1f4238ac71511391e561d280810f911dc62298dba8c8704042d344159df6205c02c805700b601744338c23082a3bd42d48eb5006a00c48578eb30bfa0f0c43d887110d60d1c6c344158cb2308c0de8031006a2f5c3b885a90b5e105441187fd106e0d5c857882e882b196402c8057006200d402d805d082a1ffc42490af10821ed47b88842882b20142e786590c86016402b8031006a016c02e822d06ae105447890af11a23dc4743441586ae14ec20a47719846205c32181bd105a20fc2e785a9118216bc29d880b045a0d5c20ac1d30e1237d47c087970da210543b847098e121e5220ac41504852f5e303860b17ad20be4178f711061308e40b805900ae016c02e886710ba140c75a4bd78b52211a5dcc60917ad205e77d8817109a3bd475c88390b5221ec2d685af10ba1ab63568804903f06f44124817902e18743218efb10e220e42d48475051e21ec2d78c23100a)) (q (ReplayFast.packedGroup 6 0x2f605e8c808b331664362806a901731cc404c18d1a152016293871e8383010c0e046b18cd2224a084c1370d620422401c66514750706071802503820b623ffc13b025e346a3fec131027e32aa3f2ca3304ee29923f1c0d908dd1f562ef8cf88fa733445ba8d1c810f0f8c04347d1984e05d46ab42cb859617fa25ec4bd0e71085e10882168f9b0e041bf8a568f972434040899c8f071edc0bd87828f9302047d6456f8ade263a3e2c7ad11fe1f0663c8d4d032634423dfcfd912451ef60b9817517d11ede7628bf08f6b34146a7818d18d91ece3d981970316065462947b38fbe06240c38c5c8f6324d4481815f12951eb64d28a83034e248a3cac39d01c51e2e2d589528f0b0ebc012477784a60e323b8c29f12691d7e4a6866912ad162e335894c8b1318e42c4858b00d5194e23c8f171761189e3088f9a89a7057c31344c78c121a64263865b08ea18247678fa509f6056c2ce864d0f1e37b42f98e9109a63c142d68b1289a719244a489510a2619446168e771dfd131e3048653098e0a341bc837f06da19343c787491f4a055c0ad875f09a60d1454d475f8702247a269cfaf126912a609a84a909a5130e03c827083c3050c26180ec81cb12a407281e08eaf319c6a4818d19fd1cce227861686470c3c6fd8e908147028c19142af80360aba1edc15d0f8d008617c802107a9095e6408d8f04ae366a073cd2f1a8234fc65480c7007a0f6c07345bf8b7e2712396cd7f0a56355a394c4530c2d1c7e1f484d481a30344035471d8e36241c50289c08e371c6c49c815b15c91c6e0ac815f12f11a4e27490be855f006415745d7810208bc204869302ba0c063a787530e2e1b4473d841b0ac2175c18047198086087c0354689834e3e9c0ad86890ea51a461478dc88b9f0a4423a815d0d22173a1f0cfcf20ad05fe0ae834b07c205fa0e1c1c303c506ee148834903751c5614987c68e1308bc6e546ff84ca281a003c277000d1b7e229844d12d91b2e4c2895f089e25aa364c293045e1e1235cc6810ead1ad635a85df0bb6360235acd650bb235a21bbc34f0d690dbe1bb836e8043008401182ae8d6b08bc1fb46af8b8e18644b987591bda19520d6c1dd035a3a72356c2a103bd02d605a80b3003601840fd46a7862a18e234ac44f0efd1a2e08c81a08d07017c18f467782fa307a319d06f0abe0fbc80b84a488af07ec10e821f0c710e1638c841884db020434241f98c8a115a0dcc38503f23ebc0dc826d00f209ca2fdc0671ead169e112822b05ad118e23180a9088d07a611d81e88b07089c11182508987427c090908c866b2bfc13b8a5a85bf051c79582de8663169c70981790e8d09863a787531cf60c0211fc29302ba0cd20bfc15d066100be130864f04c216ac33186f90b6216e42db8aff1472254c04084c315a208fc73786b90e261b2c295818302fe0d5407f8a87005e3d4c11183ad03bd130e0ae8ea68957160c76c43318f421be419785f90661098613085230ca230b2130c5fb0c6612ac32e82610afa2c9475f8b34895718cc3d0861b08f219542ce87770e9a1cdc1308ebd0afa0eec31b84c3095518ce32e87a10be62d82306c64f0a1917ee24385230a1a148c70145f38b8e3a3a198c7c7066217cc6e945cf8e5a1b7c3088101057e4154248421984321ad22c7c64513e115a62b48878840f173c103886e8aeb13747774207804e00a43df820710f217ec2ba885b0b1e1c6c35e818502b61f8a2bac20710f217ec28188650c123cf42ba45fb8f7e0d6c2da8802840f181c103875f0e321ccc2c7857510b6140c432456b805600a42b545698ad239fa2e7c88f0b9e141443245cf8a0e216c4378027005617ec2d888788b2f182c7b8458f804e00b47d6457588ea1aba2b5c72f0dc21abc2fc82c08ad33aac103c02b005a181c2a34103840e0ae436486a70205000e001858e81c7000c071456780063b7a143c003050d15560018e20804b000c012406b800601aa2a8c5cf0245152602881b28a7f026c0d04209841208546e244f987d21ca227ac15d17a1131e32088e2800305e4000439b8b8a0e6a15dc03d0575124e3228e8c86fb08bc1be40b1852202c2247c0d11e4511de3208be688d30dd46f741238c36048a233c353091d10563048e0a88070e047bc43c18b9a1a2a1dbc60d09250eae2e4854886cb19844b142bf8c220afa081c12f020506e61c281b8813b02ec04e40d581aa386a0dec47b03790ca632383c0861719141db43018c8e15d2044c64101110afe14882be85e718447de410381ca040a15dc0c91cc50a261ad8357125502ae055835b06b2286a12fc3530f4509167b08fbf06be3fbc13c42418b6e2bfa11fc15b13ad08de71680de83fb181c2a141f38322066468c41bd808a010426c84c0828f37f482f89728067053c0194125896e3d8a07cc14701f20bcc2654121853a3ea207ac46d0b5a119a06fc14f1eea400a056c0270d0502ae0f9892280ef0e5c1ed83aa80b7193c6ee405980ee058a02bc6150b860efc2b585550e3e10da01ac47f02c500ce2509002806302ac03d402f86be3802007c00300d604841148638801b000c06f80f5024218e2005cf691daa13e2001c00f000618cc1a3800b10aa06f44128231098e0034303864d0f1e1d24703887115be1f92007c0031d72002c122400d8016215400685b510f50036402800d10f6) (ReplayFast.packedGroup 6 0x17fc81a811f036e146c21f86b50f62210435a824907f9027631c84e909ce139424380c90ba60314811822701a203ec2508495093e036c05c86df058a0524287851b0cae16e42198f5f0bfe4364141885d1dc607bc12982b11206084c097809f107a04dc08486a10d2e027410684de813f084c42e83e30bb2093c09b852b013e152c4c181cf122d093e12787d2858b0b142ff463d9e160b1c06f454f81ae003a062c63909ce13942e98495093e03143f180dd015a119403086570bfe436403d87951dc5031627280c9094206dc0a4850f0a3616e404380c521ba024c223801d0e0d03160db86df1205021e42086b5030e021c2ef80c4810f210440885db010d14ce0248822858b16d42a782c504463cfa1fec16f02d633ba124c5d910f1032632780c88413241c335890c81930324296881683530ff429985fb09ed04c63328956807300e4098813d1a4d032629680c8825f31f43ef8189030e317a07dc0d72132003a024c7570092220c442880a81cf092425f40c990fa142a056c3fd08dd021e3ea86b4807300ec29580391abe358c6ad8211019100e601d80bb030e1ed401c8d231a4e18f410580ac804f04bc01385df109a361460e8d491b26366410880868093177c3ab4005825e02ec00285df0412012465d8d6d01f63572024c18701cd00160d48005009122160c481870bbe318a441c5df10791d5e3ab88830312061c62b488398ea064c686487d89ca193c287483d9a3232040c98d548fab061c6a245dd907a17743ea487b938e114c4e848798d6a2104438816b0bb633e243ac6e706d121c66b28cdf02d6366a420cdb11081076e0ed8e9c83f740cc0fd456f9202243447e88ff0ade24220cacdad1a3206546aa486f987a05dc678485b90de216c5f6817b19b521be6ca8c1d02fa330a430ca7514fa29cc1968a8890b705dc0bc8c308a830a7c2a048458e3209ac07046cb82ca1b7a2b6c56d108a32fa24bc6cb092e05b45f6484582ee305a3dec16b02ee304a3dbc6ad05a91e163c2820e8d5b1ab416d478386720da23bec91304ee247a3b9c9d90cca276a3acc84910de113c4fa470d85420b5a0a4c149217d1b7e3c187b70f7a1c3465746cb892e32c2363cc0d02ee32ca351c9bd06a6276a307c9bd034e2b2a2b8c17902f62fd226fc4df0a9515b60b5816d17f10b2606f82c91f9d150e11480d089bf15c42b6898888ab0d2c1ac8ad487bb33ac0b58d74825f2114097439d8ba61b2c36f845112b50aee6688c2902e2356215cc17118490ade29d853d175d0ad61bc8eb083f73edc27681fa8567297413b8a2a8443183c2a1877d0eb1083e0128287073907a668a8b168187216c6608cc50566331a014c0c3005233ac15b8dbe818700a415a82b319b100b63b984df175900a66de8ce70572376a013c029005a009c5f940bb8176030a024c86110e21b0c363868f0d46042443a822117ea07a466c403987ba0f8c69e4005908a21c40d486c7000a00e410a820f1a3d00e6422887100920aec2298d09194e3d9c6014005908a06a436186a30072001443a8455009121d610a820f19a904be0978ca102663312437c84913c91006200859b020a01941f940cb8b2621ba05dc0c70175030e05d80cb01863092438c0290056009c5f5486f810a39c427b486b867617fa433c9a104ee266a3d9c45108a62bc211ccc85047234721f9c3f31d3108e60cc8dae832306443d941038206366c6c582391b4d0f4e34e83d290c304c409e8d34835706546a64109a0560014685404999ae21140d586c30d8e1a8c15d8109007200140248cf4821321140d586c30d460424653485d807221723efcc6f031a341a064c02d0192218201dc03900751ece3ef87b318ca066467d4109a056042468082b719f9211609b884490cb0cdc2ff40bd819602f2081cd19199a369c6c581031b1d070e0e185fe90c30f8c74d40fb84220adc07d403b807a00ec692485d807600dc62a421b8086086c035485b98f60ad415b8d88813f30bc6448d21031a027a42ac4790de521366618cb1030e328a408cd9b1aca061c69747b5983a061c600463d9a5a105c69742138c7a204204ecd81013a3272106c213041a36d22a5c0292135091e123854a825f04e409b812f1a1d07563bb81d481a300fc06840b7816e02e401f806a8c7b18f40c48187188518f66508193188d06463d987b50322063c628422199760aec65c40c58bb234ca060c221044e0b6a05fc31b0c7902ee05d80c1019230d205dcc1d018a366a05cc0bb017e02e2424c45308a2277a423c847190102fe06280bf17b902e661280b9190102ee06080c901762f8a17cc2f9088d211e0f98dac908b04f40988ca490871ac403548419b3617646cf483f826e3dba41ecce30bb2337a41cc221044e0b5a048c3ed012120de449865b112d20d65678ac303ae2b1a194c669168e2b2c59c882316562aac29d86070c460ca240bc817106719945d148258ba62092418c22f0f1920be4d08a6314c229a41d58a5c87330fec1cc83ef0af60f4a40ac5d310291ac63588876905b28ec13b8a6c8f2b11bc21f804f0f2920ae6668ca9031a3132414c0a901c120967848bc70cbe2da2403c82904ee201a411c9d10cd2276a40fc5d310373bfc7934817969e19ac5b448159df219a43f247ff826e1ffa07dc13901f520466228caf031a327a406c44f1619))))) (q (q (q (ReplayFast.packedGroup 6 0x18e623c853d0111183630583a68b47191c2d145fb88f237522eec4790f5505c607f818481f703ec0b845b38b6605bc0b98cd08b6732fc0bc8d588b132d345dd8b4a87fb35e41fe8daa8b0b0574091458395960d3c519456b86a63ee22afc7e5169505c66628c1f02e2352a062c0c51695100640b84008ab7073c3ff8cce889b0314226454fa0a61ce2226cb13089a2bfa293c2a506890b2e2fd904484a30b2c12840479e8e17ec023846e88db019c02f846c832b149c0ca42b590920ad2299c5290a650be62be82f881eb3ab407a454b86f22b022a1c5251a3114ce2928d5485fb03dc17e812a8a4f149c0c581871a75149e6bd818f1a1513e60c4818718b513a62958d7e809b0134274835b06a62892274ca4b069e2ba2026c987009a245a273c37906fe2a7a26fc35b1431134e51a83a5145108167ec8205143512a614e83150d9e2e2a24fc35915050b6e18e82da892b02ac4ab8a3d06aa2a2a05bc495016e288c1ad8ad4892b24d4489835112ad000e0018636891b3ec478d444595a2057459f436596c62ac41848a8681eb0d945b140d381a603d2215cd0118d206346a544038b021572200c16916c90ca676e8190863f1a6427e430b86f22b5216dc31b00d50b1613289d68573040434442b593d211344fc42a98cd62552153d0ab16a109a6432836684cf099c2b1424f86ea3db2124c2210c9e205a123c66b13b108a61138c7f1a2e064c6a94227844e31c40c68d08844f06240c38c6084431364306405d82d60172084c15f0211087e7838b4c843b149c27c421786e6134a106c13f1009082609c821683f7178c12341ef87be12a20f2c3710d91031e308856a817b031c05e41cf826e1ff20e2c5d10615070e1bd878880231cec0088c57031e31d20ddc2b5156d06a6538840306ea2b5a062c7b3018905264ac8663129904c60ac815b15cd047e58186651601042623a87c680bb05dc02e40b192ae248c48f80b11269040e4a180fd889e251207dc6c702da05ac5f740e38c161a4206ec0d10bbe0082068c0d119761ef46aa40d181a21ef40b68bf481a30ae466640c39e9a059205bc34f06a628f2056cc9b031a34e2053cb250cca2c8a04ecc05031a2f8a002c657000a027407e816506763cdc2ff409d8cae001424a809c813f19a4555409d90d60592023c061063d009e4378dac800b14b40024021892e3b2a007c5b71045001601385b7000a1432006c8410d6a21e40b585dc800b034425080270a36001421f800d0852117c284800f05460a8414f829d16ba00c43588784801f13a42738509001e18e418d8842801f1c642d3856308550036013851b000a110c21f865709d2117c0da8509001e3b1c1b3800d08521b7a006c4e70a1200343588566801b13a427386390e32240c34985091d8e0d9c72c84e909ce0c0c15482a70d621e1402387bf001a205404e400f89d2117c0da836d0a123d8c3b684290dbe008418f85b30b06003c72d87bf0652255a007c5090eda1b7c007402189d2139c31c87190ba614243b681b50dbe008413782290b760a2a010cf6309d206d4007cb5d12060eb41a185d3055a16ec07d807b0eae201c3c24005800a06dc27484e7004e14242e980211cb2429400780ad1045008600284e909ce146c81e8447008a153c002903d004e14240db8f630a65001606e81b709d2139c32b80270a3610cc28484870ba61b7c80281490b76001415882791f060a845ae8031004203041348e37016e0a2c02785b301c6077c3db83af0c6a208c064809f025d008636f8829004218d418d80870f5e01aa010c63905b608943fd8e8900d50016013851b0b76195c802814901ba06dc27484e70ba6008472c828305de18e42b282fb054e0aa47638e590dbe18941b68487018600fc2228785014e01ac2c485bb044a240c3df8005073e247c49189350442253a010c149036e037436f84e9004218d478d80871205008632b8027200a052414681b701ba1b7c27484e706da146c2848639004211142a181030b761efc481894b12ae3db449a41038dbe18942438e5b075a16ec8218f430b66078c481849f000900862e98447004203ec061c0491205008631c8d8d004216ec24681e50f7e1f1406183291db503ee72d85bb0505037632b80270a12401419b85bb06d1036e356804701c503460138509102d032e56a86691595032641e80c903122022064cc73030e318a062c80d15f102b60a48048813b32446b081931a51003e06b8e4b00a6003a013c52d004e142a042c1191a15009e01384a1010a14b477385d30352143c10485b10b7210040658149010d02162968ee7010a032436f80950b72205a01cc2691c7500a60988954804f03242e984e509ce13a404e8635036e009c81180fb0a8608a40a484a1092a1b7c0db85d30a1e16c42dc82830f6e396c0e187bf0f8a030c014852b1299009e272809d09d2139c24384a1092a127c0db86350192174c28d86570a1e0db42d885b9029217fc06280270fc60374056843f00f601843ca903703f61efc3e2894f126a06ec4894027836e18944818049088a009c7e185850ac6211417d81c4804f174c2ca8f25044a087c04a8005804e20440028102804f00ec01385df007103160db85d30dbe407c86e8095088e0124792855b04de219c43d8870813b13a427280c90c72027432b855f0aba18f410e81fb092a) (q (ReplayFast.packedGroup 6 0xd3c2b0442980aa013c2374111802a014408843ed81ae10c475d40d981b210a475d4365a1b20d0624e811a867b38c40b243098b52077a15ac15b02b22b2212cc2b50eb108e61bd8375153904f600e813c83a307443868f30827b16a42d6902920fe1792099c13d0265054e2b4888e8227054c11c83090226096419e85b903d606dc08b83dd1f6e0c8429c84ed0b560a0c1b285df02dd0cf62c482388613193c11c425982a60f9c11c4247834e066a11cc1530862143a0a9c1ab02a6274412389d683271204230415382a6044c0c9818f0681064e0db82390356054c089819308023f3c13285b90ada1f447db84ed06420a0c0a0863114762a24416835508c1064e11c8193022508e60a981ab036e1b7c327840083270cdc2ff849d0d51050612c8dce826704cc0a08d1a831310ac0c48c770326343a0c4c189030e31620a9c46d02a6195c2c4415388da063c0db8113067616cc0f98e5b1d8e0c8411c90910a16054c2dd830906ca0a0c335882d10b508e619081b70b7217fc141849d10b6054c2af83650cd620b20f9c5b30ad9063e327846c82ef3f14156833c822b30fc3c9818f0471009e013882b03e6211c0bb8be2822721ec0b2811508da16cc2cd8509036e0d8c089811707ba0fb42ef85d902de11041fe459b8b6611b408a887b02ca06dc2248363012a424c29c84bf02de018403185b10b363d6c1fe45b38b5611b64328400822b21ec1b1820502ca06dc36f8fcf0fa206ac200846d022a41ec2c984610b6221042d986870a5236aa236c1b702ca21ec1b181ab0802142436f8fcf0fa2423410288791082016c294846d088630846d088450c621f2a0d5c5ab10c9062e437818b03563442299c5330e5921f60ae89ce90f716e42d7840090f3053478543ed836e2d8c1f68f9916422a1c2228f7c8b67176c7ac416d8fa237740b685330a4a16ca40ac81518f121c60ac8d4d031b340c0c68c6a8317063c0c58d0290df368c69b81871add0fa681385e482df21bc1f4816f02f232c2437cd9519b605ac6b04845834e1f023acc7591419092612480048fa321143e8817b02de3052432c5ad0a1d21065a6871d101b18c46b547cb8f9627aa0e7c1cf10191e4e3c98d1c907b36742928d9a905333842948cc2902f0d8c36f47ff8c5a0aea3bdd06b0a1d1d0e75f857d08f642bc26c8e348d7304041aa86848a7314e4414469389ba18ea33bceeb1c0503d62d580f48b1316ac2b6c0f50b11156e7848bc70d25100640b8401169513a66758c3902ee369a1d8c3b1094913363a18e1682db14ac2948c4102da13a2236c46508da142408a42bb8ada0aea25dc34f0d710f4e25d83d283d71124284811282eb05d40bd816f17f505d65fe817519f5044e08a811300be07aa184cb4d06122a0a0a9c153099a156a12cc67704b2307a33bc16f02f6303229cc84102f214e22adc6771b4109660ba8d4a84ab11ec26041cf84aa096209ac1cf026904fe09f8a8287db1dec5cc43e78b7216dc1ec41358ffe156c09a8ca087c70f8c1f68de707ce377a3c9cc0702ee32b23a1c74317ee05b465e474382ee05ac60a43e9907a35221eec44d07b90f8e1f483e28e0f1d0c6d444df8e0e1e4c26f48459b5221146bb484980ce043a1f5cbe51092320a1f1c3e307d6378a1f6c3e507da3782426cda31ade05ac674484982ee313a09fc34b159504ee09f8cc7027636a209fc13f026e33b21eec3dd1b4d1d0e3a18d7687df0fbc26046778cee3312422c16d1875210e61c8d7502da369a420ccb302de331212cc259191520f60b98cc28b6705d4612444d889a05bc0bc8cba889b35540b98ccc86130c2455543fd8b660ff2062c44d018920a66b58ce502d6368240acc4b02d631aa1e9c3f507a5204614983da901b41c4648468380c21a0a405c1d304850f6e23c83da90130d3c11780811c09137e1a984de840b3f641028a74900b3c0459f445588aa29d41a98a8a8e0f1e4c3838a768f270d541a58359144d0a263c9828906b2287a3dec7bd16d91ff657f865f16011cee39d8af68ff711e423a8b188e7728c4540873b16351f96585844f15ed1126049844901291f8e78284fe8f571eac5914481890205bc0bd8c0a82a730dc0a98da087370204204839a8fbf2d5c5808d8716651f561ad8a3a8fa7187c3118abe8d9f186c36747c59d423ca23dfc4790c461f3a3dec35915191ede59f87b58cca2d02051c3bf014518f6311863c8f673ca454647af850e3e42367c61d0d9d1e4e54c835514a11ce63008a970c162efa366cb191cd22cca2fdcaa90e722c6a2b0c22f0ac21b343a48e070f250c06117815d0bf6102404083008f57197c590479588120ddc1a784e28f130d3c518476d84ee298239dce0f16751ce61968b408d8f1b1c2b045a386960a4430885a28b9f0d2c2e745d7869e175a38ccb0714f628ac5788e0f161d1b4e32f8b408d8f1b4c3cd43f787ee138e2f486c6805b00b4271470786960d3c50e46b9845e1ae42b046cf8c262aea364c6130c362b8212dc3bf08f2096c74046c78bea17bc2fb85a30a011ab632c8b408d43196456942f3860e0bca131cbb103da098a12dc74f1d461d9412d8e4e8d2720945b246918c12182c53e46898cb62cfa33fc50920f9194e23c8615077e39b4329874f0eca18b40eb46478c46022231ec60b06b21934044878f0b4219fa235c46b0be5) (ReplayFast.packedGroup 6 0x3f141ec848307520cf42f280e11cea445c2c08555021a0d14700433d87523c4c169833d068b0d1c17c83258d5a19643ef42f985de1e3c3a480ac85df193473f860117690b4e14f8f511c020b4c086836509710a2627f877908122dea13ecb83174a2a4c1928a46843b0d145c4420b8cb226744f58a0f064a26c20e0ca0b13de0a2439c83a68317082c742409d85121ce403c84bf0bca159432687970f1e1d743a484ab013a2e9c5b88a9480f30a2439c80790cfa1e6410e4079895602745c28ba7064a2a52001c0030a221cc423d814d215d000e2888001000605940e085af0a420da405b89db00f23e8c398858d01f2159c0c58fe705de0be203cc3d5071e062a001c511000216bc0008521000601e41b5904d04f901e673984830c7638ac759847f00f10d165db8a51064a2a62001c0010a423d8414f834506861aac31d8e73063a0b3c759847d1f46000c88b8462868b042c2908e73090601e60b18079088e445c7d141c18382144218cc213091604ba13ecf9101070dac041863b0dbe1a0c75d421d9cfe3aa451a41c1800214840e08165068a0d9c10e8fa30e62163418c8f0b1d661b7c2fe90dd05f1087629084331ce616a42e983d50b5e087413e43d5828612f4759434582ca148421985a90ba6042c7b0812b071e16bc1b480b70316273c10ec165016e0e3c1b4818b138e05941c78369016e062c21b80a50e02210c10e87d083f707ec71e83a70c0e2d6a0e0c0010a4239cc0e08f611f223e8c23e858d07aa16bc1b583ad209a1ebc03c84468383000473985a9038216bc13ecb450497273c59e8b3b146237cc2f986070db63aa20e0c0011ce609f41a2824b138e2a841bf81c0868b16a42d780ab05da182c3038a84849727bc5be8ab9151e056c125427d9ce616a4085829f04fa0d140ff836d0383271c57a8b0503822bf21a2c9c715ea2c1452d815b0f9a154213ec29f09d207fc1b6853483ff108c1a281631f8a130c139827d03fd14d629a82ed0c0e274c5ad8b2d03822d4a29ac29f068e0d6c1a181570b5e28bc51f81b1146d13a61c985351c620d1c21b41d99ee207641d3443785ca0bb43038aad13a62d6c596815b06fe1542176cf71074e056c4e642e59342299c50b815b0c0e0d6c1d34001858a000401480010a220b945a187730ab613a40ad82e51606015e20485170a2a13fc58b8b350e9e1d342e1844f0e423a5402b84371ed22d841dd8a6f0ac6396472d81e7156a0bb456a44e996d20b963da866505c9097e563825f154d13560ad87b920e613fc2048b6e8957056c3dc907309fe10245b9851316f90b962ad85170a2a1dcc0ad811f16662c543f18479089e1d3c33e87c50e660b943908799151228ec7b4810b0b6a29b45ab8e591cfe2acc095817b0232346221ccd511aaa105c6044257823216f4685424b88f218f2051c61f014507ee0ad85be83b3056c501400180020b120ebc265142107060ad81b18b8e048a000c511000212740a68730832b3bac0a6c14d1e5a17fa09acf4d1e15034670a825e816b0dfc09140b18b82196c4ed8ab516862cd41bf815b024502b659b8b451d062c1204eca4514863a0c524408386863e0c0789056806b07040ec400180021444759847f090e1cc431b80f9026a240c058803500b23f1403681650bfa148c2cd85171cb601dc76381030cae20ac1d48f3101723d440fd8257013a02b40d886c312ae20fc3478357010502c67748eb30c6e1594481873101f211c42cd8517016a040c0648195012e0db4058894b129224b43d88f050d1502c67b08e59016102d62cd847d1d8e396c0678049016602d403190b10ac611b203bce5b123d00062888eb308fe3ba424387ff0e6218dc07c81d70456148c03b84ab000209d421c80d10dbe177c1b4824b004112ae2fe816500b23f1472d8ec7095607ec42d85df105613a40be8571184907ee1158fb103f63872255c339004e177c008828306ba123221cc24d0b65021655487e5010a2ca213ac5891cb6033e1418537091900067b08e591d8e0d9c22a82b50dbe0f7465a8d4d1c96177c000407788e22c145b68521026a189459b8b451d06056c3a7874d0cfa1f1438b87370f322a347b08ab71ed6188c08c80cf095e13541dd873f0e0a01dc7e2844680ef327c67d8d0702f239fc03b41d79d6618dc2b284711dd21cc44ee851713b627344e789c71e0a272474185c3089e1d3c33e82e50e421d943ad879900fa10e40eb85e11e52025c4ea8275134a12ac07082da8fff14447598ee90c6e194429085c108fe11f432d8b4313b62cd40ad812306da0dfc1bc8381156a2b54537852703723f1478c4039819200e40ca47d3865a24b215dc7ff0999029625f80a481cf0d4c568400d801a1f4c1fe80e705751f4e2ec800d07ba039c068476d8eda28ba052c093014a02523e5c5370a8116ce86e85b30091162613280dd21ba16cc2c4479392060de449a475992060dfc496472d93f6113c4f6470d88aa2132126c24d097d1aae1c988748d0f0de4562461b81f218ea2d9c1290d5604aa2cdc44112b1162602482648ad32c9432d8b2086030d3c18043f98c361f4a06dc0db05a90f7e30f83f881cb0f7c072432386f20c8a2b0c35315a514e632c8954844313741104481900e221a236c94b12a2240c4a483ab12891106220846184ca242a220c65b12ad089611282d28857))) (q (q (ReplayFast.packedGroup 6 0x428b85150a4602e409785af056a04a40b28369016e030c6a68d7521ba3aec0498c6b00c6017c00e8019086a049c1e88226825f1a8c4ec820b139d04a656183530419030e0b280c306d202dc15a88431ae2105c60740bb87da3aec031806107d102e62888ec701720c8483484ef053e3aec2d780c3017616a42ff8e5b0312086c24e904d016604bc0648213068e105c02e8fcb041902ee76385af09de0c9c72d85450bca08ac1f440b98b5e3b1c06180b91cb6062405d834701d212543e581410c621f4205dc1890b52086c0618511090e08340a9809b025217942bf813306d6081c0a18449017504ce7a6847d093a0f440e88562817702ec0a088430fa2064c0998215089618c44458e84825338ec25f8553025204bc064841717b62f640c38bdc83130ea4241906f07a2018c03483f505021792061c9d9139e038410540b98a22396c76380c301720d1c7c184948173121c1068405034a14f42e485a90436054c04d80b90bca15940e386f10ec2395c23b84d5146102e671d84bf0aa6386405c81290072217409781890896105c0998be517be18c40c541a596be082c59e40c38b52086c100835b018628ac51881a5077e026c2e88ea28403086c1d482031e1a055c106820f013608042e8809b080a2ccc5a08b5f1566046412d84790341086e1728a62841f3c3472e882f038e026c1bd820f1ea2325464582e318b5083e64b8c8d05c63172106cb151616082e30082ec840f1b7c86e8814840318b43178c98815727344e989cf1b0e271a01dc0030002144410385150a2e3e8c3988523060e03e42b285111ce6189424386510ba619c43d287a70e8202ac01d8af7138e2bd457883ab15f902ae31281650b5e0da405b80ab03ff0ad40e0c87d137902ae6bb8d75041a353201dce7307ae159432b836d0b523b1c72d8201105e00ec05581c1139a27544d98263139d070641780ab038e07042f6860705ce2d4a0e3caa715520eac55741c1905e07043cb878f0eca1d2437884d51679070604d85d1080a1904754864d068e069429e81ed0de20b9c17f8767051a0a5414b82330e460f1c339843d072e323a0d2c5af146d02ae5848aa316162c446498e828007144400180010156060e0c18956834715dc70f83c0832b244471e899712d2260446f8940830714e44ac417192fa24344b7893d1242264429e86d4821725944be8e8312e902ae055847b032a42ba055c0ab1ce616a4085899912ce25fc4c6899312ee24fc23c84090b8e13ec33e8e790b5e2472085c5a90156009601281078b5e02da055c0ab08f642bc8338eea8157255c2d48025020e16bc055410792b20d1c1958e730ee23d841a1875902ae252c4a481b112a100964a589491286361c4a74003820e000400185af01c1000e0128107000600040858b6d16862da4581861302b6102427f867d0f423f0453783470a2616bc58b80b71f1a33ca085c51108f6042c32c8e3d1f220552085c5af01d1041e083800301222774083c02500060004289851108f6041c08585af022b2d0c0ad8b170b9a41cc3a9867d1cf61e843a58e0d16d2184c7e08ad5156a29bc244812106d5042e356815b1c2a1d2c32c8b150d422c04085837f1f222aca083c10716da04545a2812d8c02056c1d38b04822b2ea4255867d0f3216d4177410796da041c300864d0f1e1d242558b448217056c1d385eb0bce0732083cba9149e2e1c255815b01021d4c35e81711dd10096012851081d31f545b440e193360d6c4ed40c3945e0d6c59a409d93ba02466eb89d880f3056c1444025800216bc012406d82b610e2012c52108663bb424380030002174c291802502ca0da405b85a901220c9408a806d056201e2036c06d1685024605b82f916d901e626f807917062b9c5d28a93148e0de41be407982b601b41448d770e9e1d4c3ae8e7b0e962bbc5758a270c5a2dc2036c15b05121d3c3a687530e2e1af473d874b15de2b8c56d8aeb144e1b2423c8081077a14ec30187810c2e060c0c281a5034603a408386a508b100c614e8302804b000c000806d0b52009424a836b075a078c0188325168604540ad80911aee3ebc190880d16d100c65b6836b013a2772012c001000601b42d4807901860454290802521ba12fc22385e50f2209bc5a1815b012100962908f83068e0a7c0858b031686056c14480910e9e19f47d786d10f421b9c367836d004a17cc32a8b610b3e071c0e482d1059a37e426680fb0c622932012c15b0512024433e80310f42083c01285f307962d82061c0791f060d1c192407996da3e0c1a382f880db3bb4001800107520f642d4806d06d6078c03c821d04fa04540ab82890e9a02442448f73166a2d643df8ab480f30ea40f1836b02ae01e410581c080f30ea40f1836b092a0c9403c406d800214842d480030a46042c7e28447018603840368a15022b375c509406d82163f140ab852116da01b4138812c80db0eec0858fc507b2055c2f183e300da04b413981b903ce2e745b085c70ab204543b0412d96860246144867d0f4229bc1c085511f82184c5d0406d8bc6058c0368fc502ae397436780910f3e045672b82891685024605c829f0866121c2e98fc114de09cc0ff827f07923d3410d849d025a009c22c87270e4a1d0434b80a107d6024408a40c387523d4416985e51cea380424e80c285a70ea478982d281c3) (ReplayFast.packedGroup 6 0x241449780c3126d009e4b780271219015e0148952804b0034398800101f2145c0e58fa30aca00442518003004a3af4236402582ca145c24389530c4a040c3d88d7d1afe32ec0728d0a80230044000849b001a000c28b81cb005211847638089004a25fc4bb899512e2243c499899308f2015c5d840258a2e072c7638089004a252202bc74d0c2a3e1a013c97d0216264449884790e9a187c7c340258a2e2514012895d12ca194c4b040258a2e25147a689550b5e252c30086531ee224641ab89268023000424d800d00063e8c28b8e5b1f223b842b281cb055641bc236400d8a22000c00680250022144c013853912fe265449f8971121e184c0d14027832a2662012c0010022144c04140118006255c001800d0b3616a4012400d8006060c000800309363e4405c89590eb2166c739894b128625244a8846b1d05000e28880030a2a000424d84a30006145c0e58011004e0594006905306ce115436f83dd040e024c03c81311ae610d458b400d804e059400084a3013200040018011004e059428b805900e205940e5849b001a195c2ff8563071a099c17e826b00922d92006c165001a093402b405989463e8c3988ee107f6016416d82c30dbe0f7406b807900af16cc5b240278002126c7c880110002126c251800300ae024c013405780be015c038c7731421015e1328b69023e2d0c0ad805680bf017c251873104ea276a02fc49b10d6195a008c0030a2e000424d84a30022059402f905306ce1b7c1ee8093013a01c408f844f02510276829836708aa1b7c86e813b0e0e17fc72c82dd090e194429186250e621c7c30d90d9062e0bc43a281910e1a392c37e81cf0705017e000801102ca128c02f80998126026436f40938b5e0fb409e8092813316bc1b4405f8022017c04c877300e10266038866516822b4c5598b3306a60dc4408407181ce2d8c3008b3f05da2bfa006c4a30dbe00341b485b50b21017e000801102ca128c7d187311dc20fec02c82c305b61b7c1ee80d702de177c162405986ce0abc341805e801b003415d8b628023000424d800300223e4428b81cb0936016403880898bfe100c2b18e5b1efd01c602c849b094602ec013cf4d004e195a02cc517073e01643b989d680b30994332811f162a02645a087130e921352008c0010006145c0e5849b09460e7c7d187311cb63e447a68ee10aca0aac156906f0d0600447a686571d76009e43582690dbd004628b8683016641a424680710b12099443580590022177c01340718a2e01c44da89b71562022404c40718c8201c44f089e3134e268c4f3847901c501c603880890132281c4d789ff06b2165a044c7130e2e1d243cb8f29135a3a0c4d540718a2e01c44f989f71352187c31c403b82ba1e52001c03b000616bc0334083893602e429040798e5a284201dc003000201e404e851101c20e7c24d80b90b5202ac5008a0913da267c23c8409010200ea03cc00300cf27744eb865b13b500ee3758e80803b277405889d68007144401d81650006000425185af06d21b7c04984bf003a17942d484ac8077144400180010946126c01d806700f2144c7c881550b5e04541a38495075a3d4c7008223061101e624d8b6d1f220e7c2d48b4300f22da43a7874d0eba1cdc55a8b3516b23dac3168f2080cf00ec000849b00060e7c7398f91017216bc0938b4316c22ad459a815b0b8e02d201dc001093600ec2898f910172055432c8b4115662c540ad8e1f1f1900ee000849b0946000c1cf806701060224356865902b62c04599803b08f214dc3e28f728113020c1cf81570b5e1ab432c8b33007719643dc8b01007628ea041cb4516d6055409683470f7a418c86c8f5280cf14841cf8e731f2216a404480670b5e020c1258f83068e04cc125815b0159019e70885a902ae120c25683b50c7e179422380670b5e123c0bb824b068e02b4099caf5165a181c17640ad8f721adc33e86070f422ab45a9837f0be502265a28b05015a2cdc55b82b716b611e43a783f90c0e02243ae82ed151a151c1a381c91c01000e0008003026614420a0c141151504ce099813116062d0c5b68ad508120c2c0bf855b09fe2a2c6f581419ec22ad2099c49b04ca2c0c5a18b6d02b6102427f85c10cfa1e847c8812f9c1a2ad2093cb8917562944255803b881200ea05cc5131dd63afc07c8399098100ee04086ea80070004001803b0a21017e7e386de8077156c2518165056a00ec32d8ad101ce3e3c59f403b856a2d9c5a28b051c7a2b5c00681fb0c1a38543d1854d151a3a7455b40038002144413280030cb62d12001c2650cb612ac3a7867d0eba1c5c3cc8f290cb62c1432d84a3073e102420c841d01022a3451f829f06ba16d416c8b5b039217641dc40018076255c01d89030076250c01d80030002145c02f80b91295030e6e089148173195c1b685af12261ea449a406392361ea449e405f8b52190428a8077128a252c4a4894f0b5e1014741853b0ea2244a01dc03b160600ec4ed8001000600ec28b8515166a2d0c58b8bb102b610243a787530dae1c8473d805f15aa018c5378e590b5e2ad451e83710e11018e56a8b170ba2026c3aa837504620eec0f48f770ac5017e59a8479162e3b1c55a81190cae396c1b6853f14dd00ee01d80030002145c28a805f16022bdc4e3860109aa19f43cc8ea90b5e28a202fc03b0006)) (q (ReplayFast.packedGroup 6 0x2bdc282850700ad01661af83ad00b1015e4e38aff15e6056c2e08fa50e9e19f43ae87a10ffa38342dc8aa11452091453c86370aca2dc42d88afa803b000400e85050a0e193c1d685b10b72016439d401d80ae0004327801c80e3019c5c8908e80c711d43e486271435007628283ad0b6200742dc805900e214143d585b100b2099432f8b571476383c54440598b62016200ec5b10a0a16e400e806300e3272c4e9899b1c1e2692031c5050812141c0ad84ff0cfa1e8413280630b82383423a840909fe1d34397874f0e2e39442dc85b100ce1ccc3e48e6b0e32423c556851302020d547c88f491969019e50d84d30c4d018e13285c11c1a2a947c882a520c618ec1a1836d05ea3d242f98e270ac62c7a02bc001168a141402b405981de3efa02bc5b9164e015c1a3835f13ba056c546810104da28fa02bc5b9164e16c400e8dfd0e9a1cbc5468101076e2d6a006cad90b7227ac0068a410ea639ec6ff40278ea639ec6ff8d2b0b6228d2008c2310dba17dc2c7400d96ee27ac7d38b80800314bc000400382322ad2000c0031296000c4ab800d0006000428185170a2a00444a380271206251476787531cf6015c72c8f610cae0db449a891f15ba248a02bc609129224b44bd8934804f00a42d684608023240c281851500ee251c0088ecf0ba22dfc04d874f077637c436b80270cae16b42b1836d00ae1182013c949077e2542008c517128900360008003001a16b4220400d92b2000e0088b430022273c00680010a0600440138b1b00063964564841514c5000e0088aa9001a00042818011004e145458d8b2900062b22013c011168600347638011139e00040068011004e16b43da8264804f2aa428b8b0b0b5a396c2818515163609945948473004e2cf432b845b167614ec3238a811e9a18ec02c84eb097a046c29b80cf05b63c043ab80cd0041009e08c84730b860efc1ef81ed14c5004600889db0022003428b89c90002140c00880271395017e2d689d6804f3b3c33e87991f7616ec4cd4011801a0004281801100be018c01385171cb214545b4815b00ce1d4c73d86bf0e9a1cbc5928ad5162e29bc1988b3480c7003400080111d8e017e281802702b6145c28a80670e9a1cdc59a8b69164a0b8455a402782b6145c03387531cf6009c7b08e591d8e1154537874715a9009e28b815b00ce1d4c35f874d0a2a009c72d865706da2cd455a87fb15aa046431182e90de5009e0ad8b3514de2ad458b809b06f63912008c0010022009a02ccf4910d5009e28185ad04ca029c3b585bb100500460ad800d0002140c28a8011004e3d8422a87fb0d220c7a013c1650a2a145c0ad865706da009c83987531cf6097c23c815b20e61d4c35f874d0e6e103427a8a9b158a16f412b8bb9213e1132013cb0902b61ee433e8799160e15ac56140119d8e145428b815b0a06009c839874f0dae1c8402f809b1ed21d541dd80110b5a195c2b1826506da015e0f385df04b9004628a850300ae056c83987fb0e9e1c847b4809b00222cbc55385df0bb2070a008d0730e9e1c847b487530d7e1d3439b805900222aba02fc15b20e619f43cc874d1cb6018c32b836d0ff6298402f8a5480c7396c02b815b20e61d3c5348a6100b3103432280a2804f015c72d8a5d004e2c2402c815b08f21ee43a6867d0f322a8c02fc7371cb6046431182e9095e19341dd8347075a41ba013ca5d00b2009c584405986f62a8a013c15b0f721d3c3a6867d0eca1e64551811905d23aa4588831300bd00461bd85bc801b003402c801100022da432f8026801b01645a1805900220034000850300c6276c0ad851300ce1d4c33e8e7b0f420c2c58b8ad51f1a012c0a0406380c601644ed40638002140c02c815b0022003428980670cfa1e843a6872f094e148c0388b171f1a2ad4545806307021dbc537406382b618946e885f30be2179c03c81010c4e12445b08063037229ba03cc5ad0ad101c67b085ad03ae17040974067a0e63e945c6406387ca10345bf809b072e0f140d0870b0e7a07ba02fcb0f0b6a28aa02cc00100b216b403340598002004432d80578b5a0992012c15b09f9007614f83f1068500465b68b450002277428185bb00490036000800d0a06004400e8825004f16b45b2401d8d5a024432c8b23098e16ec07440118a062db45a289dd0022009c33e87991d5216ec51f40118c0218245cd400d800216b40008503003a015c5b68b43001a3d84033830b002217045b2405780ae1a2432d89d701ce056c70a874b15a1015e5a28e3d13ba009c33e87991f722c9a00ec01d00ae075c5a18b6d00ce056c058876f166a1704091838114dd015e02b86891689015e02b865b0589015e3d9878f0e92019c013c15b004d00767b085bb003a075c0588b6c803b00745a280b10dfd007600e80b105890076012801c804f3e943dc8b94804b2c9c3b58a3e802300444e18585140100460ad812317262b8c548829106960422006c00d0b822e7c5088aed042e2ac2006c00d138628044dd815d06e6048a006c15b09ce048c5c98ae3157a11d4372400386e2332a000c511001a1454000800d0006004401289570936015c4a485170396009c32b85a90bfe15742b1836d095a0a3417d869d0b5e1dc405b805f0c0218542ee805880bf25f4031890c804f145c0138943129618040838f70804f05c472c802680b3) (ReplayFast.packedGroup 6 0x11841ce8903128a24b4489894b06f601fa070c5ab0a1211ec75f8eeb09c2027422b85b10c663c7206bc0d31f520cdc32b40d38a3e034c2d58ec10b623afc77584e1079e3c72069cfa9053e044c07a894c819b19844aa40c782b62ce2033c5b9018e1c740b281b7043e063c0d585090b063534307806714662be42158b3880cf183c5198af91672019c5a540c7836e044c10f835f0e0614242d585b90506157c2a0885b021a127409a40c389b20012048c657071a0c5414e86a71ec2163474b8e290606024427840198032212205dc44301a500be1b9861d005e19f40a885a50b3a1bec11f40b98ec614c405c84dd000102e62d685750aca06f426e80c30a2a02ec0208045098217f423885130afa02e444d88ad114a18640e6836d06fe0c1442740b989ba16b428a85750aca06f405d8041008a1304238857d01720db40638e810e9e19f43ae87a10be623144b988ee818f236446e86af117902e605c85ad0aea15940de80c3008200fc19440ab8c4202aa061c7e90fda1fc40a387f28173137405c863a817722d446688e5028e23ca05cc04f1c490236009804f0b5e023205ac051009e06ca058c53100ed02b61bf837115ad02ae2e581ed0aad029e2958d1a814b188c42a40a38862093204ece3307c1026677290be812712c40024091829e086474e40898af63d0425a8636810b0d4c70a822f1d160ccc33e8e5481070a441178e3e809704ac07b804a80ff3da436c8786803b14b400e4079858e17fa03bc52d000101ce0ee82191715018e10c830280af0d34540404b81da41a416a400781361b5c3908f690bbe01ca000c001000e012c2d5801d803a252c00e850715ee00744e7801d1592015c28b8e59161616e45318231167e201451887890d8d015e2828507003a2b240ac8165167e17ec28a85170c7603e42978084803b141c00e8943003a240c00e8505128e24d40af87110e9a1d4c35f8e7b00ae018c72c891f04620dd436e8f030bda07dc49440638e6e057c23a80630fa62552031c1650a2e18ec4a28515125a03e44a483710a5e095a02bc9530e221d4c73d874f00ae3964031891e80af1c443a98e7b00ae16e43e9891b03ca24c202bc5b91ec2244c0f2892c803b1414283801d00ae2b0457989c714f218441a5829100ee396452d8375021101de4e38ac10a2a2a844bd8af480af14142838165003a102402b82dd0a2e396403b89a513ae26f44e489a1069605742e1823107ed01de0ad807708ea13443a687530e5e1b8435e8e7b00f2020c080861106960a440638627057e168c248874705821a140c083a3042218a4413807f1c11020e5438a7b0d2a294a03ccac300f21dfc52c407782b6102453e8ac5160e297c1a584e30da9015e00e85150ff6015c4d289b3137a272c4e6861106960a44311814480af1fec0ad84cf0e9a1d4c3978e7b00ae01dc04188610d9a1844321897b1565020e2e78a7314fe0dc47c9407782b629d454d8ac702020a3c31184930d522f0a02bca7d154a360c562401d8b72007451480570a2e39645788a5b066a2b044e3834f08d1015e2dc801d14522bcc23a8ac1138e20c4550401d8b72015c28b8e5920a611c400e89d7137a266c2eb89ca803b10240ad84cf0e9e1d4c38b8e7b00ee020420d801d00f2175c33d8a6a80f32b0c2278ad0803b00745904077942e28ac51686951471015e2dc8057133601dc4eb85d7137901de2dc899b137e27f44dc815d0976019e2ea803a80af16e402b80670a2a056c26887531cf61d3c38b840900ee02040f2841b15a2113c28b8ac280ef056c268874d0b72288c517832d06e225ec08c82e91475019e0418ab080c7171400840578a2a015c5628b1906022c8202bc5b91459012e00080070b56012c4a58507009614144a3890312a6250c03b85170d2a2512025c5070b72141402c804b0b621cea025c5050a0e012c4e5800d0c8a16e402c89d7134a271c08083550102396c433828313420e6c5e081eb1789012e02b815b0a0a141c2dc80590096018c2dc805908ea012c53c810115fe191428b8e5b0d523c145788283066a296c28085c3178a08b4724406388ea056c040851704ca1ccc35c8a7a809711d42dc80591452012c268405782b6141428385b9164228b45798409172e00763cd8e42800f0074003404b8e9a1cbc2d88066803b16ac00040078002007402b80070f26000428385051206254c4a58943128e24d42e084090e22101c3a785ef0ae6009e2dc8912800f015c2838505000e26f44e789d71396271c2eb800d8b72266a003c5070a0a003459f8b1b0da617045648379056a001c540834b05220c3c19186f516521b841798692800f2b2457b81650b723d84518838f155202040038c11014a298a006c2b50a0e14140138aff15e62b042a58fa51bd61d4c550865f1cf600340258f6114f1009e15a8505081213fc03187ab00f22b445b185b9004d01e632f8ad30bae01c62dc8a3a80c70ad420484ff00c62b446f58379156205fc7bd40638a0a102415a84ff00f219f43d087530d7a1d34397874f0e2e141c2e08e0d0b7211d40418f61040a018c2d8807081072a6c2eb8a2080f32b143438deb02fe2a947b08a7c80af25642838505160a2c9c5b38b4515ae175c205401d803a00042838057128614144a9894b128e197c4aa82df0b62253a02bc959003b000400e8507160a)))) (q (q (ReplayFast.packedGroup 6 0x10142e180fd0826174c232894d0072007448f877d045a366c5e980550a52251c0618dd8803b396c72c801d120624b4043894a8073047414185931cb6396448184cb02ca00e2058c375081a057c36a85f50bd217bc2fb8578814f0e1c293408d88fe0ab42ff4089818618ea037c0131c0500f60098112803b004c565803d003a39642098089014e16a403740898826007401e85b11cb201be5638acd0a322b243878ac50112023201ec03d0b5216c4053403d959626f472c80b108662a6c72c801d0cae2b34564853b0232188c1b68645081211e4741874f0e9a1d4c38b873705d21e0435f8f6b095e0a5c14a85250a5200f4359841b0832067c1d0806f0cea0752058c4a70a35029e0658ad08113022423d8eeb09b23ea427080f909820f34797850e811b11ec7758ebf09b23ea407c84c107a606fc16390ae803b023456a801d011f004c0d5401d803a2b4c49d80670cd62b42046c6491592023c72c808d137a046454d408d811e3a0c3a6873715a6023423c8615094e3984257862d0c620eec3a68e950e9e1d9472c8657153620d41b682ea811b2b4c07180a70a2e0232053c51715d1023e053808f158e2b54209802f0a15029e046808f8a2a2b1a046c0d3159502160ad87b8805f059401740778a3611ec77590d9071901b61a58f1080d7353c0b98cc880ab14ec1d283850d19014e0d48eaf13b9004e00980b08003004c0004051802601da027c01301b5011600987848083004c079403f80263642018c013050d00b6009806a802f005c2948542802f029c6a140158f7213fc2048af480271f9c0188051009e0054009803f0082014c00b81b5005a01140828055085216ec0b1828509021d5a02acedd005a011408280530062013c02a828500a2005c0da803f008201244434055802e00c42dc8106808b005c0818031110d00b60278017007e01b40188107005a06f428d80550a1211bc022844680db005c0188107002e380a016c7c3002a004c0b08051009e005c0da803100a601540c786c50b3201b4088821f0dbe0ff40b490991e8a16d42db802c80db01b43e18017031e0054009816100a2013c0da803100aa021427b808d0fa203dc03385b708de05b2046c4312131021601880150026058400b802f020d01b600b80310ad90176017851c802f039c00b8031010a023400bc03f016a010476e852d0a5e1f0c0278013002e01542838505011e0ecc08884cd04260c6402e88bd00da227a046c0e7106d021608688f88063013c2a480308087037c16a40319dba02143e18051009e004c01f804100a6015401880430ff206442d6808f116a03a4410808111ca056c0fa40438b5a00c4021803f00821f9c0c8811b0f86213c074880106b621442d4815b074e181c42940438236192408485ad023600c43f3803f008206441b68013009e023c074808d0cb2021402188b3017203bc290408d8236196404640e9810a042c1c9408d8f86011440e88131d7a02e40ad88190362203a021c11b010a1f0c020808101da21cc08c815b17f500c601880850086046a018c08d054a0d0c04680e906da014400a87c30062043c020803f0d8a021408d83470fce084c07a884b0c16040446681bd11ca16b40ec88b481eb21fc08d87c30be61e7c33c8f291075023608d8649011a045409180f4822b0234042811b0c9200fc02081910722042c1b4408d810a046c04680f5022a215c32c8858822b1f0c01f804106a621c207ac08502360144027805300aa04543fc408d80621f0c0288015021e023436f408583561b1408d86490f86011400a80130a2a145c0b180f501ce1fd43f787eb0fc21fc41df835302ba35cc04287d90ca6042c3fb811f024700c41b340e78a2e145436280e681eb145c28a86c501ea0414073811f8fba1fd43f787eb0fb6098c3f840e7809e01440d98013002a058c073887f10da0efc431411b8b56224a08ac6590fed04363288837110d042e13d8ef08213224c32e8876820b0e2437640f781ee20cc08241078d62221a082c8ed11aa132447d4103912e198c43b40f791d605a447b40f5870e03a2076c649008621b405c80ed10ed010e44b8659111900c60218041006103be22e885e81db224c32e889681d30a941824031862a00c2073c045007e010411440e585ee40fc78f40e38cce2b52070c9550ac22da206bce65169d034e3338ad2818b11544ab8455015a0d3449a40ad88aa248a052c15f08f20a4c1b880a50c961f1a043c15f1f2e39f4384407f8a0a00be0438903010e274402d81210b56142403f802f0a32096423289c913ae273c4de89c70382170c5e68377001900be4ee89cf137a00bc4d9408780b604840db850900fe021c0628519071e034c0d382b51a9e02b40dd40d3871e06dc38d82a71a9e183c5a88b3915f22aac6f58e4c818b021c02d81210b5611ec28f8fa9018a019c26c8eeb1d7e138407c82c7063613042d8867f079a1652062c5ab0a12119404381b700fe069c06282b51aa9021e0db85ab0a1201fc4a6808709b21e2c0a4851901a5021e4a682a90f15016e284847b0b62016c26c8eeb013a03e41f790ae80b701fc2dc82050b6206dc2d58509022625342b685190cae11941b6805b12a612dc25a84d7073a15bc0828039010d034e23287b10a6501fe0698fa9055611ec7a685b90a323b0428480d70b5613b40708113123e) (q (ReplayFast.packedGroup 6 0x5403f806e802b0db400e82b103fe059401e809d023a003c06881a7195e040404b834b0029025e0b2811d013233ec009851b06da003c5628ac70a122b0420485ab01aa2b4404b800508a6032421f8f0e802b0a44242832f16321be4284867d0029034600e82b100262b2c0208b2b167204fc148865706da0f6a01ec0e5056200f200ec5ab0039026e0898954803b004c007801d12a62d2c59f85b914720d540718240803b004c00780e5003a2d344a6804116562ce42dc8e5b02b6026432b8ec71466157c1418aab06aa04646948f5119fd0076003801d001e16e472d82830136069c4a280510a3214a400280991d8e252469881191259026e72d85b9001e039400e809b01a20144159815b0a32195c763876d06da1ee43a986bf033601bc08c850914422a841aa80e281a316e400780e5003a026c15880d10a322514515835501c603bc57840d1802616e472d8283036e0014763863b107a1a0c7a385b708dd026e00981b7001e2c2c5a08e670a3216e472d80991d8e0a0c78080d11a19007600981b7001e114400e8e670b72396c1418a631e02026c6cd81f118e9007621980f301de0072079c40d08a2003c0ad84ff1cb616e43a787211ed2285c1aa80e314b603be284806e81cb1894003878b00261894158811280bf004c078805e803b00744a140259e660092058c0e501323b5c82040a59f521472038c00f034e2ce202cc15b0d321ee2003c0070ba6016433580130ada019c4a64059800e01c400780a5000e255405882350b862d04206815b01de41cc58082610a122b4c02c8112816325545a080b101df394c720879a8163141c58040a5814a2d0201ec03d12a902960038b15014a145c28c8b3308f216e45a68a3b12aa1ca42db8b00814b174c014c0130ad9001e2e9855b0802001c33280290a2e2c52014c5d30802156c28a800f000e174c3db80070cca2ccc0588ab3023202942e9855b08f2103432b836d071229b404d8028816302942e98ec70ab5029600386650ba610042ad80a51cb2145c53680b10ee50296003866515a6174c55980ef16661dcc05287b681df174c20085150ab5001e2e9855b000e145420040078ba610042ad85170ba62cd42ad865706da03cc3b98b690c8a185458b840d01ea21a4723874f0e9a1cdc0038a6f1cb2000c55a8e610c5603ba003c231000d03d62e9855b01e6195c1c385d30802156c07a8517162d03d63b980f514de2ad41bd8b3508f2000c04d840d005306840ad802881eb174c72d855a81e7174c3db8b4281df0a4c1b88479171e391c23c879c81632d0456980b1162901a6259905280c30b0c2ff403f8b6216e40ef402d80d201842d3802d007e0892055c22d0155000e0018b3481db2564076892c81a7120c2d8851d0226380c7758fa901a63afc26c85b701de12b43eb405f80be2b5c0b284671a9903c65468b4516a2003c0ad834701e20ae459380f3160a18345b6836102ca0172079cb51001e2a341a382b9164e14242d6881a81e32a341a382b9164e28fc1b5841f01c7394c7b28de880bf2a342d883ad16b616e451f81e306aa038a007c013001e275c432800f0b56275a007c013001b208c007805f0a0a14244e3807f13a2240c4e789cd08f21ca4006405f80be27744e780f1139a11e40b281571206174c00785b91cb6266c28489a110ce0a0c4e383d90b8a08b42048081178207e2078c165001e3ea419d865680bf003c331850513a1003e007801313a1003e291850b00be004c00740ef9c563c54078833e81db0dcc49a40e9893a053206fc5ad01be140c4a680e78cd2254a071c1d31b11037e284895681b7199c4aa40d7845e0d440af8e151a260ccc33e85ed0f3238e206ac19d20d9020e11780830d02202a068c9cf1552046459440c79ec201dc0d6402f8a2a00ba043c371010d02d60ff87b081070d24041407b8b42138a03bc14f046d01ae009850c80ab088431d404f87fe117c016404d90720a2a022c0f91dd501064a689d100aa094c03b8067043e11ec022804f0226063c0908f4d1f520a8415182390e3635bc026807b196e05f40bc8c1100d6429406a804080f735bc0f0807b1a9e06440bd90a5182101ee0a58f4f04a1013e23d804f02c9011603b821f08f62534022804f9e9a044a022c077043e25340228121022501163bb8054808311ec7ae8e5f0082143c02784db07e601ec022404f894a0ec41d7804e808301043bd408d893e2d3a03bc055016a1464063807701a211ec0468eeb1e9a3c5407c874281a32c7405a80d101ae2ce2068c0c701a1035e4e8894d0ed616bc51940778cae094c03b850c818f16ac05ac05504a6253405a80c71672035c0b280db0b72157a06dc11d0a32094c4e880db1a9238ec632809b1619036e4e8860f01622c3206bc055016a14640638b390c8a094c2dc855f0506035c5e58b0d146610343a8907281af195c069c33b1f52380a063c9d1018e253205ac9d1129a031c5a78b4b0a1a030c23d8b390a323bac75f8b0d0aca0534839850f1dd20ec43a7839f168e1d740fe405593a2253402a8a651cb6396405a8aca80ab29940688e5b00a9034625380d6816b0d4c0ac8b3901a22aaa02ac02f1c0501463be8952803b0074009875e803b014400e895480a3004c2c540398026253200ec01d0026052200ec11d00a2195c1b6811d0b62253c2dc8913128a) (ReplayFast.packedGroup 6 0x3d82008c3bb04a9002600a80091f7e002400a835f1c620eb400985b70a16004424e886a80230054004835f1ea63804111803e801304740b280090c9e009c00980110052019c2d5802500a216dc85080a3204605b2014c5ab0051009e004864f004a005400987bb093a128403c863a804b00542d580110b721b7c06082bc8043004c0c740098056002400a80110b72001c0128027006600dc31d803b059e0084414811702d620f201dc011002605bc07487ba806f00440098249018603ac0b74033802235240d3800e804f00ac0128663001200442dc8b4515ae057401340258056001c00480110b72004c5198acb167210ac1a7815d15f235842848b1d08ea00cc5a8802513a100ce00985b9146608bc59c80150492003c7b0878d155500ae00485ab002216e400984451696009e6a4852b0a5235946b381170066125a004c0270076001c2dc8011022e16ac009802b001228cc511805f02ba28fc29980c30f7500262dc80270022045c01d802b0bbe175403a80bd002609dc00480b50c1e3552015c5df0022004c05a80711aa90026008834f045e001c31285b9002a045c03a807d002619240ae807b0d6a35546398d7500121bdc37c86d10ae61aec1218411081a06140e480a101fe04dc74e869b0d3e1a5c37487750d8208246b682c30c6a17fc2998471155619bc37281ae801300dc008834f02ba01ec117807d066617e414d829903f21044206840f014213f434d874f00121b440158242807716e400885ab00262b4451c8b3f169620241204027802616e40088027001e069c51985ab1696183c03885d500762f3a013c013002202d400a8c09007a009c11d8d4705a20b3465780fb027208540c7800f068e005415885ab0c92189402a83110dde1da40218b3f15a219b4598837902cd010e02a80130a3a004c124863a804f00f42dc8013016a010c2ed85df1ab235541ff8a33004e00541a380110b72004c331800f144628c451f8249017618ec030861b1ec2319416784711dee28840cc8714808716ac44040278b5616e4013403d807a16e40098011016a3534604823d001e1b7c0f08175002a16c470184a91442046403f8a2e807b16ac2dc80b51812353411e8027800e28e200ac0130022044c0258027002600440db85b90086027436f83631cb600f40258027002600440db85ab0b720054010403d8096009c0098011036e16ac2dc8593007a014c78d805b0a3a017435480550dbd016e01e85b90b56004c1418027002206dc72d8363013a1b2a029c5b9002616ac2c982830096009c00881b71f5e3c2c40b404b8086059402583390cad012e2dc85ab0026010c00881650226396c1418027036e027442d8015802a1caa013c013036e014c2dc8027040a0d8c0b280b51a99009e009804b0a3a195c01385b9070e1a0c2db8094808716ac00a8043150e198c031404b8026380c1f3805a804f00f40098677007a004c2d5851d010218ea008c0270096004400a894b1292251c4918fa902421dc449685091286021c481406f84423d82025c5b7090e01ca008c0111f3e004c00a892300220db45de894d12b203b433180cd0096254a028c5b90849012e2dc86a70b0e031a008c0110ba61e2a008c01312a6004432b81488023004c0088651094e1472008c94b0022055c00a89231f7e02d2008c04b12b211e427e87531cf61d3c2dc893512261c24496838b0b56240c48f89530b8a00442db89428097014448f804b0f1501461c48958809711e400984fd0e9e01bc0a485b90ba6094c14180510b8a129c1c38903002a248c496891306be012c08c822d0a122f242c789428103001400a8a8680e7004c285406380260054541405f8cc6220202bc13f1299014e00980150f59010e00a8a8c807b00540098113124500be01e802f06de19740218347156e003c1498f6d1689010e017836f0656094c1ca865d0c92003c2918e3d036e3cd46d1403d865600bc1298b5c805f00bc334803d150e0a441a68b3f049e275a01ec02f0cd22cfc01e8a3901ae275a01ec66902d23d8482984b116622cfc18a829d008605a435385651ec20c5433482c901ce076c8408f3916a900be3338231065619240298657001e0db40178b4101c23bf2017c0530cae0db400785230462094c195802f007a2a0402b8e9e807b0cac3248efd069a02b2017c65720a60a7418a8f61005e0f0c05884990079014e32e85230462094c1958649185a003c1c88053168a3bf41a3898b0d4e15f4039403d80c60b5a017c3c3012100761488379065d005607282b10026026c2d885ab058a004c158801d001e005401785b90b6e00f45a38a3315f20d5404080831c1e2b2c58e80d300b900f600982b1003a06dc0078015034e198c0078f3b00bd00be00982b1003a00540788663003a00bc01e82210c6e1594009800f168e2c7459c815b1f4a1d3c2dc875d16e228ca01ec013002a1472017c0130562007400780150a1200bc5a88af90b822ce472987530cfa39ec3d08b791c1a2b2c5558ec10a3900be009866301e10076009801512b22534331878a802b00544a5801d016a00bc37c867d0f7241cc4a48519128900be00a801d0cae0db449a830d004d002e228800a802b195c00e8013056207fc0b2803d013a047400780d1034e32bc0808015163600bc04c851b165233ec2d58b3f000a3eca00ac01d02ca))) (q (q (ReplayFast.packedGroup 5 0x182c6d2801c8007174c0014011811e0b12006c5d30099002e06c82c4800b16bc16240038cae0e2400180050106004c532400580a2000e009800d0016021c32b838704a60b1400b8011000a19a4141800f00a600f401d800300c6188c23c8645004a00ac26284f31a622f5439a84bd0a9e18140194025813234c467f85250a52056c6978d0d01be0b2a008c00f0cae0db41628519010600fc02d80410876030c0228010802f021c007800d0016094c1628537002e14640128669008300ec01f89250055009628c8657070e0b140618eeb008a095434180cf1c46386c0598048802f002c29b8657070e16ec00b803300a600f401d80550c4611e474186450e9a1f3c2da805e802f0b14334800d8016021c12982c5001a157c32b8387155614dc541828f13a22ce42dd8af900820092006c0870cae2744005838706da094c1628aab002e2a0c7a68537097a024c31b82831466159411680ab169215ec5a3853b1672071458685190102003467f40258cae0db40028b2b0c763a0c18386e30e99005e025860b05622744020894d165601fc012400d82b62532005c087001a0b147a680930c6e159432b838708e2055c1b68253001e002c1d48059155625345958b39010a046431180170e9a41bc39b8fd080b3003c162805909fa1d4c35f80730102091a02cc2c50cd200ea00bcaab16562ce45a48c930f71002e32b833b1f52146400781570015003604386570676055c162800d002e14647d4800b8016010200bc2c50cae0e1c039800d0102005c0258a8300fe2cac305802580b22ce2005c2c50cd200fc01d800b0055005e32b83871cba0b14002811d002e009431d4081858a000c040866902322caa043c0070589020e007866904c9020604f8ab080d338bc7b080690131011e002806680731f0427c818c805b00b405f402f80262534023803512a600bc06d40358072174c0738046805f24d4040891f006a25340178046810316bc02385a9006a253449a865d12b2253c4898e590c0e24b46e08902806b011c2d480b9129216b44a1894f0c0e00d42d78076806b3dc44a5401f8b7600a200dc7bb20d600a2004c01b003e00d2001c009000501fe004808c80fb00247d5407b8012031203cc0091ea901de00480b680d7002403540758012032a039c0090ebd01c6004878280cf002440f406380123be2030c0091db5017e0048b5880bb00241b4405b801228f202ac0091605014e0048ab480a30024537404b80122d3a023c00912ad010e0048ae8807f002458b403d80122cd201dc009168500de004836a80670024545402b80122c92014c0090a1d009e0048366804b109c023401580ee) (ReplayFast.packedGroup 4 0x16001800b000a1eec06181b70d9600a43dd801b011600c2002c0230011000603387bb018600a4001800b000210843eb84a5215e0b5400e831d0c6e013c28d4001800a01f4033800300160b5400090690cae003c0db838d02ca146c016803901520032002c0670f7600a4061842d0fad000600c8015000209e40058ec70042004c01540018026000402e802500ba00dc00280210f763ea4053851c802b005400c40259d8e07ca00ac01300f20052010c2a5053a002a00ac06b004a12747c8400580e201a2000c019023a01ac00284e500010016002800b00d63b0401a4005800a006400a8278800b008401980130076002c7b08047000900ee0098033006b43a41c3851c8067004c037800b1d821eea017c00300cd00b60078027009240f406e402b814a01aa013c035002100967b0800a803b17f4032802c8033001c008400b82ca002a00bc7bb005210bc857400b804e047403d802f001e00746a681590026005c00586df211a3f3c01c8ddd01760064057400b801e00bc08e807b003a35340ac8013002e044c81e80250072368c03a80b1024a002c6ee401d80260072012c00f1a9a065c81e8c78802f005c021401d805e003c0d38061002f2b2c007802f02b2005c02b865706da2a0c3058da500d9005e565802f00ae2a0c5a8800f02b2)) (q (ReplayFast.packedGroup 1 0xc00f805c800300bc000800500160b1c1a085fe800b019c000863b011203aa000c1b7005e00040b28009000a01da004c6df002e1472000c0670002) (ReplayFast.packedGroup 0 0x270022004c003800100ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24833 : (runProg 6 (evenMask 217) (s24833,get4 s24833 0) p24833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h109 h110 h111 h118 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u46 := (R u110 Z2348 110)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24833 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4132,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z968,(R Z5027 u79 79),Z968,Z968⟩,⟨(R u68 Z1864 68),Z6752,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2947 57)⟩,⟨⟨Z248,(R (R Z4453 u32 32) u96 96),Z248,Z248⟩,⟨(R Z1229 u96 96),(R (R (R Z5344 u32 32) u96 96) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2123 121),Z6940,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3341⟩,⟨⟨Z459,(R (R Z4737 u78 78) u79 79),Z459,Z459⟩,⟨(R Z1390 u123 123),(R (R Z5595 u32 32) u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2320 u46 46),Z7177,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3620⟩,⟨⟨(R Z675 u46 46),(R (R Z4882 u78 78) u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1573,(R Z5684 u109 109),Z1573,Z1573⟩,⟨Z2699,Z7386,Z2699,Z2699⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4188,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R (R Z5089 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u110 Z1961 110),Z6783,(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u57 Z3014 57)⟩,⟨⟨Z304,Z4478,Z304,Z304⟩,⟨(R u121 Z1270 121),(R (R Z5431 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u110 Z2175 110),Z7038,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3412⟩,⟨⟨Z523,(R Z4781 u78 78),Z523,Z523⟩,⟨(R Z1442 u96 96),(R (R Z5613 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),Z7213,(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,Z3684⟩,⟨⟨(R Z731 u47 47),(R (R (R Z4924 u32 32) u79 79) u96 96),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1718,Z5814,Z1718,Z1718⟩,⟨(R u53 Z2731 53),Z7434,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4278,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1100 u54 54),Z5135,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2010,Z6869,Z2010,Z2010⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z345 4),Z4566,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1313,(R (R Z5509 u32 32) u96 96),Z1313,Z1313⟩,⟨(R Z2239 u123 123),Z7068,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3469⟩,⟨⟨(R u4 Z566 4),(R Z4825 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1497 u85 85) u125 125),(R (R (R Z5629 u32 32) u96 96) u109 109),(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,⟨Z2576,Z7272,Z2576,Z2576⟩,Z3727⟩,⟨⟨(R u65 Z840 65),(R Z4972 u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,Z5981,Z1787,Z1787⟩,⟨(R u53 Z2808 53),Z7568,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R (R Z3998 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4426 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1153,(R (R Z5238 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2065,Z6910,Z2065,Z2065⟩,(R u64 Z3270 64)⟩,⟨⟨Z384,(R Z4634 u109 109),Z384,Z384⟩,⟨Z1347,Z5556,Z1347,Z1347⟩,⟨Z2276,Z7113,Z2276,Z2276⟩,Z3566⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4844 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1535,(R (R Z5645 u32 32) u96 96),Z1535,Z1535⟩,⟨(R (R Z2663 u113 113) u123 123),Z7333,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,Z3786⟩,⟨⟨Z914,(R Z4993 u79 79),Z914,Z914⟩,⟨(R u4 Z1828 4),Z6719,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2882 u54 54),Z7806,(R Z2882 u54 54),(R Z2882 u54 54)⟩,(R Z4068 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4142,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R (R Z5034 u79 79) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),Z6764,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2952 57)⟩,⟨⟨Z254,(R (R Z4458 u32 32) u96 96),Z254,Z254⟩,⟨(R Z1233 u96 96),(R (R Z5349 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2140,Z6957,Z2140,Z2140⟩,Z3355⟩,⟨⟨Z466,(R (R Z4745 u78 78) u79 79),Z466,Z466⟩,⟨Z1398,(R (R Z5599 u32 32) u96 96),Z1398,Z1398⟩,⟨(R u110 Z2391 110),Z7181,(R u110 Z2391 110),(R u110 Z2391 110)⟩,Z3641⟩,⟨⟨Z707,(R Z4889 u78 78),Z707,Z707⟩,⟨Z1594,Z5707,Z1594,Z1594⟩,⟨Z2706,Z7401,Z2706,Z2706⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4204 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5115 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u110 Z1965 110),Z6791,(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z3062⟩,⟨⟨Z317,Z4490,Z317,Z317⟩,⟨(R u121 Z1277 121),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z7047,Z2198,Z2198⟩,Z3418⟩,⟨⟨(R Z544 u79 79),(R Z4795 u78 78),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1446 u96 96),(R (R (R Z5617 u32 32) u96 96) u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u64 Z2473 64),Z7228,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3692⟩,⟨⟨(R Z779 u32 32),(R Z4941 u79 79),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1735,(R Z5836 u109 109),Z1735,Z1735⟩,⟨(R u118 (R u117 Z2780 117) 118),Z7448,(R u118 (R u117 Z2780 117) 118),(R u118 (R u117 Z2780 117) 118)⟩,Z3891⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4302,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1116,(R Z5171 u109 109),Z1116,Z1116⟩,⟨Z2030,Z6889,Z2030,Z2030⟩,Z3158⟩,⟨⟨(R u4 Z352 4),Z4578,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1320,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1320,Z1320⟩,⟨Z2248,Z7073,Z2248,Z2248⟩,Z3493⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1505,(R (R Z5633 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u118 Z2598 118),Z7295,(R u118 Z2598 118),(R u118 Z2598 118)⟩,Z3733⟩,⟨⟨Z864,(R (R (R Z4980 u32 32) u79 79) u96 96),Z864,Z864⟩,⟨Z1797,Z6185,Z1797,Z1797⟩,⟨(R u53 Z2818 53),Z7633,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4010 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4432 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1163,(R (R Z5242 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2079,Z6921,Z2079,Z2079⟩,(R u64 Z3278 64)⟩,⟨⟨(R u1 Z395 1),Z4658,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1364,Z5570,Z1364,Z1364⟩,⟨Z2284,Z7128,Z2284,Z2284⟩,Z3583⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4848 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5650 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2668,Z7341,Z2668,Z2668⟩,Z3799⟩,⟨⟨Z922,(R Z4998 u79 79),Z922,Z922⟩,⟨(R u4 Z1836 4),Z6733,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2916 57),(R Z4076 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4158 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z5052 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1891 53),Z6770,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2956 57)⟩,⟨⟨Z277,(R (R Z4462 u32 32) u96 96),Z277,Z277⟩,⟨(R u57 Z1242 57),Z5388,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2159 u46 46),Z6972,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3375⟩,⟨⟨(R Z488 u78 78),(R (R Z4750 u78 78) u79 79),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1420 u32 32),(R (R Z5603 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u110 (R (R Z2399 u78 78) u109 109) 110),Z7192,(R u110 (R (R Z2399 u78 78) u109 109) 110),(R u110 (R (R Z2399 u78 78) u109 109) 110)⟩,Z3651⟩,⟨⟨Z713,(R Z4895 u78 78),Z713,Z713⟩,⟨(R (R Z1603 u79 79) u96 96),Z5757,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2713,Z7421,Z2713,Z2713⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4222 u109 109),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u118 (R u110 Z1970 110) 118),Z6819,(R u118 (R u110 Z1970 110) 118),(R u118 (R u110 Z1970 110) 118)⟩,(R u64 Z3071 64)⟩,⟨⟨Z330,Z4502,Z330,Z330⟩,⟨Z1288,(R (R Z5439 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u111 Z2216 111),Z7056,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3425⟩,⟨⟨(R u4 Z551 4),(R Z4810 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1471,(R (R Z5621 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u111 (R u110 Z2484 110) 111),Z7233,(R u111 (R u110 Z2484 110) 111),(R u111 (R u110 Z2484 110) 111)⟩,Z3712⟩,⟨⟨(R Z784 u32 32),(R Z4949 u79 79),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1755,Z5858,Z1755,Z1755⟩,⟨(R u118 (R u117 Z2784 117) 118),Z7477,(R u118 (R u117 Z2784 117) 118),(R u118 (R u117 Z2784 117) 118)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4340 u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1123 u85 85),Z5192,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z2038,Z6901,Z2038,Z2038⟩,Z3211⟩,⟨⟨(R u68 Z366 68),Z4598,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1331,(R (R Z5517 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2266,Z7080,Z2266,Z2266⟩,Z3531⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1509,(R (R Z5637 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2613,Z7299,Z2613,Z2613⟩,Z3739⟩,⟨⟨Z879,(R (R (R Z4984 u32 32) u79 79) u96 96),Z879,Z879⟩,⟨Z1813,Z6455,Z1813,Z1813⟩,⟨(R u53 Z2822 53),Z7646,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1179 u85 85) u119 119),(R (R Z5246 u32 32) u96 96),(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨Z2083,Z6925,Z2083,Z2083⟩,(R u64 (R Z3289 u32 32) 64)⟩,⟨⟨(R u65 Z421 65),Z4682,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1369,(R (R Z5587 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2290,Z7139,Z2290,Z2290⟩,Z3589⟩,⟨⟨Z657,(R Z4857 u78 78),Z657,Z657⟩,⟨Z1565,Z5659,Z1565,Z1565⟩,⟨Z2678,Z7354,Z2678,Z2678⟩,Z3806⟩,⟨⟨Z940,(R Z5003 u79 79),Z940,Z940⟩,⟨(R u68 Z1851 68),Z6738,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2921 57),(R (R Z4092 u79 79) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4172,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z5074,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6779,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3010 57)⟩,⟨⟨Z290,Z4470,Z290,Z290⟩,⟨(R u57 Z1253 57),Z5417,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2166,Z6987,Z2166,Z2166⟩,Z3384⟩,⟨⟨Z512,(R Z4763 u78 78),Z512,Z512⟩,⟨Z1430,(R (R Z5608 u32 32) u96 96),Z1430,Z1430⟩,⟨(R u111 Z2444 111),Z7196,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3677⟩,⟨⟨Z722,(R Z4903 u78 78),Z722,Z722⟩,⟨(R u65 Z1689 65),Z5770,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2717,Z7426,Z2717,Z2717⟩,Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4262 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R (R Z5123 u32 32) u96 96),Z1087,Z1087⟩,⟨(R Z2001 u47 47),Z6842,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u4 Z335 4),(R Z4522 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1305,Z5453,Z1305,Z1305⟩,⟨Z2224,Z7061,Z2224,Z2224⟩,Z3451⟩,⟨⟨(R u4 Z560 4),(R Z4819 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1476,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1476,Z1476⟩,⟨(R u110 Z2495 110),Z7251,(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3721⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4956 u79 79),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1763,Z5864,Z1763,Z1763⟩,⟨(R u118 (R u117 Z2788 117) 118),Z7504,(R u118 (R u117 Z2788 117) 118),(R u118 (R u117 Z2788 117) 118)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4420,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1137,(R (R Z5222 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2055,Z6906,Z2055,Z2055⟩,(R u64 Z3265 64)⟩,⟨⟨(R u68 Z373 68),(R Z4628 u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1339 u122 122),Z5529,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2271,Z7089,Z2271,Z2271⟩,Z3542⟩,⟨⟨Z602,(R (R (R Z4837 u32 32) u78 78) u96 96),Z602,Z602⟩,⟨Z1519,(R (R Z5641 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2639,Z7305,Z2639,Z2639⟩,Z3775⟩,⟨⟨Z895,(R (R (R Z4988 u32 32) u79 79) u96 96),Z895,Z895⟩,⟨Z1818,Z6714,Z1818,Z1818⟩,⟨(R u64 Z2876 64),Z7673,(R u64 Z2876 64),(R u64 Z2876 64)⟩,(R Z4052 u79 79)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4445 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1208 u32 32),(R (R Z5340 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2095 57),Z6936,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3331⟩,⟨⟨(R u65 Z428 65),Z4720,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R (R Z5591 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2294,Z7161,Z2294,Z2294⟩,Z3595⟩,⟨⟨Z664,(R (R Z4876 u78 78) u109 109),Z664,Z664⟩,⟨Z1569,Z5676,Z1569,Z1569⟩,⟨Z2693,Z7360,Z2693,Z2693⟩,Z3829⟩,⟨⟨Z961,(R Z5008 u79 79),Z961,Z961⟩,⟨(R u68 Z1859 68),Z6746,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2928 57),(R Z4118 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4137 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z969,(R Z5028 u79 79),Z969,Z969⟩,⟨Z1865,Z6757,Z1865,Z1865⟩,(R u57 Z2948 57)⟩,⟨⟨Z249,(R (R Z4454 u32 32) u96 96),Z249,Z249⟩,⟨(R Z1230 u96 96),(R (R Z5345 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2125 121),Z6941,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3351⟩,⟨⟨Z461,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z461,Z461⟩,⟨(R Z1391 u123 123),(R (R Z5596 u32 32) u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u110 Z2385 110),Z7178,(R u110 Z2385 110),(R u110 Z2385 110)⟩,Z3632⟩,⟨⟨(R Z676 u46 46),(R Z4883 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1578 u32 32),(R Z5685 u109 109),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2700,Z7398,Z2700,Z2700⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4190,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R (R Z5102 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u118 Z1962 118),Z6785,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u57 Z3015 57)⟩,⟨⟨Z306,(R Z4482 u109 109),Z306,Z306⟩,⟨(R u121 Z1271 121),(R (R Z5432 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u110 Z2180 110),Z7041,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3413⟩,⟨⟨Z535,(R (R (R Z4786 u32 32) u78 78) u96 96),Z535,Z535⟩,⟨(R Z1443 u96 96),(R (R Z5614 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2454,Z7215,Z2454,Z2454⟩,Z3686⟩,⟨⟨Z759,(R Z4925 u79 79),Z759,Z759⟩,⟨Z1723,(R Z5824 u109 109),Z1723,Z1723⟩,⟨(R u53 Z2732 53),Z7444,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4282 u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1101 u54 54),Z5137,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u111 Z2012 111),Z6884,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z346 4),Z4570,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1315,(R (R Z5510 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2242,Z7070,Z2242,Z2242⟩,Z3470⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1498 u85 85) u125 125),(R (R (R Z5630 u32 32) u96 96) u109 109),(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,⟨(R Z2581 u54 54),Z7278,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3729⟩,⟨⟨(R u65 Z845 65),(R Z4977 u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z6105,Z1788,Z1788⟩,⟨(R u53 Z2809 53),Z7580,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R (R Z4000 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4428 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1154,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1154,Z1154⟩,⟨Z2066,Z6911,Z2066,Z2066⟩,(R u64 Z3272 64)⟩,⟨⟨Z387,(R Z4635 u109 109),Z387,Z387⟩,⟨Z1349,Z5557,Z1349,Z1349⟩,⟨Z2278,Z7116,Z2278,Z2278⟩,Z3575⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4845 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5647 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R (R Z2665 u113 113) u119 119) u123 123),Z7335,(R (R (R Z2665 u113 113) u119 119) u123 123),(R (R (R Z2665 u113 113) u119 119) u123 123)⟩,Z3787⟩,⟨⟨Z915,(R (R Z4994 u79 79) u109 109),Z915,Z915⟩,⟨(R u4 Z1831 4),Z6725,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u118 Z2898 118),Z7810,(R u118 Z2898 118),(R u118 Z2898 118)⟩,(R (R (R Z4069 u32 32) u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4150,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R Z5035 u79 79) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1881 53),Z6767,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u57 Z2953 57)⟩,⟨⟨Z264,(R (R Z4459 u32 32) u96 96),Z264,Z264⟩,⟨(R Z1234 u96 96),(R (R Z5350 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2151,Z6961,Z2151,Z2151⟩,Z3357⟩,⟨⟨Z476,(R (R Z4747 u78 78) u79 79),Z476,Z476⟩,⟨(R Z1415 u32 32),(R (R (R Z5600 u32 32) u96 96) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u110 (R (R Z2396 u78 78) u109 109) 110),Z7182,(R u110 (R (R Z2396 u78 78) u109 109) 110),(R u110 (R (R Z2396 u78 78) u109 109) 110)⟩,Z3642⟩,⟨⟨Z708,(R Z4890 u78 78),Z708,Z708⟩,⟨Z1597,Z5713,Z1597,Z1597⟩,⟨Z2707,Z7405,Z2707,Z2707⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4206,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5116 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u118 Z1966 118),Z6794,(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u64 Z3064 64)⟩,⟨⟨Z323,Z4494,Z323,Z323⟩,⟨(R u121 Z1279 121),(R (R Z5436 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u47 47),Z7048,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3420⟩,⟨⟨(R Z545 u79 79),(R Z4798 u78 78),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1447,(R (R Z5618 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u64 Z2474 64),Z7229,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3696⟩,⟨⟨Z780,(R Z4943 u79 79),Z780,Z780⟩,⟨Z1736,(R Z5837 u109 109),Z1736,Z1736⟩,⟨(R u118 (R u117 Z2781 117) 118),Z7451,(R u118 (R u117 Z2781 117) 118),(R u118 (R u117 Z2781 117) 118)⟩,Z3892⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4312,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u118 Z1117 118),Z5176,(R u118 Z1117 118),(R u118 Z1117 118)⟩,⟨Z2031,Z6891,Z2031,Z2031⟩,(R u64 Z3171 64)⟩,⟨⟨(R u4 Z353 4),Z4586,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1322,(R (R Z5514 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2254,Z7074,Z2254,Z2254⟩,Z3498⟩,⟨⟨(R u68 Z583 68),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1506,(R (R Z5634 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u118 Z2599 118),Z7296,(R u118 Z2599 118),(R u118 Z2599 118)⟩,Z3735⟩,⟨⟨Z869,(R (R (R Z4981 u32 32) u79 79) u96 96),Z869,Z869⟩,⟨Z1803,Z6245,Z1803,Z1803⟩,⟨(R u53 Z2819 53),Z7643,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4014 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4434 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1172,(R (R Z5243 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2080,Z6922,Z2080,Z2080⟩,(R u64 Z3281 64)⟩,⟨⟨(R u1 Z398 1),Z4660,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1366,Z5575,Z1366,Z1366⟩,⟨Z2285,Z7131,Z2285,Z2285⟩,Z3585⟩,⟨⟨Z653,(R Z4852 u78 78),Z653,Z653⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5651 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2671,Z7343,Z2671,Z2671⟩,Z3801⟩,⟨⟨Z926,(R Z4999 u79 79),Z926,Z926⟩,⟨(R u4 Z1837 4),Z6734,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2917 57),(R Z4080 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4160 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z5054 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,Z6773,Z1924,Z1924⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z279 u78 78),(R (R Z4464 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5395 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2161 u46 46),Z6973,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3376⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4755 u32 32) u78 78) u96 96),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1423,(R (R Z5604 u32 32) u96 96),Z1423,Z1423⟩,⟨(R u111 Z2432 111),Z7193,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3671⟩,⟨⟨Z716,(R Z4896 u78 78),Z716,Z716⟩,⟨(R (R Z1604 u79 79) u96 96),Z5759,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2714,Z7423,Z2714,Z2714⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4226,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1039 53),(R (R Z5120 u32 32) u96 96),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1977,Z6821,Z1977,Z1977⟩,Z3072⟩,⟨⟨(R Z332 u79 79),Z4504,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1299,(R (R Z5440 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2219,Z7057,Z2219,Z2219⟩,Z3427⟩,⟨⟨(R u4 Z554 4),(R Z4811 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1472,(R (R Z5622 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u111 Z2485 111),Z7236,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3713⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z4953 u32 32) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1760,Z5860,Z1760,Z1760⟩,⟨(R u118 (R u117 Z2785 117) 118),Z7490,(R u118 (R u117 Z2785 117) 118),(R u118 (R u117 Z2785 117) 118)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4348,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,(R (R Z5195 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2044,Z6902,Z2044,Z2044⟩,(R u64 Z3218 64)⟩,⟨⟨(R u68 Z367 68),Z4606,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1336 u122 122),(R (R Z5518 u32 32) u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2267,Z7083,Z2267,Z2267⟩,Z3533⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1510,(R (R Z5638 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2623,Z7300,Z2623,Z2623⟩,Z3741⟩,⟨⟨Z882,(R (R (R Z4985 u32 32) u79 79) u96 96),Z882,Z882⟩,⟨Z1814,Z6471,Z1814,Z1814⟩,⟨Z2859,Z7647,Z2859,Z2859⟩,(R Z4034 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1181 u85 85) u119 119),(R (R Z5314 u32 32) u96 96),(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨(R u57 Z2086 57),Z6926,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3317⟩,⟨⟨(R u65 Z422 65),Z4692,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1370,(R (R Z5588 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2291,Z7143,Z2291,Z2291⟩,Z3591⟩,⟨⟨Z658,(R Z4864 u78 78),Z658,Z658⟩,⟨Z1566,Z5662,Z1566,Z1566⟩,⟨Z2680,Z7355,Z2680,Z2680⟩,Z3808⟩,⟨⟨Z941,(R (R Z5004 u79 79) u109 109),Z941,Z941⟩,⟨(R u68 Z1853 68),Z6740,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2922 57),(R Z4100 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4178,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R (R Z5075 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6780,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z3011 57)⟩,⟨⟨Z301,Z4472,Z301,Z301⟩,⟨(R u57 Z1254 57),(R (R Z5418 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u110 Z2167 110),Z6995,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3385⟩,⟨⟨Z514,(R Z4765 u78 78),Z514,Z514⟩,⟨Z1435,(R (R (R Z5609 u32 32) u96 96) u109 109),Z1435,Z1435⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),Z7197,(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,Z3679⟩,⟨⟨(R Z728 u47 47),(R (R (R Z4908 u32 32) u79 79) u96 96),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u65 Z1700 65),Z5787,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2718,Z7428,Z2718,Z2718⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4264 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R (R Z5124 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z2002 u47 47),Z6843,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u4 Z339 4),Z4554,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1308,Z5478,Z1308,Z1308⟩,⟨(R u111 Z2226 111),Z7062,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3456⟩,⟨⟨(R u4 Z561 4),(R Z4822 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1485,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7259,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3722⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4964 u79 79),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1765,Z5866,Z1765,Z1765⟩,⟨(R u118 (R u117 Z2789 117) 118),Z7506,(R u118 (R u117 Z2789 117) 118),(R u118 (R u117 Z2789 117) 118)⟩,(R Z3990 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4421 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1146,(R (R Z5235 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2056,Z6907,Z2056,Z2056⟩,(R u64 Z3266 64)⟩,⟨⟨(R u68 Z377 68),(R Z4630 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1340 u122 122),Z5530,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2272,Z7108,Z2272,Z2272⟩,Z3543⟩,⟨⟨Z603,(R Z4838 u78 78),Z603,Z603⟩,⟨Z1520,(R (R Z5642 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2649,Z7308,Z2649,Z2649⟩,Z3778⟩,⟨⟨Z908,(R (R (R Z4989 u32 32) u79 79) u96 96),Z908,Z908⟩,⟨(R u4 Z1822 4),Z6715,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u64 Z2877 64),Z7691,(R u64 Z2877 64),(R u64 Z2877 64)⟩,(R Z4056 u79 79)⟩⟩,⟨⟨⟨(R (R Z225 u85 85) u101 101),(R (R Z4446 u32 32) u96 96),(R (R Z225 u85 85) u101 101),(R (R Z225 u85 85) u101 101)⟩,⟨Z1212,(R (R Z5341 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u121 Z2112 121),Z6937,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3333⟩,⟨⟨(R u65 Z430 65),Z4724,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,(R (R Z5592 u32 32) u96 96),Z1378,Z1378⟩,⟨(R (R Z2316 u46 46) u47 47),Z7173,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3596⟩,⟨⟨Z666,(R (R Z4879 u78 78) u109 109),Z666,Z666⟩,⟨Z1570,Z5678,Z1570,Z1570⟩,⟨Z2694,Z7364,Z2694,Z2694⟩,Z3830⟩,⟨⟨Z964,(R Z5010 u79 79),Z964,Z964⟩,⟨(R u68 Z1860 68),Z6748,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2929 57),(R Z4120 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4138 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,(R (R Z5029 u79 79) u109 109),Z970,Z970⟩,⟨(R u53 Z1874 53),Z6758,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2949 57)⟩,⟨⟨Z250,(R (R Z4455 u32 32) u96 96),Z250,Z250⟩,⟨Z1231,(R (R Z5346 u32 32) u96 96),Z1231,Z1231⟩,⟨(R Z2131 u109 109),Z6944,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3352⟩,⟨⟨Z462,(R (R (R Z4743 u78 78) u79 79) u109 109),Z462,Z462⟩,⟨(R Z1393 u123 123),(R (R Z5597 u32 32) u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u110 Z2386 110),Z7179,(R u110 Z2386 110),(R u110 Z2386 110)⟩,Z3633⟩,⟨⟨(R Z677 u46 46),(R Z4885 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1590,(R Z5686 u109 109),Z1590,Z1590⟩,⟨Z2701,Z7399,Z2701,Z2701⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4202 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z5108,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1963,Z6787,Z1963,Z1963⟩,Z3052⟩,⟨⟨Z310,(R Z4484 u109 109),Z310,Z310⟩,⟨(R u121 Z1274 121),(R (R Z5433 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2186 u122 122),Z7042,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3415⟩,⟨⟨(R Z540 u79 79),(R Z4789 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1444,(R (R Z5615 u32 32) u96 96),Z1444,Z1444⟩,⟨(R u64 Z2471 64),Z7220,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3689⟩,⟨⟨Z760,(R (R (R Z4939 u32 32) u79 79) u96 96),Z760,Z760⟩,⟨Z1729,(R Z5826 u109 109),Z1729,Z1729⟩,⟨(R u53 Z2735 53),Z7445,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3887⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4286,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1102 u54 54),Z5164,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u111 Z2021 111),Z6885,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z347 4),Z4572,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,(R (R Z5511 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2243,Z7071,Z2243,Z2243⟩,Z3471⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R (R Z5631 u32 32) u96 96) u109 109),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R Z2582 u54 54),Z7281,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3730⟩,⟨⟨(R u65 Z851 65),(R Z4978 u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,Z6121,Z1789,Z1789⟩,⟨(R u53 Z2810 53),Z7582,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4429 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1155,(R (R Z5240 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2077,Z6917,Z2077,Z2077⟩,(R u64 Z3275 64)⟩,⟨⟨(R u1 Z389 1),(R Z4648 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1351,(R Z5559 u109 109),Z1351,Z1351⟩,⟨Z2280,Z7118,Z2280,Z2280⟩,Z3577⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4846 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R Z1548 u96 96),(R (R Z5648 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2666,Z7337,Z2666,Z2666⟩,Z3789⟩,⟨⟨Z916,(R Z4995 u79 79),Z916,Z916⟩,⟨(R u4 Z1833 4),Z6726,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2910 u119 119) u128 128),Z7821,(R (R Z2910 u119 119) u128 128),(R (R Z2910 u119 119) u128 128)⟩,(R (R (R Z4070 u32 32) u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4154,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z5038 u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z6768,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z275 u78 78),(R (R Z4460 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1235,(R (R Z5351 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2152,Z6962,Z2152,Z2152⟩,Z3359⟩,⟨⟨Z482,(R (R Z4748 u78 78) u79 79),Z482,Z482⟩,⟨Z1418,(R (R Z5601 u32 32) u96 96),Z1418,Z1418⟩,⟨(R u110 (R (R Z2397 u78 78) u109 109) 110),Z7190,(R u110 (R (R Z2397 u78 78) u109 109) 110),(R u110 (R (R Z2397 u78 78) u109 109) 110)⟩,Z3644⟩,⟨⟨Z710,(R Z4892 u78 78),Z710,Z710⟩,⟨(R (R Z1600 u79 79) u96 96),Z5715,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2709,Z7409,Z2709,Z2709⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4214,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5117 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u118 (R u110 Z1967 110) 118),Z6796,(R u118 (R u110 Z1967 110) 118),(R u118 (R u110 Z1967 110) 118)⟩,(R u64 Z3069 64)⟩,⟨⟨(R Z328 u79 79),Z4496,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1280 121),(R (R Z5437 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2212 u47 47),Z7051,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3422⟩,⟨⟨Z546,(R (R (R Z4800 u32 32) u78 78) u96 96),Z546,Z546⟩,⟨Z1469,(R (R Z5619 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u111 (R u110 Z2481 110) 111),Z7230,(R u111 (R u110 Z2481 110) 111),(R u111 (R u110 Z2481 110) 111)⟩,Z3707⟩,⟨⟨(R Z781 u32 32),(R (R Z4944 u79 79) u109 109),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1738,Z5855,Z1738,Z1738⟩,⟨(R u118 (R u117 Z2782 117) 118),Z7455,(R u118 (R u117 Z2782 117) 118),(R u118 (R u117 Z2782 117) 118)⟩,(R (R Z3974 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4318 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u118 Z1118 118),Z5190,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨Z2032,Z6895,Z2032,Z2032⟩,(R (R Z3183 u46 46) u54 54)⟩,⟨⟨(R u68 Z361 68),Z4588,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1325,(R (R Z5515 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2264,Z7076,Z2264,Z2264⟩,Z3527⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1507,(R (R Z5635 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2602,Z7297,Z2602,Z2602⟩,Z3737⟩,⟨⟨Z871,(R (R (R Z4982 u32 32) u79 79) u96 96),Z871,Z871⟩,⟨Z1805,Z6269,Z1805,Z1805⟩,⟨(R u53 Z2820 53),Z7644,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4018 u78 78) u109 109)⟩⟩,⟨⟨⟨Z175,(R (R Z4436 u32 32) u96 96),Z175,Z175⟩,⟨(R (R Z1177 u85 85) u119 119),(R (R Z5244 u32 32) u96 96),(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨Z2081,Z6923,Z2081,Z2081⟩,(R u64 (R Z3286 u32 32) 64)⟩,⟨⟨(R u65 Z415 65),Z4668,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1367,Z5582,Z1367,Z1367⟩,⟨Z2287,Z7132,Z2287,Z2287⟩,Z3586⟩,⟨⟨Z654,(R Z4855 u78 78),Z654,Z654⟩,⟨Z1553,(R (R Z5652 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2672,Z7347,Z2672,Z2672⟩,Z3803⟩,⟨⟨Z935,(R Z5000 u79 79),Z935,Z935⟩,⟨(R u4 Z1838 4),Z6736,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2918 57),(R Z4084 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4162,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z5056 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1931,Z6774,Z1931,Z1931⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z280 u78 78),(R (R Z4466 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1250 57),(R Z5396 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u110 Z2163 110),Z6982,(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z3380⟩,⟨⟨(R Z492 u78 78),(R (R Z4760 u78 78) u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1424,(R (R Z5605 u32 32) u96 96),Z1424,Z1424⟩,⟨(R u111 Z2433 111),Z7194,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3674⟩,⟨⟨Z717,(R Z4901 u78 78),Z717,Z717⟩,⟨(R Z1605 u79 79),Z5760,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2715,Z7424,Z2715,Z2715⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4238,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R (R Z5121 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1984,Z6823,Z1984,Z1984⟩,Z3098⟩,⟨⟨(R Z333 u79 79),Z4512,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1300,(R (R Z5441 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u111 Z2220 111),Z7058,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3428⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,(R (R Z5623 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u111 Z2487 111),Z7242,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3718⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4954 u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1761,Z5861,Z1761,Z1761⟩,⟨(R u118 (R u117 Z2786 117) 118),Z7495,(R u118 (R u117 Z2786 117) 118),(R u118 (R u117 Z2786 117) 118)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4370 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1134,(R (R Z5209 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2047,Z6904,Z2047,Z2047⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z371 68),Z4616,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1337 u122 122),(R (R Z5519 u32 32) u96 96),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2268,Z7084,Z2268,Z2268⟩,Z3539⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1517,(R (R Z5639 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2634,Z7301,Z2634,Z2634⟩,Z3756⟩,⟨⟨Z885,(R (R (R Z4986 u32 32) u79 79) u96 96),Z885,Z885⟩,⟨Z1815,Z6473,Z1815,Z1815⟩,⟨(R u64 Z2868 64),Z7650,(R u64 Z2868 64),(R u64 Z2868 64)⟩,(R Z4038 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4442 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1182,(R (R Z5327 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6934,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨(R u65 Z424 65),Z4694,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R (R Z5589 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2292,Z7145,Z2292,Z2292⟩,Z3593⟩,⟨⟨Z660,(R Z4873 u78 78),Z660,Z660⟩,⟨Z1567,Z5668,Z1567,Z1567⟩,⟨Z2690,Z7356,Z2690,Z2690⟩,Z3809⟩,⟨⟨Z952,(R Z5005 u79 79),Z952,Z952⟩,⟨(R u68 Z1854 68),Z6742,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2926 57),(R Z4104 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4180,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z5086,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6781,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3012 57)⟩,⟨⟨Z302,Z4474,Z302,Z302⟩,⟨(R u121 Z1265 121),Z5424,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u110 Z2169 110),Z7025,(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3386⟩,⟨⟨Z515,(R Z4766 u78 78),Z515,Z515⟩,⟨Z1436,(R (R Z5610 u32 32) u96 96),Z1436,Z1436⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),Z7200,(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,Z3682⟩,⟨⟨(R Z729 u47 47),(R Z4918 u79 79),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R (R Z1706 u101 101) u113 113),Z5809,(R (R Z1706 u101 101) u113 113),(R (R Z1706 u101 101) u113 113)⟩,⟨(R u53 Z2728 53),Z7429,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4266,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,(R (R Z5125 u32 32) u96 96),Z1090,Z1090⟩,⟨(R Z2003 u47 47),Z6850,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u4 Z340 4),(R Z4560 u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1310,Z5479,Z1310,Z1310⟩,⟨(R u111 Z2228 111),Z7063,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3458⟩,⟨⟨(R u4 Z563 4),(R Z4823 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1495 u85 85) u125 125),(R (R (R Z5627 u32 32) u96 96) u109 109),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7265,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3725⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4966 u32 32) u79 79) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1770,Z5869,Z1770,Z1770⟩,⟨(R u118 Z2805 118),Z7516,(R u118 Z2805 118),(R u118 Z2805 118)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4422 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1150,(R (R Z5236 u32 32) u96 96),Z1150,Z1150⟩,⟨Z2059,Z6908,Z2059,Z2059⟩,(R u64 Z3267 64)⟩,⟨⟨(R u68 Z378 68),(R Z4632 u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1341,Z5538,Z1341,Z1341⟩,⟨Z2274,Z7110,Z2274,Z2274⟩,Z3550⟩,⟨⟨Z609,(R (R Z4841 u78 78) u109 109),Z609,Z609⟩,⟨Z1531,(R (R Z5643 u32 32) u96 96),Z1531,Z1531⟩,⟨(R (R (R Z2660 u113 113) u119 119) u123 123),Z7314,(R (R (R Z2660 u113 113) u119 119) u123 123),(R (R (R Z2660 u113 113) u119 119) u123 123)⟩,Z3780⟩,⟨⟨Z911,(R (R (R Z4990 u32 32) u79 79) u96 96),Z911,Z911⟩,⟨(R u4 Z1825 4),Z6716,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2878,Z7754,Z2878,Z2878⟩,(R Z4064 u79 79)⟩⟩,⟨⟨⟨Z228,(R (R Z4450 u32 32) u96 96),Z228,Z228⟩,⟨Z1215,(R (R Z5342 u32 32) u96 96),Z1215,Z1215⟩,⟨(R u121 Z2117 121),Z6938,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3337⟩,⟨⟨(R u65 Z431 65),(R (R Z4733 u78 78) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R (R Z5593 u32 32) u96 96),Z1379,Z1379⟩,⟨(R (R Z2318 u46 46) u47 47),Z7174,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3611⟩,⟨⟨Z669,(R (R Z4880 u78 78) u109 109),Z669,Z669⟩,⟨Z1571,Z5679,Z1571,Z1571⟩,⟨Z2697,Z7377,Z2697,Z2697⟩,Z3833⟩,⟨⟨Z966,(R Z5017 u79 79),Z966,Z966⟩,⟨(R u68 Z1862 68),Z6749,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2944 121),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4140 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z973 4),(R (R Z5032 u79 79) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1877 53),Z6762,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u57 Z2951 57)⟩,⟨⟨Z251,(R (R Z4456 u32 32) u96 96),Z251,Z251⟩,⟨(R Z1232 u96 96),(R (R Z5348 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2136,Z6953,Z2136,Z2136⟩,Z3353⟩,⟨⟨Z464,(R (R Z4744 u78 78) u79 79),Z464,Z464⟩,⟨Z1394,(R (R Z5598 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u110 Z2388 110),Z7180,(R u110 Z2388 110),(R u110 Z2388 110)⟩,Z3637⟩,⟨⟨Z706,(R Z4887 u78 78),Z706,Z706⟩,⟨Z1592,Z5706,Z1592,Z1592⟩,⟨Z2703,Z7400,Z2703,Z2703⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4203 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z5113,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u118 (R u110 Z1964 110) 118),Z6788,(R u118 (R u110 Z1964 110) 118),(R u118 (R u110 Z1964 110) 118)⟩,(R u64 Z3057 64)⟩,⟨⟨Z311,Z4486,Z311,Z311⟩,⟨(R u121 Z1276 121),(R (R Z5434 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,Z7046,Z2189,Z2189⟩,Z3417⟩,⟨⟨(R Z541 u79 79),(R Z4794 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1445 u96 96),(R (R Z5616 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2472,Z7227,Z2472,Z2472⟩,Z3691⟩,⟨⟨Z762,(R Z4940 u79 79),Z762,Z762⟩,⟨Z1734,(R Z5827 u109 109),Z1734,Z1734⟩,⟨(R (R u53 Z2736 53) u54 54),Z7447,(R (R u53 Z2736 53) u54 54),(R (R u53 Z2736 53) u54 54)⟩,Z3889⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4290,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u118 Z1115 118),(R Z5170 u109 109),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨(R (R Z2026 u101 101) u119 119),Z6886,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z351 4),Z4574,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1317,(R (R Z5512 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2245,Z7072,Z2245,Z2245⟩,Z3472⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4828 u32 32) u78 78) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1500,(R (R Z5632 u32 32) u96 96),Z1500,Z1500⟩,⟨(R Z2585 u54 54),Z7293,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3732⟩,⟨⟨(R (R Z859 u85 85) u113 113),(R (R (R Z4979 u32 32) u79 79) u96 96),(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,⟨Z1790,Z6125,Z1790,Z1790⟩,⟨(R u53 Z2817 53),Z7586,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4006 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4430 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1160,(R (R Z5241 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2078,Z6920,Z2078,Z2078⟩,(R u64 Z3276 64)⟩,⟨⟨(R u1 Z392 1),Z4650,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1363,(R Z5564 u109 109),Z1363,Z1363⟩,⟨Z2282,Z7122,Z2282,Z2282⟩,Z3581⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4847 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5649 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2667,Z7338,Z2667,Z2667⟩,Z3791⟩,⟨⟨Z917,(R Z4997 u79 79),Z917,Z917⟩,⟨(R u4 Z1834 4),Z6732,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2914 57),Z7835,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R (R Z4072 u32 32) u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4156,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z5044 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1888 53),Z6769,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z276 u78 78),(R (R Z4461 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1239 57),Z5362,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2157 u46 46),Z6963,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3373⟩,⟨⟨(R Z487 u78 78),(R (R Z4749 u78 78) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1419 u32 32),(R (R Z5602 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u110 (R (R Z2398 u78 78) u109 109) 110),Z7191,(R u110 (R (R Z2398 u78 78) u109 109) 110),(R u110 (R (R Z2398 u78 78) u109 109) 110)⟩,Z3647⟩,⟨⟨Z711,(R Z4894 u78 78),Z711,Z711⟩,⟨(R (R Z1602 u79 79) u96 96),Z5748,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2710,Z7417,Z2710,Z2710⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4218,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5118 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u110 Z1968 110),Z6804,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z329 u79 79),Z4498,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1282,(R (R Z5438 u32 32) u96 96),Z1282,Z1282⟩,⟨(R Z2215 u47 47),Z7053,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3424⟩,⟨⟨(R u4 Z548 4),(R (R Z4805 u78 78) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1470,(R (R Z5620 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u111 (R u110 Z2482 110) 111),Z7232,(R u111 (R u110 Z2482 110) 111),(R u111 (R u110 Z2482 110) 111)⟩,Z3710⟩,⟨⟨(R Z783 u32 32),(R Z4948 u79 79),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1743,Z5856,Z1743,Z1743⟩,⟨(R u118 (R u117 Z2783 117) 118),Z7459,(R u118 (R u117 Z2783 117) 118),(R u118 (R u117 Z2783 117) 118)⟩,(R (R Z3976 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4324,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u118 Z1121 118),Z5191,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2033,Z6896,Z2033,Z2033⟩,(R u118 (R u110 Z3204 110) 118)⟩,⟨⟨(R u68 Z365 68),(R Z4590 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1326,(R (R Z5516 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2265,Z7077,Z2265,Z2265⟩,Z3530⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1508,(R (R Z5636 u32 32) u96 96),Z1508,Z1508⟩,⟨(R (R Z2610 u113 113) u122 122),Z7298,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3738⟩,⟨⟨Z877,(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),Z877,Z877⟩,⟨Z1808,Z6453,Z1808,Z1808⟩,⟨(R u53 Z2821 53),Z7645,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4022 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1178 u85 85) u119 119),(R (R Z5245 u32 32) u96 96),(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨Z2082,Z6924,Z2082,Z2082⟩,(R u64 (R Z3287 u32 32) 64)⟩,⟨⟨(R u65 Z418 65),Z4676,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1368,Z5584,Z1368,Z1368⟩,⟨Z2289,Z7135,Z2289,Z2289⟩,Z3587⟩,⟨⟨Z655,(R Z4856 u78 78),Z655,Z655⟩,⟨Z1564,Z5654,Z1564,Z1564⟩,⟨Z2677,Z7353,Z2677,Z2677⟩,Z3805⟩,⟨⟨Z938,(R Z5001 u79 79),Z938,Z938⟩,⟨(R u68 Z1848 68),Z6737,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2920 57),(R Z4088 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4166,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R (R Z5060 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,Z6777,Z1937,Z1937⟩,(R u57 Z3003 57)⟩,⟨⟨Z281,(R (R Z4468 u32 32) u96 96),Z281,Z281⟩,⟨(R u57 Z1251 57),Z5416,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2164,Z6983,Z2164,Z2164⟩,Z3382⟩,⟨⟨Z493,(R Z4761 u78 78),Z493,Z493⟩,⟨Z1429,(R (R Z5606 u32 32) u96 96),Z1429,Z1429⟩,⟨(R u111 Z2435 111),Z7195,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3675⟩,⟨⟨Z719,(R Z4902 u78 78),Z719,Z719⟩,⟨(R u1 Z1663 1),(R Z5764 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2716,Z7425,Z2716,Z2716⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4242,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1082,(R (R Z5122 u32 32) u96 96),Z1082,Z1082⟩,⟨(R Z1998 u47 47),Z6829,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z334,Z4514,Z334,Z334⟩,⟨Z1302,(R (R Z5442 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u111 Z2222 111),Z7059,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3430⟩,⟨⟨(R u4 Z557 4),(R (R Z4818 u78 78) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1474,(R (R Z5624 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u110 Z2493 110),Z7248,(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3719⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4955 u79 79),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1762,Z5862,Z1762,Z1762⟩,⟨(R u118 (R u117 Z2787 117) 118),Z7502,(R u118 (R u117 Z2787 117) 118),(R u118 (R u117 Z2787 117) 118)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4412,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,Z5210,Z1135,Z1135⟩,⟨Z2052,Z6905,Z2052,Z2052⟩,(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128)⟩,⟨⟨(R u68 Z372 68),(R Z4626 u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1338 u122 122),(R (R Z5520 u32 32) u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2270,Z7087,Z2270,Z2270⟩,Z3540⟩,⟨⟨Z599,(R (R (R Z4836 u32 32) u78 78) u96 96),Z599,Z599⟩,⟨Z1518,(R (R Z5640 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2635,Z7302,Z2635,Z2635⟩,Z3763⟩,⟨⟨Z888,(R (R (R Z4987 u32 32) u79 79) u96 96),Z888,Z888⟩,⟨Z1816,Z6493,Z1816,Z1816⟩,⟨Z2869,Z7662,Z2869,Z2869⟩,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4444 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1186,Z5338,Z1186,Z1186⟩,⟨(R u57 Z2093 57),Z6935,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3321⟩,⟨⟨(R u65 Z427 65),Z4716,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1373,Z1373⟩,⟨Z2293,Z7150,Z2293,Z2293⟩,Z3594⟩,⟨⟨Z663,(R Z4874 u78 78),Z663,Z663⟩,⟨Z1568,Z5669,Z1568,Z1568⟩,⟨Z2692,Z7357,Z2692,Z2692⟩,Z3823⟩,⟨⟨Z956,(R Z5007 u79 79),Z956,Z956⟩,⟨(R u68 Z1857 68),Z6743,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2927 57),(R Z4112 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4182,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z5087,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6782,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z3013 57)⟩,⟨⟨Z303,Z4476,Z303,Z303⟩,⟨(R u121 Z1268 121),Z5429,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u110 Z2173 110),Z7037,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3388⟩,⟨⟨Z517,(R (R (R Z4771 u32 32) u78 78) u96 96),Z517,Z517⟩,⟨(R Z1441 u96 96),(R (R Z5612 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),Z7204,(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,Z3683⟩,⟨⟨(R Z730 u47 47),(R Z4919 u79 79),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1712,Z5812,Z1712,Z1712⟩,⟨(R u53 Z2729 53),Z7432,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4274,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1098 u54 54),(R (R Z5126 u32 32) u96 96),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u111 Z2008 111),Z6854,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u4 Z341 4),Z4562,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1311,Z5502,Z1311,Z1311⟩,⟨(R u111 Z2233 111),Z7066,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3467⟩,⟨⟨(R u4 Z564 4),(R Z4824 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1496 u125 125),(R (R (R Z5628 u32 32) u96 96) u109 109),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2560,Z7266,Z2560,Z2560⟩,Z3726⟩,⟨⟨(R u1 Z814 1),(R Z4969 u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z5872,Z1782,Z1782⟩,⟨(R u53 Z2807 53),Z7525,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R (R Z3997 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4424 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1151,(R (R Z5237 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2060,Z6909,Z2060,Z2060⟩,(R u64 Z3269 64)⟩,⟨⟨(R u68 Z379 68),(R Z4633 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1344,Z5547,Z1344,Z1344⟩,⟨Z2275,Z7112,Z2275,Z2275⟩,Z3563⟩,⟨⟨Z615,(R Z4842 u78 78),Z615,Z615⟩,⟨Z1533,(R (R Z5644 u32 32) u96 96),Z1533,Z1533⟩,⟨(R (R (R Z2661 u113 113) u119 119) u123 123),Z7332,(R (R (R Z2661 u113 113) u119 119) u123 123),(R (R (R Z2661 u113 113) u119 119) u123 123)⟩,Z3782⟩,⟨⟨Z913,(R Z4991 u79 79),Z913,Z913⟩,⟨(R u4 Z1827 4),Z6718,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u64 Z2879 64),Z7803,(R u64 Z2879 64),(R u64 Z2879 64)⟩,(R Z4066 u79 79)⟩⟩,⟨⟨⟨Z243,(R (R Z4452 u32 32) u96 96),Z243,Z243⟩,⟨Z1218,(R (R Z5343 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u121 Z2119 121),Z6939,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3339⟩,⟨⟨Z440,(R (R Z4735 u78 78) u79 79),Z440,Z440⟩,⟨(R Z1389 u123 123),(R (R Z5594 u32 32) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2319 u46 46) u47 47),Z7176,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3613⟩,⟨⟨(R Z674 u46 46),(R (R Z4881 u78 78) u109 109),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1572,(R Z5683 u109 109),Z1572,Z1572⟩,⟨Z2698,Z7383,Z2698,Z2698⟩,Z3835⟩,⟨⟨Z967,(R Z5025 u79 79),Z967,Z967⟩,⟨(R u68 Z1863 68),Z6751,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),Z4126⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24833 ok24833)
