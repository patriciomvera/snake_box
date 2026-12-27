import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s24841 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131948912148508) (lf 155653) (lf 155653)) (node (lf 62125695688749) (lf 139654889193596) (lf 62125695688749) (lf 62125695688749)) (node (lf 141302345375905) (lf 828750302298963988) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440993) (lf 8560226106682844512324) (lf 3440993) (lf 3440993))) (node (node (lf 81605370651179753903570950) (lf 963857187447865374) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11585104750433446281258) (lf 1144046255204073550) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8389500973) (lf 1153022669743390742) (lf 8389500973) (lf 8389500973)) (lf 86870478929950)) (node (node (lf 10805780629) (lf 1035922480349102124) (lf 10805780629) (lf 10805780629)) (node (lf 125357748953220) (lf 7305586270103599759372) (lf 125357748953220) (lf 125357748953220)) (node (lf 139654554501334) (lf 936856485370658884) (lf 139654554501334) (lf 139654554501334)) (lf 14362402902)) (node (node (lf 1035923583015338118) (lf 1080962874132250676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131956429430928) (lf 6789068429939049660430) (lf 131956429430928) (lf 131956429430928)) (node (lf 3227925) (lf 972874282710007856) (lf 3227925) (lf 3227925)) (lf 1144046255673950320))) (node (node (node (lf 106501) (lf 1080987063388209180) (lf 106501) (lf 106501)) (node (lf 1080961229026295952) (lf 8412679170193105797178) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 134155989721284) (lf 6936804515414115024916) (lf 134155989721284) (lf 134155989721284)) (node (lf 3408241) (lf 972891875030270032) (lf 3408241) (lf 3408241))) (node (node (lf 10805715087) (lf 9298167906335885885470) (lf 10805715087) (lf 10805715087)) (node (lf 68723570860061) (lf 1135032458745413732) (lf 68723570860061) (lf 68723570860061)) (node (lf 13577312605488510795824) (lf 972859989058846742) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 11543830572)) (node (node (lf 1279072875734867980) (lf 11677925422) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 7047028807) (lf 6493992581253686394892) (lf 7047028807) (lf 7047028807)) (node (lf 14020088513050138345532) (lf 127554087092316) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 1144016568994218042)) (node (node (lf 12416589993) (lf 131953878499386) (lf 12416589993) (lf 12416589993)) (node (lf 52232641372183) (lf 972865489972428814) (lf 52232641372183) (lf 52232641372183)) (node (lf 3359023) (lf 1153025970560024632) (lf 3359023) (lf 3359023)) (lf 1134993975837704220))) (node (node (node (lf 598057) (lf 6420241643651337650206) (lf 598057) (lf 598057)) (node (lf 64324987297813) (lf 125351037091916) (lf 64324987297813) (lf 64324987297813)) (node (lf 66528037642343) (lf 1153025968144105492) (lf 66528037642343) (lf 66528037642343)) (lf 3187075)) (node (node (lf 12013723795) (lf 9297942734051098345516) (lf 12013723795) (lf 12013723795)) (node (lf 138551150198964) (lf 140748629434406) (lf 138551150198964) (lf 138551150198964)) (node (lf 974899) (lf 846773497706807344) (lf 974899) (lf 974899)) (lf 11678031918)) (node (node (lf 123705863954577) (lf 1080959575597367342) (lf 123705863954577) (lf 123705863954577)) (node (lf 15638143177) (lf 6936804511016068513804) (lf 15638143177) (lf 15638143177)) (node (lf 140754603131070) (lf 1153018272770555942) (lf 140754603131070) (lf 140754603131070)) (lf 126452897726542)) (node (node (lf 90673421238059478307651596) (lf 15435874382) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709622509769) (lf 7305739393590442262542) (lf 123709622509769) (lf 123709622509769)) (node (lf 3547567) (lf 1153049060304551992) (lf 3547567) (lf 3547567)) (lf 837768490630152220))) (node (node (node (lf 7379454317793767374980) (lf 102265185058846) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 9002839869819446395028) (lf 126451891093580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080992018976014504) (lf 87970997305366) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 86870344319004)) (node (node (lf 711652314142883974) (lf 837764093925867564) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015844126878) (lf 720657313635139596) (lf 105015844126878) (lf 105015844126878)) (node (lf 16980549861) (lf 1044936279357980728) (lf 16980549861) (lf 16980549861)) (lf 12080021511)) (node (node (lf 125905692565667) (lf 125356405981236) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712209) (lf 1153025967607234572) (lf 1712209) (lf 1712209)) (node (lf 3547567) (lf 846773493277622320) (lf 3547567) (lf 3547567)) (lf 1080981567373705302)) (node (node (lf 34637904994319) (lf 138553498501216) (lf 34637904994319) (lf 34637904994319)) (node (lf 69825364418639) (lf 882783598598979598) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440975) (lf 140750105575484) (lf 3440975) (lf 3440975)) (lf 983068)))) (node (node (node (node (lf 155659) (lf 117653516173340) (lf 155659) (lf 155659)) (node (lf 7583703057) (lf 1080966172667117626) (lf 7583703057) (lf 7583703057)) (node (lf 140752589553824) (lf 936836693356052500) (lf 140752589553824) (lf 140752589553824)) (node (lf 3424613) (lf 1153049061109858372) (lf 3424613) (lf 3424613))) (node (node (lf 783713206245908614) (lf 1144001175227039774) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12819325107) (lf 8855446079352376918102) (lf 12819325107) (lf 12819325107)) (node (lf 7584211023) (lf 846759199492243478) (lf 7584211023) (lf 7584211023)) (lf 1035914784774340638)) (node (node (lf 14563942553) (lf 98967723868206) (lf 14563942553) (lf 14563942553)) (node (lf 47834057990211) (lf 675616916227932172) (lf 47834057990211) (lf 47834057990211)) (node (lf 13872496543863466164312) (lf 108862389338182) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 16107233392)) (node (node (lf 7046766631) (lf 8412724202890844700724) (lf 7046766631) (lf 7046766631)) (node (lf 14564237461) (lf 666610816484802574) (lf 14564237461) (lf 14564237461)) (node (lf 3227927) (lf 1044931877553274928) (lf 3227927) (lf 3227927)) (lf 139646903238776))) (node (node (node (lf 1155205) (lf 1080989262411497500) (lf 1155205) (lf 1155205)) (node (lf 3959840803) (lf 9371909862027747311674) (lf 3959840803) (lf 3959840803)) (node (lf 57731273252903) (lf 828743701471100948) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506545) (lf 140751447769168) (lf 3506545) (lf 3506545))) (node (node (lf 11879456909) (lf 1035914783767707678) (lf 11879456909) (lf 11879456909)) (node (lf 4094009373) (lf 1144052852273938552) (lf 4094009373) (lf 4094009373)) (node (lf 141303419117745) (lf 140747555438614) (lf 141303419117745) (lf 141303419117745)) (lf 94567060324396)) (node (node (lf 52231030431767) (lf 7896044228741662457902) (lf 52231030431767) (lf 52231030431767)) (node (lf 5973352521) (lf 1153011673955860492) (lf 5973352521) (lf 5973352521)) (node (lf 140754468896956) (lf 140753058922600) (lf 140754468896956) (lf 140754468896956)) (lf 125353251864652)) (node (node (lf 3959791659) (lf 639052) (lf 3959791659) (lf 3959791659)) (node (lf 135804250415255) (lf 140748226936846) (lf 135804250415255) (lf 135804250415255)) (node (lf 3473717) (lf 7969885253729721565240) (lf 3473717) (lf 3473717)) (lf 11543085084))) (node (node (node (lf 1384583) (lf 7895981169550786134046) (lf 1384583) (lf 1384583)) (node (lf 103916265447603) (lf 139646433083468) (lf 103916265447603) (lf 103916265447603)) (node (lf 62129454227529) (lf 972858889547218964) (lf 62129454227529) (lf 62129454227529)) (lf 3416479)) (node (node (lf 10182728842672787832836) (lf 9297969755648862617644) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4228341807) (lf 114355853836368) (lf 4228341807) (lf 4228341807)) (node (lf 111830139851395718072385586) (lf 972874287273410608) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 95666437718062)) (node (node (lf 123156108132496) (lf 963865985822670894) (lf 123156108132496) (lf 123156108132496)) (node (lf 51132458639373) (lf 828739303424589836) (lf 51132458639373) (lf 51132458639373)) (node (lf 141304359002337) (lf 891803991993270310) (lf 141304359002337) (lf 141304359002337)) (lf 9060679758)) (node (node (lf 103915728511117) (lf 17046683726) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008925627905540248) (lf 8560117990604973473806) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3342661) (lf 7969885255928744820796) (lf 3342661) (lf 3342661)) (lf 1008905279020367900))) (node (node (node (lf 42334217805837) (lf 123155906297886) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639465) (lf 1144052852273938508) (lf 3825639465) (lf 3825639465)) (node (lf 909411) (lf 7305658333195195957270) (lf 909411) (lf 909411)) (lf 229381)) (node (node (lf 963857191810515078) (lf 1008900880974053420) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228358201) (lf 7010429357724455305228) (lf 4228358201) (lf 4228358201)) (node (lf 16443547829) (lf 972880884343177276) (lf 16443547829) (lf 16443547829)) (lf 963869285229969460)) (node (node (lf 6641602578041397330052) (lf 138550545711156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 62127843434513) (lf 1153029266142167052) (lf 62127843434513) (lf 62127843434513)) (node (lf 3227913) (lf 8560145030894435418160) (lf 3227913) (lf 3227913)) (lf 1144031962157006934)) (node (node (lf 91276186993368266130636814) (lf 15301804132) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1843297) (lf 1153035863346249742) (lf 1843297) (lf 1843297)) (node (lf 3244369) (lf 891817186132803646) (lf 3244369) (lf 3244369)) (lf 102259816349724)))) (node (node (node (node (lf 548883) (lf 138546787237916) (lf 548883) (lf 548883)) (node (lf 132503030849705) (lf 963872580610670650) (lf 132503030849705) (lf 132503030849705)) (node (lf 843875) (lf 140748226986004) (lf 843875) (lf 843875)) (node (lf 3424615) (lf 1153035867104346182) (lf 3424615) (lf 3424615))) (node (node (lf 1187857) (lf 1144001175227056158) (lf 1187857) (lf 1187857)) (node (lf 4094124077) (lf 9298239994716249522262) (lf 4094124077) (lf 4094124077)) (node (lf 7449927727) (lf 1153025968278323222) (lf 7449927727) (lf 7449927727)) (lf 86870479274014)) (node (node (lf 1532063) (lf 102266258800686) (lf 1532063) (lf 1532063)) (node (lf 117661167575174) (lf 846764700271607820) (lf 117661167575174) (lf 117661167575174)) (node (lf 13872496542763149099064) (lf 114359947460688) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 17046741118)) (node (node (lf 7046897705) (lf 9371972909123995729972) (lf 7046897705) (lf 7046897705)) (node (lf 16376332436) (lf 675618015739559950) (lf 16376332436) (lf 16376332436)) (node (lf 3490079) (lf 7010609525898806263864) (lf 3490079) (lf 3490079)) (lf 10603446300))) (node (node (node (lf 122887) (lf 126451891093532) (lf 122887) (lf 122887)) (node (lf 12148170899) (lf 1026922977675739194) (lf 12148170899) (lf 12148170899)) (node (lf 135805324288167) (lf 7969840197942238478356) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539315) (lf 140751984640088) (lf 3539315) (lf 3539315))) (node (node (lf 14027202705) (lf 95669054717996) (lf 14027202705) (lf 14027202705)) (node (lf 68723570810925) (lf 140747018821646) (lf 68723570810925) (lf 68723570810925)) (node (lf 140753663295664) (lf 828752502127525924) (lf 140753663295664) (lf 140753663295664)) (lf 1035922481221517356)) (node (node (lf 10805829775) (lf 9371783754641110941742) (lf 10805829775) (lf 10805829775)) (node (lf 14027399367) (lf 6936768482219049484300) (lf 14027399367) (lf 14027399367)) (node (lf 2089087) (lf 1153018272636338212) (lf 2089087) (lf 2089087)) (lf 8926462028)) (node (node (lf 1417261) (lf 15435874380) (lf 1417261) (lf 1417261)) (node (lf 135254360244374) (lf 1153012773601722382) (lf 135254360244374) (lf 135254360244374)) (node (lf 3473723) (lf 936849883871707192) (lf 3473723) (lf 3473723)) (lf 963864884028997660))) (node (node (node (lf 1384581) (lf 783713201681711134) (lf 1384581) (lf 1384581)) (node (lf 99517816152213) (lf 1144031961552699468) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506789404901) (lf 1153049057888632852) (lf 132506789404901) (lf 132506789404901)) (lf 3539325)) (node (node (lf 810731505810817156) (lf 117659287601196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523341871) (lf 6493893502061884063756) (lf 8523341871) (lf 8523341871)) (node (lf 16510779570) (lf 140749300826160) (lf 16510779570) (lf 16510779570)) (lf 1035923580733145134)) (node (node (lf 11208532131) (lf 9298239972726016966702) (lf 11208532131) (lf 11208532131)) (node (lf 52232238784583) (lf 7674692288364302270476) (lf 52232238784583) (lf 52232238784583)) (node (lf 141304291885296) (lf 6936804530807277813808) (lf 141304291885296) (lf 141304291885296)) (lf 139646903238734)) (node (node (lf 96768634421388) (lf 131955757547606) (lf 96768634421388) (lf 96768634421388)) (node (lf 68725718491165) (lf 846754801445732366) (lf 68725718491165) (lf 68725718491165)) (node (lf 3260743) (lf 936852082760745020) (lf 3260743) (lf 3260743)) (lf 12482723868))) (node (node (node (lf 94567664820356) (lf 10604183582) (lf 94567664820356) (lf 94567664820356)) (node (lf 12416614568) (lf 117655797940302) (lf 12416614568) (lf 12416614568)) (node (lf 7584194661) (lf 1153018271696814102) (lf 7584194661) (lf 7584194661)) (lf 125353251864604)) (node (node (lf 5972893719) (lf 963864884029276204) (lf 5972893719) (lf 5972893719)) (node (lf 1441185969646010416) (lf 666609716973174796) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 8121147495) (lf 140750106132540) (lf 8121147495) (lf 8121147495)) (lf 12483338298)) (node (node (lf 1368103) (lf 9371783757939645825076) (lf 1368103) (lf 1368103)) (node (lf 62128917192721) (lf 1153035863212032012) (lf 62128917192721) (lf 62128917192721)) (node (lf 3244301) (lf 1153029268558086192) (lf 3244301) (lf 3244301)) (lf 125353252028516)) (node (node (lf 105015240155279) (lf 15436021862) (lf 105015240155279) (lf 105015240155279)) (node (lf 53332555800657) (lf 140747018584078) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211609) (lf 1153040264614051902) (lf 3211609) (lf 3211609)) (lf 1080966172666970140)))) (node (node (node (node (lf 1204359) (lf 1135024762163740700) (lf 1204359) (lf 1204359)) (node (lf 797232803100295312) (lf 102262635085882) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 107598678076773038304280612) (lf 7674638249566820237332) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3441003) (lf 108857960136774) (lf 3441003) (lf 3441003))) (node (node (lf 3288473613) (lf 963857189729648670) (lf 3288473613) (lf 3288473613)) (node (lf 33539064504349) (lf 9372081019704308629600) (lf 33539064504349) (lf 33539064504349)) (node (lf 1974385) (lf 1153030366324899862) (lf 1974385) (lf 1974385)) (lf 1144001175831429150)) (node (node (lf 51129237020685) (lf 123156980039726) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646665) (lf 87970326216716) (lf 1646665) (lf 1646665)) (node (lf 2072701) (lf 118757993971800) (lf 2072701) (lf 2072701)) (lf 1080966174076698682)) (node (node (lf 15637749927) (lf 117660227125306) (lf 15637749927) (lf 15637749927)) (node (lf 48934106587207) (lf 846764700405825550) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326251) (lf 846777891324133432) (lf 3326251) (lf 3326251)) (lf 1008893184392282140))) (node (node (node (lf 1171591) (lf 1144046255204073500) (lf 1171591) (lf 1171591)) (node (lf 33538930286629) (lf 1144016568390189114) (lf 33538930286629) (lf 33538930286629)) (node (lf 135255433986214) (lf 7674701299961603538964) (lf 135255433986214) (lf 135255433986214)) (node (lf 3424633) (lf 140753058463838) (lf 3424633) (lf 3424633))) (node (node (lf 10134659219) (lf 7895990184446622285868) (lf 10134659219) (lf 10134659219)) (node (lf 139100906021045) (lf 936838889090973732) (lf 139100906021045) (lf 139100906021045)) (node (lf 958547) (lf 936839992696242214) (lf 958547) (lf 958547)) (lf 94567060668460)) (node (node (lf 10671546511) (lf 1080959575597350958) (lf 10671546511) (lf 10671546511)) (node (lf 14564270277) (lf 792710506405560332) (lf 14564270277) (lf 14564270277)) (node (lf 14093884496544365527102) (lf 7674728330355460833316) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 117656670355534)) (node (node (lf 33538393350157) (lf 17046683724) (lf 33538393350157) (lf 33538393350157)) (node (lf 12691792317210438467608) (lf 8560081961807954444302) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3408193) (lf 101161378742328) (lf 3408193) (lf 3408193)) (lf 94566053412892))) (node (node (node (lf 1646737) (lf 810734799580200990) (lf 1646737) (lf 1646737)) (node (lf 103915996881045) (lf 1144037459110920268) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080992019110461640) (lf 855771900197453846) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3441023)) (node (node (lf 10256777027746147745798) (lf 131952938975276) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015911243935) (lf 7305550241306580729868) (lf 105015911243935) (lf 105015911243935)) (node (lf 8121131061) (lf 936849888300892216) (lf 8121131061) (lf 8121131061)) (lf 1144009971790233646)) (node (node (lf 1351717) (lf 12080218164) (lf 1351717) (lf 1351717)) (node (lf 12322920488879407095878) (lf 1153024868095590412) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 141304157569248) (lf 1153022671488221232) (lf 141304157569248) (lf 141304157569248)) (lf 1026938371710943318)) (node (node (lf 26941189349415) (lf 125359358771296) (lf 26941189349415) (lf 26941189349415)) (node (lf 53332690001951) (lf 855762000834707470) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457357) (lf 972880879779774524) (lf 3457357) (lf 3457357)) (lf 15033171996))) (node (node (node (lf 43432789811215) (lf 837756397344473118) (lf 43432789811215) (lf 43432789811215)) (node (lf 1531963) (lf 1135030259721961550) (lf 1531963) (lf 1531963)) (node (lf 8389501029) (lf 7674674279463350894614) (lf 8389501029) (lf 8389501029)) (lf 810734797835190277)) (node (node (lf 10268893333) (lf 1144008871808450604) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 6493929530858903093260) (lf 4765294659) (lf 4765294659)) (node (lf 7986798679) (lf 104464342827070) (lf 7986798679) (lf 7986798679)) (lf 1089614)) (node (node (lf 783718705347707014) (lf 98964100186164) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 132506252353681) (lf 140746884349964) (lf 132506252353681) (lf 132506252353681)) (node (lf 3244303) (lf 7969930285327948841008) (lf 3244303) (lf 3244303)) (lf 1144039658738401380)) (node (node (lf 855780697969049742) (lf 138554572243056) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1585320401323098192) (lf 6936651393026784149524) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195229) (lf 7674737355146901635140) (lf 3195229) (lf 3195229)) (lf 5235114012))))) (node (node (node (node (node (lf 90119) (lf 8053686300) (lf 90119) (lf 90119)) (node (lf 7583703087) (lf 102259816497210) (lf 7583703087) (lf 7583703087)) (node (lf 140752589619408) (lf 846764700808478740) (lf 140752589619408) (lf 140752589619408)) (node (lf 3490145) (lf 1153035866970128452) (lf 3490145) (lf 3490145))) (node (node (lf 81605370723237347941498886) (lf 1008893184392658974) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105016045559987) (lf 138546787582030) (lf 105016045559987) (lf 105016045559987)) (node (lf 7315497005) (lf 7305757412386998288406) (lf 7315497005) (lf 7315497005)) (lf 963857187447488517)) (node (node (lf 12416393365) (lf 9298239971626505338924) (lf 12416393365) (lf 12416393365)) (node (lf 1630279) (lf 7674521151578461880332) (lf 1630279) (lf 1630279)) (node (lf 66528440295513) (lf 1044942876427747396) (lf 66528440295513) (lf 66528440295513)) (lf 15033475168)) (node (node (lf 1384489) (lf 98964100202548) (lf 1384489) (lf 1384489)) (node (lf 1080987069898621072) (lf 6936642382528994508814) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3277077) (lf 972874282844225584) (lf 3277077) (lf 3277077)) (lf 1144046255808168048))) (node (node (node (lf 172037) (lf 1135030259721961500) (lf 172037) (lf 172037)) (node (lf 1080961228892078224) (lf 8855401027962940342330) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 134155989721252) (lf 7010591491709087449108) (lf 134155989721252) (lf 134155989721252)) (node (lf 3441009) (lf 1153040265822011472) (lf 3441009) (lf 3441009))) (node (node (lf 11879456911) (lf 9371954882630858309662) (lf 11879456911) (lf 11879456911)) (node (lf 4094074925) (lf 1135033558257041510) (lf 4094074925) (lf 4094074925)) (node (lf 141303419314385) (lf 8560262110191096102934) (lf 141303419314385) (lf 141303419314385)) (lf 837764097616855084)) (node (node (lf 1302559) (lf 138550143057966) (lf 1302559) (lf 1302559)) (node (lf 5436416069) (lf 6936714439023520940044) (lf 5436416069) (lf 5436416069)) (node (lf 114852565098911132447113276) (lf 17181179996) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 8926117964)) (node (node (lf 15637815465) (lf 12483231802) (lf 15637815465) (lf 15637815465)) (node (lf 103367511432038939215151126) (lf 87970460434446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3457327) (lf 7674728341350577111096) (lf 3457327) (lf 3457327)) (lf 1144001175226662940))) (node (node (node (lf 79791760605869320014184452) (lf 94568603549726) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 93091568025198314593337380) (lf 131948912164940) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62129454243913) (lf 7674728321559367811092) (lf 62129454243913) (lf 62129454243913)) (lf 3219847)) (node (node (lf 1466515) (lf 9371729710346070769708) (lf 1466515) (lf 1466515)) (node (lf 138551150198956) (lf 936845486160740400) (lf 138551150198956) (lf 138551150198956)) (node (lf 811091) (lf 855780696961564720) (lf 811091) (lf 811091)) (lf 11678048302)) (node (node (lf 88521290481808) (lf 1135002771931119662) (lf 88521290481808) (lf 88521290481808)) (node (lf 51132727140421) (lf 7010591487311040937996) (lf 51132727140421) (lf 51132727140421)) (node (lf 17181958334) (lf 8560118003799113007142) (lf 17181958334) (lf 17181958334)) (lf 131950321729614)) (node (node (lf 90673421238059478307602444) (lf 16107044942) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709622509721) (lf 7674674275065304383502) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195205) (lf 1153025970828460092) (lf 3195205) (lf 3195205)) (lf 98961147199516))) (node (node (node (lf 1006739467) (lf 10603823134) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 1144040757645852748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 909421) (lf 87970997321750) (lf 909421) (lf 909421)) (lf 95666437472284)) (node (node (lf 7895918115861830975622) (lf 9297996777246626889772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139650796044462) (lf 6493920523659648335884) (lf 139650796044462) (lf 139650796044462)) (node (lf 2072821) (lf 140749837697080) (lf 2072821) (lf 2072821)) (lf 12080701492)) (node (node (lf 125906229436579) (lf 126455917625396) (lf 125906229436579) (lf 125906229436579)) (node (lf 53331750412365) (lf 7674728317161321299980) (lf 53331750412365) (lf 53331750412365)) (node (lf 3383707) (lf 1153024870511509552) (lf 3383707) (lf 3383707)) (lf 117656670634070)) (node (node (lf 61026184060943) (lf 139653010145376) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232641437727) (lf 891790797719519246) (lf 52232641437727) (lf 52232641437727)) (node (lf 3457359) (lf 140750105591868) (lf 3457359) (lf 3457359)) (lf 16912449564)))) (node (node (node (node (lf 286731) (lf 123151745400860) (lf 286731) (lf 286731)) (node (lf 97318524526761) (lf 102262635069498) (lf 97318524526761) (lf 97318524526761)) (node (lf 1153045214162190496) (lf 87970863087636) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3457381) (lf 936857580318883910) (lf 3457381) (lf 3457381))) (node (node (lf 86871083442310) (lf 963857187447881758) (lf 86871083442310) (lf 86871083442310)) (node (lf 104466222637234) (lf 9298167937122211463254) (lf 104466222637234) (lf 104466222637234)) (node (lf 7584210991) (lf 846759199626461206) (lf 7584210991) (lf 7584210991)) (lf 1080950780913909790)) (node (node (lf 14564139161) (lf 6862999539014284247086) (lf 14564139161) (lf 14564139161)) (node (lf 56630687948871) (lf 1153003977374351372) (lf 56630687948871) (lf 56630687948871)) (node (lf 13872496543863466164280) (lf 1044943975939375174) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1089656)) (node (node (lf 3825541157) (lf 8855446060660679245876) (lf 3825541157) (lf 3825541157)) (node (lf 16443449493) (lf 720658413281001486) (lf 16443449493) (lf 16443449493)) (node (lf 3277079) (lf 140749300269104) (lf 3277079) (lf 3277079)) (lf 139647037456504))) (node (node (node (lf 1220741) (lf 125352379449372) (lf 1220741) (lf 1220741)) (node (lf 3959840787) (lf 8855446063959214129210) (lf 3959840787) (lf 3959840787)) (node (lf 108203214782563847118798918) (lf 828743701605318676) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539313) (lf 1153049061915164752) (lf 3539313) (lf 3539313))) (node (node (lf 14026940557) (lf 9298239963929923944478) (lf 14026940557) (lf 14026940557)) (node (lf 8389107757) (lf 76972458491916) (lf 8389107757) (lf 8389107757)) (node (lf 140753663492304) (lf 1044917583902130198) (lf 140753663492304) (lf 140753663492304)) (lf 963864887183458348)) (node (node (lf 52231030431759) (lf 8264979110216524578862) (lf 52231030431759) (lf 52231030431759)) (node (lf 7047094345) (lf 6494001588452941152268) (lf 7047094345) (lf 7047094345)) (node (lf 140754468896956) (lf 7674593222366639472676) (lf 140754468896956) (lf 140754468896956)) (lf 126452897726540)) (node (node (lf 3959808043) (lf 14362001484) (lf 3959808043) (lf 3959808043)) (node (lf 135254427492550) (lf 7674584203072756809742) (lf 135254427492550) (lf 135254427492550)) (node (lf 3359035) (lf 891813887597920312) (lf 3359035) (lf 3359035)) (lf 837764092583575580))) (node (node (node (lf 1646727) (lf 8855211861385427648542) (lf 1646727) (lf 1646727)) (node (lf 101716973740181) (lf 1080981565829988428) (lf 101716973740181) (lf 101716973740181)) (node (lf 62129454227497) (lf 972858889681436692) (lf 62129454227497) (lf 62129454227497)) (lf 3441021)) (node (node (lf 10182836929063844724740) (lf 102266124582956) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4228341791) (lf 5460875833932270125068) (lf 4228341791) (lf 4228341791)) (node (lf 2023669) (lf 96767761416240) (lf 2023669) (lf 2023669)) (lf 95666437734446)) (node (node (lf 1008894837821472912) (lf 9298122879135705120814) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12249124504285802504260) (lf 828739303558807564) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 141304358904033) (lf 1153030367398641702) (lf 141304358904033) (lf 141304358904033)) (lf 138547391594574)) (node (node (lf 103915460010125) (lf 123159664394326) (lf 103915460010125) (lf 103915460010125)) (node (lf 68725987057741) (lf 1153022669206519822) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162439) (lf 891816086486958140) (lf 3162439) (lf 3162439)) (lf 1080962874132037660))) (node (node (node (lf 80999653353768227677749252) (lf 125354929586206) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8120639541) (lf 1008923970718318670) (lf 8120639541) (lf 8120639541)) (node (lf 909355) (lf 747680007824130070) (lf 909355) (lf 909355)) (lf 229383)) (node (node (lf 1253401) (lf 1080958476085723180) (lf 1253401) (lf 1253401)) (node (lf 4228358193) (lf 7231790286609372577804) (lf 4228358193) (lf 4228358193)) (node (lf 2007221) (lf 103364831182908) (lf 2007221) (lf 2007221)) (lf 1026919680013271092)) (node (node (lf 8412490009117514285188) (lf 139650057355316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 62127843418185) (lf 7674737324360576057356) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260681) (lf 1153025970023153712) (lf 3260681) (lf 3260681)) (lf 1035951068523839584)) (node (node (lf 91277957943850287122169894) (lf 138553766936676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53332690051161) (lf 972855591146553358) (lf 53332690051161) (lf 53332690051161)) (node (lf 3342673) (lf 936853182272372798) (lf 3342673) (lf 3342673)) (lf 963872580610506780)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433083420) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 132503030849681) (lf 1008908577555464250) (lf 132503030849681) (lf 132503030849681)) (node (lf 1876069) (lf 6493992585651732906004) (lf 1876069) (lf 1876069)) (node (lf 3457383) (lf 972886377337913414) (lf 3457383) (lf 3457383))) (node (node (lf 1140973581) (lf 8265105202209998159902) (lf 1140973581) (lf 1140973581)) (node (lf 4094124061) (lf 1144031961552978006) (lf 4094124061) (lf 4094124061)) (node (lf 8523735119) (lf 7674737329858134196246) (lf 8523735119) (lf 8523735119)) (lf 1134993976442454046)) (node (node (lf 1532051) (lf 11677564974) (lf 1532051) (lf 1532051)) (node (lf 126457260597382) (lf 855771899526365196) (lf 126457260597382) (lf 126457260597382)) (node (lf 1024123) (lf 114359947477072) (lf 1024123) (lf 1024123)) (lf 17046757502)) (node (node (lf 11342766245) (lf 9372026952319524274228) (lf 11342766245) (lf 11342766245)) (node (lf 134154915709076) (lf 1153003977508569102) (lf 134154915709076) (lf 134154915709076)) (node (lf 3162407) (lf 7674692312553558081592) (lf 3162407) (lf 3162407)) (lf 837756396002066460))) (node (node (node (lf 188423) (lf 1135033558256893980) (lf 188423) (lf 188423)) (node (lf 12550824099) (lf 9298185936127558189114) (lf 12550824099) (lf 12550824099)) (node (lf 135255501365446) (lf 846758099980615700) (lf 135255501365446) (lf 135255501365446)) (node (lf 3252619) (lf 1153049062452035672) (lf 3252619) (lf 3252619))) (node (node (lf 1543675923) (lf 6862972516317008347180) (lf 1543675923) (lf 1543675923)) (node (lf 68723570810909) (lf 101165807984696) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153054011328954544) (lf 846766900637040676) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 1080958477495304236)) (node (node (lf 12819112095) (lf 95662746730542) (lf 12819112095) (lf 12819112095)) (node (lf 14564270279) (lf 7231916387398939181068) (lf 14564270279) (lf 14564270279)) (node (lf 14093884496544902529118) (lf 1153022670682914852) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 138547391594572)) (node (node (lf 33538393350187) (lf 16107044940) (lf 33538393350187) (lf 33538393350187)) (node (lf 1777753) (lf 6936768483318561112078) (lf 1777753) (lf 1777753)) (node (lf 3522875) (lf 1153035866164822072) (lf 3522875) (lf 3522875)) (lf 1008900880973791260))) (node (node (node (lf 1646725) (lf 8855220868584682405918) (lf 1646725) (lf 1646725)) (node (lf 103916265447589) (lf 1026943867054456908) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506789404841) (lf 792721505414152214) (lf 132506789404841) (lf 132506789404841)) (lf 3359103)) (node (node (lf 1237015) (lf 123156845821996) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 6789041407241773760524) (lf 8523341855) (lf 8523341855)) (node (lf 2007157) (lf 846777895753318456) (lf 2007157) (lf 2007157)) (lf 1080959577006932014)) (node (node (lf 12013838499) (lf 9372026949020989390894) (lf 12013838499) (lf 12013838499)) (node (lf 44535523106831) (lf 7969840193544191967244) (lf 44535523106831) (lf 44535523106831)) (node (lf 141304291885280) (lf 7674674293757002055728) (lf 141304291885280) (lf 141304291885280)) (lf 139646433083399)) (node (node (lf 103365905588364) (lf 14362280022) (lf 103365905588364) (lf 103365905588364)) (node (lf 1567320846489067548) (lf 1153024868229808142) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3342663) (lf 936852082894962748) (lf 3342663) (lf 3342663)) (lf 622620))) (node (node (node (lf 9664831620) (lf 138549069316126) (lf 9664831620) (lf 9664831620)) (node (lf 12416614552) (lf 1135024762163740750) (lf 12416614552) (lf 12416614552)) (node (lf 8389533805) (lf 6936804516513626652694) (lf 8389533805) (lf 8389533805)) (lf 131950321729564)) (node (node (lf 3825410069) (lf 1008900880974069804) (lf 3825410069) (lf 3825410069)) (node (lf 175926021685304) (lf 1153002877862707212) (lf 175926021685304) (lf 175926021685304)) (node (lf 8121147479) (lf 936853186835775550) (lf 8121147479) (lf 8121147479)) (lf 12483354682)) (node (node (lf 10846892702916925472774) (lf 98961281613876) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 101553310987325458780586000) (lf 972854491500707852) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260685) (lf 7674737344151785357360) (lf 3260685) (lf 3260685)) (lf 1135032459349426276)) (node (node (lf 104465417232550) (lf 138553901154406) (lf 104465417232550) (lf 104465417232550)) (node (lf 12986944728738600517712) (lf 1153049057485979662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227993) (lf 104459913625662) (lf 3227993) (lf 3227993)) (lf 102262634922012)))) (node (node (node (node (lf 1335431) (lf 1144031961552699420) (lf 1335431) (lf 1335431)) (node (lf 1080961229026328744) (lf 1135009369000886330) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 107598678076771388835266596) (lf 7969786154746709934100) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457387) (lf 140750776664134) (lf 3457387) (lf 3457387))) (node (node (lf 5435957261) (lf 9298122870339612098590) (lf 5435957261) (lf 5435957261)) (node (lf 68723570860085) (lf 1035953266674679908) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454063665) (lf 936831192039817238) (lf 62129454063665) (lf 62129454063665)) (lf 783720902088310828)) (node (node (lf 51131384569877) (lf 125356003328046) (lf 51131384569877) (lf 51131384569877)) (node (lf 4899528773) (lf 87970326233100) (lf 4899528773) (lf 4899528773)) (node (lf 14020088513050675347548) (lf 118757993988184) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 102263507845178)) (node (node (lf 11879653541) (lf 123157785346106) (lf 11879653541) (lf 11879653541)) (node (lf 52232775721031) (lf 855771899660582926) (lf 52232775721031) (lf 52232775721031)) (node (lf 3375405) (lf 1153024871048380472) (lf 3375405) (lf 3375405)) (lf 1026907583170199580))) (node (node (node (lf 1237127) (lf 138546787581980) (lf 1237127) (lf 1237127)) (node (lf 33538930286613) (lf 9372080998813587701818) (lf 33538930286613) (lf 33538930286613)) (node (lf 1908841) (lf 7969849205141493235732) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 1220755) (lf 8264925065921484406828) (lf 1220755) (lf 1220755)) (node (lf 139100906021037) (lf 936838890701586468) (lf 139100906021037) (lf 139100906021037)) (node (lf 958515) (lf 972868789715271718) (lf 958515) (lf 958515)) (lf 1135001673023848492)) (node (node (lf 12819095703) (lf 95665565302830) (lf 12819095703) (lf 12819095703)) (node (lf 15638012101) (lf 792710506539778060) (lf 15638012101) (lf 15638012101)) (node (lf 115457101795695841518534718) (lf 936838888755429412) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 117656804573262)) (node (node (lf 33538124849165) (lf 14362001486) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101272279) (lf 1153018271159943182) (lf 15101272279) (lf 15101272279)) (node (lf 3440961) (lf 1044936275599786040) (lf 3440961) (lf 3440961)) (lf 1135001672419213340))) (node (node (node (lf 1384601) (lf 7896017198347805163550) (lf 1384601) (lf 1384601)) (node (lf 6936804533563976614036) (lf 1035953265466703948) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080992019110461608) (lf 891800697216483350) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473791)) (node (node (lf 10256777031044749778950) (lf 11543707692) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 140200551866543) (lf 7674485122781442850828) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389566565) (lf 972878685319921720) (lf 8389566565) (lf 8389566565)) (lf 1144009971924451374)) (node (node (lf 55528894341157) (lf 12080234548) (lf 55528894341157) (lf 55528894341157)) (node (lf 12322920481182758518798) (lf 7674701295563557027852) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 3162371) (lf 7305757426680649449520) (lf 3162371) (lf 3162371)) (lf 1035945570965700694)) (node (node (lf 26941189349391) (lf 126458870415456) (lf 26941189349391) (lf 26941189349391)) (node (lf 69825498701903) (lf 1153025967741452302) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490125) (lf 972880879913992252) (lf 3490125) (lf 3490125)) (lf 15301640220))) (node (node (node (lf 43432789794827) (lf 837756400163045406) (lf 43432789794827) (lf 43432789794827)) (node (lf 94905178124558541550665770) (lf 1144037459110920270) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315693645) (lf 7969822184643240591382) (lf 7315693645) (lf 7315693645)) (lf 10604290078)) (node (node (lf 10805780631) (lf 8855401020266358947884) (lf 10805780631) (lf 10805780631)) (node (lf 1613893) (lf 6789077436038792790028) (lf 1613893) (lf 1613893)) (node (lf 17114783975) (lf 1044939577892864062) (lf 17114783975) (lf 17114783975)) (lf 1105998)) (node (node (lf 8486285992611741450374) (lf 1144013269854945332) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131956429430984) (lf 1153049057351761932) (lf 131956429430984) (lf 131956429430984)) (node (lf 3260687) (lf 936845485690978352) (lf 3260687) (lf 3260687)) (lf 1080990363332509798)) (node (node (lf 104465350049934) (lf 139654083887216) (lf 104465350049934) (lf 104465350049934)) (node (lf 141302345441489) (lf 7010438369321756573716) (lf 141302345441489) (lf 141302345441489)) (node (lf 3342685) (lf 891820484667686980) (lf 3342685) (lf 3342685)) (lf 117653516156956))))) (node (node (node (node (node (lf 155655) (lf 138546787221532) (lf 155655) (lf 155655)) (node (lf 7583703085) (lf 963872580610654266) (lf 7583703085) (lf 7583703085)) (node (lf 123709555343520) (lf 855771900063236116) (lf 123709555343520) (lf 123709555343520)) (node (lf 3514795) (lf 107758448508996) (lf 3514795) (lf 3514795))) (node (node (lf 81605370723245044590043142) (lf 1080950779504328734) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12819341499) (lf 139646433427534) (lf 12819341499) (lf 12819341499)) (node (lf 7584211047) (lf 7674692293861860409366) (lf 7584211047) (lf 7584211047)) (lf 963857190736281630)) (node (node (lf 14563877013) (lf 9372026947921477763116) (lf 14563877013) (lf 14563877013)) (node (lf 47834058006599) (lf 7969669056758351577100) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528306077785) (lf 936857584882286662) (lf 66528306077785) (lf 66528306077785)) (lf 15033491552)) (node (node (lf 3288670247) (lf 1144013269854961716) (lf 3288670247) (lf 3288670247)) (node (lf 1080987069898621072) (lf 7010429358823966933006) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3162391) (lf 1153040263674527792) (lf 3162391) (lf 3162391)) (lf 138547391594616))) (node (node (node (lf 303109) (lf 1144037459110920220) (lf 303109) (lf 303109)) (node (lf 1466419) (lf 963872582892437562) (lf 1466419) (lf 1466419)) (node (lf 1099005867796758692) (lf 7674674278363839266836) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3457393) (lf 114355518275664) (lf 3457393) (lf 3457393))) (node (node (lf 14026940559) (lf 8486529181489698734110) (lf 14026940559) (lf 14026940559)) (node (lf 4094074909) (lf 9372081023002843512934) (lf 4094074909) (lf 4094074909)) (node (lf 141303419314353) (lf 1153040261929697302) (lf 141303419314353) (lf 141303419314353)) (lf 94566926090284)) (node (node (lf 34636696838159) (lf 139649654702126) (lf 34636696838159) (lf 34636696838159)) (node (lf 5973286981) (lf 7231862344203410636812) (lf 5973286981) (lf 5973286981)) (node (lf 141304224719037) (lf 127554087092318) (lf 141304224719037) (lf 141304224719037)) (lf 9060335692)) (node (node (lf 15637881001) (lf 138550948364346) (lf 15637881001) (lf 15637881001)) (node (lf 135804250415303) (lf 87970460450830) (lf 135804250415303) (lf 135804250415303)) (node (lf 3375413) (lf 1153029269094957112) (lf 3375413) (lf 3375413)) (lf 783720896249823260))) (node (node (node (lf 1187975) (lf 774706002426953758) (lf 1187975) (lf 1187975)) (node (lf 93091568025198314593337364) (lf 8053702732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62129454243881) (lf 936830092662407188) (lf 62129454243881) (lf 62129454243881)) (lf 3375485)) (node (node (lf 1220629) (lf 98967589650476) (lf 1220629) (lf 1220629)) (node (lf 138551150149804) (lf 936845487771353136) (lf 138551150149804) (lf 138551150149804)) (node (lf 811059) (lf 882802294725836848) (lf 811059) (lf 811059)) (lf 837765197128482862)) (node (node (lf 1008894837821472912) (lf 1144009971320078382) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535388872717) (lf 7674674273965792755724) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114775742) (lf 846767995585265702) (lf 17114775742) (lf 17114775742)) (lf 131950455947342)) (node (node (lf 103915728511141) (lf 983118) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101272265) (lf 828740402936217614) (lf 15101272265) (lf 15101272265)) (node (lf 3227973) (lf 1153029269363392572) (lf 3227973) (lf 3227973)) (lf 98961281417244))) (node (node (node (lf 2885804043) (lf 10603839518) (lf 2885804043) (lf 2885804043)) (node (lf 9002857885867424645268) (lf 1135039055815114828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 893027) (lf 1044923084547358742) (lf 893027) (lf 893027)) (lf 98964972404764)) (node (node (lf 963853893275631750) (lf 9371783753541599313964) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139650796044446) (lf 6789068428839538032652) (lf 139650796044446) (lf 139650796044446)) (node (lf 16980549813) (lf 891816091050360892) (lf 16980549813) (lf 16980549813)) (lf 98964972601396)) (node (node (lf 125906229469349) (lf 131953475846196) (lf 125906229469349) (lf 125906229469349)) (node (lf 62127843434573) (lf 882782499087351820) (lf 62127843434573) (lf 62127843434573)) (node (lf 3178761) (lf 855780692398161968) (lf 3178761) (lf 3178761)) (lf 1135024762902249558)) (node (node (lf 34637770743823) (lf 126459138850916) (lf 34637770743823) (lf 34637770743823)) (node (lf 69825364418591) (lf 1153030365788028942) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178833) (lf 1153049060572987452) (lf 3178833) (lf 3178833)) (lf 17046683676)))) (node (node (node (node (lf 548875) (lf 131948912164892) (lf 548875) (lf 548875)) (node (lf 97318524526737) (lf 1135009369000869946) (lf 97318524526737) (lf 97318524526737)) (node (lf 1153045214162190496) (lf 87970863104020) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3359079) (lf 936857580453101638) (lf 3359079) (lf 3359079))) (node (node (lf 95667176464518) (lf 1008893184392675358) (lf 95667176464518) (lf 95667176464518)) (node (lf 1548349) (lf 9371954913417183887446) (lf 1548349) (lf 1548349)) (node (lf 8523735143) (lf 1153024868766679062) (lf 8523735143) (lf 8523735143)) (lf 1080950781048127518)) (node (node (lf 12550660243) (lf 7896017207143898185774) (lf 12550660243) (lf 12550660243)) (node (lf 98530627489893313900199942) (lf 792721504743063564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13872496543863466033208) (lf 140750777221190) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 16912523388)) (node (node (lf 3825606697) (lf 9298167918430513791028) (lf 3825606697) (lf 3825606697)) (node (lf 16376332484) (lf 6789077437138304417806) (lf 16376332484) (lf 16376332484)) (node (lf 3326231) (lf 140749300285488) (lf 3326231) (lf 3326231)) (lf 1144052852743716988))) (node (node (node (lf 1351813) (lf 1135032458745249820) (lf 1351813) (lf 1351813)) (node (lf 12550840499) (lf 9298167921729048674362) (lf 12550840499) (lf 12550840499)) (node (lf 108203214782563847118798886) (lf 1153022669609173012) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359091) (lf 118753564786776) (lf 3359091) (lf 3359091))) (node (node (lf 11879587985) (lf 9372026940224896368670) (lf 11879587985) (lf 11879587985)) (node (lf 8389107741) (lf 936826794463068174) (lf 8389107741) (lf 8389107741)) (node (lf 140753663492272) (lf 140747555454998) (lf 140753663492272) (lf 140753663492272)) (lf 963864887317676076)) (node (node (lf 1288081174635470862) (lf 8855274920576303972398) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 7047159881) (lf 7674593209172499939340) (lf 7047159881) (lf 7047159881)) (node (lf 17181941948) (lf 7674638258362913259556) (lf 17181941948) (lf 17181941948)) (lf 131950321729612)) (node (node (lf 3959775267) (lf 15033172044) (lf 3959775267) (lf 3959775267)) (node (lf 118761685827734) (lf 7305658328797149446158) (lf 118761685827734) (lf 118761685827734)) (node (lf 3391803) (lf 7969930289725995352120) (lf 3391803) (lf 3391803)) (lf 94563100622876))) (node (node (node (lf 1187973) (lf 9297933719155262193694) (lf 1187973) (lf 1187973)) (node (lf 103915996995749) (lf 117655797940300) (lf 103915996995749) (lf 103915996995749)) (node (lf 66528037642313) (lf 81370169442324) (lf 66528037642313) (lf 66528037642313)) (lf 3473789)) (node (node (lf 12147925139) (lf 11543347244) (lf 12147925139) (lf 12147925139)) (node (lf 8523341883) (lf 5534662810227242549260) (lf 8523341883) (lf 8523341883)) (node (lf 2007219) (lf 96767761432624) (lf 2007219) (lf 2007219)) (lf 963865986829303854)) (node (node (lf 123156108083344) (lf 8855446057362144362542) (lf 123156108083344) (lf 123156108083344)) (node (lf 12249124497688531337228) (lf 8560117989505461846028) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 141304224686305) (lf 936839988267057190) (lf 141304224686305) (lf 141304224686305)) (lf 138547525812302)) (node (node (lf 846773498580074636) (lf 125358687682646) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53332555702301) (lf 7305757407988951777294) (lf 53332555702301) (lf 53332555702301)) (node (lf 3211591) (lf 891816086621175868) (lf 3211591) (lf 3211591)) (lf 98964099989532))) (node (node (node (lf 81000833945388945089052676) (lf 126454441230366) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120639513) (lf 1035945568885194830) (lf 8120639513) (lf 8120639513)) (node (lf 811051) (lf 7674638250666331865110) (lf 811051) (lf 811051)) (lf 1105948)) (node (node (lf 1677910037) (lf 1135001672419475500) (lf 1677910037) (lf 1677910037)) (node (lf 4228325425) (lf 7674512144379207122956) (lf 4228325425) (lf 4228325425)) (node (lf 2023543) (lf 103364831199292) (lf 2023543) (lf 2023543)) (lf 98964972961844)) (node (node (lf 8412526037914533249156) (lf 837768491972378676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62128917192781) (lf 936825694481678348) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326217) (lf 7674728336952530599984) (lf 3326217) (lf 3326217)) (lf 1144037459580928096)) (node (node (lf 91277957943850287122137102) (lf 139653278580836) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332690051153) (lf 78071634558990) (lf 53332690051153) (lf 53332690051153)) (node (lf 3424599) (lf 936853182406590526) (lf 3424599) (lf 3424599)) (lf 1008908577555300380)))) (node (node (node (node (lf 1204357) (lf 1080981565829988380) (lf 1204357) (lf 1204357)) (node (lf 132503030833321) (lf 1026922976333381690) (lf 132503030833321) (lf 132503030833321)) (node (lf 57731139018789) (lf 6494001592850987663380) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359083) (lf 972886377472131142) (lf 3359083) (lf 3359083))) (node (node (lf 3288473615) (lf 8486466131094915432478) (lf 3288473615) (lf 3288473615)) (node (lf 8389107771) (lf 8486529217773582450784) (lf 8389107771) (lf 8389107771)) (node (lf 8523735087) (lf 891795195766030358) (lf 8523735087) (lf 8523735087)) (lf 1134993976576671774)) (node (node (lf 12483543186) (lf 11677581358) (lf 12483543186) (lf 12483543186)) (node (lf 1035945575462789254) (lf 891800696545394700) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1040507) (lf 1044949473497514064) (lf 1040507) (lf 1040507)) (lf 102263641718842)) (node (node (lf 11879653543) (lf 12482871354) (lf 11879653543) (lf 11879653543)) (node (lf 16376168596) (lf 792721504877281294) (lf 16376168596) (lf 16376168596)) (node (lf 3227943) (lf 7969840217733447778360) (lf 3227943) (lf 3227943)) (lf 86866653331484))) (node (node (node (lf 319495) (lf 131949449314332) (lf 319495) (lf 319495)) (node (lf 837768498751226002) (lf 9298239979323086733370) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135255501365414) (lf 846758100114833428) (lf 135255501365414) (lf 135255501365414)) (node (lf 3375481) (lf 17180639324) (lf 3375481) (lf 3375481))) (node (node (lf 3422740499) (lf 783720898263105580) (lf 3422740499) (lf 3422740499)) (node (lf 68723570745373) (lf 101165808181304) (lf 68723570745373) (lf 68723570745373)) (node (lf 974965) (lf 936838893184614436) (lf 974965) (lf 974965)) (lf 1080958477629521964)) (node (node (lf 88521357582479) (lf 963865983540887598) (lf 88521357582479) (lf 88521357582479)) (node (lf 15638012103) (lf 7674638245168773726220) (lf 15638012103) (lf 15638012103)) (node (lf 14093884496544902529086) (lf 1153024869706203172) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 139646903238732)) (node (node (lf 33538393350181) (lf 983116) (lf 33538393350181) (lf 33538393350181)) (node (lf 66526963769431) (lf 7674638246268285353998) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 972878680756518968) (lf 3350935) (lf 3350935)) (lf 1035922479140667420))) (node (node (node (lf 1253521) (lf 9297942726354516951070) (lf 1253521) (lf 1253521)) (node (lf 103916265447573) (lf 1080987063388209228) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506789388489) (lf 828750302433181718) (lf 132506789388489) (lf 132506789388489)) (lf 3383707)) (node (node (lf 10256524826167014998022) (lf 125355869110316) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823216705583) (lf 6936615359831718608908) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389599349) (lf 855785095008075832) (lf 8389599349) (lf 8389599349)) (lf 95666438078510)) (node (node (lf 12013854883) (lf 1144009971320422446) (lf 12013854883) (lf 12013854883)) (node (lf 52232238784527) (lf 846753701934104588) (lf 52232238784527) (lf 52232238784527)) (node (lf 1157564759124345056) (lf 828759094633889840) (lf 1157564759124345056) (lf 1157564759124345056)) (lf 139647037456462)) (node (node (lf 103365704188044) (lf 138552827412566) (lf 103365704188044) (lf 103365704188044)) (node (lf 53332690001999) (lf 7231979438893234110478) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375437) (lf 8560226102284798001212) (lf 3375437) (lf 3375437)) (lf 639004))) (node (node (node (lf 11543879812) (lf 139648580960286) (lf 11543879812) (lf 11543879812)) (node (lf 12416516248) (lf 1144031961552699470) (lf 12416516248) (lf 12416516248)) (node (lf 7584194637) (lf 7010591492808599076886) (lf 7584194637) (lf 7584194637)) (lf 139646903238684)) (node (node (lf 5972893717) (lf 1080958476085739564) (lf 5972893717) (lf 5972893717)) (node (lf 175926021685296) (lf 720658413146783756) (lf 175926021685296) (lf 175926021685296)) (node (lf 8523800679) (lf 972881983854805054) (lf 8523800679) (lf 8523800679)) (lf 1089612)) (node (node (lf 96218610196643) (lf 1008905279020564532) (lf 96218610196643) (lf 96218610196643)) (node (lf 101553901350691461298454544) (lf 972854491634925580) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3162383) (lf 891809489551409200) (lf 3162383) (lf 3162383)) (lf 1144039658134208517)) (node (node (lf 96768768655502) (lf 139653412798566) (lf 96768768655502) (lf 96768768655502)) (node (lf 1585320401457348696) (lf 720658413683654676) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277145) (lf 140750239793214) (lf 3277145) (lf 3277145)) (lf 1135009369000722460)))) (node (node (node (node (lf 1335443) (lf 1026943867054456860) (lf 1335443) (lf 1335443)) (node (lf 8855234388183685070992) (lf 1144016568389845050) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134705812644005) (lf 792714904586289172) (lf 134705812644005) (lf 134705812644005)) (node (lf 3285391) (lf 140750776680518) (lf 3285391) (lf 3285391))) (node (node (lf 5436219409) (lf 9371909846634584522782) (lf 5436219409) (lf 5436219409)) (node (lf 33539064438813) (lf 9298194966416557129828) (lf 33539064438813) (lf 33539064438813)) (node (lf 13577312605488510992464) (lf 936831192174034966) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 810742499852582956)) (node (node (lf 51131384569869) (lf 126455514972206) (lf 51131384569869) (lf 51131384569869)) (node (lf 5436416071) (lf 1044923083876270092) (lf 5436416071) (lf 5436416071)) (node (lf 14020088513050675347516) (lf 140751985180760) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 1135009369605242938)) (node (node (lf 12416524453) (lf 125356808634426) (lf 12416524453) (lf 12416524453)) (node (lf 52232775720983) (lf 891800696679612430) (lf 52232775720983) (lf 52232775720983)) (node (lf 3457325) (lf 855785090444673080) (lf 3457325) (lf 3457325)) (lf 1035914782559158300))) (node (node (node (lf 1368199) (lf 139646433427484) (lf 1368199) (lf 1368199)) (node (lf 31339638464533) (lf 117653516173388) (lf 31339638464533) (lf 31339638464533)) (node (lf 62129454243941) (lf 855765299235373076) (lf 62129454243941) (lf 62129454243941)) (lf 3473785)) (node (node (lf 12013707411) (lf 8855220876281263800364) (lf 12013707411) (lf 12013707411)) (node (lf 139100905971885) (lf 936839988602601510) (lf 139100905971885) (lf 139100905971885)) (node (lf 974947) (lf 140748629737510) (lf 974947) (lf 974947)) (lf 1144008872412823596)) (node (node (lf 12819095695) (lf 1144009971320061998) (lf 12819095695) (lf 12819095695)) (node (lf 14564335817) (lf 8560081960708442816524) (lf 14564335817) (lf 14564335817)) (node (lf 141304358953151) (lf 6789194543922755797030) (lf 141304358953151) (lf 141304358953151)) (lf 123154362794062)) (node (node (lf 90671650296583557193433100) (lf 15033172046) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564384969) (lf 6936804512115580141582) (lf 14564384969) (lf 14564384969)) (node (lf 3473729) (lf 140749837140024) (lf 3473729) (lf 3473729)) (lf 11677319196))) (node (node (node (lf 1646745) (lf 8855247890182446678046) (lf 1646745) (lf 1646745)) (node (lf 9002857885867424759972) (lf 125352379449420) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1049465172316979368) (lf 936836693490270230) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3506559)) (node (node (lf 118208171548823) (lf 138550008840236) (lf 118208171548823) (lf 118208171548823)) (node (lf 140200551866527) (lf 639588119208902668) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389566517) (lf 101165807927352) (lf 8389566517) (lf 8389566517)) (lf 12080021509)) (node (node (lf 99517145063587) (lf 117659824472116) (lf 99517145063587) (lf 99517145063587)) (node (lf 12322920488879407095822) (lf 7969849200743446724620) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 3416479) (lf 7674692308155511570480) (lf 3416479) (lf 3416479)) (lf 1035945571099918422)) (node (node (lf 26941189316623) (lf 131956428636256) (lf 26941189316623) (lf 26941189316623)) (node (lf 53332689936415) (lf 7305793436785970806798) (lf 53332689936415) (lf 53332689936415)) (node (lf 3359055) (lf 1153040264479834172) (lf 3359055) (lf 3359055)) (lf 15435874332))) (node (node (node (lf 43433863667727) (lf 9297996769550045495326) (lf 43433863667727) (lf 43433863667727)) (node (lf 11585104751533025091634) (lf 1144040757645852750) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 7315693613) (lf 828744800982728726) (lf 7315693613) (lf 7315693613)) (lf 10604306462)) (node (node (lf 12416393367) (lf 8855446056262632734764) (lf 12416393367) (lf 12416393367)) (node (lf 11953832472922519257092) (lf 6936651388628737638412) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17114783959) (lf 140750240350270) (lf 17114783959) (lf 17114783959)) (lf 14362001413)) (node (node (lf 1035920284480454790) (lf 963869282075787316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 123159329702032) (lf 720657313769357326) (lf 123159329702032) (lf 123159329702032)) (node (lf 3178773) (lf 936845485825196080) (lf 3178773) (lf 3178773)) (lf 126452763656294)) (node (node (lf 1450033) (lf 16912449656) (lf 1450033) (lf 1450033)) (node (lf 123709622460577) (lf 738678309751390228) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375457) (lf 8560181070686570725444) (lf 3375457) (lf 3375457)) (lf 123151745384476))))) (node (node (node (node (node (lf 548871) (lf 139646433067036) (lf 548871) (lf 548871)) (node (lf 7583703081) (lf 1008908577555447866) (lf 7583703081) (lf 7583703081)) (node (lf 140752589619360) (lf 891800697082265620) (lf 140752589619360) (lf 140752589619360)) (node (lf 3391845) (lf 140750642446404) (lf 3391845) (lf 3391845))) (node (node (lf 96217938927759) (lf 1134993975838081054) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685107379) (lf 1144052852273938510) (lf 12685107379) (lf 12685107379)) (node (lf 8523751535) (lf 7969840199041750106134) (lf 8523751535) (lf 8523751535)) (lf 1008893187010068510)) (node (node (lf 12416458905) (lf 1144008871808794668) (lf 12416458905) (lf 12416458905)) (node (lf 56630151028807) (lf 675616916093714444) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500640313) (lf 108862389321798) (lf 66527500640313) (lf 66527500640313)) (lf 15301910628)) (node (node (lf 3825541159) (lf 9371909858729212428340) (lf 3825541159) (lf 3825541159)) (node (lf 16443449541) (lf 7674512145478718750734) (lf 16443449541) (lf 16443449541)) (node (lf 3211543) (lf 96763332231216) (lf 3211543) (lf 3211543)) (lf 139646433427461))) (node (node (node (lf 565253) (lf 1035953265466703900) (lf 565253) (lf 565253)) (node (lf 3959857203) (lf 9298122885732774887482) (lf 3959857203) (lf 3959857203)) (node (lf 134155788124324) (lf 7969822183543728963604) (lf 134155788124324) (lf 134155788124324)) (node (lf 3482023) (lf 140751447752784) (lf 3482023) (lf 3482023))) (node (node (lf 10805715085) (lf 1026907584512950302) (lf 10805715085) (lf 10805715085)) (node (lf 8389107765) (lf 9372081028500401651824) (lf 8389107765) (lf 8389107765)) (node (lf 132506789224625) (lf 82469681070102) (lf 132506789224625) (lf 132506789224625)) (lf 94566926106668)) (node (node (lf 52228882882575) (lf 837765193303277614) (lf 52228882882575) (lf 52228882882575)) (node (lf 7047028805) (lf 7674584201973245181964) (lf 7047028805) (lf 7047028805)) (node (lf 17181942004) (lf 17181179998) (lf 17181942004) (lf 17181942004)) (lf 117656670355532)) (node (node (lf 3154485291) (lf 139650460008506) (lf 3154485291) (lf 3154485291)) (node (lf 119311441649815) (lf 1044923084010487822) (lf 119311441649815) (lf 119311441649815)) (node (lf 3424565) (lf 7674737348549831868472) (lf 3424565) (lf 3424565)) (lf 810742494416699420))) (node (node (node (lf 1253511) (lf 774706002561171486) (lf 1253511) (lf 1253511)) (node (lf 93091568025198314593222676) (lf 138546787237964) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66528037642341) (lf 1153035863748902932) (lf 66528037642341) (lf 66528037642341)) (lf 3391869)) (node (node (lf 83417800140907063963435012) (lf 6862999537914772619308) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564735) (lf 104460249186366) (lf 1564735) (lf 1564735)) (node (lf 679987) (lf 936845490254381104) (lf 679987) (lf 679987)) (lf 837765197262700590)) (node (node (lf 123156108132504) (lf 8855401021365870575662) (lf 123156108132504) (lf 123156108132504)) (node (lf 51132727140365) (lf 7969822179145682452492) (lf 51132727140365) (lf 51132727140365)) (node (lf 141304359002353) (lf 1153025969352065062) (lf 141304359002353) (lf 141304359002353)) (lf 8926462030)) (node (node (lf 97318390243469) (lf 16912449614) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101272217) (lf 828740403070435342) (lf 15101272217) (lf 15101272217)) (node (lf 3260741) (lf 7674737350748855124028) (lf 3260741) (lf 3260741)) (lf 963869282075574300))) (node (node (node (lf 1155085) (lf 117658348077086) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 139646433427532) (lf 1515577) (lf 1515577)) (node (lf 892971) (lf 140748227002390) (lf 892971) (lf 892971)) (lf 98965106622492)) (node (node (lf 963857191877664902) (lf 94563235102764) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 139650795946142) (lf 6936642381429482881036) (lf 139650795946142) (lf 139650795946142)) (node (lf 2007269) (lf 936852087324147772) (lf 2007269) (lf 2007269)) (lf 98964972617780)) (node (node (lf 125906229502117) (lf 12080578612) (lf 125906229502117) (lf 125906229502117)) (node (lf 62128917192783) (lf 8560172032700990390284) (lf 62128917192783) (lf 62128917192783)) (node (lf 3211529) (lf 855780692532379696) (lf 3211529) (lf 3211529)) (lf 1144031962022789206)) (node (node (lf 34637770711055) (lf 131956697071716) (lf 34637770711055) (lf 34637770711055)) (node (lf 69825364353055) (lf 936826793993306126) (lf 69825364353055) (lf 69825364353055)) (node (lf 3211601) (lf 882809986878046270) (lf 3211601) (lf 3211601)) (lf 102259682131996)))) (node (node (node (node (lf 286739) (lf 8053702684) (lf 286739) (lf 286739)) (node (lf 132503030849709) (lf 1144016568389828666) (lf 132503030849709) (lf 132503030849709)) (node (lf 827491) (lf 1044923084413141012) (lf 827491) (lf 827491)) (node (lf 3408231) (lf 8560226107782356140102) (lf 3408231) (lf 3408231))) (node (node (lf 95668115988614) (lf 1080950779504345118) (lf 95668115988614) (lf 95668115988614)) (node (lf 4094124085) (lf 1035945570093285462) (lf 4094124085) (lf 4094124085)) (node (lf 7449927759) (lf 855766398747000854) (lf 7449927759) (lf 7449927759)) (lf 86869471903749)) (node (node (lf 1302675) (lf 8855247898978539700270) (lf 1302675) (lf 1302675)) (node (lf 98531217785703672605851654) (lf 828750301762093068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13872496543862660726840) (lf 972891879459455056) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 16912539772)) (node (node (lf 7046832169) (lf 8855464075059188760628) (lf 7046832169) (lf 7046832169)) (node (lf 14497120404) (lf 675618015605342222) (lf 14497120404) (lf 14497120404)) (node (lf 3490077) (lf 1153049059767681072) (lf 3490077) (lf 3490077)) (lf 1144052852877934716))) (node (node (node (lf 1613957) (lf 1080990361923141660) (lf 1613957) (lf 1613957)) (node (lf 12148170915) (lf 9371954898024021098554) (lf 12148170915) (lf 12148170915)) (node (lf 108203214782563297027211302) (lf 7674692292762348781588) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424627) (lf 1044953867785846872) (lf 3424627) (lf 3424627))) (node (node (lf 14027071633) (lf 6641611587432091074604) (lf 14027071633) (lf 14027071633)) (node (lf 33538661785629) (lf 140747018625038) (lf 33538661785629) (lf 33538661785629)) (node (lf 132506722107568) (lf 1153049058022850582) (lf 132506722107568) (lf 132506722107568)) (lf 1026915281966759980)) (node (node (lf 10805829783) (lf 837765196256067630) (lf 10805829783) (lf 10805829783)) (node (lf 13490512069) (lf 6789194529629104635916) (lf 13490512069) (lf 13490512069)) (node (lf 16980541628) (lf 792723700545093668) (lf 16980541628) (lf 16980541628)) (lf 131950455947340)) (node (node (lf 90067113590792198824411146) (lf 15301640268) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 135254427492502) (lf 7674593210272011567118) (lf 135254427492502) (lf 135254427492502)) (node (lf 3440955) (lf 936849883737489464) (lf 3440955) (lf 3440955)) (lf 94563234840604))) (node (node (node (lf 1253509) (lf 95668115193886) (lf 1253509) (lf 1253509)) (node (lf 103915996995733) (lf 1135024762163740748) (lf 103915996995733) (lf 103915996995733)) (node (lf 66528037642281) (lf 140747421220884) (lf 66528037642281) (lf 66528037642281)) (lf 3506557)) (node (node (lf 12147957909) (lf 11543363628) (lf 12147957909) (lf 12147957909)) (node (lf 4228243487) (lf 720654015100207116) (lf 4228243487) (lf 4228243487)) (node (lf 2023603) (lf 1044931881311469616) (lf 2023603) (lf 2023603)) (lf 1026916381478387758)) (node (node (lf 1335331) (lf 9371954891426951331886) (lf 1335331) (lf 1335331)) (node (lf 12249124504285802504204) (lf 1153022669072302092) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1157564759124345056) (lf 140748629196838) (lf 1157564759124345056) (lf 1157564759124345056)) (lf 139646433083397)) (node (node (lf 103365905588388) (lf 126458199326806) (lf 103365905588388) (lf 103365905588388)) (node (lf 68725987057693) (lf 7674692289463813898254) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227975) (lf 1153030368875036732) (lf 3227975) (lf 3227975)) (lf 1135006070465789980))) (node (node (node (lf 81000834017446539126980612) (lf 131951999451166) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716906541208) (lf 1080981565829988430) (lf 101716906541208) (lf 101716906541208)) (node (lf 13355992209000642658346) (lf 792716003963699222) (lf 13355992209000642658346) (lf 13355992209000642658346)) (lf 102263641554972)) (node (node (lf 3825410071) (lf 1144008871808434220) (lf 3825410071) (lf 3825410071)) (node (lf 4094107697) (lf 7969660049559096819724) (lf 4094107697) (lf 4094107697)) (node (lf 8523817079) (lf 1044938478381236284) (lf 8523817079) (lf 8523817079)) (lf 1135006071070359604)) (node (node (lf 8412526040113757855876) (lf 9297996781644673400884) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 62127843418129) (lf 936825694615896076) (lf 62127843418129) (lf 62127843418129)) (node (lf 3195149) (lf 882802290162434096) (lf 3195149) (lf 3195149)) (lf 1144037459715145824)) (node (node (lf 105015240155303) (lf 131956831289446) (lf 105015240155303) (lf 105015240155303)) (node (lf 53332690018385) (lf 140747018567694) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178841) (lf 972881979291402302) (lf 3178841) (lf 3178841)) (lf 1026922976333217820)))) (node (node (node (node (lf 1335429) (lf 117655797940252) (lf 1335429) (lf 1335429)) (node (lf 132503030833297) (lf 1080966172667134010) (lf 132503030833297) (lf 132503030833297)) (node (lf 107598678076773038304280644) (lf 6936768486617095995412) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391851) (lf 1153040265150922822) (lf 3391851) (lf 3391851))) (node (node (lf 5435957263) (lf 8855401012569777553438) (lf 5435957263) (lf 5435957263)) (node (lf 33539064504365) (lf 9372026976508780085344) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449731119) (lf 891795195900248086) (lf 7449731119) (lf 7449731119)) (lf 1144001175697211422)) (node (node (lf 33537050976269) (lf 117659421818926) (lf 33537050976269) (lf 33537050976269)) (node (lf 126458200121478) (lf 936836692819181580) (lf 126458200121478) (lf 126458200121478)) (node (lf 1007675) (lf 140751448309840) (lf 1007675) (lf 1007675)) (lf 1026922978548154426)) (node (node (lf 12416524455) (lf 12482887738) (lf 12416524455) (lf 12416524455)) (node (lf 1761367) (lf 828750301896310798) (lf 1761367) (lf 1761367)) (node (lf 3260711) (lf 846777891189915704) (lf 3260711) (lf 3260711)) (lf 963857187447488540))) (node (node (node (lf 581639) (lf 1135039055815114780) (lf 581639) (lf 581639)) (node (lf 1482805) (lf 1135009369001230394) (lf 1482805) (lf 1482805)) (node (lf 127558852591782) (lf 1153024868632461332) (lf 127558852591782) (lf 127558852591782)) (node (lf 3408249) (lf 140753058463836) (lf 3408249) (lf 3408249))) (node (node (lf 5570224147) (lf 783720898397323308) (lf 5570224147) (lf 5570224147)) (node (lf 103916399665325) (lf 114359947518032) (lf 103916399665325) (lf 103916399665325)) (node (lf 958563) (lf 792724804620124198) (lf 958563) (lf 958563)) (lf 94566926450732)) (node (node (lf 105014166282391) (lf 1008901980485681198) (lf 105014166282391) (lf 105014166282391)) (node (lf 14027399365) (lf 7969786150348663422988) (lf 14027399365) (lf 14027399365)) (node (lf 14093884496544902398014) (lf 7674701308757696561188) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 139647037456460)) (node (node (lf 26941055082509) (lf 16912449612) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882073) (lf 792711606051405838) (lf 66526426882073) (lf 66526426882073)) (node (lf 3375425) (lf 972878680890736696) (lf 3375425) (lf 3375425)) (lf 1080958476085461020))) (node (node (node (lf 1384593) (lf 98966650126366) (lf 1384593) (lf 1384593)) (node (lf 101716973625493) (lf 1135030259721961548) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506789388457) (lf 846764700942696470) (lf 132506789388457) (lf 132506789388457)) (lf 3408255)) (node (node (lf 84023517438318590189256710) (lf 126455380754476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216705567) (lf 7010402336126691033100) (lf 69823216705567) (lf 69823216705567)) (node (lf 8121131109) (lf 882806692772347960) (lf 8121131109) (lf 8121131109)) (lf 1135002772535476270)) (node (node (lf 97867676287139) (lf 102266661453876) (lf 97867676287139) (lf 97867676287139)) (node (lf 52232104501263) (lf 846753702068322316) (lf 52232104501263) (lf 52232104501263)) (node (lf 141304291786976) (lf 8560118009296671146032) (lf 141304291786976) (lf 141304291786976)) (lf 1008923973335646294)) (node (node (lf 1433647) (lf 139652339056726) (lf 1433647) (lf 1433647)) (node (lf 69825498701911) (lf 855762000700489742) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391821) (lf 1153035866433257532) (lf 3391821) (lf 3391821)) (lf 14362001436))) (node (node (node (lf 1171471) (lf 837756397210255390) (lf 1171471) (lf 1171471)) (node (lf 101716906541208) (lf 1080987063388209230) (lf 101716906541208) (lf 101716906541208)) (node (lf 7584194605) (lf 7305739397988488773654) (lf 7584194605) (lf 7584194605)) (lf 139647037456412)) (node (node (lf 5973155865) (lf 94566053691436) (lf 5973155865) (lf 5973155865)) (node (lf 175925887434800) (lf 6051207673089068548108) (lf 175925887434800) (lf 175925887434800)) (node (lf 8523800663) (lf 104464342810686) (lf 8523800663) (lf 8523800663)) (lf 1105996)) (node (node (lf 127005338427555) (lf 1080962874132234292) (lf 127005338427555) (lf 127005338427555)) (node (lf 132506252353737) (lf 76972122931212) (lf 132506252353737) (lf 132506252353737)) (node (lf 3211535) (lf 1153030368069730352) (lf 3211535) (lf 3211535)) (lf 1144039658604183652)) (node (node (lf 104465417232526) (lf 16107110512) (lf 104465417232526) (lf 104465417232526)) (node (lf 1585320401457348688) (lf 6789077440436839301140) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3342681) (lf 140750239809598) (lf 3342681) (lf 3342681)) (lf 1144016568389681180)))) (node (node (node (node (lf 89070240841860) (lf 1035951066443415580) (lf 89070240841860) (lf 89070240841860)) (node (lf 1080961229026328720) (lf 8265105217603160948794) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 128108474179749) (lf 1153018271562596372) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375473) (lf 1153049061244076102) (lf 3375473) (lf 3375473))) (node (node (lf 9731956877) (lf 8855446048566051340318) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860077) (lf 9372026978707803340900) (lf 68723570860077) (lf 68723570860077)) (node (lf 13577312605488510992432) (lf 1153035863883120662) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 11543814188)) (node (node (lf 1279072875734867988) (lf 131953073193006) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 5973286983) (lf 140748226920460) (lf 5973286983) (lf 5973286983)) (node (lf 14020088513050675216444) (lf 10738188380) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 1135009369739460666)) (node (node (lf 15637749925) (lf 126456320278586) (lf 15637749925) (lf 15637749925)) (node (lf 48934106488855) (lf 936836692953399310) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522861) (lf 855785090578890808) (lf 3522861) (lf 3522861)) (lf 86869471903772))) (node (node (node (lf 1630343) (lf 1144052852273938460) (lf 1630343) (lf 1630343)) (node (lf 33538661720085) (lf 123151745400908) (lf 33538661720085) (lf 33538661720085)) (node (lf 66527500755045) (lf 855765299369590804) (lf 66527500755045) (lf 66527500755045)) (lf 3506553)) (node (node (lf 1237139) (lf 783720901215895596) (lf 1237139) (lf 1237139)) (node (lf 103916332548268) (lf 140748629237798) (lf 103916332548268) (lf 103916332548268)) (node (lf 974931) (lf 828759099197292592) (lf 974931) (lf 974931)) (lf 810743599364210734)) (node (node (lf 855771900802154638) (lf 1008901980485697582) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15638077641) (lf 1153018271025725452) (lf 15638077641) (lf 15638077641)) (node (lf 17181958390) (lf 8560081975002093977638) (lf 17181958390) (lf 17181958390)) (lf 125353251864654)) (node (node (lf 90673421238059478307651620) (lf 15301640270) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564384921) (lf 7010591488410552565774) (lf 14564384921) (lf 14564384921)) (node (lf 3522881) (lf 140749837156408) (lf 3522881) (lf 3522881)) (lf 12080021532))) (node (node (node (lf 1646761) (lf 9297969747952281223198) (lf 1646761) (lf 1646761)) (node (lf 9002857885867424759956) (lf 1144039658134208588) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1080992019110232232) (lf 972865490509299734) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3539327)) (node (node (lf 118208171532435) (lf 139649520484396) (lf 118208171532435) (lf 118208171532435)) (node (lf 140200551768223) (lf 5534689831825006821388) (lf 140200551768223) (lf 140200551768223)) (node (lf 7852564533) (lf 101165807943736) (lf 7852564533) (lf 7852564533)) (lf 12080685108)) (node (node (lf 99517413499043) (lf 123157382692916) (lf 99517413499043) (lf 99517413499043)) (node (lf 12322920488879339913230) (lf 855760901323079692) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 3514795) (lf 846773493143404592) (lf 3514795) (lf 3514795)) (lf 1080981567239487574)) (node (node (lf 61026184060967) (lf 15033368672) (lf 61026184060967) (lf 61026184060967)) (node (lf 69825498701855) (lf 7674728318260832927758) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408207) (lf 103360401997884) (lf 3408207) (lf 3408207)) (lf 16107044892))) (node (node (node (lf 81604190059559036492267526) (lf 86866653708318) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11585104751533025091626) (lf 1135039055815114830) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8389501005) (lf 828744801116946454) (lf 8389501005) (lf 8389501005)) (lf 86870478913566)) (node (node (lf 14563877015) (lf 9298167914032467279916) (lf 14563877015) (lf 14563877015)) (node (lf 11953940561512800755716) (lf 7010438364923710062604) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16577781975) (lf 891820489096872004) (lf 16577781975) (lf 16577781975)) (lf 14362001415)) (node (node (lf 1035923583082487942) (lf 1008905279020580916) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131955422724240) (lf 6493920524759159963662) (lf 131955422724240) (lf 131955422724240)) (node (lf 3195157) (lf 1153035865627951152) (lf 3195157) (lf 3195157)) (lf 1135039056419192944)) (node (node (lf 3288719405) (lf 17046683768) (lf 3288719405) (lf 3288719405)) (node (lf 141302345441441) (lf 792721505279934484) (lf 141302345441441) (lf 141302345441441)) (node (lf 3408225) (lf 936856480941473860) (lf 3408225) (lf 3408225)) (lf 125351037075484))))))
set_option maxRecDepth 524288 in
private def p24841 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x162631985888b0318cc2c045c18c66173a2cfc5c10b3d176e30285da8b2318142c8458f8c0a163a304c6270c3517ee31386248bf318ec31c45a78c76169a2fbc63b0c1116d62da85fa8b9316d42e445eb8b6a17da2e9c5b50bd5170e2da85d28b33190c2fc45938c86170a009c641002515b63208592899318c4264446f8c3211ba0d7c599035d010e2b680428acf159c02145658aca010a766c5151d9909ee28b827a84fb145c13e42818a2e0a0228dc5130a35148e28985228a43144c2904e498a26392229dc5150a75106620784189dd700ec7874ec780723baa756c03b1d8d3a0e2498eac9cfb064c7414e7b805639ea736c02b1cf9395e0538e6c82f300f40bc417b807a05ea0bec03d02f9060601e8180862700fc1894311807e0c4218ac03f06290c5e01f831682ff00f40bf416b805a05aa03ac02900e901ce014807281a300ac068408d80720232047c039011d038e01d80e281cb00ec07240e9807603a2073c03b01cd022601c8088811700e404540e1807603820b4c02d02d105be016816e82db00b40b64301805e0c02594c5131cad156e01c8f30836b06e40da8b288027156c00949518296349a481ce7719a123064818203040a2302481c95103fe240a6a2cdcb08523512799c48d08593cc6052808a9e5f00e401e81f49e5b11f40ad81be9bd300fc1d64a8b86c60d7253cca7907b60f5c5394a7994f20f845454c0582120532589cb13180a046467b4bd997b237b41a98de89e5706ac777c2d51e55191e77786469e5712542d5c5130b553ca626d84790a3b144c28e459d8c4e1672793cd35186e08f46cd4f2585a21b02748ce4105e5147e289851e9cab06ac72a45ab8a3a3a442d545e38c4e178a362c2d1059a1b12791c6510ac20bc275ec5131d7a1472121c2270485182e12185a98c16189c2d44f21805200b478fc20f03a1168632a85a09e273c4c0214d339b8234cc20a8da499af00b40178cb119c2105466b4f1d870216da308c6110c7617823bcc6270c1515d601886410aea02022b4c6330ad2010a1bac3750ef2010a78dc6090c76192a78cc3a7027d3c5e2f785858c82161278ac39f0e7517c62f8857f8c8615fa789c56f0acd3c4605980d69e1f03fc0704f0d86f20182785c22712d1232615282a9119118be31d862f099117ce31985f29e1319042ba4f07859a26922b7c6430add3c1608480ad00c115ae021856b0be91de62b486330bd11dde3bb877900c13c0e72082f09e03083c0fb4eff81de03dc1d14efd855a33aa77dc0ad029517b631d85ec9df302c403045b38b8216ca309c6270c25194e11284d08b57194c2d585358a2a14d4260827a9def0e043224ef583fa07ca779c05f04453a7e23b8e9e9de3175c777c6490bfd177632a85dc885f10442174eed89ea12342994eeb8146022a774c30b08553b9e1e6848300d2399a772c45b1dc7068413b4ee1855607fc17a4edf8ad6010a76ec19f08bd3b6e1dd83ae9db30b6c2a14ed7890e14ca30dc61b08dd3b5627e853e9da70c2c70e455d8aba191a768c36509413b3e16d828b099e151229cc5150a713b3624985389d97051c6934ec985ea180e32386490b71157e2af86029d8f02fc0744ec5879e0fda761c1331a4d3b0627183909d73120475c8532843f0b742a2421b843e015c10d4ebf82ea07ea75ece9b1d77145427a848d0a693ae674d85208c2b06640c984228ac7158c30a846e9d6f148c75ac46f0c8a195430a4eb38226007a758c205093d3abe74c86589d5b13dc1f085329d5719342ecc6270bb13aa614682f49d4f191c32486209d4b38fc30f4ea3890e3a8628a85349d3f08142504e9d89c2108a74dce910ca53a6631d86109d2f069c10081ea84e709cc237442f861610ba74ac4670942076c1ae45338a2a14ca749c4e30a4d3a4632a86448b47189c2d1456b8c3a15aa132c02d032605440b6425b84b613341324e8f815a0532746c03d032a07bc0bc40bd817a1342745c22d05153a2626783aa9d0f3a1c65f8191199d3a1e0c6818f19c13a16015810300c13a0e0a8816a9d0313ac12f4e7f9cfe340c1918d1499ff33fc18e831b1a0133fe682832319fd39fe19583271a0139f605d80d09cf702ec08180d09cf3041c0a14e779a52126c68b4e7589f61342739c285022939c6053814280e300a4038461788de10b430b86490c1d39be0c9803d02a205f2736c0a90156331a735c03d032a05fa2e5c6410b9518b619f806088cb119429186450ac616ac316827b08da1322232c46508ce132413d862f0c7616ba734c10f003d0e0632a85aa86f70dec02c83809ccf0d8c1a74e6586c60fda26fc16703a1106e20784df08fa106a731c22d04c539862c486330af116fe32f82f50ac315842df4e5f9c7e17f272ec52108ce09ea72bc4dd09020ac428e45ad8a2a395c2b186451ca216b42ae86570a6e14e425a84630a39394613e84bb1ca1396e32b8e598c9216b272bc5150b56194c13e84c10a6d3956113827a8837056c20d4e5384d60bca728c27f08ce1472727c33b08bd39362ba86410bc9392e237865704e7192430b427184e6016c1384e4989aa11fc28e4e47876a13cc722c4d904d61432721c1ff092a0b4417885351c8316dc71fc6550ca538f6271852e82930aa4090c0690241051e0a38055029138ee1ea830b06b1116e02a805b0445116622c805f08b5) (q (ReplayFast.packedGroup 6 0x15bc03781b108b609d280dc123024e3ab4633501181460234719c1f10a85388e2ba8cd09277041c0a6457587d240c4808893b203e3b547b384992036016402b8091015a029c050845f204a38cc10182070936388c5b88be90042018c2ba8f8f1b6515d6018832d0a0e03dc4a4856507b20f542ba501ba02224ec80f8ed51ece0fa480d901d029a126402d810708be088471990250936080c7118e111b660e6c2838948a03b3d9c18a501b87d24072808ced507d240aa49dd01f1daa12641f4893b0212408402c805f0682052c80d90270442363249dd01f1daa40cc7148e3106da12641f49011204a080c49d83b5126940ce1f49031a04e051a817c335062940b62658390a0570424810902980b20532813c2df0a8538ce71583ef1c6540966c68d8520470fbc6bf4ca587423292810c1090791407e057849907d20e0c80ec05d029916de2db82f2a03738a424d8e38a033042c13a501789320fa41bd50159a4e345c1f68d22a02702fc7755011815a088402d814ca01f02c41c1900d80be0882805c47309ba0a9c28e50098bf616f2272c4e50a5d401e1c384d0a00b030c268500381660322800c25101a13ffe20e816c9ffb064c0bc4ffb883e11827fccfbd01913fde2ab8cfc9feb0c441898ff389fe0eba7f8c063010201b47f7c56f0aed3fb603180829fd7027c04545359c7e0e0429a4fe98b7216dc72c8e3f0a693f9e28b8fe50c1216c432d85349fcb12f42628fe39d423f8672d827a9fbf17e42854fdd898209ea7edc095198d3f66081825504ed3f5e04b8b949fab040c1314fd380ba017c13a4fd180ae015413a4fcf865e0c527e6c28f05460a943d548c785560a5415388c69cbf14e472f83f69f970a941794fc9890214827e3c0fb01cd3f1605080889f87031c7e0c57f0b0d292e1b18a4a9f7f135428f4fbd8ae6160a7ddc227051e09f27dcc05504413ede27785369f6b11fc2904a09942e0d8c5044fb389d613427d8c34108c13ebe14d86189f5b13942944fab89e218ba7d4c2db0a8926064bb836313013e9e14384d09f4b0ab46784fa38a363a6c29b4fa189fe134252ac47f14a93e7e07c80e09f3b059c2114f9b89fe10d27ccc43b08693e5e15984dd0a3d3e562b485789e9b13547984efd81fe039a72ac19702fd21be21d84228c9321bc3248e551f2a3bf42a48f4c9dfb21bc7ca8efd13b93e5672a8e3d051a270c324886f1f2a15244fb89fb09de0b4c29b865d0cbe16442b0812d05ea01dc03e81fd123e3dbc0fb4f958fbe26cc4ee8147079a347a7c9c05906013e4629e84d09efb01640a54f41828e346a72ac86f1efa3d0472a89fb13860f8c4e883bb09fa0ebc05f80e100ba015407d837f08093e361c8838f09ce0c027a0c64913f23df47a089b30fbe11fc1e88f8b1a3e193c1ff858f023e03141c884eb1f193e3e08382749f1b27dc4b2827104d636e27c5c2ad0a413e262af863e9f0f01541c24f85845a097a7c1c4fd0a893da61f38f689f0303ec0704f7f844a09f27bec5590c913dee1ef8e648acf15fc2b34f7982ce109a7bbc2b90a5d3dd61488f73835209fa7b8ce5f07e93dbe14282e49edb0e54084833907913dae11684d09e6711e426d851a8c9321bc3248f6713f639547b58f3309c627e27b1c4ef1ec53dae3248f6713f621bc72a8f330a4e27e27b4c2d31d993d9e27d853e9ecb1204155851c9ec70b4c29b4f61876a0fd27afc14719f93d7621d830308653d6e03e8bda9eb33a6c28e4f5782e20c0c21c4e9587963cc41b18e950c9d3c3e28e8ef704f9254627d8333068210ca32ac4fb087210cc0cc84608c9321bc4e18f0f1386254432a89ef0c9227441858e1d06660cc4201464992a219541e0864908060cdc198833f08423d5626583aa8817050c205495190de277477e865500ba01644a84f5385fa17240214f518ba218d27a7c26704b93d3672a89fa9e97157431b4f49833a09d27a3c0bf01fa03827a2c4d7087e142a7a1c1a508bd3d0615687de9e7f02f406846438c8638e279ec5850ac93cee27384209e73138421046558caa27ec4378e550c923ce44fc8f339c6a26cc1e887de8cab21bc76a89d10caa3cca79cc4e10a4d3cde05f81149e6b06640f94f33938627bc4e883151da53cc61e58f1188fe146a30ec3630c393ba60d58ee89e1f0f8c1f389d11daa27ea77ec3dd138519264fb864913dd3ba615085231d733bdc13f4eb7814a022274bc0af02893a562af83f29cbb144c0d582a11d6d39561f389c29ca302fc0704e438346117a71dc0a3011119561f189c28c9311644f3843f1c71190e6df85071c61004e00985648c83125c74a463b8a263ae2232c51308c918e62898e5c8c67144c72846318a2a390a313c4f91dd118961e78efc8c3b123c71d461b88223cca30cc5171ca918360198f108c0f122c74b427f8a2e09fa20bc40f082d031e01180c68857104421542fd804e0bf2037c02100dd01ae010806a80db008403640d98066036206bc03301ad036e01980da81ab00cc06a40cb8046032a03fc03100fd020e0188082810300c40404085806202120b9c03502e50bfe01382fe8193008c064430f806e0c3a186c037061914de28a8536885b104421645d78c92175a302c6490c0d174632a860c8b8f18742e345978c3a165a2b9c61d0ae515ee30e857a8b9f18742e845c58c6617122cac6330b29) (ReplayFast.packedGroup 6 0x3fb627e8fa8882f11c420b4627891e189a7edc0931fd93f5e04b8fda8c3702747eb44f589ea186a306c0ed0c1944be2a68e92a25b13ec2a24f7989d23de2895c32f062144a619783129cfb00b473e4e4b8822392c75d5127851e080c8935109854e080c791900a846308c4884424389b2090a893c2c90c52431a892c20f03a5448e1c0827a9f5b0af47d6446388c6119c7f151218346118288fc19704e944761d480e4a2370ca404e8564a23302ac038511789ce1092874c33b21d1445609c808a8107003404145c583423ee413a416d883e05b217ec3ef06aa0dca003c0270b8a15a400382fca22702a40385111815e0532887c65508b118b60d1862ca21b139c211510b815601ca884c22f003d3ff60a88ffc8b8f171c17e51079d4e1282882c203093d440e1988312a20304040a14cbd80b232f287fc16102ad43f6050808a987f2d7c08c8c3e9c2b13548354beb97d638841a98e14a16f02cc85b500381da400a11ad0d706a208d287dc347023243e603190f8a11f016c84750f9812601b287bc05b00ae050a87ac33300c143ce1988310a1e3048c0a150ef89320dea86dc10b21b543b611b80caa1d7042486550e9883e11722e3c5c7077117060538072883b13ac20e42358bd2179c2e0856f046a0c7418650bf834a018285bc0ed217e42da873c12f01cd439603180930101438e1998310a1c302fc07250df9fd60b6404650dd86e617a42f285c51e120bf400680808d3302e407246978d321a5c03050db834a09da86cc33d07fa0f2211ac00d00d9054e0a98234a1af0c741a88372a1ab0d2403650d3867a02bc1be50d1806e0be47a94e7b84aa39ea867c41f060105a60c98168a16b008c85a50cd827a0222295c4e30a55432e01480a700c1432619e83fb0709164e18d82f9061a0bf42c985cca18f0a3c1648618a18b0b7c0bc50c389aa1472272c2cd035214d20e1c2bd09c906f60de846703853fee19d8ffa883b107413245f181ea03242f883b89efb04247be9020a18306940ce8422a17f3f04064462d816218b285ec1cf03aa42ee0548072a17303b485bc0b301a9298621e8a60a16b3b7c2c180c8a167027c04450b1805a00a40ea502980ba40a2857c0ad215b04040a650ab85be15127eac2711faa09d2854c04500e5429e0d08274a14b162c06b50a380ae015413b50a180ba017c13b509f81ae3c5c1dc509d8882111c413508381f2420a4c4c26b131120be1a0845c905320bc21f88288ccf085c25846658cca199c030509b866e0c0241ac04d009e0532415c82b106a10f44185017867a405a84cc657212f396413e5095859a266a849c3e1111929ae1f38a6aa123083c256508f80ae0532846c33f094e388a845c4e10a5d422678e82f4a10f121c2778ea09f3b13a47ce456b8ad60ee2842c1550469420e05c80d08b8f171c2fa5081817241fe07c80e482d305440b4507d84660a2a83dc427033e1082499c36d06ce24ca83cc1051cd9105e26b8416a0ef2e94631812519f141d60568c04a0e708b47d950718a8e3b52837c4ff1f6541b615c8faca0d73d6429946278822189a834c51b1e961422833ccc719e60bb466c506581fa039a831c5d10c89418632685fb0939417e02a80e0a0bb051c689505b888e1422294c5470a5141660cd8218a0af14247a8842aa0ab3a84235827aa0a7142c828c5f90c45413e10281be848709ac121504d89fe10ca758c4771d61412e2a68526a0930c2c74183e10cb6178c1ac46299e3a0bc22edc5db0c51411e0d4827a8f4b06a43d25045887607f424f4f4f8cb619643bc85f90832142c0ac8f4ea087133c12e5041a072196a81fc2d30b7e3a827c5c4731f15181630286209fbf3f7c32c503d888e106481e850a882f111c20b503d8c0a18da74bc1091d2d40ee2cf862aa07317ec24f503789ba0a6c28e5035852a1482819c0af07fa0512818c0c109a1409604f8072a03f05dc0f9501b814204c40a143a781fe0e9c0714e778166032a719c4e9084d15de16882c9134d15d62ba8d270aea3b547b3849907d215dc719901b1a2e39dc1f78d1d1a1b343422f501b9daa15d4719849907d2405c68e83eb1a45405e7c383c8a0230b0c6784e338aee15d480b8d171cee0fbc1a08d1c8aef15d476a84990aee0f541ee8e332036409c4334e338aee3b547b3849907d20c547198383016202946bb8357177538ce2bb83670aea345a2bbc575093215dc1b68e332022406e02c805f04423342719c57706da15d476a90272036017402f827501ce345c19e833f19a2409c7198d1d175234a46718c670a0e049c80ec39d1131406e2bb836d0aea1264808c3e919a2345c711c0b1070932f602a83c88aef15d476a84990aee0fa466880a91c46345c1f78d1d197a0884807c05f1a1b016c1e44cbd9ece409c7198543175207bc65e8d0d079203fc633812710c5343602e83410666039c6948d0d18ce10a409383a11129388e0548f671c462ea480790270a8607bc65e838500ba0cfc198833d01ce34a46868d1d18ce10a41cd8127112915de2ba849907d215dc1b88cd1163e345c0498ba91c4738cc80745778aea3b5424c8e2320222c7c5d4901d19c6406c2bb4fb980b63ee22bbc063010215e42bb85890b2a15bc03781b10436116c0eb902701ce150c63381ef01de32f40c3800f81aa003c0b9501d80c6068480d80810aee))) (q (ReplayFast.packedGroup 6 0xd8c1ac509f81e2427a91ec4750c5148ee1c88395078a0c020b6c15102d948e623f8608a46f0c041ca52358a2e06a423b8608a467105c82d82fb07660e3282dc4d720b548c62fc846c94830d9c1b68a4092e70db44b9522f86720e52916c03b01ba3c32182c3b507e5004e1828012a457083c0f95229875e489e27f9128810f0cfc780808706f948961dd9223875a0ebc26584ff22520e4a910c5571d25487e2208626a43b09e415f521b86c20d2a29dc49307c214ea90cc19f1e19485e32d8493240548561f087e8a41b48347d0521388c63d62908c4ff08a210ca074c36506b1030606080e88c0b111c302520f88e6146a8a1c4cb228548361178e68a417007408a4f5d893a3d741ac52099d363a0a903c1ab2319481673781f28b4b169412252038a2e06a48b95201833205fa8ffc441085547f62778ed6a2ff0a740d4847722fd47ee72d90869fc70b5424a81ab1fc547e616b90991d4147de03b81faa3eb1144256518d892e158a82ace3f07024152777c41123193ae614f81a909023bba54aceb90a3d25fe2238a9492eb25fc4ba498ba3ae262c3f651f3859a16b28f8c4971d69262e14a882292ff262c1b2897ea3df446488984b0a3db06a4243820509ca166c8bc51eb89fa13428c9c4fd232547a62a38526a3c7120c16691e2a3b709ac27791daa3c706a48f151e78906478a126c24d09a14796016802b04c5478e2498fe6852f09ac14b40b981f202e28f0c2d1212523fe8f088ff055a1eca45dc8bb11fa07fc4a651d7855a0a4c516498da3ae26341528822a3c30aac1548822899314542645093892a3a82535ca6b07ca424a535ca6b1125477e24384731eb13f2e1358fcaa3bb0ab428f51db854618c2236c5af08d9132623484c90c5e16cc236c65920a911a6236846892570b4449551d9811a04fa037c063012601ba4a7c2c9129d45ee2b0917aa01b0164806510984d644228ebc2ad054e1f228eacde317a6049c64651d388a212ba8e8c4fd043d473e165827ea39b11fc52948bb840a080c45d4fc3816603b47e14f3d9e7a035a8dfc2b9237d472e7e8893aa39304240a544c184d613028e3c2db05154576101915ca38b13f485551c38406470a893c26b224d470e24584a0a38300bc016842689830a8c26051bf85b63a2a8dec26b12bd46ee2838cee838312047b281ff034e07043264fab88223eaa8dcc1a703fe45e28bfd17f050146de11884d0a36b0f8c4c251b388da131413d4ded86ca37b28d8d1230585038e0bb80e2a35f0cac2b451ad9f3a0b0a72ec47f092e39728d5c489138146a601e803f0871165e0b985970b15469e10182f4a2c712148b14f6b909607fc42944e989d23daa8d2c2ad05e510b6242844109e210b28d1c20322f5468627e83aaa33f0ab43d4519d9c4a100468f519b85da33da7e1cfc301a9466622084f10a15465e163912ca32b0d941a55193a00a04528c8c2c9035609fa090c2930241463e208848f0c1146362478562a07b12243144f9989e6142a121c28f0485182e81d84a0838316740e044c188ee056c223903d08321304305462986ca1272302c4170c0a127214bc2910c520a5a303c45b214d168e24585a30bf6181c7cc8eb083d7168c2fd81eb093e3e660b88f98a24708bc891518b89f610d28c4cd25174e049c6325187840a0bd28c2c17702ad460e01680290399460614982910f7545fe2628608a2fb428c73c517b859e0bd28bcc069090607028bbc05b00aa08628bad0bd02be3aca8b9c4830c1145c60af81d4a2df2df40938bf497332e6462b812719d922ae08b811919d52156455820310a945b65d18c61024e347a8b5ccdf18aa049c5cb516997ea30340938b7ca2cf2c6c567812715e9217e152885ea2cb0adc7454ed189123b425cacccd18a6049c5ca51638882127a89fd13f13f92136154884c9547111c55151619f72453a81ec4712079457e2388447082e181424f515d8916127a8adc16302ad456616c8e8a8ba7010c2e98372a28f016402e814292a7254c8a38904a29b45344ff5157807e007a73ece7d22ab07cc0fd9153833641122e8c5d10c3d454622d914f815a050a4a9c20503fe254a6d4ccdb05da332263dcdb718f60e846d4514d84d625aa8a5c03b007204fa8a4c0b10445451e10188c2a28b07cc76381faa28705a421884229d133a2477583b0a28341ec22f8420a27f09ac4b4513d8c2a44ee2118e4f084d0cee0e28423084e0cec721513983f641160518222a087132c82140e383e6411421a40b98172038a832d06501ce03e412f5137888e412289acf290c8a0e0471f84db08f23c3c13f84c108d63a82899c47909b61062824c48b209144c601680510056013c13a825a9fab3f5412e512382be055a882cfdf210d414e0d28460a083121c2389087088e4102823c64508d6448a19ac33506212c8e829849e855f01a41578b229eb33d647504f0d86ee3c327d7d0371dee3eba14cc227053209f214bc227052e411a725c5151c95171e19285c6846b026c11a50d18636434217ec32905f94126239910489cb0a442724e1589de38527cfc0b91f3d3f9624990489a1b0d04686446988d23f927f8c0931fe140ce08090329e8b13c47a2511d81fe4472874c19f21d105b60cf816ca1bf0ae47454fff833e3ffa86cc10921b1027e04f90de9ff7067c7fd50cf8676433a869c3fd21a5) (q (ReplayFast.packedGroup 6 0x4c2c3b184f7005648ec3a384eb09260f8495b86ec8dcb1be49858763262a1a9433d805100a627dc230874706220d947f284330ef91a9639886a526461ca2352c6f90cf613bc38183b307761c8c31a864520b61cb4790912f0d4a1ccc594931b0dc91c8e393867b1c7e3a0c3914703805600bc1c746f98dea4c8438587030e1a19ec7a686451c7e4c9c37c532b805200bc5bd8e09068a38aa994c4e307254c5e016802f262e1c1a993c3db24ed4c96015802f07291dde027804d005a00bc02880530876111c88b87768cf719ec3885323805a00bc98bc4e7084d19ee98b867b262a42aa990c02b005e4c7e2718394a63b11cc2904cb1996208fc669531782464c5c00a8114a63700ac017931989d60e52925c29524954c5e7d49315805600bc989c4cb07293c3e1138f0ea62313f41d74fef88f212043574f2d809e0134028805325aa33aa2cdc06301263fbc93a4563881e158c2cd8f2ca61f3d2c288530d86260ec239cc3e507ce1ce4985c02b005e0eec1c751c189c24702984c03d007207ea983d3070d0a0f84340530787ca0f9c39d432f865e0c02982c1f702f14c0e1c584d09bf7111c1754df99bf237fc1a98dfa9bf30d5c1aa8df88b2f165c06a52e981464ba287cc34721f14c062548558a5ff0694742460588e2181297ec0af028542d607690b4a5f7029c88052f988f2136c75e52f7808e0532873c0fb21cd3fbe7f7806aa5eb12a471152f3820a4bc619e83c8a5df267c512830b14314bb60809110a5d7074415f52e983e2433275dc5bf1d754b9e24f8ea722f54b9614282c0a5c706640be52db953e4b6c4c945cb8b960c32970c0fb02854b7e1d983929e473c8c79452dd890a122453e52db82b6241296cc33d07054b5e6088119163d4b5615882b50cc94b4e0ff82050da5187630e86110c4d4b4623f84d50882418478852cf9c4a2fb41a98e18a59b2fa41ab8e10a0d3135483452cb9c5238741a98bf0a593011c02583c8a58f011c02583c9254f13f49605277892649da882c4fb235140e668383531a210bae26a8473090e13bc953903905d20bac5915039a54e1354239848709de421c882865b05de40e2953c47309aa4a9c8615009840640248e152c5856645ea94dc48125352cb65968b45032e05e2961c16121794b0601d803f07614afe3a28743003d47de8fb83e507c2223a8fbc89707ce29ba744c4cf1d113d561dd91f707220e3c2738f54a4e309ac8d251f78776420c7369271075a01548fb4f5587760c0402e832f1cda3d541c852bd8a32156295dc6490222268295cc39b073e32b27f8c3551fe147de198837ea1eb00fc87a4f738276404a2e1c29d1ee50c3e0b891f683db428c49d4083808615a42e1857901060c3a0f4c1ed08d607a2725c4950b55123624681a90906392a95bc2b120d53abe0348b568c1711d424582010c1645e227acebb1d5e13d295ac5471d2510be27c842ea36f15648134eb589d646da262c65923c1130e20784791d6a3ca2232c4c3096e12f426284649fc30b342d5c5ab256a12ec7f052b59d4212d42d5521385960a628bdc4730a393f761668fdc866b10e419a843484bf13ac131825f033a3e3a217c48f085d21be437849ea2eb080c8bd8650897f0adc8ba44b9898e12fc25c8295208f0b34231c4632426411c28e52b38c8a1472926d24d0fee0ab451d51e589d600b40158260a2eb13ac11691e522e921061028840a013402417a4ef79dee4942958c5591ecd4abe27889f2a55b10fc31352978ab215d282bcf67252d3d96279830b091e415a770cf650c063b82955c2a11e1d18a62448628a40f145c90350fd826243f2954c295059a3d6282bc43f20ad4a9e24384ef0c9a192c32285fb0bf238fc24f850b05da421a314c4470c514a962498996a5470b4c3c852a18176045294fce9b0a714a7614a87f2a537069c1394fdd8a7214dc2358fdca533152c29f48a9887a22a289ac2cd22694a5e22c8e38a52b10f43134efb9f723bea942d2851e2139761e88e5c816302c41bf5293852a464477b90c2a0d313c4239844120d14a468f08e5b23213f7e2778fdf23f94a3e244848b1289412632685fb20914a3626585449543110421e8aa09ccb0f74732528b84063b42944c26b1f6f0b4c7488fb6a50f02b41114fbd9f7a400a942cea723854a0e2438205055240fa940c36507c6467293fc47f07a2148285fc33f217d49f613584d90a1549ee1da8e44a4f30814768527789de14ca2cac2d30fed003e2c48595001d49d6031807e839307248895273857638f2938c40524df0404736513387de364a799c2e71d153c6e8998f1b1e6549b621d8e9ca4d70a3471e5269a25610da85ac0b3216946e615491b8a3030a548c042fd812e0bf229dc4f70a75499e1ff9074a4cb0d047a1407b8a9201ea7a7c4d71e9d498e02b8460a4c34764051813ea4bf347c6068119163501ee2938079899614fa009c36509120d741ac807900f6004a92ec33d06f91e960d587a4a4af13ec2194ef180ba495a1f9cef107e5496e02a837ca4b30d8c1a5525780aa0dfa92ac48906ce1272929c54b1da94866790820f1e5e12b42589219039d49460d5827a9da311d4768524f8b720bca926c293052a20fa296c54d0a59492e149828f0f9d49261b684750941491e243849c91db11d44765245892645ca921c36714c949061ed8e64a47f) (ReplayFast.packedGroup 6 0x5436b802916d60d2496886d4840311ec24181a702b61b7c2099321002a08041b2877f0a260ac4594864d0ca2463c2b0877b225a0b1c4fb826b25a60bc2100c04d082600540288277043a014c1bf808d0dbe00a412082010ce206dc3398ada8483120c0d3804d082600540288277043a125c029837f0dbe4c84015802d158a30646968ac3048208fc13991730c421934250851d0efd11ee13b841326421acc23d86ba8ce700540158029002e00b45768b27166a08f40ee8b2c84ef19cc13b82c70cea0134029841306fe056c00a808d005200bc896831309b60d1456e835115b119d6163815b002a005c028805306aa0d4c0f3912d02f60c4c6a4427784ee104c33993210efe11fc0ad86df005200bc7d787190cea01f41aa868b05ba2d7c1a28de68ceb013400a808d0826014433a8221050a460a33ac029005e2f541a28ad68ce7104c13b86df009a014c1bf8015011a013c01580510ce219cc5c3823d04de2f0a339c27708264c843bf847f0dbe144c026805306fe01f4345867303c2079433a918d0c8a40dc08887188ceb104c00a804d00a20884561467388264c843bf847f009a014c1bf815b0dbe3ebc38c82dd0ce60f446f5467188264c843bf847f0dbe13742898497009a014c1bf815b002a0234014802d005e2ae469c8bab164e01f41a4868b1e2219343229239240e079438c82dd1a6d09de026805308260dfc0ad8015011a4c8400b802d00a20d9423d827715722aec5d5807d0d2619c469b90c51a5608840ee8d2c8ce311d40f081e51da2463430f4277882609dc00a804d005601441108203183109de36f8413002a0134028823d04ee08841018d5284ef013c028827688f70d9423a804d00a6104c1bf86df005600b4017851309ba11ec28e851b0cca0d2469c823f188519960158029005a2bb411f8b268c6300a40178bdf06922b6a23dc36508ea125c026805308260dfc0ad8015011a005c028864d0c8a178c2fd84a1093a10ec23d835b155a0c0c8c6925703b205ec5d7447b86ca11d400a801700a2076c0ee918d02f22af20adc6df08264c840ad80150db21e343c0875109ba11cc23d876d06ce1cd41e5928488f7056c20987810dbe11ec32585f92642056c3c684dd02b600ac017930b071e1e243b383b30eee13cc284447b82b6104c3c093210f1a1b7c26e92c50ce9104e36f841302b61c42209c051009e09dc23d870b054e0144029826b262e104c79486510ac218c422e919705e518c698b826b005a00bc318854b1a6518c61359317054e3ca432585f91e8a19141c0804f009a18c40a58cd68c6309ac00a804f00a618c43b586d1218e267c8e883c90eb620d41da8cda8cc713641358f988c6313ec00a801700a205e421a45bf9ac62cfc0dd8d308b5705e48c5456384d6370226dcdf917be2f841a88bdc88fb0d1c6b642af89d6398a0adc56309b6013c026805100a6056c14682a9226219920adc2af05a2136c0ad84ef23c207fc2df415b82b61c348e08563055e0b4426d81a7092a1dc4376847d22620ae41468fe70e35158e26d82af03fe069c24a815b0a2a0a8c8ed878523821dc423e856289b7136c85884db02b60abc2d59131005600bc34e86b709de478432c85f91c8a0ecc99445aba1621aea26dc15b26421aec3c2828d055e056c014802d09de136c38e82b703a21bbc16891e103fa09ac78144db89de0a34157849502b60b540d58fe31fd2089411386ef23ca099c17942af802a056c99086d683830b54375415ba646070436286f5002a136c35f869b0d9e056c00a869b0d7e1464014802d0cc60b1415744db8d8a1a7c0e08707009e0134028805325aa069c24a85150985070600a86c10d8a1bd499181c108fe125426d86af0e2e069c14f85aa89b71b1437a9323038211fc26d86310d460a54795463189b63ae437841c1802a1b0411691e504ce13ac015802d1cc60a3437a86ab0d5e19c43188069096a0702355c2d1092a08b48f2826709d600ac0168e63051a1bd423f84db25f23c8c7ac81ff09ee1ac483786aa8d8b00ac01686e709d61b1415b8e628d8b1b9c37c86f10dea11fc00a86c50dd61b0237cc28d22611b9e373828d21611b9e3738703092a1be437a847f1eb213bc38546e789b6137437347038df2005435f93230d9e0a9c79486451c7e1c0c75084930d951c0e00a84ef0da91be600a8f248dd706ac72545ab85aa16aa374c29f0b551b9e99186ea8dcb3b5c74d920e8d4f3c0c29c46a5890e127a33dc4871d61198601990b487eb0f341fa4015802a11ee990870c802b198433d847b264a13ac26986a5002a120c0d884ef0df200ac01788c70a3a192c32285f91c7e0e3c98583b31c8a1ba474186e68cc319ec23d932509d6134c2668015264213bc35286f9009a044424181b10cf6013c028805325aa0b140a1851d05163cb432282c707a238fc29b87390cc10056991932108f61a9437c867b0a62005400b805100a61a9c790855108c21b9439f92bf1bf61d2a372c4ef009a014c1bf932b26161c0c3728759088e1d7a381c773088e1dfa372ce830cae157432d85fb07c24c94269849308fe41ac788828d07a2460c0fe8ed10ce51a9e27786bb1fde135499286a7261613ac24986ab0d3a0f84153906a88f700ac017847b0ee2139c1ca447b88f64c843c2447b8d4a11ec20986f90cf6136c3728f210d6e)))) (q (q (ReplayFast.packedGroup 6 0x2da6607866118c92d7e2e081d0965b2b142b84b298c1a3f048014b2786a2164a592c13b1f3d2b6656c8b25031e06146a14b2595b234f40c48d5695b3061c0c8818d1a7d2b160c891ae958727dc1b6836714892af626a82a704d64c3c8614abb9f9a1f0414887a6801707740054ab9863e24fa2b2c31d06a21592035cfbd00d524fe1ab893e955b2ab455c8b7906862da255cc345068e381a556ce0316e20d2471346eba5960d541a88be48b7f062c0c68d30836b16fc0da86ea952b070c54a84cd0a4e15343ef4a959d2629ac31d82250fbe151c3f287a90fb21f840d4829104f616cc32f93270fa918ee11687d1152a133c31d90ab05921ef2357c337070918ee16687e48a430f6c249847f053e06a431d8521097a1abc3264a9594d60b2c3c84a6b845a1f42515cb9922ce04748b64a099a46047458f494f8ee24c9a2e7c107015e173a374c1a90dd10936275824c929b151c7d6493f81261592495d08d078618b233bc227051e137433b472985920a3c39448f39dfe0bca463c15502f9222e5cf8cb903ba331a41fc22712d520d61b188f48ffb0174068873e88370db420d478d814601823c4c03d033201823c2c94d06ca24fa3c0c36d06c620322d4c8210ffa0d94405441b86ca23ca20ac5a9083506ee0dd841511a91dfe0168a09145500b60168a0706ce280a3bec999132e266c30e8994804b009c012802116491dee3bd894f145d1dee49582d512311dde53583df07b60f5c445477381e603dc62547718cba157c920476d845e05aa3b5c1ab05aa09fa3b3c4eb1eed1d8e1ef8d268ebf0fdc32385208eb713f47d491c509c6464a1ccc4f31d3217e47d5842b073214223acc15904ce0972305c117161d069e0d3860a8c2b18540bc4751890e06a416682911fcd1d2e15581a91fc11d1e02e8f868e87067c0d282608e7f48bc1c84739859a3a8472d8fba8d0f139c1c8429b85361a1a39ac1a9246a16c413f4597840a07fc49c400f818a0e42005c185001e15e403f80090016165a042c35501091cce0cd825c8e634a644ef472d83560a54245820308e607ac2d8864d24a212ec8bd472985ea3c7430c472788e6080c76485208e47033400f471d866e0dfa38dcef1080918e614a82cd1d42195c72c855d0a3e12ec31c471985ba150a38bc47506ca0d32388c05500e5020615b8167217900060048001012e3e540404015802a3ad2386c01521e91c2e00a922c8e0f00549064703802a39a237cc01522ad1bd600a8f0c84630054118462d802a18b2378c0151e091bbe00a8eb2803f005400f4061802a018223ec6ef08fa35ec1a28d6e88fb0d2423e46ef96722cd41a18b328ddb35746ad835317651bae5ac81b71a691b9e65e90c88dbf119c235929f0a351b6600a833d1df11b5e07780d48dab0d541f6812706e63934872402b865200aa369c5132535130e28984c28c5311c431446d189ae3d920adc36502b5001e076800680a308b402846cf890e4a3a365c09324e91b262758f8484bb13ac12e426389d6098a362c1311f891b062758ffe80270f8c00946bf853a461a35dc4eb1e9d1ade28b917e8d6713ac83246b18a2648e2357c5152489130626c84c08d5711dc82746a3a336332a063c02721a101b623a9194802f00541a081a31e09001e05980c680070d14003857100da000c00680168acb049c07680b307421594852402b87de00aa34fccfd1a4e04ac5d445ab855a16aa34ec2a115291a1e2ae8e59044e40dc233827a8cef13dc823414b8d0e1cdc34387550ede0d8c0a583cd0ced052e01c8be7008e011401f814b20711a1e37d868707b619ca343c6870e791a6e1e88f108d270ae484546878d0e0f9c339c6730ce11a2e1cf8bea8ceb325c1a98c9c8ce7011c022814a8ce300fc01c86659a262e941a98d088c630fc46894611817e417c044426189d60982229c4530959173e00a90be8b570a9c15587a68acb15ec2e78081001a0c32291c47108e627aa23dc02101261592209c0f107d615aa158c0bf027639ca13bc22d20dd09be02c805708bd0906279848906161104215861106b108fe19e92f4843b0c8c1958dfc8403008c0108ae082f712242fd85e306ca3d720adc48906b1035e201808d815e4402029c05315320f3441f405387960f44412405189d60adc12e404f99fa0bb4671404d82763d1a017c0f101ad00b61b68365142500ae07a839d024e0ee478b860c802f009c1a283231ea5005698d80150876005c016802f0056445c394402b802e104c3968015088e1cc200ac413002e1cb400a80170dbe4c8439990492015005600a80170d9100a65dc8d6903ce34fa00bc015002e1b2c209874309164c843a5847f0dbe00b4017900b040619342fd849f08761d1c89b91170e7d005e00a841304021b4c1b2804d00a60dfc36f804f005600b40178051002e34e4621823d04de368a00bc15b0052005420982010da60d9424493210dae11fc026805306fe1b7c00b8051011a19342fd849d087616aa046c47f09ba147428d83490cc900a600a841304021b4c1b2848926421b5c23f86df09ba0134029837f011a00ac0148017005a00bc028817b06261b4426d821d04820d5c5b78c451a7635341a4823e8483005420982010da60d9424493210dae11fc36f84dd009a014c1bf808d005600b45d58b870c622ebc11fc23f0a4610a4830421da642) (q (ReplayFast.packedGroup 6 0x110452d482b893220aa499c951126516a624c85a90f020d9c3fc482ba13a20aa54dc333062925ce54d8973198d185619c83008333185467f819881cb03fc0724cff8a9232d665e807298d3041479f4bb39f7240341e446158332070c24c8bb320f218525d9c549038649cc271853d200a1ff408a84d107920b7c0a98fb903a1185624c81990a922a8c65e92d9180a138c8968d0d176607445f083170e7e0e5418083c902c218540858cff06e12f868969204976744b427184990676143e39f9236833312640cc8558801b2b6469e800c83330f1c1ff81990716143c736824f056e1446066811520fe40947c8813e8a1f0664287825903a20e2c12782b7019a0ffc1e283c709a214f488e8c690229143e1e38e6c83330f1424c850f033209c41248be109d60f145d993188333143c0e58199070f0984854823083330e1c28781cb078a1264160851109f644b41418335200e066469c84e708c1144624c826f00e50e1e1e2850f0a220e1c5d949338622495a288d3131a86340c2a2450f878a1264499850f21b64994829824909f6401c7bc450f926609c42758cb4896b143c25a8510926724cc6a193131a02340e972824d04c1340649993130a892e9e6818d21163a34945d38c0f1a2a0d0c08c8ff092670f1424c8d011ff634149728be1126608c40248e4e9a0b44b472181d09a030e1c6808cb525c934068959257070e0ffc1fd83c709324384680833b247531a609f9261014631a2680d12b03a239bc103c20719ff2b6465b9067190a34f424d8cd782322c3265acf9d2475321665b81891a42046458e4bfd999a0bb467c4bcf90c20b3443a4bada27a10c40aa84d0917f081445f4b27890e4b72457c205040622ba190cc2f1b8e37546428dd3179e2d44190893e9117080c3c247299586277a041c2030e5100360068cb71a2a222c66c8d05173e2a8430d8cb9004603cc19084290105159e6818b1d1a4a34846858349164d08e62b38bfd180208e46014aa381fe438201ac03518112a866898b9f06ae341254ec49b198123b6239847711d91b9e5508aa3153900d666c823d1969003601b803500622eb2001ca9b000639fc373800d00663172006cd3f0066003264ec19b2272086a649cc65046b0d1c11a4b6786823b72599cf3915d70d0469b46e79536000c69a800d996234f469f849b01de2c740068d028887008c013802115d50c6e1fd86e683132a6c0c4421d88860874707831b1c01112e2258bf501de30024b9c97319fe34146808d11162e336462e82f9069206340778f5292eb21fc4414973806e00cc6494573893225d41b389728413116c10442018ae6080211ac3a1046915c62b88b329537335c04e8099162d01ae03584430ad1198604988a90ae6345466c81910cc122a61008c08914b330c666812918a50dc61b888a48d5f10f422389f0841332f477983c880073a1c66b8003197d081e4528209040e2d9a1b8c4991d0e2d9c1b886ae914f33ec24d8cf2914b3a1c65b8cc7193a2c32226d1bd13bd0c765d3831d18c90c9e30d8b67064d112645488a70882229218ec12519f5087618e821c888711242268443153522a622388a89a8713341ca4c7998f22e7a69fcc530936319269ecccb0936348269dcf3b04c934e65d78427221d210610188409a6f117c22c819f084d34d66638cd905de339a596c033165934b61ab8da6998b12248af4cb7996e30225b1c1890c372d8c30d418996ce06225eec4fd225a44a41d84bb38396108c1804b698a7a0a0c2684b6796ce341462e8c09176634525b3c49b16d12d8e04e8bdc8ae32d9c24d8b62801b009c2b48571069243540068f5280072c346628c531cfe000c663432797fe33146298327199d1abe04880990d5e2c5a5b4cb69063a342a64ec3610136327265bcbff0936303a658ccbf09363382634c20b05be4c240304b6b88f63c247ed46619cfe198462e4b2d806e00d4634497f806625fa2c1c03d032a01822b3ccb1047608f465942018b06302c1008b7d17ea2b846008567181d160e04b8b7c8ae70d840498b2d2006160c2b98b6b1a5a337458790f9172d2dae6908ba721f22c72596c36101262cb45c54a4180622e3a4bfc031171506265ff8cb7199e062464e444f893229044bf89de889703cc0768c54800703bc00144458216447a035c44f0896111454d406397522c7c031806a800f302458b800716d631723c6c0390f1934ce048809300720182698c03d00c10cae1958e2b06423842195c32b063a387a696c32b03221982695c19b0342096a1b8c37106de0da451f4cd7961a026c663409399ae024a43fc36d06ce21fa66bc09b012e2b3a049cb1701262e7a64eccc7199e314c195866098f331740938d12965b00c40118af518ca318462a90fb01e62cb22b3d0f9065600cc07781911e25001e0118b97173e2e2c5d380f30066001c0c8832b0acd2ed616f813e8c373f5c30d8bb492ff11044bf4a419586111c5204c4b86820f22621c47309aa4b9a035cb1f182201ac63348bf840622fa60cc205040622da5f0c4eb0e8639d422f48b5840622d25efcc25168a2f0c5b58c78926f33c41778ce29267133c8d482308f0b12644998785126d2f7604a8b9e81cb039429e9030833b40640ce826297ab13fc7374bb9816603625d9c3210cc12ebe89583949757081446a4b6b80c601aa193c3270cc1) (ReplayFast.packedGroup 6 0x42c08684eb00063bf46868a9b06361e7491b84990ab23a747378bb506e1000e08684eb000e03940ce83ff0a9223b4001843b0a1e13ec5ff912d1cea42ac05e821f058e089412581b714d61e948c0827b0b6217ec8ae87bc836f094424c821b036d143e001819d021a03941e28389093213ac69b425185260ab415488e2836f32cc6078cc1036e080c4584003821a03940ce81050d320ffc24c84eb000e24cc001824b1fa211143038f910f35000e287810d01ca067408286990a920ffc1c484990636001c54d8abd04a2410c12e90ab045e086c0c08ad9000611f669a86550dce126c156847d1ab635841a889a884a303940ce83ff0a92143c24c810d020a1a6454d8abd07120c6c275800704a23e4424c813f22a6009c174c76d0caa1b9c1568a9d05d12af6066838909d6445c11a81630a7a452c00f450f800e143c0ce476d905603fa0cec0e5033a07c211ac389017a445a0f8c105197a403c3868c4b24ae04341c48499063613ac00381f10ab2082459990191a6a16a42278654833b043427580e5049e3e4424c80070412043427580e5020a312c1c48259084a009412a8cbd180a403c386925706361a6407f844f20cd03fe67d897319620bb466740e5821a13ac24c80ff0eda067416f80e5046a22bc55dc1a5203122be12d8e811ff6350a11ac3ff09320c6c003821b0cc204342758baf0a9208d43d3d019088a060c0c442358932086c33083e91d0234d45359181046906763b6810d093244b40ce926516ce096a0cec0ff0a920ffc3b684990636043400387a70a8a133c0ce47a78cc2126474084cf14d642ac8c0821b16591db607f80070a1f1524126c111058503fe07f810d201e1264003855921161db207fd00f20321264807810d09d603fc6868baf09f644b421c90ab218a3ff460140ff8932156408684eb01fe14f4126850e81ff04348158499000e082465e84eb225a151426782610e7e39bc1e480ff0f3707cc8ec476da0321db2126c24d1d39043683c810c83e30ffc815410d84e204343cd83ff000e1524162866109321e9c10d81f11d9e0b7c55d8efd17321e423d3c79b07fe001c2a482c50cc222bc55d88ed09320c6c1d98d351982081424d87b90f4e2af43dd48af858a3b3c3de82030473324c660410d84e21e6c2a483ff000e0b14330912d15360fa424c831b05d2043410d8ecf157608e477e823599da33ac5888ce5046a315a11cc3c721c2048c3308ae0821b1e6c1ff84990636001c2a482c5078a0f1c086912d0cc212644578abb165a2d9c137878903e608e2457c6611d9e1ef41018cc3059e1e42086c79b078e43843cd83ff0246001c2a482c50cc2043455d8ae0821b452c83e810d003d1e6e455902b115e126418d8007041219843cd48af800e22ac15f88af050a126477e8007041232f4602900f063644b46868a9b225a022c0fb817f15b22ed40c448af800e044415f476d8eda3a0211cc25b047222bc6604c938b561eec15187ce965b2cb4677476d8eda096a642c285058525d627984f1139d223643f897506ca2232607cb11161a0bbc5874c0b999633ac1778cdc8ae3044438185710582300e11782608ae30444381815f058100de01b803318b5009e01380210ae121f614982ad10f92f7e5ef930297ff13ec73a8bdf849e31a25e6c3ed19d52ed656c8b63996e32143c6849b163b2c5c08c8d1095c3300c85b8c569157042c85083c891533004587811919b91e761ff81468f3716a469a42e999b233cc1748ce68f1b332c66b8bfe864f09640e841998bf6470a003c499000e0e2c1c481991e7641ec213834108be13ec05e41998332001c1c5852f09320c9c2ac40bd820a02f480093028a2314f4839432787fe0c9c00381050716066473680bb03a61444745853d05ba1e7a288c51104a2073a193c199000e0e2c29784990ab2001c1c58499078a4484193912d1cea462c0aa8e8c864f42ec1e28007020a0664193878d03360752193c007020a1a643cd8105078a160c9338e6d0176448c3ce83270a7a1e7e83981148f3b12645da82210092007a3cdc057008a083473680bb02fe448c00f4655963a33bc08e8d20864f04fc8b28114800f001c0cc84991c7a1562006c79d0f361e5c3ca86d10f3d001e1e38199000e2b84870832709ce2ebc00684fb220a22a2006c4e707fe0fec24c90a900e64094961801f00ae3f4413790050a7a4c1456c8b63115632dc596811b00190c9e1e3819907fe001c8708ae10a920f141fd849924760c4418081cf00e640942758655221e3f441328ad909322a6c22c83270932116445586e7055a2cb6660849b19cd2b8685d8006915733bc607811b1a41001e0cc800703a501ae6928b1d1a2a34846498d0a800f0f140cc8499000e13ec882806b09ce22a680292c3003d01ae1888654800f0ffc0cc83c507f60f1c0d884991c8601ac7ce84e708463b8c0cd878d1a66438433088a90402339c5ef823b000d198633088ab15c204746054a5ba53a20ea455c11b11562c62330cb111156300a035c3fb07fe0f141e38cc703361e3454d84991c8615240cc806b21c20c0491d84eb1dc61982035c3c5078e066c699878d0932390c1f4923b060213ac221821d1a7643847718b2d0896296c92f86e700d60ab42f48ceb06420f441b990d706aa2f32663c19903a92e9e16e813e94b728ac5d34951888e))) (q (q (ReplayFast.packedGroup 6 0x13fc7d88234818f04441d480150889010e749813f036e010a006c49906f6002c1df85e9071239b41c58bdf155a096419084ff075238cc0068459018d17a60058e9302220ef422284eb0bd10c8601f83a50029002e005813d0641112e24c85568017126400581090dd6186c2258e6c8c37126400586eb026604bc1ca8bdd0aad002e24c800b020a39b4275844b849e47ac2ab400b82461264087811106f60c8409d86eb0aae47ac16f92a7003e08c40a98155057e0744039800b005b1e140168729224e15ca005c44b0c36395c65c8c5d00162e7a190c4991f06155a01ac03506411db61d4813e8dd714942ac465595ea04645fa410d821a0b8a1c3cacf02322df2035cc97195610a463540439d264b941c385e8806f00dc021811900d517a60889237088a137c16145bf99da347c08d8c0c86730ce47128b77068a3812287c7e7224e1f0a26dccdf05de33b223ecbfd19bd113e271810b218209d2006c951001911267518ea50d490ce619c8b6506862dba19cc347069237fa106c203040a22e2105c20d041601820c0cffd030208bc12e40bd817a3442195cb1d181108767a58e44801b298452e400380060cac006821d071212647b386e709b6143c19c421d8b82087424c8003001a143c10e832b071212640018f67001a1b9c9798338843b0cac00680ad020a050c1958003071243647b38a9b02622ab434c89a8801b000c00685e90b820032063c21d018d0036224832b0dd602e41c58389020a000c7b383b309322bac79d8903067a113c1bf8057008a02ec73681151db205fc00680bb022a3b6400f912308fa1952224d0d9000612647b3832b020a1bac7be83c507160e241d99141028612647b3826f00d600dc05080b90b7e047405d81150a860a146f291d50891195632a8025117e111c5d546eb800612642a186eb1fa2406402f900f06fe04cc20446eb8006150c16e86eb026603fa375c32b00061baa227c33d089d1bae1c5852705820c9c161427b84f6382a0ddcd8903762ce2373c3411c850ba61748d1e8d331bac96692ca8413082460845c9812e02745dd432b80060cac2e485e980e632f405584088b931704195400d9056462400645bf9ece12640a1800d105602845f98caf024e415a2b8d2d71a45159e6338d27024e2ea226dc33d01610ce679d823486570ce419580030932136c287c409078a02c226dc32b000612641bd824a884b0a1407f43398932109419e832b0672000c1bd837f09323d9c137850f1db2150c7e88e9300f248ec26d80fe8a1f3f4407f847d8a860a14170442580063d9c195849908123434481432ba1b2042419c80031ece12640a1914f014209bc0358043006e04640018f6715360ce42128efd0655109637583470ff10ce619c80031ece1264212847d0682390c93280fe88fb000c813849908fa0cf41bf80b11fa203fa23ec0030932102423e44e989d2042c74044e99d023d2413144db888a3e74642449b82220b0219cc00306724c4c29f447d9766240a227c0a506fd11161b884e305810ce621280031d262a8c19c8499088a0dfc05280451fa22e9c2b882c2888b000c5519027081232f496483c923b2042c2b88c84884b000c1b9c1330a850dc629382c086570cac64f8b71188e3844714893f17d10c8662e8fc318110c76239910722f50c6e09e808e85ff45b48b3811922d10ba66838357174509ee1ab8be68377357c69781bb1add096e8868161003d092e69192d703e108d6694844f1a2d08762df8dc08413046c67842078466007a100c287022907c62d48d16836f13ac972419d937a01f448c4189a3021eac15587f4818f37046c78e2b1c3e382465780ef013a031a086d08503e903fe49b8cd0817b2c5c08e8ce681270e2c5ef406b967e2dec24d8b708087307c628849b188d00de7138d8b093638da013cc61024a2e8a012ccc1161a0474665400781de002a001c00700ea009400180bd021a0334013824b2606406429e8049022a41f400f4027817a000c08680cd004e13ec3cf4027817a0094001810d000e126401380370a7a410c7378c9c806f03343cf4027817a0094001810d019a12640138b6708b2410c2748114804f2a6c05e802503e215241e2800301720e2424c831b0f3a043401380370a7a0ba42758499228100de54d80bd004a07c42a483e9000602e41c4849906361e7408684eb046a11f4415806a804b02f408684eb17fe2a6c1c48259004a095400180b909320c6c3ce83b303120fa41e28549033a14f407f8e43084a3b1c01b800d10560c7201bc093043a06dc8b5831d0dce00dc63c916d07a2010c13689b48087064456280430bd217241b984db0d5e0bfa0dbc4491a2a34946328d0b0742159a07fc4991a6e009421280ff12e632c445282ed114d03fe22480fe833b02f408684eb17bd062605e810d0006033424c85590572045205ec0bd09f604340c1d105002902f624c831b00061e740868007153602f41e385491dfa060c0c490a70932499433087a68313198424c8e8104b622bc5358e6f23020624695904504020c820c4cad90311060e05e83c7033a429c001879d09320c6c0ce92651dfa2a6c80c844503062d8c0c4419d8932043400380bd0a920b0c116826116ce13ac0018efd15360c6c3ce8b691cde327410340bd817a4c6408640e59cde231c13040bd8932001c10483390792) (ReplayFast.packedGroup 6 0x4444ef843f09e6272a21fc093201e406465e8073259240ac3af843f05be0864161879f01fd10fe3af82c30126475c2a289e1012644b4807901913be0ecc54d843f13130f444d6443f89aa44b47df864b0bf21434284843b13b610fc4c48e6f1a89262626784cb04ba108c4c4475f812640ac65e92c900e6000c4ee8aa30ebe0b7c807879f1ece14fc0bf84cf197a4b24807925d09560d0422e90ff0e051e7e29e801505822d8a3afd1d908cb083c5f081d08127024c3ec441f88ca397212dc4ef1459024e08880931c7a281a049c1110125072e0bb85008127107c0e58a5309c632f4964900f021e3a4c25280930e7e48dc3af825b057d024e83c8259049e024c0e18219003e4614280475f8e7e1c0c91b81630845107e0e58a53197a4b24271870300e6497457084af0ebe042c0829237072a107c0e882bf0f3e0982529c111140f40ac2a991d72022154c5298209140e41e2529c2c1140f154c65e80730ae24bcc1c48aad1ef229645038a570e0e294a5b2c47f25252d8e83c8660839748842a7902b0396349a544cc11022e2c7a0e5d0170a9e40ac5448d17152e072a599c20f09612cb615d852e963b0b3484c8538962f11943584aeb95d614ea588d1ad05812bd68498aeb9cb61daa573c1570e052b8662584ae95b300c45b54acf967604646c34ac58d321cf254bc9bd07c2272a544ca9715120f8453b40079ad632445ed8da1000e351a55ec39d0736316a54ec26b10e12a66011802115cd21fe02f8310805b21fc0164a8d89ce4012474c8e91a39115622b845500c129ee1c783371f1929e607880f517f529766d48cf494ab3b042a948fd88e62952474cd2707de345a451c0b3213d1dde3bb8a8d11460f8c53d46bb888e1aea013c02719ed106e474841b11f928fe23c91cc945b13cc5464a1f9f2601ca509c0f101ee315249fc93f19922e8466d8c5f000e32ea3c0c5a90f0108261048d228e971d2c3de498da54219824c5c4f70fad254602c9262927f332404a8ba081df03bc62f493782ee07d2499c5010029208e27b89ca90170a9494446318c6224fa3a5c2d1059e1e8a029ce3d00a50abe1f091f2846724cc691405392a2014c088823311fe0aba119c053022604444a8801f04662634157c98b0eee2982119c2331f66057c8919043055e040c88f405380a625443a58a1f145e28b43f68a13055a3a0c32b855d1f6a281a3a5c05312a2208c49b425189021d2a029c95100a628b43f683d1140d014e128895113c2014c1668a5d09021ba42498a3f07a2202a52ec8e907a21eca128c25112a2297450f8a2f14260f84530c5531bc5297652e895114c229e4029c05314b129e638192c30e0e20741e88a5294c309444a88a9914f233b252ec25112a2262c3bb8cec93172a3453d88a307c633b2128c951131506261288188927f346468f83ef1a21136e26d8ccc8c6324fc318497380ba496a4a8c9510aa6348a4a8c553126518c63188d1a926724cc693493f87d60fb468749378aa63782499c3eb1a39208e14a8293104524b650d83631419240e052925c8487090c7dd48ed87b63dc4993426584ca484473747818f022002351c6a319b9231e27782cd044e48c4722486f865e474c894475f86820cf425746e786820cf425942438b5e169c121444f84d6256a109c21505890846108821300c1085610a821700c10efe00a82c085070f3c7cb424d87ba092e23f83cb06c61d7a105c47f0381068e164925081470d8c72f4035859a0b44496402d910a0d8c447400b8146002c24c84e3041613f4016821b1f5247148c9402d805a002c051820b09fa024c27191eb1a860ef40e2910d060100b605184e30416002c0e484fd012647ac6a192c120ea21bc24c81a31f621b9c7fd844f225a0a0c8c980150246471409d8035005a0caa01ac5a90069082e0518499244106de2388b228147002c0518ec70146002c83a84990ab221bc105869f036d082e1428ed505c9028e0059075077e0ef4125803901464ba488a926104160932125c86f0932156400590750392126c275824b202a0e245ef8aad074a1a6451f4435886a4c323d5c4852355072e3d581cb06ce292245fc35506a22e72457c3650655229e68b83ed1a4d21be24c800b067a388a41fc473220e4c723d5c36d03951e9e094812b172507c664881f11bed1e7e119822f057d1e7637c83b08f37048c0a346eb90ca0f6c43a44619f3e15c2100c79510260f7c40541f1824e04a45ed400b8dd6002c24c814721de07c41c5879b120507c6877800b028e1bac24c879d077a1e7c0f8857100e6080402b826f20de118427f82c109ce3e9a0f8c00b028e1bac0f8479f828e240a3cece930dd7002c24c85570dd6464c5b48f828f370e245ef84ff15d5060672a8180812f20fc4d34085812e02123a8c4750ea11ca6239925488f700c423d4707852a44d230dc0ed1ced080606182008c2303b45dc45e98272184211fc3fb047d07ae24581ea8b2b0a247c844138066104a270c4e110dd092624292d0846b13ac38341cb94f60d9452c41b7911a345a063c2cb0b29002e00591cb21de126400580c7077a002c24c827109d609244818fa11e85031e375855723d609241384043850a0b8a006c19f02ad002e00590250019002e0058499077e0ef41bd800d00e601d485485c100ae072c0638043071239b41c58bdf1c66)) (q (ReplayFast.packedGroup 6 0x25c4d2809714022754491817305260c1a0b9ca8314e6250c27982932521025e04b82ad134e26644ca83d10cee265a090c1610845025e04b89d7135611fc4dd89d30926135427792a8812f08a40b982a113fe135438989b90e060f4428f86450c9e0e042c7812111be083c15782c7027a09f40fa81cb012d0abe9158177051508a615082af0451072e0e58014845313dc4d483d1138a1354166863908d61a72105d27703073a6c7df417382e6245c0c18a7515260b2426a815514a1060e15082d50ed616cc32f8183041629320c1c4ef212505ce0b98925045224520b9c18305420c1c15082c902e50c1e16a8aea834716c40d1422985420aba0c1c183150a2d94524418383560a8427b849505aa424c29a86570c8a39643194173a32216c42d988fd0ca239244dc415585420f4420f406d82e601b44d289d513f2055416f912d13e627f44e387ab136e110490f847506ca208a0aac2931246080c4e389b708ea285430f8ed080db05cc0aa81831446284423982ad144a430c32685d90bf612242398a0507a20d94314806d093a1cb4510418393a20a840c182df225a274c4dd8489139e1bfc37e8184830711cc1508183218619141c09191122d060e15089490d7e0f44526415582e605544d0800308e608a416f90ab225a132c4cf82ad132e0c2c0c18a0b07220f4418b90811c2610fc70c4229932e0ab4114891108e6430c32685fb04063b444ca4229855a1224497820314160f441b2883e82ab05cc1508155060e27dc4f78709138626cc18583d11c921c0c18b8dcb04521932183c9f709f642ac48f8b65136505560018155060e0b7c85584cb099e1eac23982a1021e0e3430c82fb06d2430c32686450ef217643098381082e1adc1cc921f13620f440364399938226fc467842d02e243fa1b4c9c5136a0f447da8eab00d90c1e23982a104920c1c86192930c9a118c48e4307854224844da83d10d7d092648a929313890556150912d058e13ec855847302aa248426a89551e1e24220c2c47309aa1104278917b1886193432586130bf617e4216842b093a46642848185060e0da407b856a82e705cc4ea81730e3e27444e789d3135609244dd41738e3e16b40b98aa5150e2a9c2478aa90882487c74c8623154e48f4534422985820b0c3098431224505ce38f85ad13f605cc50e899f1472135490f860f0aba1a6c5074173854205cc114830b062e154470d8dcf07a20b0439b893284930f441b2824884530a840b9831714c60f442a8897482e711cc593851314fa1d4c3a78a8509f213542208c430a3a193432586130bf617e41cc842d093a46642848229030e0edc88d856d040605ca503cdcd1b920e7464145ad8e3e16b44e383e113e60c2c2a883171c391c7e38f8a0713ad1cb617d872c940f27544e88999090e154415089ab07a23784160895509da18e238fc71f140e280250ac381059246cc9034a07934e27ec2398551021e49344ff89b90e264a4c1e8801f124a37840bb91b1058125d670d8e3507420d5c654813917dd1c7e2d6855112ea286c1f08a35146e47f432c85f90cb61de427b871f058225bc1528de292eb0b342a889c707c23b0c6fb45ad8b5a154495d82ad08e6121c4ba83e11c2a38d41e88a0a92eb0ab450c8a0305d60f4421d84471bc22c4450a45ad85420b3427b85ad07c2270c23984871d463d6432b84bb212d25568d4801491fb0a844aa8a670356125c1e88b168e3f28dc51a871f09d61c0c91982311466058c2118bad15cd1cb621d8f3a8e4f1ff491d830120f20e3219ac0930fb1060e90f906321850556164872c8127055404992b503050a2e1078f012456409473781d082ab272c0aa818313be27744ba89db090a11044de921f1d32184c311863d1d6249f446981c312bd05560c18093220a13ec2718e750e06055419a418393c2024c47e84cf03060a348eb82dd0515060e0888182887f0e741cd8c9483071c9c04989df030610fc50389ca887f0b7c21f4a0793be281c72489ac940f193421f899b0c26276c4de89ad0822123c217920302e248ac46948fd8e4e024c0c1811121561cc421fc4d513b626f4208899b123239744d6418393c20444049843f09f6060a21fc72723ae277c26a809309f642ac89682c7087e147419a8a3f1ffa1144886443f8c8a0e044cd843f12311c9e0888726801f003c12247278e4e2782411c5d109391c9e4cd809311fa277c95889dd0542135428e864d0c2626f44e5921f13b51afe164872681271f6408880928cef48247da465389c60e3230cd309003d06560ca91488b4b3774646839d1bc5096e4d683651379070631585610d7d05ee23a817a8127266c4f181c101260a4c0e189cb212a26f446989ad08d2485c74140938382277c12d80931d26295414980c5212a257c8de822709b241542d244638c26487a21fc61912bd07064cd89e10382278a218c171085d07060e082c70542208c4ef84d5135a11fc7248f590c8a11ac1c0827e838319dc27588230542070484a89df0a0213543298462838319dc275882303820a8421f909513be154c26a8dc308c60b0c112922b212210c42684677939619dc4af41c1854224640e0847f13591e7e2208c42887f10fc4f1475f85aa47ec3b5443f93ba266c4f089df09aa0a84243847310462a5c83540938fb210fc271809323d2024c00189dc887f) (ReplayFast.packedGroup 6 0x17e41c081110a760f3c4dd899913563b9c863847f06c623441a7891700ce0b7c232453b9c8e271426189b48a6b09ac4e940a38a6a028c4b544c387aa092a051c53513ae01b405183d50a6a2722051c111014601b415284c28a6b044429d806d0a6a028c036853b0ada130e16084c28adb0a4c156896e8a77044405182c100da0a9429d83db07ae29c427c8a108a770a94261c3e914c1028e051806c892f011497b43f7a2ee3a3a051c0a312d6028c4eb80a307ee0f544e443f78146125c4dc83cd06c60fdc30085f91c8e27fa24bca85149213cc24b40a38222028c261853587ae2572261c95d24d6147c26183b51ec223b42ff85fd12da396471f8fdc898725e426189828a3f0f344ac40a38222028c1eb83db14220a9453884f989de09ac11382cd20aa16da261c7711d05028e26182a5014609ac27c83cd129e26ea27cca05147a0b347489326814729341e68a4d144a028c53844c389ee0a9426183b524f6231c31a863f1c7e157c7418f61079a280a261c9b5079a268c05189c489770f344a740a3859a124c051449d8e8e4442222c4450a55125e1e6927b1f123d8224ac367135112462488a3d06da29ba248c367149511a60d485171ddd0c161ea836706090fce1e683f288c711049078ea70e510fce1b183f31dcd11561b19242887f0f3c105443189de1354372442f87360e84643442b987e37ca210cc2b169604646dc441f959e30721dbc97b0982297a1ccc59711d50c3e0ff88fa860f0a14589428189ee0e62127c43b2219069e1568fbe8333123c18585e30c260d7c187842e812f0ab493f406d822200d6036833500f600d40368335012e44bc4d04097866a01b401a8997012e043c4d3899909123a0c1f0865b0bc617ec4ca83651fca3b441ae899f03fa01dc7978937003d025e71e828d132e44bc04b8199057a086c03a81a71262249c45983e1040a01a459d41a7849e283c0d388e4849f025c1f082e305a2080c6b34199812e043c71e84e3057e06643934097945224a45028097040647847528ed08333043c0cc89310d8e24bc48583e1003e1364135816124da3f7a0ccc10f09120664279824f141e1c844b884750406007c26c826b02c249b4591424f8912145474183e10cb6178c2fd82e305a22b1c4ca847506ca190430441999472282c741847506ca066432d403580da0cd403d833500da00d489789fb049e0a4c89781c31366270c8f188d8849f44bc4fb84ef138625942498738806b0cd403682811d2600d418381c309c638f403a89c9049e3b041fd83ff115e26e2127c24f04b2134438983b70a010efe7a89198860f138c71e810f057e1c9c4e4848913fe26e44b5871308ea0d9438181611d3a10ec24e85fb13ae18f43314281866a01b427180351c7a0a040e1830713561d444684307860e0a3424384f707c23a0c32d86590cae1de430985f91cb21adc1df8b1d044a236c90f86a111ae1c0c0bb915a877f48ec46a824f04b248cc94a86b912020ede381817715cd0c1e1468487059a11a439a88ce85030a0471e828d021e138c15f872712ba256c24383e11d06196c3098b1d044a259c90f86e312c61c0c0b09184850338f4146810f090e44bc2718237044e0afc3938307076e3a0c32d86570bf6396413e8281058e119c30c81611d3a13845d68ef4876f1ce41ccc4ef13a50c1e39c84ef09ee29c201ac307225e38f414689f713f600d4277846915ea25044a3893909263a0c39c865b121e480c0e188bc838307047584307a25e38f414683070732254c1db8945127a230c76881a9207645e21dbc9b9232216c42ce85fb23723b4447c41a786ca069a1ccce3d051a070c49283b7077e11d420f83650731107e8938984877f449c4bd43b7950a299c1b284750733285430f91c2860f38f414686cf076e070c18383bf126a47b445c43078d9e0c1c48983991d06196c32b8e590d6e22c21ccc751116d0c1e3af8307073211dc47b43b7876e0efc4a4890d09de1ce21dfc75f073211d452643b789ee0b3475086571cb21dac13e822712110e660d582d51fcd0da65bc8de1022e313a124cb611bea046462042299f7218b20e5c4d50a11068e156917a82e70b44488409789de13dc512406d866a01b404b854b2532409c7b384cb034626944ea829313e6248c4db81730b6246420b9c9c7061627f424884110c26480c31392ad11ba10ec4f584ad08463e740e2913f02e5068e2a58543058e3d9c81381cb133226ec0d1891709aa05544d541a392922a3c52684970822068a0e5c54b2532132c7b381cb133e265c15689a3132a11fc1e88e490c9a176430992ad0c4e10ec4ce842109560bec90d41cba532152c2a182c709963d9c81382a1039608a426a82490822123c185836903463924326861324064ab431388b1123610ec2568423062e07146e74369858e1354124830b091e0a8448986f703560c5c09e81331b9e130c34c840705860b044d78379078e11547ce4249923a05544d842298a96409c7b38543058e072c4f88411091e26d449081a3854206ac0aa86b10976068a0e5c9a908fe092204bc09700d905ce6e78d9b21420c5204bc09702e608a451d8a2714360f8450681cb00ea238c16181891d5d08a604b8a01012e275404b8173138e3c1c29d86571cb23c1c2e188dd0397083c7978703055e04f40fa817702a214041df90bc82e7))))) (q (q (q (ReplayFast.packedGroup 6 0xab4105479d88e6491a3c9c2ad22ea3e2a3bdcf631d36069a3b8c2d10f791dae27787e08ebf04a462a471f8e3e22b23a9c49325463a823a8c2ad10990c9e107832722490efe1df874f89e21be624291fe81c713fc07186f920991d1e16687d08e7f48543f5473582523172396c3e707ca26ea394d2bb143a0d94507472787ce29c238fc88906ca2242063c0c7059a1e4a389c3e707ca202237fc4870926203236ac2ad10bd1ace5cc8b9505de45aa29ac53512b913e614784f881370d1c04d40c181821aca114c4a70451104e14788c6839b0ff474b41bb839a06ea002c39d0825000600280008d7f0a5435f409b81361b52290c3cb0a411ba624086e88dfb21f43d082950f251b9641682950fdd067e0cf825c8d730f5c1ed873a838f071c82c46a184ea03fa22ec52f08b9199e7cf82608c7f35cc1cf8c6c8c6b3db41c8416190823daa016c02d02c1182e7e0861a88c71354231410b8216403c13a45ff92a621044fb884b10ba476c429451f953a215a27ac871076a219a24dc87109de21d222ec553078328246784387870e0f341e78886870f220c1e888a086d30ba458981250caa009a174c38717450abe03980ab0ccd084e6838c0702322c52077ca1301de336a0b0c88d113d054e0058002821b0a1415f408381063a4c24d815302c204320bbcdd106aa2f420b0c0830b82043a0a9d26f021904f61dd8406821b126c0888083021904866de8c2d02322d3a087c369021e047408d8af2821f2d6408c8c36821b15b467840a3951233c2041c271021a020c0519267025e49bc91140a38c16043425480a3010604f408781210a9a101497283c10786452c1094121814604f4090907924be22a48a6863f0899048604180a30c1604f4087810d094a126c2928ec1210639b41d6838d008e0444381832f02420afa09ed0bb0219043e71e85fe821b182c04186a10a9a0444087810d092e423c814853b0e0638f42578525057e2d7c0a981611f421172086c10d0106182c350854d0d72044413880a322961c0c09e8e3d11522c4c15f914d055e05ca09ec10d0106182c350854d0d72044413880a300ea40948858f0109c60e4478c86a3027a335466f86c70ef504f631a844c821b020c08781110d42182c05182c7026604f409d82e3021a07d479781710e0605dc0a882e925d638f2174c2710a9a01d4039910b039e0164257828d0a4a0c4c21d84d1075a13b41d982e90a3e337c36389df12be278c27a88c7133d147e8a6844f09ea124c4cf8ea10cae396413e89db044e147a174c27119ba0ba422746e3984604645a146cf89a20e3491383ac8d8f0fb466c46a18146020c08882c10d4217fc937812f244a154a2ffc5ff0cc11a862e086a10aa51ae68418e6d20f225cc1d6862710de0e3235bcc21168204646cb45ffa10641e41d685ff0aa51a861dd8677a2161012331cc4d022e2dda320d14d0c7f0f6c227463585c64534227817307b62f6225ac4b519a5182e3058f55010518ce1f783728c4f132c1d74619921209ac490460b8146155a2b9c5730f190e961d284d084f7182c13d444f889e2712305c35106aa2f8a300c8bf1541141e6648507199d17fe76d84ff244a0c4c02e8e6c8b6f13fc3ce45ad8b56232225ac60b180105ce16681728147020c27e80a324a647442a38545058209c42b6813302764c4483c866119a601d4039910b042e12d41358d35069e1cc22b6c2a50ad912d62b68cd3227e189422640a3810613f405184e3096a420c63483ae896b028c2718549010612d41c8873f072a0e4c0058964896b020c27e84b5210641e41d744b58146138c041854909fa3b041ca873f23d60ecc11290051f060b1c16e813b210a0e4c21a828d001610ec4fb826b096a18dc72c827d25750dce194856a8147028c09d83728ae70bb44544393a1160c02051c08309fa028a1b9cf830105028e76d85588107028c041839302220dcc22282710ada0b047d2913f19a511567e090b88727020c1c9828d022238f42b6439380da0fa404180a308aa151c1c9837b0ae618c46888003079a25da1c9c4550726149403683e9205649bc1c8445589360e4e036808304e20e4c67685ad19a50e4e041806d07d2028c138902b0266439c937912d0a8a132c1c98fcf0a7616dc22a85ad8b5a25722dbcdcd0b6625722d6c3d50b5916ce6ed839f191515ce1f48573130116b622789828923337c66e83eb19b507b61388cd28107028c04181ed00f6024a1a7c9b506c627120f6c0830222111405183e90106151c2d9837b092216b481581ed0a6a170c1a745b38146020c2a383e906f616b481581ed0b660f342db85c30bfb09ac4da45c39b620fac6d645b795860fc41f6826b1b6d16ce2a383e906f60d3c1358ac3138a0f5471245ad8a8e0fa43188cbd000622ac03989f704d6119683c88a8869f0fa466e902b093a0d3a22ad1331b290d3e6dc8db507de36ba041c06d07d20a94051834f02220b048db8083079e1192041c455144e2a44041894a88ab0fa41bd84551ba60f542d68a1a88ab24b422a85ad94fe020c4a1446582220b0403683e9069e0dec1528f970c9616b424884648b5b17e41f4837b1c8e2b0c232c5591bad0d3e03683e9054a0d3c08882c104e244fc6698d9908ca293c53983631b2614ee4b9911088cb0f544e3434f814601b415283cf1f2e193432586450bb2) (q (ReplayFast.packedGroup 6 0x144c1e583db1e621934322864f0bb2178c71f855f1cce2a2c7668f7b0a66166c0f284bd2319063e10781f502a2073a009c365248e3b440ad818f0612004a1d1c3ad0c4e48a41c6438584d6051c1388cde86930b4c4d3433784360042199c4ef07450cc67c08fc7061b13f481842f98b320ea477e42bf90d2138c15f81c31c7a49cc146830d01e204541d9900506620be48c98cb4866313b44ef895f04d639142fc85af0b76484c17982d3145d0c3643482bf24e6070c27189df0f921fb4165830d104a003e277800e861b0afc9398e3d09c647a4410815301e10afe3ec88691d2638f40a3807509c60c3415f82b901e204542ab886f003202fc92f82ff0eee023c7638903109a12ba15fce3d057e0c3471e814700ea138c14383310eee113413888a920f23e7c367433190d238f40a3807524be217c7cf8e7b00aa022c18cc44d22d50c364348e931c7a051c03a84e305f20ae42ca844d04e23e0c4548ead1cda45ac02a808a85f3051c27180f123263bf465e886f01160bfa0f3cef70a3903d600180f189c6053a06dc3350f310106265838c8057011402583850295004666885cb19a236340158d85021217c463882f9002204c45dd80411afe0d5406d8c1f1b160e241a483ed1ae20cd41918397077a026c2c98b3f1aee00fc86540db82622eec0208d7f06aa17240158d85021217c463882f9024603b405985651aee00fc199870d21d62cfc87285790b02162436b8d5921da428a020c1331ad604c45dd802b1b0a042417c80af067a34c40308d4103f2079c361402b802200ac08085ed183d00ae0089029092e17c4638839d01e200cc17c802b0082053486592ed01222cfc6bf80210c65010602085f118e20e740788123002200ac06d858d0bd64bb481183b8805704cc6b58131177617c4638839d07660be460f80b3005635fc05780f500c234c42638d4103f2079c36642f999a2004484740f5983e0c6419e8337066236146b88d7701ea0be41ab839b061a17342bf80cb8192032c305c237010517c609785cb8022051a2e3c33f0f110d261a385ca80230044638831f19a10d1607a83b8863f02fc0978f80802333440088d7f21fa2eec6c5831f183e03b405983450b950c7e18f8d7100220e24201434582323fe487d431f9b1a00446bf831f06460fa487e8bbb0b92049c1aa90dc863f0d142e5401187d202bc1fe8d8d1b0a362c078839d063e35c419285f1183e182c84f80110b8e0d242e5c5c1167d0c7e18f80d3225243cc27f8eda863f36341fe8d85073a03c46c580af07d235dc18f85f1183e182c87e8bbb213e0ee41ab80110b9617ba305c123220117c61ce80b3114617c409381191776409459f45ed9b161e6c07d80c518e20ecc6c683eb073a488c19a889286a30d445e38db106a636aa1a8c5ed17820d445e145ed86aa34b22dac85318f516ae33a8b9085471bd410884b0838f0aa415185ab0f9d02a605481c687430e841cd8ca28b3340c477545778006101a21ec441087a28c228ac60b0c19131e01d8de888db0a4c13e4413a1be020a1e9c59d0bf618da1d1c2cd001d0e66242879e86bb0814466400f88260ecc113828f08da169c26c826b001d0bc626a84ef23bd084e27786bb210d06be1678ee082e719442b0864d0b3a06fc3ac82f0829f4a841c840d5911622ec1cc836311ea07fc4a040c78aee05ca032c4e30a4e49ac03282130a920ffc1fd84e3225e0eec1d98e3d018e49cc15c8fa709da03540d7814f102a1e5c3fd83e706ca344a0d7c6ff101a1e5440787af0f8a1c4c16986a6829f3a0c1f086590bf2344c0a7836513ee39143e5414f8f86391440140d5903620e440388130f460d941f18d12818f138c08a90050fca13b406386ff1d42196432b85f91cb20d740d780d5102e1fac7228f75029d06be40787e91c8a3dd40d7435d93ee1fc47228f750f96070c3db40d587c2031c7b78ded0fa50196109854907fe0fec89783bb07660fa40888e3d051a048c28c80650fca14644c586ff059a1ce475086590cae197c2f68e590ac23dd413e84c70456053c06a83e1035f1f140e187ae829f1f1c0e187b081ab23cc1d180d50b0e16641e98d1e80cb1fc43fb866f0fd61f9c3f4873f090e145438184751d060d940a7865b0cae389456485e30bf609cc1e9835d24f24a2c03285b5035d18de35584e182b21382109c3bb07d201b42a483ff07f6138c89783c5078e0eec393886f01ce48dc271886f072a438c1d98883110e1c7c3d08213038649cc08a8a8d09da21f472286371cb2484c394487da36a261a109c71f00ea084c17f83511d8e2a0447c82050f191c9e271886f072a21f42a483ff225e0eec1d9888305a61c9c1f291f707ce421c27792830cb223c42fc81c31c8a25f243ec54907fe0fec89783bb10fa47dc43283e110de22041b28887865642ec03a8073038649cc85182e520cd21f62a483ff10fa220e1c4925f217601d403981c324e6428c172847c90fb4c7c437d07901761d9c08a485f9cda497a0b9c1731249214e1cf839d1b552136172920b03e6007c97184ff2009212e23f8808907f13ac7ea42d790e20b5c4d148239666156c7804809942a19122cbc597116a0e62157c2af23dd1a9e13582050d4d1fbe135827119b916ce503842f885e16ca193c2c1064e0b0a3d5c0890acd1c9e1f287268f432a4c1f18a848417) (ReplayFast.packedGroup 6 0x70c04140198096011c33680270056010c01e8039003215241e4849706d1006637d8039008600ac01380190cda011c022803b01a2056c3468003081500ee01c804300760f540a6800306f900ee02187008073009c021803b0ed200e422e804300561cec24b8670807319b401380430d0a020c01c803f00561cec00c8761007a011402483e9006a0ae48ac82210bd601cc37681d305521ab201dc03d007e010c01380190cda011401d804902961a043aa8083060a0fa401a820b057245642d9822100e60aa40e986a8860b009c021845d060a010c1bf430580864b220adc66d010600f402183e920da00d20a5c66d0296020c01e804302b60fa43b3803482b700640a5815b0f0619b4021802701a20ce4182415b808600ac013866d008e00fc01c804b07c2124c741865b0bc6056c1a980d107060f245f54383807200fc01d802b0b5600641cf923f0e5d0d4e3368083007a00fc0218019008a00ec02483e9006a082c15c85b322b201cc154822103a61ad20adce830cb6178c01c803f007600ac1f085ab0cda020c01e804300320114024830507d200d410582b917d645641cf80730442056c0e9835d06a50c1602180270cda011c02580d107920df20a5c02b029600ac023804502861014105c065007b00e401f802b0086009c336820b00da1a0434a803d04f5082e0a680430416000c18287650e9a0f541be430587d200e401f802b00860c1439d8367092e2a82182c66d079e010c882830507060f543a443838086000c1f4837f8056125c2dd437d805600fc01c803b06ce172c2d5420b84161bea19cc3e90086009c22e876907aa1d52105c01907d200ac01f80390aaa1a620a6c0190e11010e2e492a7008600642ab40438056006401f80390086131c00586990e89010e24b814d008600ac453414d805600e401f8ac4808700ac01c803f0a56010c34c874c808719b402186f305423782021c027022219f201ec0270cda0f4433f402b80320114025837e804f00fc01d802b075a0064022804b00860e0c0a68027041600f43ab420b87c60f6439e414d808a012c00c80430706011c0918145007e00ec01583ad0b75010e0158019008a012c1bf80430809009e0918026805700ac021c047008a43c2015c01900564a9c00187088057012c00c804506fe00ac091814d00e6082c1c4886f0b92010c9838338841719b401d8039008a01cc17f402b808e012c015414d808e012c0a6802b87924a9c015414d8246053400c8045009617244d5837f0e4a0f8c338414d808e011401f8039028a0ffc1fe86990e4900ae00c81230055010e01c803f0cda1e3c3aa83d104f5009e983875507c61da200cc019008e01140a1802707d20064336803f007200ec03683ad21a60ffc34c86fa804f125c00c401ba6063a0200cc027008617241be804307d2053400c801b0cda01b4105868086fb010c1f480190cda0df4036930686fb1724021c01900861c141ed86fa8087012c022814d06fa0064021801b0a3200fc01c85cd0aa61a622e6c66d0d021d24088914b09aa1c5416386df0d3916ee01f803b1a12318c68d86711e29117633686b901a1082e1058690804f19b400d83d10ded006602180190ede19b40238049008a012c013869700360f3c0a6c039007645b2013d14b058e010c08887210cda020c275801b0e6e11fc022807300321dbc1e785190f16135477486db0bda321422e401987d219b400c85c900d9006602180390cda011c024804500961a5c00d873707a200ec01380470092011402580430d2e19b400c8115003600e401d814d050a1af415a8b98829b010c2f682e6808719b401c803b00860fa4929854b0a8605342dd85670cf916ee336804307d2494c2a585430b76053616e80348087011c022814d008516de1da83d51a35010e313866d258e131c02183698c620346049886880870114025837d0e0a00f609185cd0df5006e387801901a20454336808309d6011401f803d0032006c01c803b009614bc8f4904b051a125c8a582c706d20df402185b703ea07f4382863304f61bea319c66d079a1cdc75d872a86d319b404184eb2096125c023804b0792024c313863081a304443b390a90c66011c00c80d1008a050c33e866d007200ec1b4437586520dd2319c2851c79189e022804b06f917c671892b91c3917b61078f2e88c70a5426a820306390c1626a920f0c9e157c182875d08c61cea182c3b5060a41a43a045eb84061b32272c4e50c3e19ea2e6d105007e173434492a70d0a0f541858e0d06c619fa2e6c3dd0ce5172e3458e0c86a700fc01c83531ae917261dd84c68b77011c022814284a3124c12843aba05a0e441c783ab09ce0cba103ce0d15363882061c0c3040e045213dc27b259d16be351847d07da419a1a9cbb706a635f22ccca5b055a0a4c51b459583fe1eda187c30f128d163610187bc8b1335ec2c48d7c87e30fbc1f88d868b130fac6bc4581a2f240ec92444138fc2104c4d1456581061f7a299c0830f7d12f614d924e86e30a5415687d0849f29ac7d9424384860ea429f84cb04e244fc1b88d9a848727f44d2854b07523c2c25e912d058e09f42d885fb12d2090c4e389b713f205643148475207a093c4f544bd92d24abc4e389b713f227cc220847524fa414481e43a9a4960c26184856d0fe90c262b682a7052a1f020f2c47f0926))) (q (q (ReplayFast.packedGroup 6 0x195c2fd855d0942392403a87d70f520f840dc81b315561ac206dc7d501b649da07ac1cb0faa168c0f480f50fae3a0c32d85fb0c521e7421d8f9d0fb503d60f5828d09d613540d881e5043e49dc32d85fb0c521e7421d8f9d105603d440e421f89d60f9c3c887d90776012c1c692c3143e45c20f5c4491c9107a60e585bb0f7d072e03387e482f70f9c1f1881a81b71f541f087d680cf09f424c80672562036c13e80670b461f5424c837b02f6277c24c929682f71f6427e847503d20ecc1de81eb08221104278817b207a0c0c311861f076217e40e5850909a613648f590310f9e29ac74492070b9507ae23a849910660f2c7a6864d0bb217ec1a5862905f6209c273914083d313f4244847523420ebc181817b10663d3432685e306b213f41ee8791215607a43de417b89e205ea0f4c8331e9a04440978645133e2adc90340db8932019c1bd827d0faa168c00181e925621f5c0f583d507c6036a0f5c2411c420ed440f41e98932019c13e87d50b46205c4ef83d50aa9019e13e87d50b46019c0f4883b09e205ec181830b10320eec8d041e98b461f5413e80670fc211d422084f102f640f4181830b0c4617e40e583b323421f5a0bdc47508821be42e8903c80cf019c3ee84fb225a3ea410f82c70f7a1e4403e848904064a2c30f85a10bba07a47ab835a80cf0c2403387bd0fba13ec85584e50f221f5c1f1817b0c9a1f8c14a917b09a60a8a033c48900ce20c4231883280cf13ec89682c7040606ac28b848908ea3b440f586210b62175c139840f23661b94146924b03123de40b382fb00ce0d32184c3e909121fd43f985ab133e13543de84fb04060c7400a83088b87100c2038ef125f909f613e8e3c8b13071c3dc427d89c61f5424485a3093209f41bd87d90fc217ac0a985890b8617ac0a987d90932194c17d860511aa0e443188147211e49bc09982590bdb44b489d45898bd6054c3ec849903620814318908f250e16222f5c4990aae149a2e1c1c304e20cbc2e18dae84fb0a342f5827d00f620f213ec1c706d21ee432b81c3165a39644b387f3044e0b3413e45eb8bd617b430781c309f21efa307c1c70f5117ae2f585ed8b32149a2f5c1c70f522cb43e845cf825e4c422e6c63f1af1172e85587bc8b9333cc29e85c88b77112480545a386ca1f52224c6451c7e0da61b481110f223da43ea43698fa20b3484387e0838f1f840dfc1bf06d211220dfc5a3088e1f6c0e3843b09de11dc10284871d3a05642dd87471d42196c2ce81bf03521f422ddc1c70882111c21d81b10fb61f743498e9d1e7205a47cd92688b470a340e3844721161f6a0e3c1c7036206243a382f10fc5071e10284990a62154400881b10b76168c0e382c51dca0cbc6cd45bb858e1f8c15582f08b473a2c14687e305e20444951444985d61f8c3e88477040a13bc22482c721be11dc10284ef0d4a188c2fc927d0f7d16662a487e4890b1214591428ba1560b7c27d828a85230b340d4829123cd16060a38762887b0e8c84183aa81eb0eec27f80f5071910ce77e8f9f20590cbe3f0826b0f7d081e3318dde81eb0cbc219402b8b3226942d585810a8e1d6c10392bb01ea28941ec83d510f600ac3f940f581ea1d6c2c085472576168c16f912d133e11043be40f58eb616042a380f52575081e2d585810eb6151c2d1877f06f6166410384fb21561722103c547133e081c2dd8a2514324bbc30e8e0d087610f48958f38840f26644cf83b51c42081c001830b142d172627182a28b7727dc2a38a36849f093c3e045998b46266c1e585991e9a193c2af85bb1cca265a2ccc5bb0a3228641ee8599049516ee2dd91c510c116ee4cc85ab0b920f542dd8a188b9316ac1e585c9055a3ed4327855f04963d8450c45c98fd216ac26387f28b77131c4cb45ab9336168e2c08549134a160427287d107d226642a5803507a226844309281132d16062c08e93134916064d189970b02168c1cb853f09f6267c1858e1d062a2a6c8178fd30c85168e2c083e3204e3d9c4cf830b0b020e5c3c8831707a2386a263c4d5076a131a2c0ced5133113968e284e48aab0dec2ac8e2889cb0eec1d58f9f2621131e1ea8e94897f08bc02544bd89c613f4151449787760e8c7cf83aa85d30ba4095925e88bb1f3439c87f28817046c5cc407780ee07da0eaccdb19b20fbc66f406780ce07521dfccd302a612421c1d1cf059642221bfc0831d950df616990871c823f2a1b4c48709c90d4e16584bc813f3a2c11684eb041e44940e7809f067313445ea81f4860b11fc4048e4885eb11cc26a921f0616183c74c83bf0aba188c8bd82ef22c50a8e00c84d0846b080c00840c380f2101c06b839080330064061423180320a8a114c0190b9d088600c822880a7006402942118032084210ac0190429082e00c892a83830064391415b80321b6200bc019002d053600c92fe802b006400a414b803212fa030c0190469012e00c87028093006437a4047803208c2022c0192195010e00c862c807f0064378403d80321bba01dc0191d09007e00c801e80730064030402b805644b416382dd05be13ec04181c3183200e4467803b0b7a0bd201dc5a3122900e614982a911c100ae2a480830222270401591c501a2265c01c81c3119d00e61498485040a06a42c089a8805727040888027090a271448a8997119e110416481c0804f) (ReplayFast.packedGroup 6 0x841aa803101ee0ca417e85d30bce06340c3818b0ade3054609806f036205a2000c0330106453c065914721ee01140a18091014200dc01780b3028e0ffc0428ae515de03dc571818d00620fa40418001072e0dcc22180e702562ba47b78a9907261152073c68f04d619e2000c32906aa00c40738adf024e0e7400086831e790216041914f0196451c87b80450286028401b802f006602cc0a383ff07d2046c07986b7165e2d1c7b783290dc6078409580850af217cc1a28397073a039c57d40f38106453c8a390f7008a051c1ff80f3032206340c3818b16562cf4590816d071d03ce041814701e600bc08d80230066453c065914721ee01140a18091014200dc059803107fe0fa408b80e702de0ca42b5800502ef0e6c1888b0082df051c1ff84af1609045e01883e9072e0dcc5a98b371ede0bb45ae40b3810602cc5698acb15a2046c56a8f6f05da2b5a059c083023a04645c18b8116fe3dbc1768b84806700bc041814707fe00dc0a180af014202448a390f7008a032c8a7926f016600cc56e8119171102ce622811916dd00ce0188421083e06343b983e9010600cc5788b750046046c194911b087215ac2c28f6f072e10ac0738b09024a42e2019c421083e020c08e84391ede1122017c083006e050c8a390f7008a032c8a7802f1b7249bc0418147233a0ffc716832901ee2ddc6c3818d01422fb423d8f09040e3dbc21581e10d96049418f8ca6805f020c0a383ff028602bc05080910196453c08b926f005e0c7c019402f8106453c0659147028e43dc02281430122028405783ff022e49bc017831f072e02cc0b7851f185236bc5a48d550c1a162c2bd8bc506aa07847ed416f98fa31bc5838b8f19363284218818d03c2118a017c08301ce00cc01780b3825604a45c7402f82de30a46d78bc5169236d463e835521ca02cc1ce8e61005d05be041851e806700cc61e8c8f1bde36745eb8deb14f2359401180b3024e0e74194818d1e79045e04180370286451c87b80450196453c041814707fe02bc05090f7228e49bc7b7811704f605bc296845502ed05be2a8908b03a62544180816f03760d4c4a983e70bfd0d4e49b8352822f0dd46148b49022e1ada1bac09107d210c427384990a5a115454c841d1ba22f446ec818d00620dd2273c55121160c041c7427b862609ea272c12b0a3d00de0418147006e49bc266c3ff228e3e32257c1270a3d00de9378036894309e495d40378106451c0a180af229e43dc7b384b108be011401b864888db2d4408c8c2e88c70ca41aa8ad8883b10746af445583a616b2224c2ed085510e61038c3502322d5a218c0f701e63122065c083019510765988119182d103e2e081d2875f159c3c843a7855a03221d1c82b105227da1c1c0030c910da68dd8ce886b741f4905435993560f8c52441bf837e31d2019c03314810d4e01e82e4869b153c064434b86d23a6c81a434384e236da192c80501b620da190c06508190c667788e6c861f020c186c14700ca3b02184c1a907050c1e10d801105ab1ef42c68594853f13ac293427d8262051a13bc28f06a50836106830e81a7034c2da4273852a3f72120c3070cc108a604186d4836706cc19a404382723cda00bc0170086100a10fc0db0fa50386070830d01cd060e27782d50306424a0f2c3bb074505161a08788826b028409a92e081db301406cc3e900d9032e8518142819303240658ddd1bc60fac6f040c9819607942d280c901b2032c6ee81e5191a051461b80ed077209042f740d9819637740f28c8d028a30dc05980ed06520c941968dd71b8a3794104822901b2161c2bf90cf1e4e186a064c21f03ca32340a28c37016603b4064857d04831614308421f819607942d240cb99e2079410f80cb03ca32340a28455186d032e0f28c8d028a30dc05980ed01961e4408481451ce2043a0a2ccf1028a375c080911103d7090467881451bae07ac0f283e907fa14ac2d28de1049e01b43eb424f8f22226c1e889aa848333c40f2821fa1fa47520a2cde119e20d840f5810103ca378c1f6821f048216942018893028a02848ea424199e217045ac8de31bc2079464683891b8a0c8c04d90fd17a5087e6f08de307da33c41b081eb03ca323419a8131080605045e983891b8a0c8c04d807316b107ae67881eb043e49bc275838c843f0eec678821f17a6028409891c8843f37840f58dc50776087c6eb834319e249bc6f1839706aa164c1908dce843f4bb467841eb871207941d141e9866a21a20f2c31f19e1073e886909a839713f476d41bf9b3e049c5df401d836606fc0eb84fd1f063b5400a808f087a0a8c266930309ce00543ec82bf10d2051c2ac92e50cc201cc885807500ae3f4410b84af039e20bc20e86c1087200741d383188383080c53b41bf923206fc28c84fd0fb23b547d48545058e156427e873109aa070434d89ac838319442b086450702266c938846d12be08947d941bf83660afc4f041b38fb2020c0c2c4fd002903d60b181c081b709f43f187e10faa072c0d9818501ea126406d8f55037e1eca0d9c3db079610c20c2c0f503961f5424485a301b60e5c0d9818503ca06fc3da41e589de11d422092470c3e044471f8752830b19a43d487d10912148414f87dd0cd606120d9c4eb046e13fc7d08277049e18ec37487a881b703d40e587d50912168c23a80db0cb6)) (q (ReplayFast.packedGroup 6 0x1ee05480a313d601ec3ed89e9016b0f3c7b08647034d02ae15687da815301ec1ea89be814700dc4f380a3256a27b2051c07b13d20ed43ed80a307ae027c71640a3872e01ec1f483d70fb640ac04f8d1e80f7276403d886b072e01b43ed407b806e279c02989ed012a01ec4f54095806e279c02989ed0a96048c3ed82ad00d70324026c54b0186150c1e383c5050a00bc1704037814627b424c809513b201343ed89e9015215244f58523055a1354861864d0c96184c2fc803709fa13ec21989cd0006279422c806a806f1f6c05189ed012a2764054854913d60ab402689e90a46430c24c803712c213ac151406b89e611043a7842d0a120c0c1d08171073e01aa054c9e9009a21ac05189ed09323d9c4f28459088238e40548d2909d60cc4657812721fa2fca054c9e912c209c42b1404d812a1f6c4ec80a313da02a44f58111009a267401a86bf238a246a054c0a300f627b204ac0ab13d602a448d809510d626fc1b380b50fb6020c0a5899d05920a4c8048475135d02d605489bf06ce246c24588d51d3e18842eb87db1dce26ba04ac0a313da0fa424c80948153028c4f680ab13d60fa424c80a910d6025604a87da8153028c4f689e9215647144df84fb139a000c1da83d5015102ae05189ed0aea0fa424c92bc815327a424c89e508b2110471740a38156028c322861f0fb602a40e188d5137e49e44d740a9815227aa055c9610fb6020c435837d13d102a60d184d513d1028e71f80ab10d602a405140ab9ed226fa054c2cd02222672051d08713d1027e1e689ae812b048c0a389d913ce27a402f89cd000601fe1ec83b51a35017e091814713d2276402f89af079a06143f7896080bf048c0a389e913b227b41ef82d31016258467c876705c9014e4f4805313d615344df83e70fb60a7c405896080a7014c4d787db07a21dea029c3e7137d01361e889ae80730b1c26a82dd133a26fc3ed8155135d00de43586510ac209ac8d282d3058e192c2fc84d513da44b44f291990c9100ce12e81a5107d0026004822d006612cc01b8039019e098c867838e807308b4004803309661a8402f805700721d0a01bc22d001200cc25986e7006e041401c8057203200cc07f4039807205340cf4037845a002401984b30e86014a019c04d00660414836800900fe00dc0649015077a085447f403780fe01340198009197a01cc80a803680ff0024204403380121034026807f1666459410b90cd164a0444474803280ff0324004840d20da23a447f404d9d16002403f840d045a3a0402692e911d200cc03f800911d21034116826322b21f6405480a280ff08b4079822d00a7406474040338ace21a2004c0090156030404f8033080e014a004c0eb094612a4060809f006603dc36481110172156c26d86b301f203f4077897f1d0e336c62a8ab3172e2ad4670832d073a02543418899113a3cf42b485050a06002405b80b50af218bc262807e81fb00cc04f84a9094603ac07b81110d9202e42ad84db0d6632fc07cc0f91992314c283901c81f30bbc6748c5706d2407207bc033094613ac1c8838d04ae073a075c22d080202bc976893b1d01030611691c709d614a404f90730222052c06080ab1d1614f475b856701d502ae088822d011a097a04fc22d09d647ac0888033045a027c728906f015503ae01880c8813f0444799822d01d6016c0199159107e027c07b80fd01f202aa07ec0f71d0203f405540f79f36156c25381f4813f3a2c0f781511cde47d404f816a81d70154019822d09d612a425180eb020603f413180f722b2022c19c40f79ffa3e6c05540eb819e1b22055d103075900ce11684e902220cf411684eb020a03dc0758039009202ac97991eb03a600ca075c0eb045a0414088833d09d63a2c8198f731d6e041c8f5910b07920fec1e083ae820f044479980eb845a03ac08280f70222156c0fa40eb832e064c12e4033839a13ac1dd91190a5e154c0648a0911fe03ac6918257036a00ca07bc15b01e7068439940eb819206246498e8b0192062464986c91f3e02343c8842525d2159a073c21f0fbd032e22381b6813b0c1c0838f8f214e43dc0cb809c8167154c0c480c8813b0b6480d81f8810b0b0c064406f8e8e1f92022c7710fc900de3ec90af078100ce3dd83cb0f5900c63a88790805f152c118821100ae12b4045814503e9008e011810701f62bec0808adf00aa016c11b823b047a2bf457b81c5043204340b490fd03f5008e07d80eb02022b7c0838afb15f20424582803316060ca404e805d005e0fa40c68023006215ac1cb8177161100c601890fd159900be07d8af900662c0c04e810715f606340808adf004604240758b0516060ca413e8147159a00bc01883351dbe0e5c2fa83b8806703ec57c80fb006610045854033820e03ec57d814702660bb457f402f960a2c0c1f78b08804314543058b28800349bc187926f0002020c8a390f7008a032c8a7812100424b9400882ed0491008622a80c8800349bc019802f010600dc0a180af0142451c87b8045019600040108aed168a2b6c08d846d1ede13945ad40218106047408c8c2f170e30947b784e518710006019802f0106051c1ff803702860284048914721ee0114065914f01660d54000811d02320d1c0108c270d6e0bf47b785e50dc63c2409590e480430fa40108c3118363dbc1768c3a8043) (ReplayFast.packedGroup 6 0xc416083a91b21011e023806102ba07440ab82c3030101763ef808300c20172069c0b707f61004033813b0272037408880bf003e006c03780c701063afc0fb80492292070c2a840b78776101418f81e4810b062404240959a4e04a463340899fe60eb4881840280ab01540f240679fe60eb4881840480ab126402a849901ce0c7c02580df0932020c00a84ff223a101402ec4eb071a426c38e816304de443202ac31f20261c6c728402b863e404c2034025838614ca00dc54b0036009432480550fbd00962a4854b0036009402e80670056022404a402b8036019c01540a58876111c7ce8038812b00a492582c112d2215c23990c30596193432285e307023d5413f8ead12b2256c4ae846b085e0f8c074408980520a3c26c826b044e090c23990c30c9a192c3bc85a7048a03141c782fb082e1a1c01c406780aa019c3e9405d8036017402a8067100501762a4802513fa11cc02e84d309d6259c11388710fc20b2c955405d803600a40a7405b897e47aa015c0290055009600d854b004a016c02a87f080b7015403387e680ab0fa40418185006900ae275814e804b006c2a58549134a2184324802500562652012c911004a1f4201dc22f2246057c12e8197107d00a61dd8002804b11cc156879323460f442dc855d2186282a00dc1110052006c2a580250c923e0c9468003080a0c641c8402580364594896803b0052009413382790a9615247c1831700aa016c10d92bb00061a8c23e8a5d00ba2af4127405d84362e5410683e31831016e0148055003600f47c191650a9607ec0fb817522920e0c2024055803609e42a580b68077006c0444029863e00a2018c083065d00a6088801b225a152c2a49147006245948a890fd03ee00a448a86490faa27144e088cf138e080c15a8398805315242a5801b07fe44b48a3803122ca454487e81f7062600ec32482030a96006c89690f7228e00c48b2915121fa07dc0bf822d0052055c01e403b875a19244918921123a0bd448b40298a96192400d912d21ee451c018916522a243f40fb817f08be00a4357809502c600f2018c3ff01e500960888025007613ac198801b22ca0ffc200854b22a200c487e81f680631b14896914721ee3e3c018403b804a0c7c01282710222006c1ff840121fa44b48a3803186260eb405583511375009600d802500aa00ec0189083027d00c6012803100aa00ec052801b225a152c2a4908320f239b40e5805d00b60c5422f80ab112a22641278897088236ea052d08322d500ee00d8055006200ec091916b01133e0c756403b803644b402a8031004a152c2a4808903ae07dc7d48ecf0076132c0e482c5067622a40d883a3169a166c5e440898036015401880250222152c2a48791045222a466981c90d4632fc66a8855172e0f440f0885080ab0154088808e80ab152c7d4802500aa101405280888157034c63d8c7f073631da044c71d008101567f6854b00061594324403b8076390c79a845e80770d0419f8404806309c4012c01b0a9645940888089006200940558054804b006c8b2854b02c2086c3c8803b004a09543c6403b9fa201c2018c54b04f2006c0888089007608b405b912d22ca3e0c01e831702ae00c42028195197e07dc0b040898036044413c854b011202de7c1855b080a02c600192ba81573f44045408980760444116801b0a9615240448f470ccd02268b2916d22d6015410d88a5118203f41e8859680ab181c0fb403b8a96006c088803b22ca086c745825304b2022402a88a905aa32fa02ad02500e245ac02a8e508113086c0b08cbe8077006c8b2854b1cfa058c0b2912d17c205f464e40318a960fec0018351111d006e16e853d0a96152407b828501121e44018801b04e2147c1148cd280370a2414282db0156006c05b80b1080900c616382dd01ee15242a5853d01121e4408182db051203fc1428279043600c407780f91fa23f4c0388241004a4c0c01d8841039621fc2d9889681f31524018854b04361e4400d84db18ae09742028ffd221624fc012839d03960832077c21b04e2147c6a8884125750226144828505ba0b6c16380f901de42cc71d80891d6e074c7e8840505aa006c11c40ef850a0b7416d8107021a3d1c8098e510d9210147dc832f2216074c077410d850a0b6c07e80ab22d61b24197410785120a1416e82db26063e7c202910b01fa074c058d00d016103f610d82d5172903e607f810322da28ac07c910b01fa16fa081cf9f1ca21c4412040ffa1663adc12080fda606101207cc0f9080a442c1208f9f145503e68099303081645ba075cf9f01d503de1ff851105ba451c079d26f1f1903be16a8c931aa103ae1d58eac816f08b415b801b081e19dc0e940ab85b609c47e885c5056e01cc0e940a986da20d2051c7810fb1017e1e683cf136d014e4c489e0807302544f6803713ce027c43580530fb600e44f5807b00be273204fc7db007227ac01b89e7010613ac82589d9012a27b44f487db013e26bc4a789be812b00e44f5807b139a00dc83889e68073025403d89cd014627b47c191c513d200e448d40a3935e1f6c1e880a3133a27a42778639092626fa051c111012b028c4ce829510d602544ec89af049a26fa051c0ab10d602544ec807b139a21ac4d783cb1f6a193c328855f0ac2028c4f684fd1f0641cc4f482c71ca62582051cf7b137d)))) (q (q (ReplayFast.packedGroup 6 0xaec03a8113223a41e406f83a5008a240c11f81f700b9011683c8547000a09c40a382c7008a09942d784a5084618541ca4045858e4514022808f05fe1bac92f40df8a02438c3fe92372286114421b40b1800a0afc0a3827906f6155c3188f8301610376163800500ca150c7c1854706f6051c05f83830c6102fe00282be80cb2f3c165834880c300140a392a1162501567c1855280470184088826b01ba02fc032823700c2020c02a87f100461f5c00183b50fd20f541a1402381ba02fc11b806101061fc403291c51222020c01140dda56a019205fc23700c2020c00287d900ca08dc0308083017e4ad43ef40bf84d608dc030808300ca449c3de91c50fae0ed40018499000a0dec2d482711b590196030811100aa08dc03080830fca01842718237010613bc19987e907b649dc32c85f91c8e39143eb83b30879015611b806101060152030c005057e019405f8061093200141bd85a901b641741ee87f880c3018495a80650fbd02fe0328790802713c40094065846e09c4030800500ca0a941358147017e338c1e68547077e221205fc26b19b9019605f8005028e08dc030806501a64ad4939800500ea0dec42f925f020a18c2069c005256a38f407881530c9101961e68005028e01841ec806509c6464c4d54065a56a38f411b827104f20a341358005077e4aea030c237000a01840a38065017e138c06983eb04e2453466d86c705f2156c8b540d3800a08dc1c240bf800a051c11b87ee80cb21d4030c26b09c60184146852e80c301841ef8fb680c301841358791046e00140a381b104e2337c66e84910d8e4464232406189f201843c88877097621e2030c26b046e00140a38791054a018415d81ec80c31e4442283cd129e211a02ac0050fb1008e03b80db0a1d005e2048403096212ac0848016801f036c007400580aa001414f8065225e138c1c880231cda3bc41904055822200142228005053d003e40381c70f59001600d854d001e00144fd401388821212002c00f0b3200140098061001e006c04181c311bd004e0078599000a0fa402a8005001e006c4d38205055202fc0d4888922f2167c3158ed1112100160078e3d0576006c46f800f0b3238f415c801b01be001403285250026034c4bd8069071a261417d92790bb61c5a069c205051a09ac17b85bd137217ec2ce8477051a01a48bc81bd08d61382002c065001e38f415c82bb0a4a0a34009854d0036001454f890513264b6c069826b07220e3406282fb082a091a002c065001e166471e82b901060aec29280130a9a006c0738205076e01d403480dd13221dd41358005161e3b9458640dd840a13041c680dd1309039e0078e3d00360aec0328525002623bc46a838d11f20bec24483650c09037617d8cc4804749bc186401389c6004c59680750036153400784e300262cb406e85990ece0194533896713ee006c48382050f0e01a40028b0d08b63b8c8a68b0e800b10048a8917d00022cd459d8b39165e2cdc011836b06de09a400240dd8222004e03284e3029e003c2a689f707d201542cc400f801e15344fb80130b12004c2a6800f13ee032c438800d05024a0c46d40cb87d2003403640bf85260814184407781b6200a009c00f0a9a070c4b389f7001a0a0471e82bb0026020c16b8ea30cae396414c89a280270034140848708b9003e71e80bf001e070c3b380131195015602a80348027003c2a681c3017e2364166801b001e1d9c0e1828d017e13bc24390870cba16443d4801301ba210c172903f03fa003446883e500ee04b2009c2cd210e197c2b091a71161003e292801301960b34073800f0049039e90e80cb8026020c29280bf01962cb43d440cb8026020c3e840138196039c009895710c20df43e8401381ce121c292828d09de0b34843865b0cae197c2f185fb1cb2158419988570dba1b8413f800d08ce06b48fc895d05e6256411583e512b609b400940e78a9a1922065c525017e153459680ca81c70b4c42140cb8c921ea4462837d108502fe05f80cb01bf153425040d389ae13644c740bf819602fc2a689a08197081424384ef01be0b1c16980e301a600e426084d701ce032a071c0df0036038a073d0df0062215a069c0d30c7a037c16882d3058e06c4277854d0036038c34981c70106213c42b927d08763a740b4915481c70b4c1f48bcf001a00d403740d381be0b4c23b8205090e006c1f4859d0bf6127c21d84470072422c74e828d02b206f40718bcf01a6071a071c693038e020c034886281bf081484390410cbe00e42b08ea9211502fe16681a901be121c10290872082196c01c80bf2115037e2a687df0c9209e406ec3e901a7003401a40bf88ee0a341e940b78aa2006c2ac408990ea02243c883d110c50226243849b10e21354239851b0c9a19142fd8e3f23fa421c16382eb23c22f3c21d844110da213c08980e300cf219c1f0886480c301940784049856e0e9a014c4990052170a023c0550aed00360f2800d092e04440238055025e010c09d84070eda00542b2400d816e125c0258047001a04bc09e400d86ee0de404483c30092003403084cf08a6440c1d8400d80c212b42e3800c80c3082c2c1819b086a133c0ab4047816e0fec2008067008e03aa02ec5730e95011e06980b722160fec2008067027604e408880bf003e015402e854d09521c2c0fb804704e2) (q (ReplayFast.packedGroup 6 0x4404d82ed002e0c4434c80d3148a290c17880031491026e6de8db31b7e36946408b4f17960c8c04d40bf804a016408083c9014e02bc1c480ad155a07ac0768017017d03b600881d306b902fe40082ad017d009685683fd02a2438c07683ff02aa005c012415582624bea0a8d0ad07120ff41ff80ed155a1f4a0a6c0f7019103b60769100828b0d5c70d40f981f20cda012c699004901560938b9a800b001402a4143800a324a09fc005069902ce00280b2827b0014192413b800a0ea209cc005227d04de0028326825b001437e4121800a0e1a08ec0050b59045e002856c821b001447f4107800a4c0207fc005190903f600292e481f3001446040f7800a154a05bc005016d03ce00282c281e300144ea40ef800a29ca075c00510e503a600287ba81cf00143f140e3800a204206fc00513c1037600289fc81ab00144fc40d3800a291a05fc00514c902c600289b68153001441640a5800a0b0202fc71302f6204a029c00500be014a051c0050fb21f8c1e587d2810b00140c44019803202ec00f81e50ab63b1c04784050812407c981801b0a01011e00d9161008d019e3d5879080c30014162405d8e5a019a02dc00511ba016c3d483d11199016e467802d11a6016c006806d0f51016e00288dd008a237c4218f690cae15748cf8036808b01143d44051805a234c00d80c8808b0114002802d11a6006c46e8543055a0a140644045805a234c00d8022805b001446e802d00a213f43d483cf008a00dc3228651070215847c188db058e3f2c46284eb20e647ac7bf88ca808b00143d482ad11b900b600288dd008a00b402d4045800a01140c4405b800a237c022805b1196237401b86451c7e0e04139405b80b6237a022c8df008a016e1ed88ce808b011432b855d119a001446e8f4d11b50116002804511a2237c46e8eed11ae13fc83988cf118a1ea4159824b119901161cb80450f51014646d800511a2237446684c7119d011600288dd008a135446d404591be2344022800511ba0f3c1eb84f7119a11fc0718fa2808b001446e88d1119a04444678035098e236a01bcfc91f7e236a016c3cf0f51009e00284d503ae099c24c84730916080c05b8011043640340528e4322ba310c7ce8623055a00dc2fb841902b201443e840258ff2036c4064023810a00160028023005a009c16680250106070c00a84ed008a0f5c29b86570cba39642af8f7500b6239c47b83b507e90116012802d0106070c03a800500c201144d5805d11e101160168025010600540e1802700460b3427f89a9008a233a030c025005a020c0e18005004e008c16683db1d9a195c32e8e590abe3dd402dc061119900963e98023004e00b43ea876b09260a4439c80250f51011624689c0804f009c022876700b501163e88027808a265c02280270cba157c0028023132a01861e69240804f00b401192a5000a265c1ed93270a720b1c2094005800a01144cd8027005a00143ec80830386234a013c0050fb2008c166829d035226b48f389bc804700b400280230366009a022c1110059009e00289e30047009c3f28023000a4ad41bd4023808a4ad4016800509c638f405186311a2601840a98023101a14cc1ea8a9523d61f5a030c07713ed0116022805b8f7e008c3f0404580b600148479029005a02c427581c3250e02fc025822f23d61f5c188806105be04dc0224061a50e04bc87e81f7008b0b542e64027805a020c022806100b602a401340bf800a423c0169287017e035416f827d03ed02fe1f88d8107da360a058c0050a8e253405840a9800a14ea02dc02d09d6001402d902a804f018401685cf00c200b400280270152151c058c4b1204e0fda054c02d00c200148479029010613ac71e8635071a04cc12c85ed0601009e013802c80c300b404181c301520d840168083000a4ad471e807500c218c400a815309fa01744d940a9805a020c0028e93256a38f403a837b002a0cac318853d09fa095465e900f044616ba02ec005079a01a45bb8b19205214ec8108b6d07de2dca022c045005a020c0e188df13fe26e44e489d7076a0f541f94045805a020c025822f03861d9c83788df1372269c4e489f5090602c4773402d815200140a38045005a33e400c84e31c7a47ac7b7402d815202fc0028147005a0f741ef805d101e2a148388a4506f62b0c1e68d1080bb00b405f83df07ba02a402e8023097a2612054c0bf00ba00b405483d907ba25f40118a70815300140a38e3d008a33e414280d31edd017602e84eb005a00140a380a901ba464c00280a900ba051c15f84eb06f638f415e8631201e32f40858e930546088c29e85ae81bb13ac002822d237e052c8f5821b011e3ab41bd8b9501aa31e2054c76700ba0b940028147008a00147fb4061883602a4473836711d501760168e930a8e001415f8147008a38f40e18f6f0ece01d467c806107ba0802016c0dd00ba037c14f8005028e01141bd802d0b910376002814701ba0174434885912ce037c42e84bd10b6000c2db40dfa56a017206ec02310e1017671e800510d201743c880dd079a218a06ec005028e01141428cf6816311a42ea405d90ea00140a38869008a21941ed82e519f1011671e84e3058e001406e82b9028e0afc13885270162151c0228631092212a43208bfc808b0b1c06e8527057202c42a3828709a2001413882bf028e) (ReplayFast.packedGroup 6 0x2ce4e88649094203540348041006a26cc26189c2814f03544e1891f014e26ca058c1470acd02be26a8870803f0a3481280bb003e0d6c97481d30552016a056d2e903a502ae6fb8bf1024a32b204ecf8f013a065c1389123009643da054c3e506b1027604e800d239502768e583ff07fa04247e890a7015239e406c809d008102a655d84b2814701a4074405d814603ac02e847f10c5017602e801b10e9017603484d50a3a191471f886524ee125c02e40a390ca003443180eb014621c2053c47f00d2285495940a389aa028c3c883d10d36191471f9277002e156c1bb8bef06220512051c875009a028603480c8813f006c061406b80d6004c94c406b825a006c0354099811203aa04ac09519f9021e00980588103020c020407f80c2032203dc1471a4501a61b882a7055a1efc034828d022600ec00f40698556016a033c01320e5018e29880f70ec5012623984710151010607387d10fc2010427782cd052a13543ea84931eb211fc3e9404180821f6402887e500923b5481387d70f221f541f18f67062e3b4c3ee405180361f92024c7e10f7a1f4414a87d5060a1f4a020c04100a21f82020c03f00d21f7c024820f07d206c43e8829500f61e440a3806709d6010415780c900222ccc09b8b1f0ab625cc04c80e100c501ee01f80690fbe0a2c024406980d201be24c80b70ae901a623987d1052a01a416682f106960f2c4da406981b6201a020c049008214f43e882df0f220054033c7bf065e09da028c3e9007e1f4414a814d01ee01bc05287e505e21f7c0288f5f00ce1ef4051818280cf02840438b3280a303dc17182e5014e02840ac8167014610ec78d809e80931f443de87e10faa1f4c14a884b1e9901067c180bf0fad00fe024802300361f6401f804080931f443f287a904a21f5201fc0f307d202cc1f482c701e61f4414a80490f7a01443f0803f03fe0a5c3df4049808203cc3e882950fb20b7c3c8814719da0f743ea40419f061f643eb80bf01cd00fe3de82c90f4a039c02887e1090207fc86184d503ce08940b94037809a030c00b83fd0ab62e62014c0131f5100160148543005a001443380eb005a02d443440298a8600b4434800510ce0f544324027803600a2009c041006e009c01f837900e60b7416d801b0026101c27e8efd058e019c1208105050a0024736404189fa009c00d80370026101c00182dd0c9100fe013801b0812004e01b82dd05b6009c00d801309f613f42678fc7008243dc8a38f8f007e0a143628049096202b418a91010d3202ac12f844e809300dc14284fb004e006c02082dd21ee451c01f8f8f09fa3f1c009808d2216030418a810f065e02aa01fc3fd007e12c2020c03705b60a1416e8027003603248b08011081e03e415682d4806f009c016c01b0a85009e27e802703d2009c091802d002600dc091814709f613f40208c6307c626f2020c3b3073a0e7c6848fcf008100de27e8eac805b009c27d89db082200b401389df002613b406f89bd09aa0f8c18586d1091e01ec4d6847f006e067448c835f0bc2177c2fc86d30a1a234c040844c806f004c26782db238e0664146864d218500b601384fd03d1009e0888013004e00b401b80eb016202d201bc12307b23d02016c049005a004c27e83b50fc2037415a83cf006e193c2af811109ea0f641a78ec48093009c00984fd0222051c0248069076a13d406e83d9055a02bc138837f19be14f405b8bfd19f2083c167861880d3044401381471a3a004c0138111028e14f48b2827100d2147c66d406987b2346a024c1470f2201fc3f04027822201a427e8cbd180a009c08583b3002613b477e80490a7a459405c88710f22215c10e828281730f6405c83cf1a3d02e61978cde8093150c16382db0f56019c024851f0171009e27e8069021632f400980e7180a009c07583d919be052c09c4069816213f408880691efa349a05fc7e10faa131c3e940698a7a13f465e80130216301403880690162044477e80b508fa318c67c81251d8e2e9205ac791016a21c2058c01307b20f54088886480d313f465e8c05005a004c03483d9022203aa034c0e7163601a40584045a1022a8c1c8402785ba45940414013808a004c27e89ca8027006c76c84fd122e13f400d80bf05ba13ec009808f062e009c07880ef01a503c65d88d4b1a9e0d5c4dd40ef93761a6411089cf10ce01f45f2842917e5034e00d84fb09fa13b400884ad135610ec06981df03ba07645588aaf01e211fc23786090bf219344e984d51c920bbc28540d395822ec46a58d4f157e076c0f1835701de29b423f8616804f480473584ac802713f427d80bf058e034c4e9827901e2273c4e884d508e644241018013004e2572069c4fd122d02fe00d80bf09fa03b4069808f028222e44248f5b11e1050600d84fd22ca09c429a8da081db006c38c40d390ce0b3c48b40bf808a13f405f89cb00361c6443389d301e2245c26a81ae817f011427e8ed90036272a022c4fd008a03c205ccce30a7a3352022c4fd008a14d413883e90fae0f3c041814719b9011627e89d301e21f5c26a83cf055a4774327858f015e01140a489aa815f459415b853d0191029e599910b1e3d0286848802281370f6c21f4059803614fa012c02500b20ffc65e4059804a016408083c902820e2405080ad014e02bc02b80bf155a3f6414680b90712))) (q (q (ReplayFast.packedGroup 6 0x1545cc802f22d201dc06d87ad055603e2036c0550002016e091805b0081017601780b7080d016e03b92a122d100be02a8051000a00ac0098055024600bc885805b080e03045ca8f6f22ce2e6451581b900820004051405b80aa016c017c05502461014871805d173201b4515802f00f101b600982e500d3000403a405d8246004c7b7405b87f6159a02cc0a91355015675680518196012e0888040808b03bc00082e4808712544d6403381ee02dc009402f8c021992009c05109fa00cc29e802f00260cd40218cbd2056497480a40438066014429e801309fa00bc19a81330465004e02880130996053c002802f00a200cc29e84fb09fa133c2658f7d1dfa32f40858043020a0e5492e808b01c243a48b582610135010e62592f101c100be02880330a7a004c00b80b900860f1c022802f05c1011602884fd002603640204043880e04cc04f402b805641da019c055005a014427d84fd0026133c26580450086012c0b1842302ae00cc061817f022603ca021c041000a045405d83910c6a32f40398042808b015402884cb008a0e44066838d005a13f40098301213640a431883350229011602884cb09fa0114009804100aa00b48158cbd00e6497430a9313019a04540d991d9022603c404280bd179a33b202ac05100260132028c01500b2151402681110002051c07e809b014e07b2018c44b0d323064008402b80ba015462c4029981e34d41a38c0a80030444015814b04e200c4000800500d200a487e805a805300040a5803104e200ac03481351d5a17a4014800d00a101a60028069063e33540958b9680d306fc09581291719016e3af8cd4805701b40888005029600ac8418271006249bc8b5405181ee338a015c06d00a204440a580fd00b6021c173802b016e03d401e405b800a052c07e827100621f640a3916b2026075488581d3020e338a015c005029609c4018800100da00ac5e58127190101460a58083000a0b1c1388031000201b4034812700a2016c0814069978a2e0408d80fd1779014663e8bf7023603f46394001829601440418005006209c403d8001020203ec6158c7f00fa2f1c0348d99023636e203ed025084101a609280fd1b3d0146088814b000a01f403f80510fc200c407380691f6d01f6088807c80ff052c13880311b7d01f60a3807b829609c40188cde80f301a40714077881645b2036c285204a02b2024c0db009201dc3ff8213100d01ae4c680408007011c00184fd00cf0054026c06721fa0104026926f0102029408b9147000203ec2e08439000a3fd4035806d024e2fe408c8afc80db2e0c08c8ad480d737645aa8dcb18662f4455c8c8880cf02940408041000a045c0338f37204a2e62033c2710082029403380310969019e04092a080872c4c92f80670252010c32a8c6080cf0ba4589405d80aa04ac5c5405b81f60002026c109000100fe053807e8073001401c803f02220b8a01fc00505b200e4026800505b200fc1f4800d00da1f42026c44b004500fe01c800504f2008c02080cb089500e602380a0806f0c0c95c8ca50be100160028857007200dc009887101d61e442a282c7007e21a414186031f9500de438800504e22a7401b805d01ee051c671403f80d600de01b8047013100de05b80eb006e00160028861007e021c438809900b900fe0338791024203dc03d403990c2001601c807904f203ac0348857044e001403288750972126c26440058072215c0758069000a0b1c14d85b900620bca01cc0eb007e016c01c886308fe3e7403c8279009a019443a80b510da0224069404d807e016c3c880eb10c6025c327858f0abe19342ec847f009900e601c807d01d601a4794864f0b1e157c32685d908f200fc02d8791009b02bc04f80270166006c02683c701b902be27580eb00d221a41e7811f018a218c432925906c60bec96f83f880fb03ac383887480f302bc075403f80f221a40d8827901d600fc07981470c4901e603e801b00f1028605b802280fb03ac432825110e901e60d88279004500de05280a0806301f404d801b001a00c404380790a3e027c09d8045000600da04dc0b1065e048c2268139079e051c22783dd1a3d01f68a680310a3e01f422680f70b0101f609c914d065e01f4006844f0a6a3a0c32b855d0d3617f44ac40478932011a035c06b0135017602e809a806f00dc04d41138516026a00bc01701350026004809a821f126409f402f805e026a026c04d013503e624c813c81eb063c04d40f1826e026a077c823013503b6258809a81d3126424e40e18956026a06ed21901350356780809a81a7114404d40c388ae026a05bc499016d0306254809a81730ddc04d40b3805a021c170407d89aa01f2058c0310a3d01f626e8966808f004c02c807d05b6011c04d878506f60b740a380b71a2d01f60098544808f02dc088807d008e3b540eb80b900261504756831b016101f603380471daa02cc138844d00fa338a023c09b03ae08d404d8719008d01f643481d71f8a3bec5e5801100fa070205cc09b091603ac438886509aa0d9c10180b8817f03d488640b980d20c7205ac0691d7901560948054816703b419a402182460082053c11d028501e600d8078813702cc324800d01aa01a405389fb13ba1f7c4fb809b1385029e06a8513238a044448f89a1138606ac3ef80a7136612dc23f91f1012d) (ReplayFast.packedGroup 5 0xc18f800104fa051c011813301aa031c6fb8c411be2004464840038006003407b80531a450016002800d0012019407b8cfc80130b94002c005000f003407b4005800200140038001000a0a140044005800a1a7c04a902508c1001e02282e68007004c000c00d0002011c037801a8003000c0748017010613ac0018131000e0004116800f205641d41d2800b22b200c2007c00f0005001e0018007001f40a40074007802e000c0988133025e020c091844b2056027483a800b0046423c60281f7007602440638179000d003e00b8003026204bc225801d0d320eb400789ba803b005c001812f1fe9005e0a3800280230e740104003803e0044001801b012606cc000800b021a043a001c003003a005a001c0030895007688590148023009400b801f010613ac091801b036600041c8844b00e2444c01c80cf00ae004413a804e802f007c00b81110035005e0128017003e002c00e83350ae24bcc80a4025816e08ca00fc01f004a19841e080bb0896011c08a4025803e001405b84610ae2025405d8e72803f0014812801f016e1a7c1588566803f0094034801e804b4094002844b008e4a8479b807722d100760a9844a8037014c00d80df13c6277c4cd82a11f7e191471f89df09de0b3475084931379006e02684eb003a06cc068801300363ab4877802521fa04548028d171a2614f439a8cf2804b06cc0a381b3003a3ab40198566803f4a84104401b8026006c12d801280370db40214019801a012c0a387d9000a018c10f80130fc9005e05b83c0802b00340a3400f806e17c464c839d1c2d00260648009014d0036007801900a2006c00b84cd24de003400a800f0032004c028801b002e13348a384eb07fe0e3418080bf01a6140200dc3fd011a29ea007c01f010e000400d80cb001d006e0068019000a3f1c87e801b016e009a00dc0b7003e0a24142800d0032006c12f802501ad009e05587a7004e2f6a00fc01907d20034020803521fa3f1c00280b7003e00b403281f0804f049c648401f87d200340208035004e0b9200cc00d0031006e0268001016e00fa00cc0190036004a00cc051005e00ac7f58ec7011e00640358067009a03c407984cb09be48ea00cc02b1d8e156c045840500ae3fac047800500aa00f4000901900320124330801f00520164676404980aa00ac763808f0116015c2ad8405007a000480c8019000a017c024401981fe01840f98019203e0392024d01909b500be01580510ab602dc204402b805e006c028802b0009006e00d85768057015401581231ede017402a802b058e00bc02d8289007a01b4039907907120e2c03a8a2b0092058c213407380da)) (q (ReplayFast.packedGroup 1 0x40098004800f000c08880148007000400980030002001c08490d3001a03dc0044007800e00340018101000203dc97680099d1e03b2003c007001a) (ReplayFast.packedGroup 0 0x640018111000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24841 : (runProg 6 (evenMask 217) (s24841,get4 s24841 0) p24841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h32 h64 h78 h91 h96 h106 h109 h110 h111 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u101 := (R (R (R (R u109 (R Z2342 u105 105) 109) u110 110) u111 111) u125 125)
  have u77 := (R (R (R (R u109 (R Z2344 u105 105) 109) u110 110) u111 111) u125 125)
  have u118 := (R u117 (R u101 Z2740 101) 117)
  have u119 := (R u117 (R u101 Z2744 101) 117)
  have u113 := (R u117 (R u101 Z2747 101) 117)
  have u85 := (R u117 (R u101 Z2751 101) 117)
  have u69 := (R u101 (R u77 (R u65 Z219 65) 77) 101)
  have u13 := (R u77 Z599 77)
  have u37 := (R u101 Z1871 101)
  have u102 := (R u117 (R u109 (R u101 Z1905 101) 109) 117)
  have u103 := (R u117 (R u109 (R u101 Z1911 101) 109) 117)
  have u97 := (R u117 (R u109 (R u101 Z1914 101) 109) 117)
  have good : Claims4 f s24841 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4845 u78 78) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1186,(R (R Z5508 u27 27) u91 91),Z1186,Z1186⟩,⟨Z2500,(R Z7071 u16 16),Z2500,Z2500⟩,⟨Z3760,Z7806,Z3760,Z3760⟩⟩,⟨⟨Z303,(R Z4993 u102 102),Z303,Z303⟩,⟨(R Z1472 u13 13),(R Z5749 u103 103),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u53 Z2762 53),(R Z7247 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4080 u103 103)⟩,⟨⟨(R u68 Z583 68),(R Z5184 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1761 u97 97) u102 102),Z6757,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7462 u16 16),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩,(R (R Z4336 u27 27) u91 91)⟩,⟨⟨(R Z969 u91 91),(R Z5369 u103 103),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z2080 u102 102) u103 103),Z6890,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z3415,(R Z7678 u110 110),Z3415,Z3415⟩,Z4718⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4885 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1233 u96 96),Z5553,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2607 u113 113) u118 118),Z7118,(R (R Z2607 u113 113) u118 118),(R (R Z2607 u113 113) u118 118)⟩,⟨Z3827,(R Z7834 u111 111),Z3827,Z3827⟩⟩,⟨⟨(R u68 Z365 68),Z5040,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1510,(R Z5860 u124 124),Z1510,Z1510⟩,⟨(R Z2883 u64 64),(R Z7283 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4132 u27 27) u91 91)⟩,⟨⟨(R (R Z676 u13 13) u16 16),(R (R (R Z5219 u27 27) u91 91) u124 124),(R (R Z676 u13 13) u16 16),(R (R Z676 u13 13) u16 16)⟩,⟨(R u4 Z1828 4),Z6794,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z3182 u64 64),(R (R Z7484 u16 16) u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩,Z4420⟩,⟨⟨(R u68 Z1013 68),(R (R Z5427 u27 27) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2207,(R Z6941 u16 16),Z2207,Z2207⟩,⟨Z3536,(R Z7704 u64 64),Z3536,Z3536⟩,(R Z4749 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4904,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1308,(R (R Z5657 u102 102) u103 103),Z1308,Z1308⟩,⟨Z2671,(R Z7144 u64 64),Z2671,Z2671⟩,Z3866⟩,⟨⟨(R u65 Z427 65),Z5071,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6447 u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 Z2922 57),(R Z7424 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4194 u27 27) u91 91)⟩,⟨⟨Z793,(R Z5264 u103 103),Z793,Z793⟩,⟨(R u68 Z1864 68),Z6829,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7577 u64 64),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩,(R Z4536 u103 103)⟩,⟨⟨Z1100,(R (R (R Z5459 u27 27) u91 91) u103 103),Z1100,Z1100⟩,⟨Z2273,Z6985,Z2273,Z2273⟩,⟨Z3620,(R Z7732 u64 64),Z3620,Z3620⟩,(R Z4785 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4952 u27 27) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1338,(R (R Z5699 u102 102) u124 124),Z1338,Z1338⟩,⟨(R Z2718 u124 124),(R (R Z7198 u16 16) u110 110),(R Z2718 u124 124),(R Z2718 u124 124)⟩,(R Z3974 u78 78)⟩,⟨⟨(R Z540 u91 91),(R Z5104 u103 103),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6733 u16 16),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 Z2977 121),(R Z7442 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4255 u27 27) u91 91)⟩,⟨⟨Z897,(R (R Z5321 u27 27) u91 91),Z897,Z897⟩,⟨Z2030,(R Z6855 u64 64),Z2030,Z2030⟩,⟨Z3339,(R Z7649 u111 111),Z3339,Z3339⟩,Z4608⟩,⟨⟨Z1137,(R (R Z5492 u27 27) u91 91),Z1137,Z1137⟩,⟨Z2418,(R Z7013 u111 111),Z2418,Z2418⟩,⟨Z3683,(R (R Z7765 u64 64) u110 110),Z3683,Z3683⟩,(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4850 u78 78) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z1202 32),(R Z5528 u102 102),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z7076 u16 16),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3778,(R Z7817 u64 64),Z3778,Z3778⟩⟩,⟨⟨(R Z328 u69 69),(R Z5001 u102 102),(R Z328 u69 69),(R Z328 u69 69)⟩,⟨(R u77 Z1485 77),Z5798,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u53 Z2809 53),(R Z7253 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4104⟩,⟨⟨(R u68 Z590 68),(R (R Z5193 u27 27) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1776,(R Z6761 u111 111),Z1776,Z1776⟩,⟨(R Z3073 u64 64),(R (R Z7471 u16 16) u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R (R Z4356 u27 27) u91 91)⟩,⟨⟨(R u4 Z980 4),Z5397,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2177 106),(R Z6898 u111 111),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3425,(R Z7683 u110 110),Z3425,Z3425⟩,(R Z4726 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4890 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1253 57),Z5558,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2623,(R Z7124 u110 110),Z2623,Z2623⟩,⟨Z3831,(R (R Z7841 u64 64) u111 111),Z3831,Z3831⟩⟩,⟨⟨(R u68 Z372 68),(R Z5048 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1514 32),(R Z5872 u124 124),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2905,(R (R Z7289 u64 64) u110 110),Z2905,Z2905⟩,(R Z4148 u103 103)⟩,⟨⟨Z724,Z5226,Z724,Z724⟩,⟨(R u4 Z1836 4),(R Z6805 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z3206 u118 118) u125 125),(R (R Z7488 u16 16) u64 64),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩,(R Z4490 u102 102)⟩,⟨⟨(R u53 Z1032 53),(R (R (R (R Z5443 u27 27) u91 91) u102 102) u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2225,(R (R Z6945 u16 16) u64 64),Z2225,Z2225⟩,⟨Z3568,Z7713,Z3568,Z3568⟩,(R (R (R Z4753 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4912,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1315,(R (R Z5662 u102 102) u103 103),Z1315,Z1315⟩,⟨Z2678,(R Z7163 u110 110),Z2678,Z2678⟩,Z3875⟩,⟨⟨(R Z462 u42 42),Z5086,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u32 Z1555 32),(R Z6661 u111 111),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 Z2929 57),(R Z7429 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4206 u102 102)⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5282 u124 124),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1942,(R Z6835 u110 110),Z1942,Z1942⟩,⟨Z3293,(R Z7615 u111 111),Z3293,Z3293⟩,(R (R Z4544 u103 103) u124 124)⟩,⟨⟨Z1116,(R (R (R Z5463 u27 27) u91 91) u103 103),Z1116,Z1116⟩,⟨(R Z2293 u124 124),Z6990,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3641,Z7749,Z3641,Z3641⟩,(R Z4792 u78 78)⟩⟩,⟨⟨⟨Z248,(R (R Z4959 u27 27) u91 91),Z248,Z248⟩,⟨(R u32 Z1405 32),(R Z5707 u102 102),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u53 Z2726 53),Z7220,(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R (R (R Z3989 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z545 u91 91),(R Z5131 u102 102),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1607 32),Z6739,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u121 Z2981 121),(R Z7448 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4278⟩,⟨⟨Z911,(R (R Z5325 u27 27) u91 91),Z911,Z911⟩,⟨Z2040,(R Z6862 u64 64),Z2040,Z2040⟩,⟨Z3353,Z7658,Z3353,Z3353⟩,Z4620⟩,⟨⟨Z1150,(R (R (R Z5496 u27 27) u91 91) u124 124),Z1150,Z1150⟩,⟨Z2454,(R Z7026 u64 64),Z2454,Z2454⟩,⟨Z3691,(R Z7779 u111 111),Z3691,Z3691⟩,(R (R Z4815 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4857 u78 78) u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1215,(R Z5533 u103 103),Z1215,Z1215⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7081 u16 16) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3787,(R Z7822 u64 64),Z3787,Z3787⟩⟩,⟨⟨Z334,(R Z5011 u103 103),Z334,Z334⟩,⟨(R u32 Z1502 32),Z5812,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u53 Z2819 53),(R Z7264 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4112 u124 124)⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R (R Z5208 u27 27) u91 91),(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6783 u16 16),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z3078 u64 64),(R (R Z7475 u16 16) u110 110),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R (R Z4366 u27 27) u91 91)⟩,⟨⟨(R u4 Z990 4),Z5407,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),(R Z6914 u111 111),(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,⟨Z3465,Z7688,Z3465,Z3465⟩,(R (R (R Z4736 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4895 u78 78) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1271 121),(R Z5574 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2648,Z7132,Z2648,Z2648⟩,⟨Z3841,(R (R Z7847 u64 64) u111 111),Z3841,Z3841⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z5058 u27 27) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1518,(R Z6099 u64 64),Z1518,Z1518⟩,⟨(R (R Z2909 u118 118) u119 119),(R Z7400 u16 16),(R (R Z2909 u118 118) u119 119),(R (R Z2909 u118 118) u119 119)⟩,Z4170⟩,⟨⟨(R u77 Z733 77),Z5234,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u68 Z1851 68),Z6819,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z3211,(R Z7511 u64 64),Z3211,Z3211⟩,(R (R Z4502 u102 102) u124 124)⟩,⟨⟨Z1076,(R (R (R Z5449 u27 27) u91 91) u102 102),Z1076,Z1076⟩,⟨(R (R Z2241 u105 105) u111 111),(R Z6970 u64 64),(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨Z3594,(R Z7720 u111 111),Z3594,Z3594⟩,(R Z4759 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4925 u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1322,(R Z5679 u102 102),Z1322,Z1322⟩,⟨Z2693,(R Z7172 u64 64),Z2693,Z2693⟩,Z3879⟩,⟨⟨(R Z487 u78 78),(R (R Z5093 u27 27) u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1562 32),Z6719,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u125 125),(R (R Z7433 u16 16) u64 64),(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u125 125),(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u125 125)⟩,Z4234⟩,⟨⟨(R u65 Z840 65),Z5308,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1982,Z6842,Z1982,Z1982⟩,⟨(R (R Z3312 u96 96) u124 124),Z7633,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩,(R Z4550 u103 103)⟩,⟨⟨(R (R Z1125 u85 85) u118 118),(R (R Z5477 u27 27) u91 91),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨Z2368,(R Z6997 u110 110),Z2368,Z2368⟩,⟨Z3647,(R Z7755 u110 110),Z3647,Z3647⟩,(R (R (R Z4799 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R (R Z275 u69 69) u78 78),(R (R (R Z4963 u27 27) u91 91) u124 124),(R (R Z275 u69 69) u78 78),(R (R Z275 u69 69) u78 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5722 u103 103) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u53 Z2754 53),(R Z7237 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4026 u78 78)⟩,⟨⟨(R u4 Z555 4),(R Z5139 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6745 u111 111),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u57 Z3001 57),(R (R Z7452 u16 16) u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4314 u27 27) u91 91)⟩,⟨⟨Z917,Z5339,Z917,Z917⟩,⟨Z2050,(R Z6873 u64 64),Z2050,Z2050⟩,⟨Z3375,(R Z7666 u64 64),Z3375,Z3375⟩,(R Z4682 u124 124)⟩,⟨⟨Z1163,(R (R (R Z5500 u27 27) u91 91) u124 124),Z1163,Z1163⟩,⟨Z2465,(R (R Z7035 u64 64) u111 111),Z2465,Z2465⟩,⟨Z3726,(R Z7790 u64 64),Z3726,Z3726⟩,(R Z4822 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4874 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1229 u96 96),(R (R Z5539 u103 103) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2582,Z7112,Z2582,Z2582⟩,⟨Z3805,(R (R Z7827 u110 110) u111 111),Z3805,Z3805⟩⟩,⟨⟨(R u4 Z346 4),(R Z5026 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1506,Z5852,Z1506,Z1506⟩,⟨Z2859,(R Z7277 u64 64),Z2859,Z2859⟩,Z4120⟩,⟨⟨Z670,(R (R Z5215 u27 27) u91 91),Z670,Z670⟩,⟨Z1818,(R (R Z6789 u16 16) u110 110),Z1818,Z1818⟩,⟨Z3158,(R (R Z7479 u16 16) u110 110),Z3158,Z3158⟩,Z4406⟩,⟨⟨(R u68 Z1006 68),(R (R Z5422 u27 27) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2191,(R Z6936 u16 16),Z2191,Z2191⟩,⟨Z3525,(R Z7694 u111 111),Z3525,Z3525⟩,(R Z4744 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4900 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1299,(R Z5585 u124 124),Z1299,Z1299⟩,⟨(R (R Z2665 u113 113) u119 119),Z7139,(R (R Z2665 u113 113) u119 119),(R (R Z2665 u113 113) u119 119)⟩,⟨Z3860,(R (R Z7852 u64 64) u111 111),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z415 65),Z5064,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1533,Z6377,Z1533,Z1533⟩,⟨(R u57 Z2917 57),(R Z7417 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4180 u124 124)⟩,⟨⟨(R u77 Z742 77),(R Z5254 u102 102),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u68 Z1859 68),(R Z6825 u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z3235 u64 64),Z7540,(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4518 u103 103)⟩,⟨⟨Z1090,(R (R (R Z5453 u27 27) u91 91) u102 102),Z1090,Z1090⟩,⟨(R Z2264 u42 42),Z6980,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3615,(R (R Z7727 u110 110) u111 111),Z3615,Z3615⟩,(R (R Z4765 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4941 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1331,(R Z5692 u102 102),Z1331,Z1331⟩,⟨(R Z2713 u124 124),(R Z7193 u16 16),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3883⟩,⟨⟨(R Z517 u27 27),(R (R Z5098 u27 27) u91 91),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1593,Z6724,Z1593,Z1593⟩,⟨(R u57 Z2950 57),(R Z7438 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4250⟩,⟨⟨Z864,(R (R (R Z5315 u27 27) u91 91) u102 102),Z864,Z864⟩,⟨(R Z1998 u37 37),(R Z6847 u64 64),(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7642 u64 64),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩,Z4598⟩,⟨⟨Z1130,(R (R Z5488 u27 27) u91 91),Z1130,Z1130⟩,⟨Z2408,(R Z7006 u111 111),Z2408,Z2408⟩,⟨Z3675,(R Z7759 u110 110),Z3675,Z3675⟩,(R (R (R Z4806 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z290,(R Z4968 u103 103),Z290,Z290⟩,⟨Z1447,(R Z5736 u103 103),Z1447,Z1447⟩,⟨(R u53 Z2758 53),Z7242,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z4057⟩,⟨⟨(R u68 Z574 68),(R Z5147 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1663 1),Z6752,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3013 57),(R (R Z7458 u16 16) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R (R (R Z4326 u27 27) u91 91) u103 103)⟩,⟨⟨(R Z964 u91 91),(R (R Z5360 u102 102) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2076,(R (R Z6880 u64 64) u110 110),Z2076,Z2076⟩,⟨Z3385,Z7673,Z3385,Z3385⟩,Z4692⟩,⟨⟨(R Z1180 u119 119),(R (R Z5504 u27 27) u91 91),(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R (R Z2480 u16 16) u64 64),Z7043,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3743,Z7797,Z3743,Z3743⟩,(R (R (R Z4838 u78 78) u102 102) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4846 u78 78) u102 102) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u32 Z1191 32),(R (R Z5521 u102 102) u103 103),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z7072 u16 16),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3762,(R Z7807 u64 64),Z3762,Z3762⟩⟩,⟨⟨Z304,(R Z4995 u102 102),Z304,Z304⟩,⟨Z1474,(R (R Z5750 u103 103) u124 124),Z1474,Z1474⟩,⟨(R u53 Z2763 53),Z7250,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4085⟩,⟨⟨(R u68 Z586 68),Z5188,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1765,Z6758,Z1765,Z1765⟩,⟨Z3060,(R Z7466 u16 16),Z3060,Z3060⟩,(R (R Z4342 u27 27) u91 91)⟩,⟨⟨Z970,(R (R Z5370 u103 103) u124 124),Z970,Z970⟩,⟨(R Z2081 u103 103),Z6891,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z3417,(R Z7679 u111 111),Z3417,Z3417⟩,Z4720⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4887 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1234 u96 96),Z5555,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2608 u113 113) u118 118),Z7119,(R (R Z2608 u113 113) u118 118),(R (R Z2608 u113 113) u118 118)⟩,⟨Z3828,(R Z7836 u64 64),Z3828,Z3828⟩⟩,⟨⟨(R u68 Z366 68),Z5041,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1511 32),(R Z5866 u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2902,Z7285,Z2902,Z2902⟩,Z4134⟩,⟨⟨Z705,(R (R Z5220 u27 27) u91 91),Z705,Z705⟩,⟨(R u4 Z1831 4),Z6796,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z3183,(R (R (R Z7485 u16 16) u64 64) u110 110),Z3183,Z3183⟩,(R (R Z4470 u102 102) u103 103)⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5428 u27 27) u91 91) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2212,(R (R Z6942 u16 16) u110 110),Z2212,Z2212⟩,⟨Z3540,Z7706,Z3540,Z3540⟩,(R Z4750 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4906 u27 27) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1310,(R (R Z5659 u102 102) u103 103),Z1310,Z1310⟩,⟨Z2672,Z7146,Z2672,Z2672⟩,Z3868⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z5072,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6469,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 Z2926 57),(R Z7425 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4196 u27 27) u91 91)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5266 u103 103),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1935,Z6830,Z1935,Z1935⟩,⟨(R (R (R Z3261 u111 111) u119 119) u125 125),Z7586,(R (R (R Z3261 u111 111) u119 119) u125 125),(R (R (R Z3261 u111 111) u119 119) u125 125)⟩,(R Z4538 u103 103)⟩,⟨⟨Z1102,(R (R (R Z5460 u27 27) u91 91) u103 103),Z1102,Z1102⟩,⟨Z2275,Z6986,Z2275,Z2275⟩,⟨Z3633,(R Z7740 u64 64),Z3633,Z3633⟩,(R (R Z4787 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4954 u27 27) u91 91) u102 102),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1339,(R Z5701 u102 102),Z1339,Z1339⟩,⟨(R u53 Z2721 53),(R (R Z7199 u16 16) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R Z3982 u78 78)⟩,⟨⟨Z541,Z5113,Z541,Z541⟩,⟨(R (R Z1601 u91 91) u96 96),Z6736,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7443 u16 16) u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R (R Z4256 u27 27) u91 91)⟩,⟨⟨Z899,(R (R Z5322 u27 27) u91 91),Z899,Z899⟩,⟨Z2032,Z6857,Z2032,Z2032⟩,⟨Z3341,(R Z7651 u64 64),Z3341,Z3341⟩,(R Z4610 u124 124)⟩,⟨⟨Z1139,(R (R Z5493 u27 27) u91 91),Z1139,Z1139⟩,⟨Z2419,(R Z7018 u110 110),Z2419,Z2419⟩,⟨Z3684,(R (R Z7767 u64 64) u111 111),Z3684,Z3684⟩,(R (R (R Z4811 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4852 u78 78) u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1209,(R (R Z5529 u102 102) u124 124),Z1209,Z1209⟩,⟨(R Z2505 u111 111),(R (R Z7078 u16 16) u110 110),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3780,(R Z7819 u110 110),Z3780,Z3780⟩⟩,⟨⟨(R (R Z329 u69 69) u103 103),(R Z5003 u103 103),(R (R Z329 u69 69) u103 103),(R (R Z329 u69 69) u103 103)⟩,⟨(R (R Z1495 u85 85) u125 125),Z5800,(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨(R u53 Z2810 53),(R Z7254 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4106⟩,⟨⟨(R u68 Z592 68),Z5194,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1782,(R Z6763 u64 64),Z1782,Z1782⟩,⟨(R Z3074 u64 64),(R Z7472 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R (R (R Z4358 u27 27) u91 91) u124 124)⟩,⟨⟨(R u4 Z984 4),Z5399,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2178 106),(R Z6902 u16 16),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3427,(R (R Z7684 u64 64) u110 110),Z3427,Z3427⟩,(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4891 u78 78) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1254 57),Z5568,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2634,(R Z7125 u111 111),Z2634,Z2634⟩,⟨Z3832,(R Z7842 u64 64),Z3832,Z3832⟩⟩,⟨⟨(R u68 Z373 68),Z5052,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1515 32),(R Z6017 u111 111),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2906 u118 118) u119 119),(R Z7290 u111 111),(R (R Z2906 u118 118) u119 119),(R (R Z2906 u118 118) u119 119)⟩,Z4154⟩,⟨⟨Z725,Z5228,Z725,Z725⟩,⟨(R u4 Z1837 4),Z6806,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z3207 u110 110) u125 125),Z7495,(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩,(R Z4496 u102 102)⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z5445 u27 27) u91 91) u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2236 u105 105) u111 111),Z6953,(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨Z3589,(R Z7715 u111 111),Z3589,Z3589⟩,(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4917,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1317,(R Z5676 u102 102),Z1317,Z1317⟩,⟨Z2679,(R Z7164 u111 111),Z2679,Z2679⟩,Z3876⟩,⟨⟨(R Z464 u42 42),(R (R Z5088 u27 27) u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u32 Z1556 32),Z6713,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u121 Z2930 121),(R (R Z7430 u16 16) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4210 u103 103)⟩,⟨⟨(R Z809 u96 96),Z5283,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1945 u37 37),(R Z6836 u111 111),(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z3298,(R Z7617 u64 64),Z3298,Z3298⟩,(R Z4546 u103 103)⟩,⟨⟨Z1119,(R (R Z5474 u27 27) u91 91),Z1119,Z1119⟩,⟨Z2362,(R Z6991 u64 64),Z2362,Z2362⟩,⟨Z3642,(R Z7750 u110 110),Z3642,Z3642⟩,(R Z4795 u78 78)⟩⟩,⟨⟨⟨Z249,(R (R Z4960 u27 27) u91 91),Z249,Z249⟩,⟨(R u32 Z1407 32),(R Z5718 u103 103),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u53 Z2729 53),(R Z7224 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R (R (R Z3991 u27 27) u78 78) u91 91)⟩,⟨⟨Z546,(R Z5134 u102 102),Z546,Z546⟩,⟨(R u32 Z1608 32),Z6740,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7449 u16 16) u110 110),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,Z4290⟩,⟨⟨Z913,(R (R Z5326 u27 27) u91 91),Z913,Z913⟩,⟨Z2042,Z6863,Z2042,Z2042⟩,⟨Z3355,(R Z7659 u64 64),Z3355,Z3355⟩,Z4654⟩,⟨⟨Z1151,(R (R Z5497 u27 27) u91 91),Z1151,Z1151⟩,⟨Z2455,(R Z7028 u111 111),Z2455,Z2455⟩,⟨Z3696,(R Z7783 u110 110),Z3696,Z3696⟩,(R Z4817 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4858 u78 78) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1218,(R Z5535 u103 103),Z1218,Z1218⟩,⟨Z2560,Z7083,Z2560,Z2560⟩,⟨Z3789,(R Z7823 u110 110),Z3789,Z3789⟩⟩,⟨⟨(R u4 Z335 4),Z5022,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1503 32),(R Z5815 u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u53 Z2820 53),Z7272,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4114⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R (R (R Z5210 u27 27) u91 91) u102 102),(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6784 u16 16),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7476 u16 16) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R Z4368 u27 27) u91 91)⟩,⟨⟨(R u68 Z999 68),Z5414,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z6916 u64 64),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨Z3498,Z7691,Z3498,Z3498⟩,(R Z4737 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4896 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1279 121),Z5575,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2660 u113 113) u119 119),(R Z7133 u110 110),(R (R Z2660 u113 113) u119 119),(R (R Z2660 u113 113) u119 119)⟩,⟨Z3854,(R Z7848 u64 64),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z389 1),Z5059,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1519,(R Z6305 u16 16),Z1519,Z1519⟩,⟨(R Z2911 u118 118),(R Z7401 u16 16),(R Z2911 u118 118),(R Z2911 u118 118)⟩,Z4174⟩,⟨⟨(R u77 Z734 77),(R (R Z5247 u102 102) u103 103),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u68 Z1853 68),Z6821,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z3232 u64 64),(R Z7521 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4506 u102 102)⟩,⟨⟨Z1078,(R (R (R Z5450 u27 27) u91 91) u102 102),Z1078,Z1078⟩,⟨Z2242,Z6972,Z2242,Z2242⟩,⟨Z3596,(R Z7722 u64 64),Z3596,Z3596⟩,(R Z4761 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4933,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1325,(R Z5687 u102 102),Z1325,Z1325⟩,⟨Z2699,(R Z7190 u16 16),Z2699,Z2699⟩,Z3880⟩,⟨⟨Z493,(R (R Z5095 u27 27) u91 91),Z493,Z493⟩,⟨(R u32 Z1563 32),Z6720,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2946,(R Z7434 u16 16),Z2946,Z2946⟩,Z4238⟩,⟨⟨(R u65 Z845 65),Z5309,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1984,Z6843,Z1984,Z1984⟩,⟨(R (R Z3313 u96 96) u124 124),Z7637,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩,(R Z4551 u103 103)⟩,⟨⟨(R (R Z1126 u85 85) u118 118),(R (R (R Z5478 u27 27) u91 91) u124 124),(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,⟨(R (R Z2371 u42 42) u45 45),(R Z7000 u64 64),(R (R Z2371 u42 42) u45 45),(R (R Z2371 u42 42) u45 45)⟩,⟨Z3651,(R Z7756 u111 111),Z3651,Z3651⟩,(R (R (R (R Z4801 u27 27) u78 78) u91 91) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z276 u69 69) u78 78) u102 102),(R (R Z4964 u27 27) u91 91),(R (R (R Z276 u69 69) u78 78) u102 102),(R (R (R Z276 u69 69) u78 78) u102 102)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5723 u103 103),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u53 Z2755 53),Z7238,(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4034 u78 78)⟩,⟨⟨(R u4 Z560 4),(R Z5141 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z6747 u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u57 Z3002 57),(R Z7455 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R Z4316 u27 27) u91 91)⟩,⟨⟨(R Z938 u27 27),(R (R Z5352 u102 102) u103 103),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2052,(R Z6874 u110 110),Z2052,Z2052⟩,⟨Z3376,Z7667,Z3376,Z3376⟩,Z4686⟩,⟨⟨(R (R Z1177 u85 85) u119 119),(R (R Z5501 u27 27) u91 91),(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨(R Z2475 u64 64),(R Z7036 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3727,(R (R Z7791 u110 110) u111 111),Z3727,Z3727⟩,(R (R Z4823 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4875 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1230 u96 96),(R Z5540 u103 103),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2585,Z7113,Z2585,Z2585⟩,⟨Z3806,(R (R Z7829 u64 64) u110 110),Z3806,Z3806⟩⟩,⟨⟨(R u4 Z347 4),Z5027,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1507,(R Z5854 u124 124),Z1507,Z1507⟩,⟨Z2878,(R Z7279 u110 110),Z2878,Z2878⟩,Z4122⟩,⟨⟨Z671,(R (R Z5216 u27 27) u91 91),Z671,Z671⟩,⟨(R u4 Z1822 4),(R (R Z6790 u16 16) u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z3179 u64 64),(R (R Z7480 u16 16) u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R Z4410 u124 124)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5424 u27 27) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2194,(R Z6937 u16 16),Z2194,Z2194⟩,⟨Z3527,(R Z7696 u64 64),Z3527,Z3527⟩,(R Z4745 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4901 u78 78) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1300,Z5586,Z1300,Z1300⟩,⟨Z2666,Z7140,Z2666,Z2666⟩,Z3861⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z5066,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1535,Z6379,Z1535,Z1535⟩,⟨(R u57 Z2918 57),(R Z7418 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4182⟩,⟨⟨(R u77 Z743 77),(R (R Z5255 u102 102) u124 124),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u68 Z1860 68),(R Z6826 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z3237,(R Z7554 u111 111),Z3237,Z3237⟩,(R Z4520 u103 103)⟩,⟨⟨Z1093,(R (R (R Z5455 u27 27) u91 91) u103 103),Z1093,Z1093⟩,⟨(R u106 Z2269 106),(R Z6981 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3616,(R Z7728 u110 110),Z3616,Z3616⟩,(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4943,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1335,(R Z5693 u102 102),Z1335,Z1335⟩,⟨(R Z2714 u124 124),(R Z7195 u16 16),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3884⟩,⟨⟨(R Z518 u27 27),(R (R (R Z5099 u27 27) u91 91) u124 124),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1594,Z6725,Z1594,Z1594⟩,⟨(R u57 Z2951 57),(R Z7439 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4252⟩,⟨⟨Z882,(R (R (R Z5316 u27 27) u91 91) u103 103),Z882,Z882⟩,⟨(R Z2000 u37 37),Z6850,(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨Z3317,Z7645,Z3317,Z3317⟩,Z4602⟩,⟨⟨Z1132,(R (R Z5489 u27 27) u91 91),Z1132,Z1132⟩,⟨Z2409,(R Z7008 u64 64),Z2409,Z2409⟩,⟨Z3677,(R Z7760 u111 111),Z3677,Z3677⟩,(R (R (R Z4807 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z296,(R Z4976 u124 124),Z296,Z296⟩,⟨Z1469,(R Z5737 u103 103),Z1469,Z1469⟩,⟨(R u53 Z2759 53),Z7243,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4062 u27 27) u91 91)⟩,⟨⟨(R u68 Z577 68),Z5161,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1712,Z6753,Z1712,Z1712⟩,⟨(R u121 Z3036 121),(R Z7459 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R (R (R Z4328 u27 27) u91 91) u103 103)⟩,⟨⟨Z966,(R Z5362 u102 102),Z966,Z966⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z6883 u64 64),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z3386,(R Z7674 u110 110),Z3386,Z3386⟩,Z4694⟩,⟨⟨(R (R Z1181 u85 85) u119 119),(R (R Z5505 u27 27) u91 91),(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨Z2497,Z7044,Z2497,Z2497⟩,⟨Z3749,(R Z7800 u111 111),Z3749,Z3749⟩,(R (R Z4840 u78 78) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4847 u78 78) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z1197 32),(R Z5523 u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z7073 u16 16),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3763,(R (R Z7812 u110 110) u111 111),Z3763,Z3763⟩⟩,⟨⟨Z306,(R Z4998 u102 102),Z306,Z306⟩,⟨(R u77 Z1476 77),(R (R Z5751 u103 103) u124 124),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u53 Z2807 53),Z7251,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4088⟩,⟨⟨(R u68 Z587 68),Z5189,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1770,Z6759,Z1770,Z1770⟩,⟨Z3066,(R Z7468 u16 16),Z3066,Z3066⟩,(R (R Z4344 u27 27) u91 91)⟩,⟨⟨(R u4 Z976 4),(R Z5372 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2082 u102 102),Z6892,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3422,(R Z7681 u64 64),Z3422,Z3422⟩,(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4888 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1235,(R Z5556 u124 124),Z1235,Z1235⟩,⟨(R Z2610 u113 113),Z7122,(R Z2610 u113 113),(R Z2610 u113 113)⟩,⟨Z3829,(R (R Z7837 u110 110) u111 111),Z3829,Z3829⟩⟩,⟨⟨(R u68 Z367 68),Z5042,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1512 32),Z5868,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2903,(R Z7286 u64 64),Z2903,Z2903⟩,(R Z4142 u102 102)⟩,⟨⟨Z722,(R (R Z5221 u27 27) u91 91),Z722,Z722⟩,⟨(R u4 Z1833 4),Z6798,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z3197,(R (R Z7486 u16 16) u111 111),Z3197,Z3197⟩,(R (R Z4472 u102 102) u103 103)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5429 u27 27) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2223,(R (R Z6943 u16 16) u111 111),Z2223,Z2223⟩,⟨Z3563,(R Z7711 u64 64),Z3563,Z3563⟩,(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4909 u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1311,(R (R (R Z5660 u102 102) u103 103) u124 124),Z1311,Z1311⟩,⟨Z2673,(R Z7160 u111 111),Z2673,Z2673⟩,Z3873⟩,⟨⟨Z440,(R (R Z5073 u27 27) u91 91),Z440,Z440⟩,⟨(R (R Z1552 u78 78) u96 96),Z6471,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 Z2927 57),(R Z7426 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4198⟩,⟨⟨(R Z806 u78 78),(R Z5267 u103 103),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1937,Z6833,Z1937,Z1937⟩,⟨(R (R (R Z3263 u111 111) u119 119) u125 125),(R Z7593 u110 110),(R (R (R Z3263 u111 111) u119 119) u125 125),(R (R (R Z3263 u111 111) u119 119) u125 125)⟩,(R Z4540 u103 103)⟩,⟨⟨Z1113,(R (R (R (R Z5461 u27 27) u91 91) u103 103) u124 124),Z1113,Z1113⟩,⟨(R u106 Z2279 106),(R Z6988 u110 110),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3635,(R Z7747 u64 64),Z3635,Z3635⟩,(R (R Z4788 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z187 1),(R (R (R Z4955 u27 27) u91 91) u103 103),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1340,(R Z5703 u102 102),Z1340,Z1340⟩,⟨(R u53 Z2722 53),(R Z7200 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R Z3986 u78 78)⟩,⟨⟨(R Z543 u91 91),Z5114,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6737,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 Z2979 121),(R Z7446 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4266 u102 102)⟩,⟨⟨Z905,(R (R Z5323 u27 27) u91 91),Z905,Z905⟩,⟨Z2033,(R Z6860 u111 111),Z2033,Z2033⟩,⟨Z3351,(R Z7656 u110 110),Z3351,Z3351⟩,Z4616⟩,⟨⟨Z1143,(R (R Z5494 u27 27) u91 91),Z1143,Z1143⟩,⟨Z2420,(R Z7021 u64 64),Z2420,Z2420⟩,⟨Z3689,(R Z7768 u64 64),Z3689,Z3689⟩,(R (R (R Z4812 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4855 u78 78) u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1211,(R Z5530 u102 102),Z1211,Z1211⟩,⟨(R Z2506 u110 110),(R (R Z7079 u16 16) u111 111),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3784,(R Z7820 u111 111),Z3784,Z3784⟩⟩,⟨⟨(R (R Z330 u69 69) u103 103),(R Z5005 u103 103),(R (R Z330 u69 69) u103 103),(R (R Z330 u69 69) u103 103)⟩,⟨Z1500,Z5801,Z1500,Z1500⟩,⟨(R u53 Z2817 53),(R Z7256 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4108⟩,⟨⟨(R u77 Z637 77),Z5199,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1787,(R Z6781 u16 16),Z1787,Z1787⟩,⟨(R Z3075 u64 64),(R (R Z7473 u16 16) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (R Z4362 u27 27) u91 91)⟩,⟨⟨(R u4 Z987 4),Z5401,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),Z6906,(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨Z3430,(R (R Z7686 u64 64) u111 111),Z3430,Z3430⟩,Z4730⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4892 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1268 121),Z5570,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2635,(R Z7127 u64 64),Z2635,Z2635⟩,⟨Z3833,(R (R Z7843 u110 110) u111 111),Z3833,Z3833⟩⟩,⟨⟨(R u68 Z377 68),Z5053,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1516 32),Z6077,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2907 u118 118) u119 119),(R (R Z7291 u64 64) u111 111),(R (R Z2907 u118 118) u119 119),(R (R Z2907 u118 118) u119 119)⟩,Z4156⟩,⟨⟨(R (R Z729 u13 13) u16 16),Z5231,(R (R Z729 u13 13) u16 16),(R (R Z729 u13 13) u16 16)⟩,⟨(R u4 Z1838 4),Z6812,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R (R Z3208 u110 110) u118 118) u125 125),Z7506,(R (R (R Z3208 u110 110) u118 118) u125 125),(R (R (R Z3208 u110 110) u118 118) u125 125)⟩,(R Z4498 u102 102)⟩,⟨⟨(R u53 Z1041 53),(R (R (R Z5447 u27 27) u91 91) u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R Z2237 u105 105) u111 111),Z6964,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨Z3591,Z7718,Z3591,Z3591⟩,(R (R Z4756 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4919,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1319,(R (R Z5677 u102 102) u124 124),Z1319,Z1319⟩,⟨Z2683,(R (R Z7167 u110 110) u111 111),Z2683,Z2683⟩,Z3877⟩,⟨⟨(R u106 Z476 106),(R (R (R Z5090 u27 27) u91 91) u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u32 Z1557 32),Z6714,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 Z2934 121),(R (R Z7431 u16 16) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4220⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5294,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1947 u37 37),Z6837,(R Z1947 u37 37),(R Z1947 u37 37)⟩,⟨Z3304,(R Z7620 u111 111),Z3304,Z3304⟩,(R Z4548 u103 103)⟩,⟨⟨(R Z1123 u85 85),(R (R Z5475 u27 27) u91 91),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z2363,Z6994,Z2363,Z2363⟩,⟨Z3644,(R Z7751 u111 111),Z3644,Z3644⟩,(R (R Z4796 u78 78) u124 124)⟩⟩,⟨⟨⟨Z250,(R (R Z4961 u27 27) u91 91),Z250,Z250⟩,⟨(R u32 Z1413 32),(R Z5720 u103 103),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u53 Z2732 53),Z7232,(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R (R (R Z3992 u27 27) u78 78) u91 91)⟩,⟨⟨(R u4 Z548 4),(R Z5136 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1611 32),Z6742,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2999,(R (R Z7450 u16 16) u111 111),Z2999,Z2999⟩,(R Z4302 u124 124)⟩,⟨⟨Z914,(R Z5329 u103 103),Z914,Z914⟩,⟨Z2044,(R Z6870 u110 110),Z2044,Z2044⟩,⟨Z3359,Z7661,Z3359,Z3359⟩,Z4670⟩,⟨⟨Z1154,(R (R Z5498 u27 27) u91 91),Z1154,Z1154⟩,⟨Z2456,(R (R Z7031 u110 110) u111 111),Z2456,Z2456⟩,⟨Z3719,(R Z7784 u111 111),Z3719,Z3719⟩,(R Z4819 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4872 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1221,(R Z5536 u103 103),Z1221,Z1221⟩,⟨Z2576,Z7095,Z2576,Z2576⟩,⟨Z3801,(R Z7824 u111 111),Z3801,Z3801⟩⟩,⟨⟨(R u4 Z340 4),Z5024,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1504 32),Z5838,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u53 Z2821 53),(R Z7274 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4116⟩,⟨⟨(R (R u77 (R Z646 u69 69) 77) u78 78),(R (R (R Z5211 u27 27) u91 91) u103 103),(R (R u77 (R Z646 u69 69) 77) u78 78),(R (R u77 (R Z646 u69 69) 77) u78 78)⟩,⟨(R Z1816 u103 103),(R Z6786 u16 16),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7477 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4380 u103 103)⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5419 u27 27) u91 91) u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),(R Z6934 u16 16),(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨Z3501,Z7692,Z3501,Z3501⟩,(R (R Z4740 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4898 u78 78) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1282 u91 91),Z5582,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2661 u113 113) u119 119),(R Z7134 u111 111),(R (R Z2661 u113 113) u119 119),(R (R Z2661 u113 113) u119 119)⟩,⟨Z3858,(R (R (R Z7850 u64 64) u110 110) u111 111),Z3858,Z3858⟩⟩,⟨⟨(R u1 Z401 1),(R Z5061 u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1520,(R Z6307 u16 16),Z1520,Z1520⟩,⟨(R u57 Z2914 57),(R Z7405 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4176⟩,⟨⟨Z736,(R Z5249 u102 102),Z736,Z736⟩,⟨(R u68 Z1854 68),Z6823,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z3233 u64 64),(R Z7530 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4510 u102 102)⟩,⟨⟨Z1087,(R (R (R (R Z5451 u27 27) u91 91) u102 102) u124 124),Z1087,Z1087⟩,⟨Z2248,Z6976,Z2248,Z2248⟩,⟨Z3613,(R Z7723 u110 110),Z3613,Z3613⟩,(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4935,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1326,(R Z5689 u102 102),Z1326,Z1326⟩,⟨Z2704,(R Z7191 u16 16),Z2704,Z2704⟩,Z3881⟩,⟨⟨(R Z514 u27 27),(R (R Z5096 u27 27) u91 91),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1568,Z6721,Z1568,Z1568⟩,⟨(R u57 Z2947 57),(R Z7435 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4242 u124 124)⟩,⟨⟨(R u65 Z851 65),(R Z5311 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1986,(R Z6844 u110 110),Z1986,Z1986⟩,⟨(R Z3314 u96 96),(R Z7639 u110 110),(R Z3314 u96 96),(R Z3314 u96 96)⟩,(R Z4552 u103 103)⟩,⟨⟨(R (R Z1127 u85 85) u118 118),(R (R Z5479 u27 27) u91 91),(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,⟨Z2406,Z7001,Z2406,Z2406⟩,⟨Z3671,Z7757,Z3671,Z3671⟩,(R (R (R (R Z4802 u27 27) u78 78) u91 91) u103 103)⟩⟩,⟨⟨⟨(R (R (R Z279 u69 69) u78 78) u102 102),(R (R Z4965 u27 27) u91 91),(R (R (R Z279 u69 69) u78 78) u102 102),(R (R (R Z279 u69 69) u78 78) u102 102)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5724 u103 103),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u53 Z2756 53),Z7239,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4046 u78 78)⟩,⟨⟨(R u4 Z561 4),(R Z5144 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z6749 u16 16),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u57 Z3010 57),(R Z7456 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R (R Z4322 u27 27) u91 91) u102 102)⟩,⟨⟨Z944,(R Z5356 u102 102),Z944,Z944⟩,⟨Z2055,(R Z6875 u111 111),Z2055,Z2055⟩,⟨Z3382,(R Z7670 u111 111),Z3382,Z3382⟩,Z4689⟩,⟨⟨(R (R Z1178 u85 85) u119 119),(R (R Z5502 u27 27) u91 91),(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7038 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3729,(R (R Z7793 u64 64) u110 110),Z3729,Z3729⟩,(R Z4824 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4883 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1231,(R Z5541 u103 103),Z1231,Z1231⟩,⟨Z2601,(R Z7115 u111 111),Z2601,Z2601⟩,⟨Z3823,(R (R Z7831 u64 64) u111 111),Z3823,Z3823⟩⟩,⟨⟨(R u4 Z353 4),Z5028,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1508,Z5855,Z1508,Z1508⟩,⟨(R Z2880 u64 64),(R Z7280 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4126⟩,⟨⟨Z672,(R (R Z5217 u27 27) u91 91),Z672,Z672⟩,⟨(R u4 Z1825 4),(R Z6791 u16 16),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z3180 u64 64),(R (R Z7482 u16 16) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩,Z4414⟩,⟨⟨(R u68 Z1010 68),(R (R Z5425 u27 27) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2196,(R Z6939 u16 16),Z2196,Z2196⟩,⟨Z3531,(R Z7701 u110 110),Z3531,Z3531⟩,(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4902 u78 78) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1302,(R (R Z5654 u102 102) u103 103),Z1302,Z1302⟩,⟨Z2667,(R Z7141 u110 110),Z2667,Z2667⟩,Z3862⟩,⟨⟨(R u65 Z421 65),Z5069,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1544,Z6425,Z1544,Z1544⟩,⟨(R u57 Z2920 57),(R (R Z7422 u16 16) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4188⟩,⟨⟨(R u77 Z745 77),(R Z5257 u102 102),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u68 Z1862 68),Z6827,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z3244,Z7567,Z3244,Z3244⟩,(R Z4528 u103 103)⟩,⟨⟨Z1097,(R (R (R Z5457 u27 27) u91 91) u103 103),Z1097,Z1097⟩,⟨(R u106 Z2270 106),Z6982,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3617,(R (R Z7729 u64 64) u110 110),Z3617,Z3617⟩,(R (R (R Z4769 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4948,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1336,(R (R Z5695 u102 102) u124 124),Z1336,Z1336⟩,⟨(R Z2716 u124 124),(R Z7196 u16 16),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3885⟩,⟨⟨Z526,(R (R Z5100 u27 27) u91 91),Z526,Z526⟩,⟨Z1595,(R Z6728 u111 111),Z1595,Z1595⟩,⟨(R u57 Z2953 57),(R (R Z7440 u16 16) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4253 u27 27) u91 91)⟩,⟨⟨Z892,(R (R Z5318 u27 27) u91 91),Z892,Z892⟩,⟨(R Z2001 u37 37),Z6851,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z3331,Z7646,Z3331,Z3331⟩,Z4604⟩,⟨⟨Z1135,(R (R Z5490 u27 27) u91 91),Z1135,Z1135⟩,⟨Z2410,Z7009,Z2410,Z2410⟩,⟨Z3680,(R Z7762 u64 64),Z3680,Z3680⟩,(R (R (R Z4808 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z301,Z4977,Z301,Z301⟩,⟨(R Z1470 u13 13),(R Z5746 u103 103),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u53 Z2760 53),(R Z7244 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R Z4064 u27 27) u91 91)⟩,⟨⟨(R u68 Z580 68),Z5174,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1734 u42 42),Z6754,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 Z3037 121),(R (R Z7460 u16 16) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R (R Z4333 u27 27) u91 91)⟩,⟨⟨(R Z967 u91 91),(R Z5364 u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z6886 u16 16),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z3412,(R Z7675 u111 111),Z3412,Z3412⟩,(R Z4698 u124 124)⟩,⟨⟨Z1182,(R (R (R Z5506 u27 27) u91 91) u124 124),Z1182,Z1182⟩,⟨Z2498,(R Z7068 u16 16),Z2498,Z2498⟩,⟨Z3758,Z7801,Z3758,Z3758⟩,(R (R Z4842 u78 78) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4848 u78 78) u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u32 Z1200 32),(R Z5525 u102 102),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z7075 u16 16),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3776,(R (R Z7814 u64 64) u110 110),Z3776,Z3776⟩⟩,⟨⟨Z315,(R Z5000 u102 102),Z315,Z315⟩,⟨(R u77 Z1479 77),(R Z5752 u103 103),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u53 Z2808 53),Z7252,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4096⟩,⟨⟨(R u68 Z589 68),(R Z5191 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1771,(R Z6760 u110 110),Z1771,Z1771⟩,⟨Z3072,(R (R Z7470 u16 16) u110 110),Z3072,Z3072⟩,(R (R Z4346 u27 27) u91 91)⟩,⟨⟨(R u4 Z978 4),Z5389,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2176 106),Z6895,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3424,(R (R Z7682 u110 110) u111 111),Z3424,Z3424⟩,(R Z4725 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4889 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1242 57),Z5557,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2611 u113 113) u118 118),Z7123,(R (R Z2611 u113 113) u118 118),(R (R Z2611 u113 113) u118 118)⟩,⟨Z3830,(R (R Z7839 u64 64) u110 110),Z3830,Z3830⟩⟩,⟨⟨(R u68 Z371 68),(R Z5044 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1513 32),Z5871,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2904,(R (R Z7287 u110 110) u111 111),Z2904,Z2904⟩,(R Z4146 u103 103)⟩,⟨⟨Z723,(R Z5223 u102 102),Z723,Z723⟩,⟨(R u4 Z1834 4),Z6800,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R (R Z3205 u110 110) u118 118) u125 125),(R (R (R Z7487 u16 16) u64 64) u111 111),(R (R (R Z3205 u110 110) u118 118) u125 125),(R (R (R Z3205 u110 110) u118 118) u125 125)⟩,(R Z4478 u102 102)⟩,⟨⟨(R u53 Z1027 53),(R (R Z5430 u27 27) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2224,(R Z6944 u16 16),Z2224,Z2224⟩,⟨Z3566,Z7712,Z3566,Z3566⟩,(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4910 u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1314,(R (R Z5661 u102 102) u103 103),Z1314,Z1314⟩,⟨Z2677,(R Z7162 u64 64),Z2677,Z2677⟩,Z3874⟩,⟨⟨Z461,Z5074,Z461,Z461⟩,⟨Z1553,(R Z6589 u111 111),Z1553,Z1553⟩,⟨(R u57 Z2928 57),(R Z7428 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4200⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5281,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1939,Z6834,Z1939,Z1939⟩,⟨Z3292,(R Z7604 u64 64),Z3292,Z3292⟩,(R (R Z4542 u103 103) u124 124)⟩,⟨⟨Z1114,(R (R (R Z5462 u27 27) u91 91) u103 103),Z1114,Z1114⟩,⟨(R u106 Z2281 106),(R Z6989 u111 111),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3637,Z7748,Z3637,Z3637⟩,(R Z4790 u78 78)⟩⟩,⟨⟨⟨Z228,(R (R Z4957 u27 27) u91 91),Z228,Z228⟩,⟨Z1394,(R (R Z5706 u102 102) u124 124),Z1394,Z1394⟩,⟨(R u53 Z2725 53),(R (R Z7201 u16 16) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R Z3988 u78 78)⟩,⟨⟨(R Z544 u91 91),(R (R Z5127 u102 102) u103 103),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6738,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7447 u16 16),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,(R Z4270 u103 103)⟩,⟨⟨Z908,(R (R (R Z5324 u27 27) u91 91) u124 124),Z908,Z908⟩,⟨Z2038,Z6861,Z2038,Z2038⟩,⟨Z3352,(R Z7657 u111 111),Z3352,Z3352⟩,Z4618⟩,⟨⟨Z1146,(R (R Z5495 u27 27) u91 91),Z1146,Z1146⟩,⟨Z2421,(R Z7023 u110 110),Z2421,Z2421⟩,⟨Z3690,(R Z7773 u111 111),Z3690,Z3690⟩,(R (R Z4814 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1212,(R Z5531 u102 102),Z1212,Z1212⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7080 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3786,Z7821,Z3786,Z3786⟩⟩,⟨⟨(R (R Z333 u69 69) u103 103),(R Z5008 u103 103),(R (R Z333 u69 69) u103 103),(R (R Z333 u69 69) u103 103)⟩,⟨(R u32 Z1501 32),(R Z5808 u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u53 Z2818 53),(R Z7261 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4109 u124 124)⟩,⟨⟨(R u109 (R u77 Z638 77) 109),Z5204,(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨Z1788,(R Z6782 u16 16),Z1788,Z1788⟩,⟨(R Z3077 u64 64),(R Z7474 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩,(R (R Z4364 u27 27) u91 91)⟩,⟨⟨(R u4 Z989 4),Z5404,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),(R Z6913 u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨Z3456,(R Z7687 u64 64),Z3456,Z3456⟩,Z4732⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4894 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1270 121),Z5571,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2639,Z7131,Z2639,Z2639⟩,⟨Z3837,(R Z7846 u111 111),Z3837,Z3837⟩⟩,⟨⟨(R u68 Z378 68),Z5057,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1517,(R Z6097 u64 64),Z1517,Z1517⟩,⟨(R (R Z2908 u118 118) u119 119),(R Z7292 u64 64),(R (R Z2908 u118 118) u119 119),(R (R Z2908 u118 118) u119 119)⟩,Z4166⟩,⟨⟨(R u77 Z732 77),(R Z5232 u124 124),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u68 Z1848 68),Z6818,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R (R Z3209 u110 110) u118 118) u125 125),(R Z7508 u110 110),(R (R (R Z3209 u110 110) u118 118) u125 125),(R (R (R Z3209 u110 110) u118 118) u125 125)⟩,(R Z4500 u102 102)⟩,⟨⟨Z1044,(R (R (R Z5448 u27 27) u91 91) u102 102),Z1044,Z1044⟩,⟨(R (R Z2238 u105 105) u111 111),Z6965,(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨Z3593,(R Z7719 u110 110),Z3593,Z3593⟩,(R (R Z4757 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4922 u27 27) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1320,(R Z5678 u102 102),Z1320,Z1320⟩,⟨Z2684,(R (R Z7169 u64 64) u110 110),Z2684,Z2684⟩,Z3878⟩,⟨⟨(R u106 Z482 106),(R (R (R Z5091 u27 27) u91 91) u103 103),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u32 Z1561 32),(R Z6716 u16 16),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 Z2938 121),(R Z7432 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4230⟩,⟨⟨Z811,Z5297,Z811,Z811⟩,⟨(R Z1948 u37 37),(R Z6838 u64 64),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R Z3311 u124 124),(R (R Z7631 u64 64) u111 111),(R Z3311 u124 124),(R Z3311 u124 124)⟩,(R Z4549 u103 103)⟩,⟨⟨(R (R Z1124 u85 85) u118 118),(R (R Z5476 u27 27) u91 91),(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,⟨Z2364,Z6995,Z2364,Z2364⟩,⟨Z3645,(R Z7753 u64 64),Z3645,Z3645⟩,(R Z4797 u78 78)⟩⟩,⟨⟨⟨Z251,(R (R Z4962 u27 27) u91 91),Z251,Z251⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5721 u103 103),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u53 (R Z2736 u37 37) 53),(R Z7234 u110 110),(R u53 (R Z2736 u37 37) 53),(R u53 (R Z2736 u37 37) 53)⟩,(R Z3996 u78 78)⟩,⟨⟨(R u4 Z554 4),(R Z5137 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1617 32),Z6743,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 Z3000 57),(R Z7451 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4306⟩,⟨⟨Z916,Z5338,Z916,Z916⟩,⟨Z2046,(R Z6871 u111 111),Z2046,Z2046⟩,⟨Z3373,(R Z7663 u110 110),Z3373,Z3373⟩,Z4672⟩,⟨⟨Z1160,(R (R Z5499 u27 27) u91 91),Z1160,Z1160⟩,⟨Z2459,(R (R Z7033 u64 64) u110 110),Z2459,Z2459⟩,⟨Z3725,(R Z7787 u110 110),Z3725,Z3725⟩,(R Z4820 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4873 u78 78) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1224,(R Z5538 u103 103),Z1224,Z1224⟩,⟨Z2581,Z7108,Z2581,Z2581⟩,⟨Z3803,(R Z7826 u64 64),Z3803,Z3803⟩⟩,⟨⟨(R u4 Z341 4),Z5025,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1505,Z5849,Z1505,Z1505⟩,⟨(R u53 Z2822 53),(R Z7275 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4118⟩,⟨⟨Z669,(R (R Z5213 u27 27) u91 91),Z669,Z669⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6787 u16 16),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7478 u16 16) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,Z4398⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5420 u27 27) u91 91) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2189,(R Z6935 u16 16),Z2189,Z2189⟩,⟨Z3503,(R Z7693 u110 110),Z3503,Z3503⟩,(R Z4742 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4899 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1288,(R Z5584 u124 124),Z1288,Z1288⟩,⟨(R (R Z2662 u113 113) u119 119),(R Z7136 u64 64),(R (R Z2662 u113 113) u119 119),(R (R Z2662 u113 113) u119 119)⟩,⟨Z3859,(R (R Z7851 u64 64) u110 110),Z3859,Z3859⟩⟩,⟨⟨(R u1 Z402 1),(R Z5062 u103 103),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1531,(R Z6325 u16 16),Z1531,Z1531⟩,⟨(R u57 Z2916 57),(R Z7411 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4178 u124 124)⟩,⟨⟨Z737,(R Z5251 u102 102),Z737,Z737⟩,⟨(R u68 Z1857 68),Z6824,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z3234 u64 64),Z7533,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4512 u102 102)⟩,⟨⟨Z1088,(R (R (R Z5452 u27 27) u91 91) u102 102),Z1088,Z1088⟩,⟨Z2252,(R Z6979 u111 111),Z2252,Z2252⟩,⟨Z3614,(R Z7724 u111 111),Z3614,Z3614⟩,(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4937 u27 27) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1328,(R Z5691 u102 102),Z1328,Z1328⟩,⟨Z2705,(R Z7192 u16 16),Z2705,Z2705⟩,Z3882⟩,⟨⟨Z515,(R (R Z5097 u27 27) u91 91),Z515,Z515⟩,⟨Z1569,Z6722,Z1569,Z1569⟩,⟨(R u57 Z2948 57),(R Z7436 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4246⟩,⟨⟨(R (R Z859 u85 85) u113 113),(R (R Z5313 u27 27) u91 91),(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,⟨Z1995,(R Z6845 u111 111),Z1995,Z1995⟩,⟨(R (R Z3315 u96 96) u124 124),Z7641,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩,Z4596⟩,⟨⟨Z1129,(R (R Z5480 u27 27) u91 91),Z1129,Z1129⟩,⟨Z2407,(R Z7005 u110 110),Z2407,Z2407⟩,⟨Z3672,(R Z7758 u64 64),Z3672,Z3672⟩,(R (R (R Z4804 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z281,(R Z4967 u102 102),Z281,Z281⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5734 u103 103),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u53 Z2757 53),Z7241,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4048 u78 78)⟩,⟨⟨(R u4 Z566 4),(R (R Z5145 u103 103) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z6750,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R u57 Z3011 57),(R (R Z7457 u16 16) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R (R Z4324 u27 27) u91 91) u102 102)⟩,⟨⟨Z956,(R Z5359 u102 102),Z956,Z956⟩,⟨Z2073,(R (R Z6878 u110 110) u111 111),Z2073,Z2073⟩,⟨Z3384,(R Z7672 u64 64),Z3384,Z3384⟩,Z4690⟩,⟨⟨(R (R Z1179 u85 85) u119 119),(R (R (R Z5503 u27 27) u91 91) u124 124),(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨(R (R Z2478 u16 16) u64 64),Z7042,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3732,(R (R Z7795 u64 64) u111 111),Z3732,Z3732⟩,(R Z4825 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4884 u78 78),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z1232 u96 96),Z5552,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2602,(R Z7117 u64 64),Z2602,Z2602⟩,⟨Z3826,(R Z7832 u64 64),Z3826,Z3826⟩⟩,⟨⟨(R u68 Z361 68),Z5038,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1509,Z5859,Z1509,Z1509⟩,⟨(R Z2881 u64 64),(R Z7282 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4130 u27 27) u91 91)⟩,⟨⟨(R (R Z675 u13 13) u16 16),(R (R Z5218 u27 27) u91 91),(R (R Z675 u13 13) u16 16),(R (R Z675 u13 13) u16 16)⟩,⟨(R u4 Z1827 4),(R (R Z6792 u16 16) u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z3181 u64 64),(R (R (R Z7483 u16 16) u110 110) u111 111),(R Z3181 u64 64),(R Z3181 u64 64)⟩,Z4416⟩,⟨⟨(R u68 Z1012 68),(R (R Z5426 u27 27) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2198,(R Z6940 u16 16),Z2198,Z2198⟩,⟨Z3534,(R Z7702 u111 111),Z3534,Z3534⟩,(R (R Z4748 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4903 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1305,(R (R Z5656 u102 102) u103 103),Z1305,Z1305⟩,⟨Z2668,(R Z7142 u111 111),Z2668,Z2668⟩,Z3863⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z5070 u124 124),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6445 u64 64),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u57 Z2921 57),(R Z7423 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4190⟩,⟨⟨(R Z756 u111 111),(R Z5261 u103 103),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u68 Z1863 68),(R Z6828 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R (R Z3258 u111 111) u119 119) u125 125),Z7576,(R (R (R Z3258 u111 111) u119 119) u125 125),(R (R (R Z3258 u111 111) u119 119) u125 125)⟩,(R Z4530 u103 103)⟩,⟨⟨Z1098,(R (R (R Z5458 u27 27) u91 91) u103 103),Z1098,Z1098⟩,⟨(R u106 Z2272 106),Z6983,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3619,(R (R Z7731 u64 64) u111 111),Z3619,Z3619⟩,(R (R (R Z4784 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4950,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1337,(R Z5697 u102 102),Z1337,Z1337⟩,⟨(R Z2717 u124 124),(R Z7197 u16 16),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3886⟩,⟨⟨Z532,(R (R Z5101 u27 27) u91 91),Z532,Z532⟩,⟨Z1599,Z6731,Z1599,Z1599⟩,⟨(R u57 Z2955 57),(R (R Z7441 u16 16) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4254 u27 27) u91 91)⟩,⟨⟨Z895,(R (R Z5320 u27 27) u91 91),Z895,Z895⟩,⟨(R Z2003 u37 37),(R Z6853 u111 111),(R Z2003 u37 37),(R Z2003 u37 37)⟩,⟨Z3337,(R Z7648 u110 110),Z3337,Z3337⟩,Z4606⟩,⟨⟨Z1136,(R (R (R Z5491 u27 27) u91 91) u124 124),Z1136,Z1136⟩,⟨Z2411,Z7010,Z2411,Z2411⟩,⟨Z3682,(R (R Z7763 u110 110) u111 111),Z3682,Z3682⟩,(R (R (R Z4809 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z302,(R (R Z4991 u102 102) u103 103),Z302,Z302⟩,⟨(R Z1471 u13 13),(R Z5748 u103 103),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u53 Z2761 53),(R Z7245 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4076 u102 102)⟩,⟨⟨(R u68 Z581 68),Z5176,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1738 u42 42),Z6755,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 Z3039 121),(R Z7461 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R (R Z4335 u27 27) u91 91)⟩,⟨⟨(R Z968 u91 91),(R Z5366 u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6889,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z3413,(R Z7677 u64 64),Z3413,Z3413⟩,Z4714⟩,⟨⟨(R u32 Z1184 32),(R (R (R Z5507 u27 27) u91 91) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2499,(R Z7070 u16 16),Z2499,Z2499⟩,⟨Z3759,(R Z7805 u111 111),Z3759,Z3759⟩,(R (R Z4843 u78 78) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24841 ok24841)
