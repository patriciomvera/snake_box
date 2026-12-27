import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s11247 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 614443) (lf 136347898544156) (lf 77978150488493595035746308)) (node (lf 15944730714125) (lf 1126035163149254866) (lf 918836583800078394) (lf 15944730714125)) (node (lf 1126004373065261226) (lf 3227913) (lf 131956697071716) (lf 1126004373065261226)) (node (lf 1080978823225868432) (lf 3441021) (lf 990910674673270796) (lf 1080978823225868432))) (node (node (lf 1630343) (lf 8389500973) (lf 94564040474668) (lf 1630343)) (node (lf 15637815465) (lf 8121147495) (lf 1026922976333447226) (lf 15637815465)) (node (lf 12819325103) (lf 3350935) (lf 112158642389068) (lf 12819325103)) (node (lf 1558312547387064346) (lf 12483338298) (lf 1558312547387064346) (lf 1558312547387064346))) (node (node (lf 1171471) (lf 7449927759) (lf 11677974574) (lf 1171471)) (node (lf 90673421238057828838834188) (lf 9445854496202495295672) (lf 126457528238156) (lf 90673421238057828838834188)) (node (lf 109964519030918) (lf 3440987) (lf 131948912263246) (lf 109964519030918)) (node (lf 107598678076773038304280644) (lf 1135032459349426276) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3825410071) (lf 9445818464107209818288) (lf 1080959575597465646) (lf 3825410071)) (node (lf 3959840803) (lf 9445872513900345000124) (lf 16107044948) (lf 3959840803)) (node (lf 12249124497688531386380) (lf 3285391) (lf 138546787336278) (lf 12249124497688531386380)) (node (lf 66528037642341) (lf 16643981340) (lf 66528037642341) (lf 66528037642341)))) (node (node (node (lf 1597579) (lf 1941707) (lf 837764097147093036) (lf 1597579)) (node (lf 1564827) (lf 8121131093) (lf 102260219166778) (lf 1564827)) (node (lf 1548349) (lf 3326231) (lf 131956831289446) (lf 1548349)) (node (lf 12544308436063486623812) (lf 3383707) (lf 6493974574551758274586) (lf 12544308436063486623812))) (node (node (lf 1384581) (lf 16175177933) (lf 1116987273641672748) (lf 1384581)) (node (lf 3959808043) (lf 7986798679) (lf 102263037804602) (lf 3959808043)) (node (lf 4765294659) (lf 3457357) (lf 1080976068271882316) (lf 4765294659)) (node (lf 16980353229) (lf 1089622) (lf 16980353229) (lf 16980353229))) (node (node (lf 11879456909) (lf 16175194343) (lf 95663149400110) (lf 11879456909)) (node (lf 8707655931444491223180) (lf 1007675) (lf 688206) (lf 8707655931444491223180)) (node (lf 15638012103) (lf 3318163) (lf 131949851967566) (lf 15638012103)) (node (lf 8707908163813707907236) (lf 11677319196) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10268893333) (lf 958563) (lf 9150611976940543574062) (lf 10268893333)) (node (lf 134152767963284) (lf 14093884496544902529086) (lf 737366) (lf 134152767963284)) (node (lf 8707854109071898132620) (lf 3482023) (lf 1080990361923141722) (lf 8707854109071898132620)) (node (lf 136905372803303) (lf 1117004865827602460) (lf 136905372803303) (lf 136905372803303)))) (node (node (node (lf 1155205) (lf 7584194661) (lf 11543429164) (lf 1155205)) (node (lf 15369347237) (lf 16980582645) (lf 1080966172667134010) (lf 15369347237)) (node (lf 68723570745373) (lf 3375405) (lf 136355548954736) (lf 68723570745373)) (node (lf 12618104419557713788950) (lf 3506559) (lf 6936768493214165762080) (lf 12618104419557713788950))) (node (node (lf 10403029131) (lf 16980484301) (lf 112161863598126) (lf 10403029131)) (node (lf 12550791339) (lf 2039929) (lf 102263037837370) (lf 12550791339)) (node (lf 55531042086981) (lf 3293521) (lf 131948912214094) (lf 55531042086981)) (node (lf 2105565) (lf 16644087928) (lf 2105565) (lf 2105565))) (node (node (lf 10403094675) (lf 62129856716849) (lf 95665967972398) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 1711436586065756268) (lf 16107044942) (lf 8781505959783715651750)) (node (lf 15638077641) (lf 3424613) (lf 125351037190228) (lf 15638077641)) (node (lf 9076870068535266394310) (lf 13690830876) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 32437539397651) (lf 974931) (lf 12482936890) (lf 32437539397651)) (node (lf 1515577) (lf 141304224751857) (lf 16912449622) (lf 1515577)) (node (lf 12322920481182758551566) (lf 3252619) (lf 140752723410980) (lf 12322920481182758551566)) (node (lf 909421) (lf 8456355868) (lf 909421) (lf 909421)))) (node (node (node (lf 122887) (lf 8389501029) (lf 131952938975276) (lf 122887)) (node (lf 7046766631) (lf 2072821) (lf 102260353433658) (lf 7046766631)) (node (lf 16980091053) (lf 3440955) (lf 16644030584) (lf 16980091053)) (node (lf 66526426882133) (lf 11543085061) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 42334217805837) (lf 8523751535) (lf 11677679662) (lf 42334217805837)) (node (lf 26941055082509) (lf 9445854497302812360920) (lf 13690847308) (lf 26941055082509)) (node (lf 1630279) (lf 3424599) (lf 131948912230478) (lf 1630279)) (node (lf 827491) (lf 125353251864654) (lf 827491) (lf 827491))) (node (node (lf 83572884127876) (lf 13577312605488510992432) (lf 95665968021550) (lf 83572884127876)) (node (lf 132503030849709) (lf 14020088513050675347516) (lf 704596) (lf 132503030849709)) (node (lf 6107553867) (lf 3309929) (lf 126452293746772) (lf 6107553867)) (node (lf 62129454243941) (lf 737308) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 102264984453258) (lf 679987) (lf 131953878499386) (lf 102264984453258)) (node (lf 94905178124558541550665770) (lf 3260675) (lf 16107044954) (lf 94905178124558541550665770)) (node (lf 62127843434569) (lf 3219847) (lf 6936768482219049484300) (lf 62127843434569)) (node (lf 909387) (lf 136347495612444) (lf 909387) (lf 909387))))) (node (node (node (node (lf 1138821) (lf 109412288176133264657432618) (lf 95669054717996) (lf 1138821)) (node (lf 33537051025421) (lf 2007157) (lf 918836584336949306) (lf 33537051025421)) (node (lf 1126004373065261210) (lf 3244303) (lf 136354743648356) (lf 1126004373065261210)) (node (lf 5839167571) (lf 3473789) (lf 1153040261258608652) (lf 5839167571))) (node (node (lf 79791760605869320014184452) (lf 7315497005) (lf 94566456393772) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 8121147479) (lf 1080966172667199546) (lf 1400875)) (node (lf 1564859) (lf 3547567) (lf 112155958083660) (lf 1564859)) (node (lf 1558312547386998810) (lf 13691297868) (lf 1558312547386998810) (lf 1558312547386998810))) (node (node (lf 43433863553039) (lf 8523735119) (lf 918829987267182638) (lf 43433863553039)) (node (lf 103915728511117) (lf 1024123) (lf 131955086458956) (lf 103915728511117)) (node (lf 7047028807) (lf 3473755) (lf 136347495645262) (lf 7047028807)) (node (lf 107598678076771388835266596) (lf 1135039056419192944) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5972893719) (lf 9445818464106941382832) (lf 1116988373153300526) (lf 5972893719)) (node (lf 16443220153) (lf 9445872513899808129212) (lf 16643981396) (lf 16443220153)) (node (lf 12249124496039062568972) (lf 3375473) (lf 8456454230) (lf 12249124496039062568972)) (node (lf 108807751488355205353373736) (lf 16912449564) (lf 108807751488355205353373736) (lf 108807751488355205353373736)))) (node (node (node (lf 106501) (lf 1941675) (lf 112161729380396) (lf 106501)) (node (lf 158331889221656) (lf 8389566565) (lf 102260353384506) (lf 158331889221656)) (node (lf 33539064438813) (lf 3375389) (lf 136354877866086) (lf 33539064438813)) (node (lf 12544308436063486623764) (lf 3408255) (lf 6936768489915630878746) (lf 12544308436063486623764))) (node (node (lf 1646725) (lf 16175177901) (lf 1035922480751755308) (lf 1646725)) (node (lf 3959775243) (lf 16712130791) (lf 1026922976333479994) (lf 3959775243)) (node (lf 13356277955) (lf 3490125) (lf 1117004865827717196) (lf 13356277955)) (node (lf 16913244364) (lf 15301910628) (lf 16913244364) (lf 16913244364))) (node (node (lf 14027202705) (lf 16175194287) (lf 95663283617838) (lf 14027202705)) (node (lf 8707709974640019669132) (lf 2072827) (lf 704590) (lf 8707709974640019669132)) (node (lf 14027399365) (lf 3514795) (lf 6040502356) (lf 14027399365)) (node (lf 9003074083391570215076) (lf 12482723868) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12416393365) (lf 958547) (lf 1026916381008625710) (lf 12416393365)) (node (lf 134153036398740) (lf 1720444884832141374) (lf 15301640278) (lf 134153036398740)) (node (lf 8707854107422429315212) (lf 3359091) (lf 131949851967578) (lf 8707854107422429315212)) (node (lf 136904835915977) (lf 112158642372636) (lf 136904835915977) (lf 136904835915977)))) (node (node (node (lf 1220741) (lf 8389533805) (lf 11543461932) (lf 1220741)) (node (lf 8412490009117514285188) (lf 16712114405) (lf 1116994970222968890) (lf 8412490009117514285188)) (node (lf 12685107373) (lf 3457325) (lf 138554572243056) (lf 12685107373)) (node (lf 103367511405016791359471638) (lf 3539327) (lf 990899681972748336) (lf 103367511405016791359471638))) (node (node (lf 11476770955) (lf 16980484269) (lf 11677581358) (lf 11476770955)) (node (lf 12550758539) (lf 13872496543863466164312) (lf 1026922978078392378) (lf 12550758539)) (node (lf 918844288368394372) (lf 3375445) (lf 8456405070) (lf 918844288368394372)) (node (lf 1810593) (lf 16912523388) (lf 1810593) (lf 1810593))) (node (node (lf 1220629) (lf 62129722695761) (lf 95663283666990) (lf 1220629)) (node (lf 8781505959783715651726) (lf 14020088513050675347516) (lf 16643981390) (lf 8781505959783715651726)) (node (lf 1663051) (lf 3457381) (lf 131948912263252) (lf 1663051)) (node (lf 9076870068535266394278) (lf 639004) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 50029725442067) (lf 974899) (lf 12482953274) (lf 50029725442067)) (node (lf 2039993) (lf 17249050873) (lf 1032278) (lf 2039993)) (node (lf 12322920480632667160590) (lf 3375481) (lf 140752723509296) (lf 12322920480632667160590)) (node (lf 893027) (lf 5772050460) (lf 893027) (lf 893027)))) (node (node (node (lf 188423) (lf 7315693645) (lf 136350985551916) (lf 188423)) (node (lf 11342766245) (lf 2007269) (lf 102260621869114) (lf 11342766245)) (node (lf 138551150198956) (lf 3473723) (lf 16912466044) (lf 138551150198956)) (node (lf 16711885001) (lf 11543814188) (lf 16711885001) (lf 16711885001))) (node (node (lf 774698310208405636) (lf 7584211023) (lf 126455514972206) (lf 774698310208405636)) (node (lf 90673421238059478307651620) (lf 9445854497302812360888) (lf 13690896460) (lf 90673421238059478307651620)) (node (lf 47834057990211) (lf 3473751) (lf 136347495612494) (lf 47834057990211)) (node (lf 843875) (lf 138547391594580) (lf 843875) (lf 843875))) (node (node (lf 1237015) (lf 13577312605488510795824) (lf 95663552118830) (lf 1237015)) (node (lf 1080961229026328744) (lf 141304224522429) (lf 737364) (lf 1080961229026328744)) (node (lf 13758980291) (lf 3457387) (lf 131949851967572) (lf 13758980291)) (node (lf 66527500755045) (lf 15301640220) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 18143888236565) (lf 111830139851395718072385586) (lf 136351925076026) (lf 18143888236565)) (node (lf 94905178124558541550600218) (lf 3416479) (lf 16643981402) (lf 94905178124558541550600218)) (node (lf 62127843434513) (lf 3375485) (lf 7969786150348663422988) (lf 62127843434513)) (node (lf 909355) (lf 8456421404) (lf 909355) (lf 909355))))) (node (node (node (node (lf 1204357) (lf 1958125) (lf 783720901618548780) (lf 1204357)) (node (lf 33537319477261) (lf 8389599349) (lf 918836584605384762) (lf 33537319477261)) (node (lf 1126003273486385306) (lf 3195157) (lf 138553766936676) (lf 1126003273486385306)) (node (lf 6107603027) (lf 3506557) (lf 990899680093700116) (lf 6107603027))) (node (node (lf 1187973) (lf 16175177957) (lf 94566456410156) (lf 1187973)) (node (lf 3154485291) (lf 8523800679) (lf 1116994970223034426) (lf 3154485291)) (node (lf 12819325103) (lf 3342663) (lf 112158642438220) (lf 12819325103)) (node (lf 12765696388194831515674) (lf 1089620) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 9961448974183116652550) (lf 8523735087) (lf 918829987535618094) (lf 9961448974183116652550)) (node (lf 6936768500368374268044) (lf 1040507) (lf 136353133035596) (lf 6936768500368374268044)) (node (lf 7047094345) (lf 3490139) (lf 8456454222) (lf 7047094345)) (node (lf 9003074085041039229124) (lf 1135043454465704056) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 2214797333) (lf 9445818463007429755056) (lf 1135002771931217966) (lf 2214797333)) (node (lf 134153036562596) (lf 9335178535360133824700) (lf 16912449620) (lf 134153036562596)) (node (lf 12249124497688531337228) (lf 3408241) (lf 131949851967574) (lf 12249124497688531337228)) (node (lf 132506789404901) (lf 1032220) (lf 132506789404901) (lf 132506789404901)))) (node (node (node (lf 172037) (lf 1958091) (lf 11543363628) (lf 172037)) (node (lf 11208532131) (lf 8389566549) (lf 102260621819962) (lf 11208532131)) (node (lf 68723570860077) (lf 3440925) (lf 138553901154406) (lf 68723570860077)) (node (lf 12544308434414017740820) (lf 3441023) (lf 990899680496353306) (lf 12544308434414017740820))) (node (node (lf 1384593) (lf 16980484325) (lf 837765193437495342) (lf 1384593)) (node (lf 11745468587) (lf 2040055) (lf 1080966172667232314) (lf 11745468587)) (node (lf 14161600707) (lf 3440975) (lf 5772050510) (lf 14161600707)) (node (lf 1810649) (lf 15436128358) (lf 1810649) (lf 1810649))) (node (node (lf 1812111379) (lf 16040911023) (lf 95663552053294) (lf 1812111379)) (node (lf 8707709976289488437388) (lf 2056379) (lf 737358) (lf 8707709976289488437388)) (node (lf 15638012101) (lf 3375461) (lf 136347495612500) (lf 15638012101)) (node (lf 108203214782563847118798918) (lf 102259816349724) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14564139161) (lf 958515) (lf 1116988373556199470) (lf 14564139161)) (node (lf 135252682408102) (lf 1720444884832075838) (lf 16107044950) (lf 135252682408102)) (node (lf 8707854109071898083468) (lf 3391859) (lf 140752723214348) (lf 8707854109071898083468)) (node (lf 136905372803301) (lf 5637783580) (lf 136905372803301) (lf 136905372803301)))) (node (node (node (lf 1351813) (lf 7584194637) (lf 125355869110316) (lf 1351813)) (node (lf 1368103) (lf 2040053) (lf 1135009369000886330) (lf 1368103)) (node (lf 16980091067) (lf 3359035) (lf 16107159664) (lf 16980091067)) (node (lf 12618104419007622332438) (lf 1089564) (lf 990906280384790596) (lf 12618104419007622332438))) (node (node (lf 13624254603) (lf 15906480301) (lf 11677630510) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 13872496543863466164280) (lf 1080966173606936634) (lf 6862972516324592599178)) (node (lf 1026930679425286276) (lf 3424597) (lf 6040502350) (lf 1026930679425286276)) (node (lf 1777873) (lf 1032197) (lf 1777873) (lf 1777873))) (node (node (lf 46731190542357) (lf 62129454063665) (lf 95663552102446) (lf 46731190542357)) (node (lf 1450033) (lf 1711436586065756220) (lf 16912449614) (lf 1450033)) (node (lf 5302231115) (lf 3424615) (lf 136347495645268) (lf 5302231115)) (node (lf 9076870067985174806694) (lf 688156) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 32437539397643) (lf 811091) (lf 12482986042) (lf 32437539397643)) (node (lf 16711622809) (lf 17249050865) (lf 15301640282) (lf 16711622809)) (node (lf 1712209) (lf 3424633) (lf 6493947545257412608012) (lf 1712209)) (node (lf 893003) (lf 8456405020) (lf 893003) (lf 893003)))) (node (node (node (lf 581639) (lf 7315693613) (lf 11543756844) (lf 581639)) (node (lf 15637749927) (lf 2023543) (lf 102263037788218) (lf 15637749927)) (node (lf 1564735) (lf 3506491) (lf 112155823816780) (lf 1564735)) (node (lf 136354006106264) (lf 1135001673023848492) (lf 136354006106264) (lf 136354006106264))) (node (node (lf 918813498284261508) (lf 7584210991) (lf 136351119769646) (lf 918813498284261508)) (node (lf 90673421184014633310388236) (lf 9445854497302812229816) (lf 13690912844) (lf 90673421184014633310388236)) (node (lf 56630687948871) (lf 3359067) (lf 8456421454) (lf 56630687948871)) (node (lf 1876195) (lf 138547391594582) (lf 1876195) (lf 1876195))) (node (node (lf 1252013892092182534) (lf 9445818464107210014928) (lf 95665968037934) (lf 1252013892092182534)) (node (lf 1080961229026328720) (lf 9445872513900345131228) (lf 15301640276) (lf 1080961229026328720)) (node (lf 1679437) (lf 3506539) (lf 131948912263254) (lf 1679437)) (node (lf 66528037642343) (lf 15435874332) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 18143888236557) (lf 2023669) (lf 138550948364346) (lf 18143888236557)) (node (lf 94905178115550791936065562) (lf 3514795) (lf 16912449626) (lf 94905178115550791936065562)) (node (lf 12396716465226405969936) (lf 3391869) (lf 990899679556829196) (lf 12396716465226405969936)) (node (lf 811083) (lf 125352782102556) (lf 811083) (lf 811083))))) (node (node (node (node (lf 1335429) (lf 1941731) (lf 102266124582956) (lf 1335429)) (node (lf 10478020865789331144716) (lf 8121131109) (lf 918836587021303866) (lf 10478020865789331144716)) (node (lf 1126004372998013082) (lf 3277079) (lf 15301853284) (lf 1126004372998013082)) (node (lf 6107619411) (lf 3359103) (lf 1153029266679037972) (lf 6107619411))) (node (node (lf 1253509) (lf 16980517101) (lf 1080958476085837868) (lf 1253509)) (node (lf 3959791659) (lf 8523800663) (lf 1135009369000951866) (lf 3959791659)) (node (lf 1564847) (lf 3375437) (lf 1035940071327088716) (lf 1564847)) (node (lf 12765696388194831515674) (lf 1106004) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 11745239183) (lf 7449731119) (lf 918829989951537198) (lf 11745239183)) (node (lf 8707709976289488486564) (lf 1007707) (lf 13691240524) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 3539291) (lf 126452293746766) (lf 13490512069)) (node (lf 9003074085041039229092) (lf 11543085084) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5973155865) (lf 974965) (lf 95665968070702) (lf 5973155865)) (node (lf 134153036562580) (lf 1720444884832141422) (lf 1032276) (lf 134153036562580)) (node (lf 8117504253868195217548) (lf 3457393) (lf 138546921832534) (lf 8117504253868195217548)) (node (lf 136904835916005) (lf 112155421147164) (lf 136904835916005) (lf 136904835916005)))) (node (node (node (lf 565253) (lf 9224444023323630321834) (lf 11543412780) (lf 565253)) (node (lf 1351717) (lf 7852564565) (lf 1026922976333381690) (lf 1351717)) (node (lf 68723570860061) (lf 3211553) (lf 15436071014) (lf 68723570860061)) (node (lf 12618104419557713788998) (lf 3473791) (lf 1153029267081691162) (lf 12618104419557713788998))) (node (node (lf 7379454317793767374980) (lf 15906676909) (lf 837765196658720814) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 2023655) (lf 1116994970223067194) (lf 12550774955)) (node (lf 1613893) (lf 3457359) (lf 6040485966) (lf 1613893)) (node (lf 1810641) (lf 16107217008) (lf 1810641) (lf 1810641))) (node (node (lf 10134659219) (lf 1974385) (lf 1116988373153202222) (lf 10134659219)) (node (lf 25841409253391) (lf 2072701) (lf 15301640270) (lf 25841409253391)) (node (lf 14564335817) (lf 3391845) (lf 8456421460) (lf 14564335817)) (node (lf 108203214782563297027211302) (lf 102260353220636) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1269787) (lf 974947) (lf 12482887738) (lf 1269787)) (node (lf 135252682408086) (lf 14093884496544902529086) (lf 16643981398) (lf 135252682408086)) (node (lf 12322920481182758551622) (lf 3424627) (lf 972865487086747680) (lf 12322920481182758551622)) (node (lf 136905372803273) (lf 5772001308) (lf 136905372803273) (lf 136905372803273)))) (node (node (node (lf 1613957) (lf 7584194605) (lf 126455380754476) (lf 1613957)) (node (lf 15503581351) (lf 16980549861) (lf 102263037739066) (lf 15503581351)) (node (lf 139100906021037) (lf 3391803) (lf 138555109113976) (lf 139100906021037)) (node (lf 1777753) (lf 138547391594524) (lf 1777753) (lf 1777753))) (node (node (lf 1155085) (lf 7584211047) (lf 11677646894) (lf 1155085)) (node (lf 1417261) (lf 13872496543863466033208) (lf 1116994970625966138) (lf 1417261)) (node (lf 1026932878649892996) (lf 3473749) (lf 125351037157454) (lf 1026932878649892996)) (node (lf 2105553) (lf 1089662) (lf 2105553) (lf 2105553))) (node (node (lf 10182728842672787832836) (lf 13577312605488510992464) (lf 1080959575597416494) (lf 10182728842672787832836)) (node (lf 62125695688749) (lf 1711436586065690684) (lf 1032270) (lf 62125695688749)) (node (lf 6107537483) (lf 3457383) (lf 8456454228) (lf 6107537483)) (node (lf 1908841) (lf 704540) (lf 1908841) (lf 1908841))) (node (node (lf 50031738724379) (lf 811059) (lf 126456320278586) (lf 50031738724379)) (node (lf 34638576115755) (lf 17249018097) (lf 15435874394) (lf 34638576115755)) (node (lf 62127843434573) (lf 3449251) (lf 6493974566855176880140) (lf 62127843434573)) (node (lf 892971) (lf 131948912230428) (lf 892971) (lf 892971)))) (node (node (node (lf 1368199) (lf 8389501005) (lf 94566456344620) (lf 1368199)) (node (lf 12416589993) (lf 8523817079) (lf 102260621885498) (lf 12416589993)) (node (lf 69823216705583) (lf 3522875) (lf 112155958034508) (lf 69823216705583)) (node (lf 1558312547387064394) (lf 11678031918) (lf 1558312547387064394) (lf 1558312547387064394))) (node (node (lf 918828891447050372) (lf 8523735143) (lf 138550143057966) (lf 918828891447050372)) (node (lf 90673421238059478307651596) (lf 9445854497302006923448) (lf 13690945612) (lf 90673421238059478307651596)) (node (lf 98531217785703672605851654) (lf 3391835) (lf 125351037190222) (lf 98531217785703672605851654)) (node (lf 1892579) (lf 126452763508826) (lf 1892579) (lf 1892579))) (node (node (lf 1253527) (lf 9445818464107210014896) (lf 1026916379263713326) (lf 1253527)) (node (lf 1080961229026295952) (lf 9445872513900345131196) (lf 15435874388) (lf 1080961229026295952)) (node (lf 12249124497688531386436) (lf 3539307) (lf 136347495645270) (lf 12249124497688531386436)) (node (lf 62129454243881) (lf 16107044892) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 33537319477275) (lf 2007267) (lf 12483280954) (lf 33537319477275)) (node (lf 94905178124557991190806554) (lf 3383707) (lf 1032282) (lf 94905178124557991190806554)) (node (lf 16174948557) (lf 3416479) (lf 1153029266142167052) (lf 16174948557)) (node (lf 811051) (lf 126452293746716) (lf 811051) (lf 811051))))))
set_option maxRecDepth 524288 in
private def p11247 : Prog := (q (q (ReplayFast.packedGroup 6 0xd0a16bc2f503d50abe1b082fd070a0b5a140c2af05010396184838e80b303ac072806b00b10c96192836486c707840e043098642096217cc2ad01e603ba104c363018505b611785d682cf05b41048166849b0be4184420d840a08340b4404f809e01620e9c2af049a025c0e945f784660a6417245f580a20162139c5990b5a09ca2f9c2c90be60c6e191831b071e09ca2f9c26f04ee165c2f8c59f01f10cc615680ec8407080c19845ef830e060c2ab45ed863e0e322f5c1110bd3088416b45e7848a165a2f2c299022a0b7c10581048bc70a1416a45e182220dfe146837e857b0ab415e45df84660b7a2e6c1970b990af614a82bc8bbb0a6416f453181e203ba069c0ad01a50e4e04880ea834705641238172834306840d1818502b214c20fec29b0725067e0fe819e83f701dc0fd45db833206422ecc1990311175e04881bc8bab040c17545c38306170a2e9c091045e072a2e7c29f050a07d22cec21905160b420fcc0af0b4101ee0c2807a83eb16740cf81f503f20b441b580c280f70a3403d859d033e0e2c2e745d18b32067c2e7c1f9018517360eb82b88b97075c09c81d08b930dac169412b825605022e3c287030e06642dd41eb83520c020cdc19b03d60ae22e2c5b5033d0dd614683748b8706640c745bd845a0a5c16e4377845a0dda2ddc13106bd166e14381db056916360c78339068116160ed835984360d621afc35f06790e4e04880e487130e2c2da833c80cb0194169437f84420b4a03dc5b505f601ea1bbc2970b490c0611882dc857f0aa41c7838d062a0ce4180818f03ae065c15f4375843e0b421b7c5bb01f50da60ab819e86cf0a4415d436182b2067a1afc189060a0d021acc13103810d3e05480fe86930664159433d82ae166a0d3c2c9034d022e163808a83e70b0c0f9432783760c9a18cc157063107ee16481fa80f70b0c2de404d80f6013219ac2a907110c060dd8300839b0b141b740fb859203ea0e0c1b9038101760dd81cc808b006c02e40198032011209fc01d027d0bae16282ea864b0dfc1a7400186c20002191c36906790c861b48366863f0ddc1ba430586ee0cd217cc3210649080e1a4835882c70d7c101400185f2000201bc13104360a3c0b180370196023c0e142e3823e0914162807701520c12170c31f06460e4c2cb4107858a041a07cc2c901f103fe16480fe81fb0b2407e42d185860b4216bc2c305ad068e16381a2833f0b1c0cf41a1858e06820d2c2c70349070e0dc81c280cf02b4033403b809200ea166c2cb05c5026e12185ae811b026c0464141804205020eac2cb05c100fe008803e807b004401e4059802601620e3c1bf03a906f60de81c683a706fc0e941d1837e0742099c017026504d600b8134826f005c09b4105859a04120e4c1bd0391072e0de81ca85cb0b2c17242df85960b7a16ec2cb05b9071611281c4819308ac06442c1852607b415c42bf857e09f416040f5826216142c680810af9017e15680f500be03ba1a6c59906990ba616182e88b830a2c10c82d385860b4a189c369062516fe0ac859a85ab0b0c16a437183d2092412f436f830e0682174c2d300af015c174432f86d20cba0b5c16b07450326008801501b202b40644355852a004c00a80f301d107160de81c4865b0d541bb832c838b0a4c0f681c486a70da41a94301847e0732011c3710602008a1a8c35106ee0e021b6c13d098109ee1bf836d04f50d2e1bb836f04f50af607982bc864f0aa40c7832703990d1607982ba85df01b401741fb854e061c0d0834506960c741c880fb03f60bba033c0d90496034a030c06100ce06422dec59b051a07d416841a781f6069c1c3c31f06460d1a19cc37706710c66164807706310d5e191831e862b0da41ab42e9870e0c54139c2c505d209cc07c45bb8b5a0dea1aec1bb06b916c6152823f01850e2609e81cc85db040c176437d807204c40b1435b830e064219fc23901850cf61ad820285f70bec1be42ff87120cf2176c2c7034606840fc85b0820f090c176410385860e1c1c582ff05f60dec19f810281630b340584103834606840fa826b05a10406091810681bb0b3408040db859a048c081402d81ba00b406d41cf8376073a17ec2fd068916e616285b705a2168e1bd82ff067a0e1c2d145b782b2090c162826704d6030c2d5819e8b6b0dfc19f45b3818616ae2d5833e8b6309c40614107859a041a2d7c2a701850ca61b4832885c706a411882e286c716641b145a78472165e16282e886f306f414b822d038d0dae02b838686bb04f40e7432786ae0da419d430f84060d0c1b4835a8203048c08043058b4e0bba173c183031d030e16282e68117067c0b0833d07120c9a032c33d00af0e241bd403b8022030c01d404d80ca013402b808b060a0de41874093855e165a046c08d01250c6607e827903490b66165822d052e0b7a0fbc151005d07ce0f982d906f60bfc18a836b01f207fc13d41f383e607dc13d80f906de0ddc18c40c1818208040b1432b8656080c17e835c8b5b0e2418a45ab85f60e2a060c223018116a6162811f048a02a417685a78b3e03ea2d2c1bd0389168e162824302b20b9c138819e8b430b34080459f87160c5e1bf8316818300e406040b1816204022cec2c5067a0cfc17f82fb06f60e2c16881f105cd166e1638185033d16661c483868b2f06fc126809703a9) (q (ReplayFast.packedGroup 6 0x646071829f04fa0d84175811d0186090c03d80ed03220e042ce4191832214d21b0c0ed06c209f217fc2ff0ba109f614c80e309ca13c4076827d09aa066409085130306090c06583650a1910b62df85ab0a610d9612485ca85db0d842d8429b84860914216429586c2030a143c15506c906460718199030606420e7c239048a115a090c29f067e17b414340e3853603b4090850501c60a542ce837b05fe13ec03b82ec81c7073c14d812101da16741bd8599052a038c2d8850a81c7038c14d812101da16741bd8599052a10f412280c3054e13ba195c2a707f100de0ab82430b7e00dc1a1431b82620caa0e7c29508f5071e05481c6815f02bc08980dc812b0b1412181550635016e02d8095039e06521b0c3610715141614a83e08a070a9c03d429b852a0a6428b418180960602090c2950a3103b614a829b0a060a6c28284dc81c704842bc80e301d9172e04d85cb071903b613e80ec8a0b18dc14f8505053618e202bc2450152047c0878057069518e603d84f48c6f0a6c2834191850609f419c831f032106f60de81cc8c6b0564318450585320a6c282423d847608f4228463389f6078427a463184860812312c2390409022e111803901150d8617d859c83930a7c0614105852617b42d740b385220b7201fc1d7039100c601f8031016604121acc18706c107fe11481fe86970a3431242d1854e0b42180c28f06b10836085851b02d30bbc20e415b8a1a0bbc20b403582fe05a40b3820d02b600d42eb41ff82fe09820f5c341068e0d2c1ab81ff01f9064e14c8300803b0a640f5401b803a006c0c9462f860a0c7c0b241cb845a072a195c1550655188e09781d706ed109e177842684bf08ac125825e8c2308e412b417b82f605ba2fcc21f0c210d960dc821b06470b2412280a90645075614c81d4850f0a1c1b243898712165a2d0c62305a10bbe11982ee8adf077419a42d18486165a026c04d0add062e14d816585120592075c2890315016610982d080a303ac0288058839f073c19d420b822a168410585f88c0b0b2405381550c0916161448584867f0a7c19f462d839a18ae2d585ae8c5308e42d7419f858e030c1c6819f0715182608580a7042e1822313c11d0bfd184e2cf85fe82cb060c3094149807204c410e835306520c4c1ac8165017e075c0ba8148861f0c3c2e441c782b2071a0b8c17502e1169611285a48a63090c06142b7823e179a0c8c1910a620ada1b7c36f05a9189608782d48b970a8c0cc818306720c7c0c785cb0525181e00a801301d5040601f80310166040201bc32906a606e410d8607006d16ce2d9833c869b17fc1a68348833f0d2c2da819e84f70b2418b827a8c4716ac1b0462180ee069a30fc31701f109ee07c827a8bb304bc2ec453180b614c20a5c14b026d1876097814683f3045c0fc45f780b60642195c32b0bed072e00b80150395166e0c2859a8317060c0c5414d8306053230dc32902bd18660dd824102b20c8a30bc1e503a5184e0cc82930c260622304c60901f9182e14682c30306182a07cc1ff04ee03e230ac1310bed184e0eb812f0b49074615581d08c23055419141c7848e0c8a0c6c0770b91008600f8021038d003e006800f0319182e0dd860a8c1f05dc2fb4307862a0cd2000c001060d18360dd8241064517161c380fa85270a2414945ad851217121b1c1830bb10d26098836281db025c076432580ee162a100c2ff0b5a0802149c2a3069104ce11d81e1042204c40bb8363064a095a01ec2930b1500260488133001200f2305c2a9069503fe0c2823d01520b2410a858b0bb609bc13b80fe831706640c5460781460c8a07fc2c906820d1c1a5835703fe03fa2edc1570c0d031600a80110189053615185da8267051c0b6814d02650e4e14d83928c1309dc19140bf8072088c05f4607861e162a302c2230645180e0578113020917d608981f88b9306142c8c1590349070e14781310386162e0c281570349070e18481c283830a3c10881e1030a04c40ab81c1061206922c4c23d04b101f603e85908af3049405845778b12020c2bb407d8af201f42c545c58546066415b454d830a06920e7c315039d0c6614f82a70a99058e0ab816306460d5c1a18318840b16bc0c385c5071500c6018803e80c706a4031414981aa0812072c239042217fc0f080e48283024c0e98149028116ee2e485968117055c04540cd853e03321afc18506bd166e14785ba809b0034026419b8556066a150c2a10b3504d608a813486c708441b1433181e60cc219ac2410669174e17985f4828f0a6c2e9412b828e04aa046c01501190bbe08c85dc85270e1c07e41bd8b56165a04fc09f05dd018e11882e48047006c031802281430a4c0de404981420122300c21f02ae057a2fbc15502bd17d614881ea83ef079c0e941db845a180209ac5a10532082c17240cd850a098a065c13d03b60c9a062c0c50416033201ac14d026900ce0198035041d031e08c85f68093012c0fb403d818e032c024803c81df005400880ca80d3039c077804f80d2013a035c06b0be9080607e82010349097e06c825e8c030a5c17245ff84720a7c2cb416d853605b21b1c28706c517f612481e904b917ee11385f9822a17720fac2a7030e07d2132c2fd0722026a131c5c901850816132820504c5175e114817f04b90cd60dd833486cb0784159430986a6) (ReplayFast.packedGroup 6 0xa2c21081e70aa1025e087811d023e025c04d838b05f60694146828b086a07dc26e40978866025c19841e78122079a0f1c2a700ee17520d2c34b049a13820bec4890a06123202dc2a90662016c17c40d981b20692013c13d004d036616481ea808f01dc1384003824e0364023800281f7047c30980fa828b05140f1820302f9045e08b8294840f0b442cf80fa8403026c1b5834a83ff04f40c841e5847218b20f0c28d04c5034e23c807709f1000e056825f0496000a023c24b008e034a0e5c5b70b460b520e3c2c70c3100561138014810f085c04340ed84f203b201bc2c5006d009e120802681a30b1c174409d84fe0272001c00301a1070e104825a837f05dc1e94029812200a20dec3c701ae0f220dbc239046d05ae156816a833b05dc0bd4191830e16341ac417b871e057e10a83210652057c311825681fb038c0df8280802b0aac00a40c9814e0322022c177011500060008044817f01dc07e83870399027610382dc803f00e410b80a702ae0c9403b8343068e0ca4189835702c202fc12880808007007c04e8002800f042c003416d80ee18b2003c0a70446001a046c331011a00a20b5c0e3068903ee054811f01f5059e17a85fa805303cc014403d800e09dc01e416385fe0dea0a9c1e50b49053e0ab86248293130c06b8430827300ac2e6859a80db0d0c1a3802186ae020200ac29103d20dc42fe802106ce0ae40a7806d00290486155806703d204e415c8197031d044e2e285c8809301dc02440c184460c4c19480390181021e06b8588801b07b40b6400b8016003403b81130242021a09fc23f027a0c9a090c30d030a0c14007411384da09ac005800d00ee021c100830a805f0a9c2d04003800600ba086c24501d101a60718068820b086c30a40f584720412074c2a70379039e16381c681ab043c106401782ee005a062c245043102e61448362816f086c0e140b5847208f2050c0e301cd027e147814881030b243044035845200d203cc2c70bb50026117800880cb08ec0bd405d858617e2028c0e300a1012e10a860e8093043c1b7402b867a0c24180402981c603a2013c05d065a05ba012c285051a155200bc155047605ba00ac0030096012404f82ba802708940f680a080230a34032854c8007000c1db4007858e058a002c11f01521882001c355076200141c783210006044c0e580f5048a0ebc1d5821103c2096406b80c50735001607a82450b5e0ea2001c07907660204001810d03960eac10e822701ea02941228027004a004400b8029005607fc08a82db072a0e8408f85f305c2054c009816a800704340e583ab043a089c165812101aa03d405280b7048a00140088003000e005405c81ff022a02d41d0811f04e617cc1b9815306aa083c1d8813f049203c415083ac8243020407a810d014a0914071811303fe04541ca83a1023e09cc18880bf05ae0e8a086c10d03fd037e113829101bd043603c810d0765044e03c83b2821b04641cd40df85e20b7a062c005004a00a408c80df018903d6002839e81df047c07740678492019a077c0a905050326086826680f30d2403c800504f901e61aa81ff027e044c08480f107620e6c1bf8381063e16b41d4405986d60162002c3550009004e0088017026200e4009857e807f088c1be4005869201e41db800507620a7c176807b007e075c0e983be807f0edc00283b1053e00fc1c0831f050a0ad4078813e80f30edc01f837b0b3216c401f837b0b3201e40648617075903261d883b7007e0dec2cc81c9077100fe002803f04420ec414282d3010304240ff4079876e0ec419f83ae807f0e6c06483af015a0edc00283b10472084c01f80ef0212033201fc349000a0ec411a822f075606441d14005876600141d18011002e06a400e81b702cd0016002803e80270b6c2be4005805600140138029004a0b82002c1ff022a0014001807903960e541d580130022005c09880f505b6004c00880170b0e15fc040858e807f0f141dd835d033a0eec1e2828906b60edc14f8015002e03241e1833f02420e341e0831f045e00fc159435b86b60e720cec3c5077606741aec199077906761ae8027002200ac0ce858086bb00440d681b10b050d6e01c839686a3055c10242af830e0aba1a4c027004a00a401582e081670bcc05941cb852e072a0ffc0e30c0d00ce01981fe863b11fc1a4851a846f08dc11d8546817315c42b980b90ad901061258040861f0a7c21642eb82ae056425c42e98376090417542e5842616e2130c43901ae104a0f3c22f03ce0282115c1870b9d07460f384768393090c0e4417182b20812033c1e903a1010611580d900ce0984020817085c30e941d3802e852b08cc1724283848a099a138c1870b2107f615481fc83e709d4134826f04ee07ca133c2e904ce09b42f842678b2e099c174424d84260b4a01dc10d0442029c18e838500ee0b4c13680fc806700cc01d41fd84820d72035c1130c060e4c03581fc843309e4138811f05c20d3a09fc0e3002a004c07440ed831e0d6c09f824d0089032e12080ca81c7038c273829501da0864071828306a20c3c26b85bf05fa0e1416985e1021e1074057847e86a3038c1f24349821e0f92187c0e309fd0bae0ac830e85330a8c2e142958532038c28d427d87420e7c02b839483230d241a8837481c703b4071827d03220a7c14a82430991))) (q (q (ReplayFast.packedGroup 6 0x47c0c182d103f60e3c1c5831701f2008c29582ef0c0a10a2011c11f05a20e3c122829100460a1c302842705de10540f6816a80470e3419c82a70a52048407980230a4d006e08f80a90076006c291854b02aa01dc06281a68037047c0fd84da801f047c18c803b012a01dc06285a080030a2414f811f030600940cc82d100ea01c41c6838b060a0ce413d80eb001e0a640a6801b01c2015409d80008077047c297803b0a59010e17a82f30a22047c14f85e7071616d406981a109f100be17a8514804302d40178021088202d402c4021808606a401040438ba6016c02b8077008601a202bc5d30462010c08f80a904e60ccc1b9805709d20a4c07181650c65016e2e9831909b60b8c021c10901c6018a017c043005e016c228845d088e11b4233845902ee17bc14481990116171c1af84050c3a11aa02dc0b5011a016c0338157064a0d0c17e8329072201e40bb8105067e057c23440798c52112a033c463089a04cc0aa8177039205ec22f405b889211542298155040900be05a82c9015200bc263821509ae13fc273805b02aa05dc0c6815f068500be05480b5023e019c0178215010601e408f84fb099a025c2ff81550339020e10a811f063213242d3815502ee020a03cc07701fe09a403c4097842a047c04b815502ee020c2ff82d10abd020e08f838f07160ca4191831702c209dc041834e812f150c1a6853e812b0bbc210402f823e12ec25f84b9097a0614017406981f6047c054810d022614ea021c0b505e6010c06a806908a21174223846702ee17bc04582ef080901a605484c7042a00f627f84e700ee00f2021c04300d10236222816d088501a621c8431086610d40c2817701160bbc2014043852202d408f80670212042c2ef840b081e104c021841080cf047c054805f000a0a9c16880ef0716085430f809480bf039c265405b898e135c273850702ee06e418d402189ae13cc27f807702b2011c0638343068e008420e4059887210cc02c843680af16a403b84fa809f02a408f85f2809309a402e4043854e0e2201dc0770219004614f82a709490036008800d0076146c27e8043092a05641218205094d010e27e84f109aa0994023403b849600ec02184b10952125c1ac834305fa0ca41c2831d0b8201a425984b7044a07b40e282f70bae0974097848702ea1802021c47508e608ac23d82f7000500ee024804309e6049c087804f09ae05641ac834305fa0cbc1c2803b0006146420e8285008207c4169404f85ee016a024c4ff0087010c08780490396132a024c077021e08ac0e682fd070a00ec2e081cb09a6103426782f703da097a021c4cd021e01240218003824e0be40b5805f009e07b40f780030119012608782f700850036006847d001a146c02484f1054e135402382fd07220adc21f40498ac2119415380cd056d0036006804900ae12c42548497096e0c74034405788ea015c252829f00f6126202bc29b045605c424940498092015c02d84f280bb09d4137827701b1016e087818709ae0d641a082fd060a0e1401d85c10a320a1420e8507028e1764273405789fe012608780570396016c29d844b050a02a408f804880b7043c153822b05c6113a02bc4cd021e010e05584fa801b004412782b1001a015c21784b10952125c123815906b20d0c17e832f062a0e1418e85c109660714095806708ee06ec09e833503fa068c0b78099019e010c02e814480af0034239800d05360322006c05709e6135c08784ff008e0bf41c2803b0b821074006850680af043c02d80970396116c02b854a800b13a421b84d902b206140024097812e112a02dc0f7054e043c17b805b045205fc2fe816b057a075c0cb811b087207fc21d411b854e0adc171838f060e13da02dc2a7021e03bc10f816b03d2016c054811f03e6025207bc10f01cd03be25f82e30861039e15384cd05c610ca04fc131013e0cdc05c40c386a6146426b850f017206ec1208585025e181428381470839019603284ce815707241b585e2812f015c2964065844a062a02dc243021e087c21a843b051a06ec169838307020dec02e860b0b3203dc1684025823e081a011c13d057d00460128010803304f412082a90376061c0ac804706860d041978315067205cc0b78065066a063c0ca825302f2077c01180e7038e0c0c0558018804b009402d851a80d30d6417e83850bc5016e012851508fe043c0be4025804a030a02cc62b008d00a62d5833e804b025c01480250a220a140fa85410ad2026c09e838d06720a642a94025836e016410982a7021e05b401282628053016404b802909a2090c034812709f2061c02d850880d3090c0b6855300ae1182014c2ad021e0a9c0db821302da03bc0f0812701e60be4034804f023600a4131828d051615420f0c2a703c211520d2c4f700b704f402d4097812e00460d284a90ac601dc29e81590ace043c2b282130022153a0d2c4f1034a15742518539021e072a0d2c213034a127c2dc848a834b043c26581cb09d1025e04b851b063a14540bec4d704260abc27f4097812e030e23e82a70a2608e406180cd871616d426a804709f9025e04b805980b211e2064c5af02fa0e2c2da80c880b311bc238809b051a0162064c35908e9025e04b80c909c2080426840c9821e084c11c816d019a13ea04bc10f054e025c0f184f9042608e42dd80c9051a) (ReplayFast.packedGroup 6 0x5e00183e4800f000c00d81a9000e0b6c1f285790792091400b40078046006a001c01b000606c417740038002000c00d81a902ce04542638579005a00c4261840b0292001c03781e50979000e000801b0042009408a816701b6045403780510b16023c1a082fd016e0c1418f8391005213bc00180910bea14043138506800704542bc806f0b160d04182831f00520d0c1898051011e037420884ed0146088c01c8003017900a601485ad01d603c402980a0805314440f28518804b0bcc011c20b01121792010c01b022a15e40b3815709ce073c10284d8803f04242ee401d855a0b0409c83fc803706bc00283d9000a0f8c00281ab00360f540c285cf003a140c1fc401d836201ec152801d045217f41ee401d8a060fdc17283ee803700141f2401987da18d41f9401787b20f4400ac35107ad000e001841080270a7c1954011848a013a006c02b07b1001e003807c801700e42bd400984c213e2003c57700fe02142ba4005800e001428d84f10c6a1352002c0070002001426b84f306b20bf41c2859d0a0e01ac2f5841c800b001c00080090016103426581110009002e0ac81cb048604441028410801317d4301811d024a01bc0048103020d0026265810d0865001e27e84ff000e1334274809b07160bec20985e109b5001e0578000800b17a40c382a702c5000e06b8436800300040068003000a125c25a84a9093a00bc25881590b7e0d0c1a083050672001c25b80b9053204bc09e847701c600740a984870b8e12ca003c3290ba6037c2438109000e12cc0e28013025e023c06082ef0811001e01f8119081100160018001001a001400384710012122c18784a4801300340008003000a001c23886350922124c17a801d044e061424085c706d2123c1a082970c5d001e24f848d00220b2c2388183095a089c17a800703520b342de809d095e00d42558199019611dc1248032800f060c25784850512066404d838d060a0c7c0c482b3025e04c40eb83770955001623a84730ba6001c318846e8007000423f800d0002000c00280090916126425280290b7d002600882390b5e0e2c2da80090b7e11c2004c2390b5e0e2c2da838d063e0ce418281870912124c14481990b5a0a6414981cd0172067c03081430252077403980ec800f05640ab8480800b000423a40038ba6000c24b8487095212740bb84b10b7e0d0c194832f0096041400b812f000e12ca001c0050005001e09e81d106ed001611c85d305220bcc0038159040a126424185bf0b660d0c14e800502721282003c49f0472174c04d838f0652126c242815502ee001408284aa800708e42e9848b09020d442464001801a0b2c00080070006002401782ef003a135c00584ff031a0d0c1a0830509e6131c00780c280170b242ab854f084614940238159001e029c11183430c1a1562004c2cb09ae13fc27983b50032003c2874003800e000417985d305de0024005801b000601dc28a841d098e092c00a80a704460344287400385e6000c2b5401b8006156a005c0030a91002606a82ef0596002411d801b09fe01dc0c68159001601b401284248037155c2a784230a4a061c02240098a8a14cc290801f083d001e00080090036008426c84cb0486008c177801d09d201dc0ac841109de001c25e402385ea13b2010c0010012006c07182cf05960084121803700760bbc00e803d031a05641a083390086015411382df0212008c20d800f053204f40ad405580ee144420c80078512042c02e80068087131414c800f06d900f601d801d05de0b2c16484fb097e104c0aa800f014e088c27b813d0c1a0cec14c403b854e0b2c17a809b0a220e341c58199067216d41738047027a003c2b440378486015c177801d09b612ec207810b0047029c0038277017d008600d80e30992134411382f505ae0b7c1778109081a133426984b9014e01dc0e6809f06820c1418f806480370bcc00d80210046000c276402384860bcc1538183004601dc0c680e90682047419c82bd05f2065c2fb402385e6000c27c402185e6000c270401b85e6000c26840098002008c004803700420b2c04d838f07160c542da8047003500de11c80550995002607182cb046602b408c8063001200f4021803b097a13a401b84ea808708e4266807702da14ec28f81c10a6d00f602c80430a59008e16582f30ba60bbc011803d00b6042c02f84e9003e12f202fc183021608e409382bd02d6003c0cb81d7034a04fc00f84c080b7104c20883990032016a01ec4cd081a00f425c40238472132426c84db05d6103c03b802280b7003c20b405989b2026c1c7831509c615bc00784de80af0bd4270405582da1332021c51d029e14ba01ec10b003d00ee11c809b071e0e2c19485b5008e136c25f815502ee001408284f4804b0064007842a804701b4023402189d201dc0ac823909de104419f838f07160c5c040401b89f615bc27b800f8126050409680fc800b05dc0af400180021104219824300b100060108001005e007401780a909ae091c06a84c7007a088c0b44001804200040d485d3000a064c08f82f50a220a7c2f3838b0b6a13840c684f8800b06a426882f50325000601080430002042408582d9000a003c00d82ef0821006e08f82a703060b442d0838f097e0a1c27a400f89c2037c007400585de1032000c0430036017c0028001048a)) (q (ReplayFast.packedGroup 4 0x2ea000c1b1000e00041f2401585ea0f7c008c0010362001a005c0a50152101a001c0030016075408a80008017064c1e8801103aa038c005401181c60b7411383de801b06f41ef400b801a0f4c0df810907c20f9414f8155042a0724005838f00220c8430881d703ba005a006c00d000602ca008c1bd0792045c00883ca801b000c00a829105e608b40df83db02ba0f54098800d026e1652006c19b07ba0764006401585e608b41ed829107a605540df81b5002a05440cd82b907ba0f5c14e8018802b0f6c1ea815d0296093c0c083d90262085400a859280330764013401783a60f7200ac13102ae0cf4015834304aa186a009c003018d002e11c81c2800706cc0014009823e0f92003c1230269000e0d6800307b2006c00381670001001e00183d90006006c0d48001004a048c08a81f9020202c426d802d097e13ec209800909d2066400540038006006c0d48007002a005c00e80190042004c1f4830f07cd004e00982f5044e055c19e834306820bf4197830507220adc1e4812707a6090c020801f078e0f841eb8605033203ac026804880430f3c31a83cc803b0bd415e401787d60fd400b840105120fc41fd82a30b8e06641fe835f03220a5c097813d02a60ffa00bc2f50522007200ac003002e0f7c00d81a900060f4411c80030029) (ReplayFast.packedGroup 2 0x20f5c00183e507b2140c1ea400180020012001c3e30003000c000801107a9000600880010026005417a81b105e6001c16583e1079600341e480090015003600783dd03ba03d41eb400b878e17fc1c783210626085c1e4800d010e03940eb83db06f2076c04781090016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11247 : (runProg 5 (evenMask 217) (s11247,get4 s11247 0) p11247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h106 h111 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u112 (R u111 (R u79 Z2431 79) 111) 112)
  have u107 := (R u112 (R u111 (R u79 Z2434 79) 111) 112)
  have u103 := (R u112 (R u111 (R u79 Z2436 79) 111) 112)
  have u127 := (R u112 (R u111 (R u79 Z2437 79) 111) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s11247 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u53 Z2735 53),(R (R Z4902 u78 78) u127 127),(R u1 Z18 1)⟩,⟨Z657,(R u121 (R Z2945 u89 89) 121),(R Z5521 u103 103),Z657⟩,⟨(R Z1495 u89 89),Z3353,(R (R Z5639 u32 32) u96 96),(R Z1495 u89 89)⟩,⟨(R Z2079 u103 103),Z3876,(R Z6874 u46 46),(R Z2079 u103 103)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u53 Z2762 53),(R (R Z5149 u106 106) u109 109),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R u57 Z3001 57),(R Z5553 u107 107),(R u68 Z1015 68)⟩,⟨(R u91 Z1590 91),Z3613,(R (R Z5662 u103 103) u127 127),(R u91 Z1590 91)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z4370 u32 32) u96 96),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩⟩,⟨⟨Z281,(R u53 Z2818 53),(R (R (R Z5246 u32 32) u96 96) u127 127),Z281⟩,⟨Z1101,Z3104,(R (R Z5593 u32 32) u96 96),Z1101⟩,⟨(R (R Z1813 u103 103) u107 107),Z3737,(R (R Z5728 u103 103) u109 109),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2581,Z4686,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z554 4),Z2909,(R Z5288 u109 109),(R u4 Z554 4)⟩,⟨(R u57 Z1253 57),Z3207,(R (R (R Z5613 u32 32) u96 96) u106 106),(R u57 Z1253 57)⟩,⟨(R Z1948 u46 46),Z3823,(R (R Z5794 u107 107) u109 109),(R Z1948 u46 46)⟩,⟨Z2677,(R (R (R Z4835 u32 32) u78 78) u96 96),Z2677,Z2677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u117 Z2740 117),(R Z5114 u127 127),(R u65 Z30 65)⟩,⟨(R u111 (R u79 Z747 79) 111),(R u57 Z2949 57),(R (R Z5532 u103 103) u106 106),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1500,Z3430,(R (R Z5643 u32 32) u96 96),Z1500⟩,⟨(R Z2157 u46 46),Z3881,Z7295,(R Z2157 u46 46)⟩⟩,⟨⟨(R u68 Z166 68),(R u117 Z2782 117),(R Z5169 u109 109),(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),(R u57 Z3013 57),(R (R Z5558 u107 107) u127 127),(R u53 Z1038 53)⟩,⟨(R u1 Z1663 1),Z3675,(R Z5683 u109 109),(R u1 Z1663 1)⟩,⟨(R u112 Z2388 112),(R (R (R Z4434 u32 32) u96 96) u107 107),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u68 Z372 68),(R u117 Z2833 117),(R (R Z5258 u103 103) u106 106),(R u68 Z372 68)⟩,⟨Z1125,(R u57 (R u53 Z3123 53) 57),(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1125⟩,⟨(R u68 Z1854 68),Z3756,(R (R Z5749 u103 103) u127 127),(R u68 Z1854 68)⟩,⟨Z2609,(R (R (R Z4771 u32 32) u78 78) u96 96),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z574 68),(R u57 Z2916 57),Z5300,(R u68 Z574 68)⟩,⟨(R u90 (R Z1338 u89 89) 90),(R Z3233 u64 64),(R (R (R (R Z5617 u32 32) u96 96) u107 107) u109 109),(R u90 (R Z1338 u89 89) 90)⟩,⟨Z1974,Z3830,(R Z5828 u109 109),Z1974⟩,⟨Z2697,(R Z4846 u78 78),Z2697,Z2697⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u53 Z2754 53),(R (R (R Z5118 u32 32) u96 96) u107 107),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u90 Z908 90),(R u121 Z2973 121),(R Z5538 u103 103),(R u90 Z908 90)⟩,⟨Z1520,Z3527,(R (R Z5647 u32 32) u96 96),Z1520⟩,⟨(R Z2212 u47 47),Z3885,Z7424,(R Z2212 u47 47)⟩⟩,⟨⟨(R u65 Z206 65),(R u117 Z2787 117),(R (R Z5235 u32 32) u96 96),(R u65 Z206 65)⟩,⟨(R u117 Z1064 117),Z3052,(R (R Z5565 u109 109) u127 127),(R u117 Z1064 117)⟩,⟨Z1729,Z3694,(R (R Z5713 u103 103) u106 106),Z1729⟩,⟨(R u112 (R u111 Z2483 111) 112),(R (R Z4458 u32 32) u96 96),(R u112 (R u111 Z2483 111) 112),(R u112 (R u111 Z2483 111) 112)⟩⟩,⟨⟨(R u65 Z418 65),Z2869,(R (R Z5267 u103 103) u127 127),(R u65 Z418 65)⟩,⟨Z1177,(R (R Z3179 u46 46) u64 64),(R (R (R Z5604 u32 32) u96 96) u103 103),Z1177⟩,⟨(R u68 Z1863 68),Z3778,(R (R Z5762 u106 106) u109 109),(R u68 Z1863 68)⟩,⟨Z2660,(R (R (R Z4826 u32 32) u78 78) u96 96),Z2660,Z2660⟩⟩,⟨⟨Z605,(R u57 Z2921 57),(R (R (R Z5511 u32 32) u96 96) u106 106),Z605⟩,⟨Z1394,Z3301,(R (R (R Z5623 u32 32) u96 96) u107 107),Z1394⟩,⟨(R Z2001 u47 47),Z3854,(R Z6398 u64 64),(R Z2001 u47 47)⟩,⟨(R u53 Z2721 53),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u53 Z2758 53),(R (R Z5123 u32 32) u96 96),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),(R u121 (R u90 Z2979 90) 121),(R (R Z5542 u106 106) u107 107),(R u4 Z980 4)⟩,⟨(R u90 Z1544 90),Z3593,(R (R (R Z5651 u32 32) u96 96) u127 127),(R u90 Z1544 90)⟩,⟨Z2245,(R (R Z4137 u32 32) u96 96),Z2245,Z2245⟩⟩,⟨⟨Z248,(R u53 Z2808 53),(R (R (R Z5239 u32 32) u96 96) u109 109),Z248⟩,⟨Z1088,Z3099,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1088⟩,⟨Z1765,Z3719,(R (R Z5721 u103 103) u107 107),Z1765⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z4530 u103 103),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z2881 u64 64),(R (R Z5276 u106 106) u127 127),(R (R Z488 u78 78) u106 106)⟩,⟨Z1212,(R Z3183 u46 46),(R (R (R (R Z5608 u32 32) u96 96) u106 106) u107 107),Z1212⟩,⟨(R u53 Z1885 53),Z3799,(R (R Z5782 u106 106) u127 127),(R u53 Z1885 53)⟩,⟨Z2667,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z2667,Z2667⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R u57 Z2928 57),(R (R Z5517 u32 32) u96 96),(R (R Z650 u78 78) u109 109)⟩,⟨Z1469,Z3323,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1469⟩,⟨Z2036,Z3868,Z6819,Z2036⟩,⟨(R u53 Z2728 53),(R (R Z4873 u78 78) u107 107),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u53 Z2736 53),(R (R Z5060 u32 32) u96 96),(R u65 Z20 65)⟩,⟨Z660,Z2946,(R Z5523 u107 107),Z660⟩,⟨(R Z1496 u89 89),Z3385,(R (R Z5640 u32 32) u96 96),(R Z1496 u89 89)⟩,⟨(R u57 Z2086 57),Z3877,(R Z6877 u64 64),(R u57 Z2086 57)⟩⟩,⟨⟨(R u4 Z158 4),(R u53 Z2763 53),(R (R Z5156 u106 106) u127 127),(R u4 Z158 4)⟩,⟨Z1023,(R u57 Z3002 57),(R Z5555 u107 107),Z1023⟩,⟨(R u91 (R u79 Z1591 79) 91),Z3620,(R (R Z5663 u106 106) u107 107),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z4422 u32 32) u96 96),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩⟩,⟨⟨Z291,(R u53 Z2820 53),(R Z5249 u107 107),Z291⟩,⟨Z1116,(R u57 (R u53 Z3110 53) 57),(R (R Z5594 u32 32) u96 96),Z1116⟩,⟨(R u4 Z1828 4),Z3738,(R (R Z5729 u103 103) u109 109),(R u4 Z1828 4)⟩,⟨Z2585,Z4714,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z555 4),Z2910,(R Z5289 u109 109),(R u4 Z555 4)⟩,⟨(R u90 Z1327 90),Z3208,(R (R (R Z5614 u32 32) u96 96) u106 106),(R u90 Z1327 90)⟩,⟨(R Z1949 u46 46),Z3826,(R (R (R Z5795 u107 107) u109 109) u127 127),(R Z1949 u46 46)⟩,⟨Z2692,(R (R (R Z4836 u32 32) u78 78) u96 96),Z2692,Z2692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u117 Z2741 117),(R (R Z5115 u32 32) u96 96),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R (R Z781 u15 15) u32 32) u48 48),(R u57 Z2951 57),(R (R Z5533 u103 103) u107 107),(R (R (R Z781 u15 15) u32 32) u48 48)⟩,⟨Z1508,Z3451,(R (R Z5644 u32 32) u96 96),Z1508⟩,⟨(R Z2159 u46 46),Z3882,Z7333,(R Z2159 u46 46)⟩⟩,⟨⟨(R u68 Z167 68),(R u117 Z2783 117),(R Z5186 u127 127),(R u68 Z167 68)⟩,⟨(R u53 Z1043 53),(R u121 Z3027 121),(R Z5560 u109 109),(R u53 Z1043 53)⟩,⟨(R u65 Z1689 65),Z3677,(R Z5684 u109 109),(R u65 Z1689 65)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z4446 u32 32) u96 96),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩⟩,⟨⟨(R u68 Z379 68),(R u117 Z2836 117),(R (R Z5259 u103 103) u107 107),(R u68 Z379 68)⟩,⟨Z1127,(R u121 (R u117 Z3136 117) 121),(R (R (R (R Z5599 u32 32) u96 96) u103 103) u107 107),Z1127⟩,⟨(R u68 Z1857 68),Z3763,(R (R (R Z5753 u106 106) u107 107) u109 109),(R u68 Z1857 68)⟩,⟨Z2611,(R (R (R Z4813 u32 32) u78 78) u96 96),Z2611,Z2611⟩⟩,⟨⟨(R u68 Z586 68),(R u57 Z2917 57),(R Z5302 u127 127),(R u68 Z586 68)⟩,⟨(R u90 (R Z1339 u89 89) 90),(R (R Z3234 u47 47) u64 64),(R (R (R Z5619 u32 32) u96 96) u107 107),(R u90 (R Z1339 u89 89) 90)⟩,⟨Z1975,Z3833,(R (R Z5834 u109 109) u127 127),Z1975⟩,⟨Z2700,(R (R Z4848 u78 78) u127 127),Z2700,Z2700⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u53 Z2755 53),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u68 (R u65 Z63 65) 68)⟩,⟨Z913,(R u121 Z2974 121),(R Z5539 u103 103),Z913⟩,⟨(R u90 Z1531 90),Z3531,(R (R Z5648 u32 32) u96 96),(R u90 Z1531 90)⟩,⟨Z2213,Z3886,(R Z7663 u46 46),Z2213⟩⟩,⟨⟨(R u65 Z207 65),(R u117 Z2788 117),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u65 Z207 65)⟩,⟨(R u117 Z1069 117),(R Z3073 u64 64),(R Z5576 u127 127),(R u117 Z1069 117)⟩,⟨(R Z1760 u106 106),Z3707,(R (R (R Z5716 u103 103) u106 106) u127 127),(R Z1760 u106 106)⟩,⟨(R u112 (R u111 Z2484 111) 112),(R (R Z4462 u32 32) u96 96),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩⟩,⟨⟨Z440,Z2871,(R (R Z5268 u106 106) u107 107),Z440⟩,⟨Z1179,(R Z3180 u64 64),(R (R (R Z5605 u32 32) u96 96) u103 103),Z1179⟩,⟨Z1871,Z3780,(R (R Z5764 u106 106) u109 109),Z1871⟩,⟨Z2661,(R (R (R (R Z4827 u32 32) u78 78) u96 96) u103 103),Z2661,Z2661⟩⟩,⟨⟨Z606,(R u57 Z2922 57),(R (R (R Z5512 u32 32) u96 96) u107 107),Z606⟩,⟨(R u91 (R u90 Z1424 90) 91),(R u112 Z3302 112),(R (R (R (R Z5624 u32 32) u96 96) u107 107) u127 127),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R Z2003 u47 47),Z3858,(R Z6490 u64 64),(R Z2003 u47 47)⟩,⟨(R u53 Z2722 53),(R (R (R Z4859 u78 78) u106 106) u107 107),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u53 Z2759 53),(R (R Z5124 u32 32) u96 96),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R u121 (R u90 Z2981 90) 121),(R (R Z5543 u106 106) u109 109),(R u68 Z999 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z3594,(R (R (R Z5652 u32 32) u96 96) u127 127),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2285 112),(R (R Z4138 u32 32) u96 96),(R u112 Z2285 112),(R u112 Z2285 112)⟩⟩,⟨⟨(R Z275 u78 78),(R u53 Z2809 53),(R (R Z5242 u32 32) u96 96),(R Z275 u78 78)⟩,⟨Z1098,Z3100,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1098⟩,⟨Z1776,Z3721,(R (R Z5722 u103 103) u107 107),Z1776⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z4582 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z493,(R Z2883 u64 64),(R (R Z5277 u107 107) u109 109),Z493⟩,⟨(R Z1230 u96 96),Z3200,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),(R Z1230 u96 96)⟩,⟨(R u117 Z1903 117),Z3806,(R (R Z5785 u106 106) u127 127),(R u117 Z1903 117)⟩,⟨Z2668,(R (R (R Z4832 u32 32) u78 78) u96 96),Z2668,Z2668⟩⟩,⟨⟨Z653,(R u57 Z2929 57),(R (R Z5518 u32 32) u96 96),Z653⟩,⟨Z1471,Z3331,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1471⟩,⟨Z2040,Z3873,Z6824,Z2040⟩,⟨(R u53 Z2729 53),(R (R (R Z4875 u78 78) u107 107) u127 127),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u117 Z2737 117),(R Z5072 u127 127),(R u65 Z21 65)⟩,⟨Z666,(R u57 Z2947 57),(R Z5524 u109 109),Z666⟩,⟨(R Z1498 u89 89),Z3413,(R (R Z5641 u32 32) u96 96),(R Z1498 u89 89)⟩,⟨(R u57 Z2089 57),Z3878,(R Z7148 u46 46),(R u57 Z2089 57)⟩⟩,⟨⟨(R u68 Z164 68),(R u117 Z2780 117),(R (R Z5164 u107 107) u127 127),(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R u57 Z3010 57),(R Z5556 u107 107),(R u53 Z1027 53)⟩,⟨(R u79 Z1593 79),Z3651,(R (R Z5671 u106 106) u127 127),(R u79 Z1593 79)⟩,⟨(R Z2320 u46 46),(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨(R Z302 u15 15),(R u53 Z2821 53),(R Z5250 u109 109),(R Z302 u15 15)⟩,⟨Z1123,(R u57 (R u53 Z3116 53) 57),(R (R Z5595 u32 32) u96 96),Z1123⟩,⟨(R u4 Z1837 4),Z3739,(R (R (R Z5731 u103 103) u109 109) u127 127),(R u4 Z1837 4)⟩,⟨Z2607,Z4722,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z557 4),Z2911,(R Z5290 u109 109),(R u4 Z557 4)⟩,⟨(R u90 (R Z1336 u89 89) 90),Z3209,(R (R (R Z5615 u32 32) u96 96) u106 106),(R u90 (R Z1336 u89 89) 90)⟩,⟨(R Z1950 u46 46),Z3827,(R (R Z5813 u107 107) u127 127),(R Z1950 u46 46)⟩,⟨Z2693,(R (R (R (R Z4837 u32 32) u78 78) u96 96) u127 127),Z2693,Z2693⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u117 Z2744 117),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z840 65),(R u57 Z2952 57),(R (R Z5534 u103 103) u109 109),(R u65 Z840 65)⟩,⟨Z1509,Z3454,(R (R Z5645 u32 32) u96 96),Z1509⟩,⟨(R Z2161 u46 46),Z3883,(R Z7373 u46 46),(R Z2161 u46 46)⟩⟩,⟨⟨(R u68 Z169 68),(R u117 Z2784 117),(R Z5224 u103 103),(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),(R u121 (R u91 Z3029 91) 121),(R Z5562 u109 109),(R u117 Z1053 117)⟩,⟨(R u65 Z1700 65),Z3683,(R (R (R Z5708 u103 103) u106 106) u107 107),(R u65 Z1700 65)⟩,⟨(R u112 (R u111 Z2481 111) 112),(R (R Z4450 u32 32) u96 96),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩⟩,⟨⟨(R u1 Z392 1),(R u117 Z2845 117),(R (R Z5260 u103 103) u109 109),(R u1 Z392 1)⟩,⟨Z1128,(R u121 (R u117 Z3149 117) 121),(R (R (R (R Z5600 u32 32) u96 96) u103 103) u109 109),Z1128⟩,⟨(R u68 Z1860 68),Z3775,(R (R Z5758 u106 106) u107 107),(R u68 Z1860 68)⟩,⟨Z2634,(R (R Z4815 u78 78) u103 103),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z592 68),(R u57 Z2918 57),(R Z5311 u127 127),(R u68 Z592 68)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z3235 u47 47) u64 64),(R (R (R Z5621 u32 32) u96 96) u107 107),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z1976,Z3835,(R Z6026 u64 64),Z1976⟩,⟨Z2703,(R (R (R Z4849 u78 78) u103 103) u106 106),Z2703,Z2703⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u53 Z2756 53),(R (R Z5121 u32 32) u96 96),(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,(R u121 (R u90 Z2976 90) 121),(R Z5540 u103 103),Z917⟩,⟨(R u90 Z1533 90),Z3589,(R (R (R Z5649 u32 32) u96 96) u127 127),(R u90 Z1533 90)⟩,⟨(R Z2215 u47 47),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7804 u46 46),(R Z2215 u47 47)⟩⟩,⟨⟨(R u65 Z208 65),(R u117 Z2789 117),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u65 Z208 65)⟩,⟨Z1070,(R Z3074 u64 64),(R Z5583 u127 127),Z1070⟩,⟨(R Z1762 u106 106),Z3710,(R (R (R Z5717 u103 103) u107 107) u109 109),(R Z1762 u106 106)⟩,⟨(R u112 (R u111 Z2485 111) 112),(R (R (R Z4465 u32 32) u96 96) u127 127),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩⟩,⟨⟨Z453,Z2878,(R (R Z5269 u106 106) u109 109),Z453⟩,⟨Z1182,(R (R Z3181 u46 46) u64 64),(R (R (R Z5606 u32 32) u96 96) u103 103),Z1182⟩,⟨(R u53 Z1874 53),Z3787,(R (R Z5765 u106 106) u109 109),(R u53 Z1874 53)⟩,⟨Z2665,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z2665,Z2665⟩⟩,⟨⟨Z607,(R u57 Z2926 57),(R (R (R Z5513 u32 32) u96 96) u109 109),Z607⟩,⟨(R u91 Z1430 91),(R u112 Z3304 112),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u91 Z1430 91)⟩,⟨Z2030,Z3860,Z6767,Z2030⟩,⟨(R u53 Z2724 53),(R (R (R Z4867 u78 78) u106 106) u127 127),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u53 Z2760 53),(R (R (R Z5126 u32 32) u96 96) u127 127),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),Z2999,(R (R Z5550 u106 106) u127 127),(R u68 Z1006 68)⟩,⟨Z1553,Z3595,(R (R Z5653 u103 103) u106 106),Z1553⟩,⟨(R (R Z2292 u106 106) u107 107),Z4182,(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩⟩,⟨⟨(R Z276 u78 78),(R u53 Z2810 53),(R (R Z5244 u32 32) u96 96),(R Z276 u78 78)⟩,⟨Z1099,Z3101,(R (R (R Z5589 u32 32) u96 96) u107 107),Z1099⟩,⟨Z1782,Z3733,(R (R (R Z5724 u103 103) u107 107) u127 127),Z1782⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z4614 u107 107),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z2906,(R (R Z5284 u107 107) u127 127),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1232 u96 96),Z3205,(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1232 u96 96)⟩,⟨Z1924,Z3808,(R (R Z5792 u107 107) u109 109),Z1924⟩,⟨Z2671,(R (R (R Z4833 u32 32) u78 78) u96 96),Z2671,Z2671⟩⟩,⟨⟨Z654,(R u121 Z2930 121),(R (R Z5519 u32 32) u96 96),Z654⟩,⟨Z1472,Z3337,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1472⟩,⟨(R Z2056 u48 48),Z3874,(R Z6859 u46 46),(R Z2056 u48 48)⟩,⟨(R u53 Z2731 53),(R (R Z4893 u78 78) u127 127),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u117 Z2738 117),(R (R Z5102 u32 32) u96 96),(R u65 Z22 65)⟩,⟨(R Z677 u46 46),(R u57 Z2948 57),(R Z5531 u127 127),(R Z677 u46 46)⟩,⟨(R Z1499 u89 89),Z3427,(R (R (R Z5642 u32 32) u96 96) u127 127),(R Z1499 u89 89)⟩,⟨(R u57 Z2095 57),Z3880,(R Z7151 u64 64),(R u57 Z2095 57)⟩⟩,⟨⟨(R u68 Z165 68),(R u117 Z2781 117),(R Z5168 u109 109),(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),(R u57 Z3011 57),(R Z5557 u107 107),(R u53 Z1032 53)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z3671,(R Z5682 u109 109),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R Z2321 u47 47),(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z2321 u47 47),(R Z2321 u47 47)⟩⟩,⟨⟨(R u79 Z315 79),(R u53 Z2822 53),(R Z5257 u127 127),(R u79 Z315 79)⟩,⟨Z1124,(R u57 (R u53 Z3122 53) 57),(R (R (R Z5597 u32 32) u96 96) u127 127),Z1124⟩,⟨(R u68 Z1848 68),Z3741,(R (R Z5746 u103 103) u127 127),(R u68 Z1848 68)⟩,⟨Z2608,(R (R (R Z4755 u32 32) u78 78) u96 96),Z2608,Z2608⟩⟩,⟨⟨(R u4 Z566 4),(R u57 Z2914 57),(R (R Z5291 u109 109) u127 127),(R u4 Z566 4)⟩,⟨(R u90 (R Z1337 u89 89) 90),(R (R Z3232 u47 47) u64 64),(R (R (R (R Z5616 u32 32) u96 96) u106 106) u127 127),(R u90 (R Z1337 u89 89) 90)⟩,⟨Z1972,Z3829,(R (R Z5816 u107 107) u127 127),Z1972⟩,⟨Z2694,(R (R Z4838 u78 78) u103 103),Z2694,Z2694⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u117 Z2752 117),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u4 (R u1 Z39 1) 4)⟩,⟨Z864,(R u57 Z2954 57),(R Z5536 u103 103),Z864⟩,⟨Z1510,Z3470,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1510⟩,⟨(R Z2210 u47 47),Z3884,(R Z7376 u64 64),(R Z2210 u47 47)⟩⟩,⟨⟨(R u68 Z174 68),(R u117 Z2786 117),(R Z5234 u127 127),(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),(R u121 (R u91 Z3040 91) 121),(R Z5563 u109 109),(R u117 Z1058 117)⟩,⟨Z1712,Z3684,(R (R (R Z5709 u103 103) u106 106) u109 109),Z1712⟩,⟨(R u112 (R u111 Z2482 111) 112),(R (R Z4454 u32 32) u96 96),(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩⟩,⟨⟨(R u65 Z415 65),Z2859,(R Z5265 u103 103),(R u65 Z415 65)⟩,⟨Z1141,Z3158,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1141⟩,⟨(R u68 Z1862 68),Z3776,(R (R (R Z5760 u106 106) u107 107) u127 127),(R u68 Z1862 68)⟩,⟨Z2639,(R (R Z4817 u78 78) u107 107),Z2639,Z2639⟩⟩,⟨⟨Z599,(R u57 Z2920 57),(R (R (R Z5510 u32 32) u96 96) u103 103),Z599⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z3237 u47 47),(R (R (R Z5622 u32 32) u96 96) u107 107),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R Z1998 u47 47),Z3837,Z6329,(R Z1998 u47 47)⟩,⟨Z2709,(R (R (R Z4850 u78 78) u103 103) u107 107),Z2709,Z2709⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u53 Z2757 53),(R (R Z5122 u32 32) u96 96),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z961 91),(R u121 Z2977 121),(R (R Z5541 u103 103) u127 127),(R u91 Z961 91)⟩,⟨Z1535,Z3591,(R (R Z5650 u32 32) u96 96),Z1535⟩,⟨Z2242,(R Z4042 u78 78),Z2242,Z2242⟩⟩,⟨⟨Z228,(R u53 Z2807 53),(R (R (R Z5238 u32 32) u96 96) u107 107),Z228⟩,⟨Z1076,(R Z3075 u64 64),(R Z5585 u127 127),Z1076⟩,⟨(R Z1764 u106 106),Z3712,(R (R Z5719 u103 103) u107 107),(R Z1764 u106 106)⟩,⟨(R u112 (R u111 Z2488 111) 112),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩⟩,⟨⟨(R Z461 u26 26),(R Z2880 u64 64),(R Z5273 u106 106),(R Z461 u26 26)⟩,⟨Z1186,(R (R Z3182 u46 46) u64 64),(R (R (R (R Z5607 u32 32) u96 96) u103 103) u127 127),Z1186⟩,⟨(R u53 Z1879 53),Z3789,(R (R (R Z5767 u106 106) u109 109) u127 127),(R u53 Z1879 53)⟩,⟨Z2666,(R (R (R (R Z4829 u32 32) u78 78) u96 96) u107 107),Z2666,Z2666⟩⟩,⟨⟨Z609,(R u57 Z2927 57),(R (R Z5516 u32 32) u96 96),Z609⟩,⟨Z1458,(R u112 Z3307 112),(R (R (R Z5627 u32 32) u96 96) u109 109),Z1458⟩,⟨Z2033,Z3861,Z6781,Z2033⟩,⟨(R u53 Z2725 53),(R (R Z4872 u78 78) u107 107),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u53 Z2761 53),(R (R Z5147 u103 103) u127 127),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R u57 Z3000 57),(R (R Z5551 u107 107) u109 109),(R u68 Z1013 68)⟩,⟨Z1568,Z3596,(R (R Z5654 u103 103) u107 107),Z1568⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z4202 u32 32) u96 96),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩⟩,⟨⟨(R Z279 u78 78),(R u53 Z2817 53),(R (R Z5245 u32 32) u96 96),(R Z279 u78 78)⟩,⟨Z1100,Z3103,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1100⟩,⟨Z1788,Z3735,(R (R Z5726 u103 103) u109 109),Z1788⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z4630 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z2907,(R Z5286 u109 109),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1233 u96 96),Z3206,(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1233 u96 96)⟩,⟨(R Z1945 u46 46),Z3809,(R (R Z5793 u107 107) u109 109),(R Z1945 u46 46)⟩,⟨Z2673,(R (R (R Z4834 u32 32) u78 78) u96 96),Z2673,Z2673⟩⟩,⟨⟨Z655,(R u121 Z2932 121),(R (R (R Z5520 u32 32) u96 96) u127 127),Z655⟩,⟨Z1473,Z3341,(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),Z1473⟩,⟨(R u112 Z2070 112),Z3875,(R Z6862 u64 64),(R u112 Z2070 112)⟩,⟨(R u53 Z2732 53),(R (R Z4897 u78 78) u127 127),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11247 ok11247)
