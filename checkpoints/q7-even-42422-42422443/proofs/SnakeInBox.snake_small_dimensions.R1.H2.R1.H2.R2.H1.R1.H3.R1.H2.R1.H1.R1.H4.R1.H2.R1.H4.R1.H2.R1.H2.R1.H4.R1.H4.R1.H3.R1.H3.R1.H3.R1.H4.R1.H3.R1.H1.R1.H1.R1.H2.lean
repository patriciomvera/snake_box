import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s37307 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3309861) (lf 936852081955274772) (lf 548869)) (node (lf 88858040197222780681601030) (lf 1026932871938015239) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940561512800755716) (lf 9150611981338590085174) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1876069) (lf 1022431476434206768) (lf 1876069) (lf 1876069))) (node (node (lf 1646745) (lf 3293521) (lf 8191201127926667378710) (lf 1646745)) (node (lf 130304812884133) (lf 1144040758250029158) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 139651802185806) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501005) (lf 972854491231715340) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715085) (lf 3506559) (lf 7231916398394055458848) (lf 10805715085)) (node (lf 33538661834789) (lf 8043564137036567134252) (lf 33538661834789) (lf 33538661834789)) (node (lf 1080978823360118984) (lf 1130488178260787212) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2056403) (lf 936825695286984716) (lf 2056403) (lf 2056403))) (node (node (lf 4093911067) (lf 11678048302) (lf 882802290967740464) (lf 4093911067)) (node (lf 11585104750433446281242) (lf 136351119769646) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16711885015) (lf 1022425977131155478) (lf 16711885015) (lf 16711885015)) (node (lf 139105000063196) (lf 8117360104038119899150) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1597575) (lf 3506479) (lf 5903651740395191353366) (lf 1597575)) (node (lf 3825541157) (lf 1080981565829988359) (lf 3825541157) (lf 3825541157)) (node (lf 127007486173379) (lf 9371927876426256826426) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805189808295) (lf 972880880249536572) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 7674566195271317061658) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 11677319198) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629901) (lf 126458467762266) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211023) (lf 6051225687487578062860) (lf 7584211023) (lf 7584211023))) (node (node (lf 945853788618670227) (lf 245765) (lf 7305793446681575456800) (lf 945853788618670227)) (node (lf 103366241173668) (lf 102266124582956) (lf 103366241173668) (lf 103366241173668)) (node (lf 14430134419) (lf 124803965845516) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 6051207674188580175886) (lf 8121147447) (lf 8121147447))) (node (node (lf 6241624085) (lf 12080021509) (lf 8191246184813662093372) (lf 6241624085)) (node (lf 4094124077) (lf 7600896326860307644468) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439179) (lf 1022424877887946778) (lf 121510733439179) (lf 121510733439179)) (node (lf 211114689265776) (lf 999877189581914126) (lf 211114689265776) (lf 211114689265776)))) (node (node (node (lf 1105927) (lf 3178809) (lf 7231844335302459260950) (lf 1105927)) (node (lf 11745468587) (lf 16107044869) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 117661435084876) (lf 7047094345) (lf 7047094345)) (node (lf 1007725) (lf 1022438074980466758) (lf 1007725) (lf 1007725))) (node (node (lf 1171471) (lf 3260777) (lf 6936804518712649908250) (lf 1171471)) (node (lf 11216124826914795126800) (lf 1135009369000722462) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609573945547) (lf 131956831289446) (lf 122609573945547) (lf 122609573945547)) (node (lf 17114718383) (lf 7305631306099873546252) (lf 17114718383) (lf 17114718383))) (node (node (lf 1253401) (lf 810742499852582956) (lf 6936768495413189017636) (lf 1253401)) (node (lf 12282388647) (lf 9371981911925203976236) (lf 12282388647) (lf 12282388647)) (node (lf 52232641470535) (lf 1022425976594284558) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577650871) (lf 6789095451536813932558) (lf 16577650871) (lf 16577650871))) (node (node (lf 10551960966121102983182) (lf 12214255621) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 139100905971885) (lf 139650057355316) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980353243) (lf 846764697520144416) (lf 16980353243) (lf 16980353243)) (node (lf 3195149) (lf 846761396367736852) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598041) (lf 3293509) (lf 7674593214670058078230) (lf 598041)) (node (lf 90673421238059478307651620) (lf 1080989262411497479) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198019) (lf 8855473095452583051340) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 6051171644292049518604) (lf 2056431) (lf 2056431))) (node (node (lf 927837190347636870) (lf 3252619) (lf 972862188887408666) (lf 927837190347636870)) (node (lf 8855234388183685070992) (lf 15435874334) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8781587041621250719886) (lf 9372063007504822370404) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132506990543024) (lf 8117360102938608271372) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14564139161) (lf 1035922481221517356) (lf 7231970444888118886438) (lf 14564139161)) (node (lf 136901614297269) (lf 8043699246124900122670) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804653068487) (lf 124807857881108) (lf 135804653068487) (lf 135804653068487)) (node (lf 16711876792) (lf 7969714093854136991758) (lf 16711876792) (lf 16711876792))) (node (node (lf 88253503491431971867082756) (lf 1080966174076698682) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1450145) (lf 9298077847537477845046) (lf 1450145) (lf 1450145)) (node (lf 122610245099727) (lf 1022424878559035428) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293463) (lf 87967909806100) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155659) (lf 3260711) (lf 103361072824340) (lf 155659)) (node (lf 127005875364007) (lf 1135019265209892940) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369576645) (lf 112162668904506) (lf 15369576645) (lf 15369576645)) (node (lf 107598678076771388835266596) (lf 1022420481854636088) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1006739467) (lf 3473751) (lf 8191291199919214952470) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 1135043454465704056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849541) (lf 8412697199984778100822) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980517101) (lf 5682272791614206427148) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027071633) (lf 100064484048903) (lf 8191147090228696973344) (lf 14027071633)) (node (lf 33538930286613) (lf 7527082324569524437036) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080978823360086160) (lf 1022408384273760268) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1728691) (lf 693632409685622798) (lf 1728691) (lf 1728691))) (node (node (lf 6241345557) (lf 1080959575597105159) (lf 8191345257408394657840) (lf 6241345557)) (node (lf 12685107379) (lf 9371972905825460846638) (lf 12685107379) (lf 12685107379)) (node (lf 16711885001) (lf 1022439171270885398) (lf 16711885001) (lf 16711885001)) (node (lf 1139548160517701820) (lf 7305739393590442262542) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1335443) (lf 3260721) (lf 6936669408524805292054) (lf 1335443)) (node (lf 7046897705) (lf 14630821978) (lf 7046897705) (lf 7046897705)) (node (lf 8486430125394151096454) (lf 136351925076026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 1022439173821022268) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42334217674763) (lf 3375461) (lf 720660609754202138) (lf 42334217674763)) (node (lf 16040468655) (lf 1144009971319816222) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898132620) (lf 139652607492186) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 6936669403027247153164) (lf 7449927727) (lf 7449927727))) (node (node (lf 47830836387863) (lf 125353386082334) (lf 8191246169420499304480) (lf 47830836387863)) (node (lf 11437512781245968695334) (lf 112161729380396) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14564352197) (lf 1022401787338113038) (lf 14564352197) (lf 14564352197)) (node (lf 7986798679) (lf 6936651389728249266190) (lf 7986798679) (lf 7986798679))) (node (node (lf 18144022454295) (lf 1035926879268028468) (lf 990895279094595644) (lf 18144022454295)) (node (lf 68723570810925) (lf 8855274923874838855732) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245001371) (lf 1022435873004388378) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 828744798566531092) (lf 3326211) (lf 3326211)))) (node (node (node (lf 581639) (lf 3309881) (lf 8117288050842128351254) (lf 581639)) (node (lf 11745452195) (lf 16644087928) (lf 11745452195) (lf 11745452195)) (node (lf 14564270279) (lf 8486484170782192386124) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 1022438075651555408) (lf 909387) (lf 909387))) (node (node (lf 43432789794827) (lf 3391851) (lf 7305757414586021543962) (lf 43432789794827)) (node (lf 97318524526737) (lf 963883575726948382) (lf 97318524526737) (lf 97318524526737)) (node (lf 131406606508239) (lf 136355548954736) (lf 131406606508239) (lf 131406606508239)) (node (lf 62129856716849) (lf 8191075021639542636556) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5972893719) (lf 837764097616855084) (lf 792723701350400036) (lf 5972893719)) (node (lf 16577388711) (lf 9372080991117006307372) (lf 16577388711) (lf 16577388711)) (node (lf 103367511432038389123694614) (lf 1130525561790906382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131097) (lf 7674539167076483022862) (lf 8121131097) (lf 8121131097))) (node (node (lf 2214846489) (lf 1035927978779656246) (lf 2214846489) (lf 2214846489)) (node (lf 2089147) (lf 9298239976024551850036) (lf 2089147) (lf 2089147)) (node (lf 1826911) (lf 1022431475360464928) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 990876586591076372) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1187975) (lf 3260743) (lf 6936768487716607623190) (lf 1187975)) (node (lf 90673421238059478307602444) (lf 1135032458745249797) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698504331) (lf 8043744299713359953998) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 8190993956846249820172) (lf 1859755) (lf 1859755))) (node (node (lf 3288473615) (lf 3375485) (lf 6125057710773940551712) (lf 3288473615)) (node (lf 3959873587) (lf 17046683678) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 9298276032309361573990) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 7969822179145682452492) (lf 958515) (lf 958515))) (node (node (lf 6107389979) (lf 1116987274648551468) (lf 846767996390572070) (lf 6107389979)) (node (lf 136901614297257) (lf 9298077843139431333934) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076798002144061571270) (lf 138003473989652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007675) (lf 6125057700878335901710) (lf 1007675) (lf 1007675))) (node (node (lf 125906229436579) (lf 1135009369000722437) (lf 125906229436579) (lf 125906229436579)) (node (lf 12416589985) (lf 8486466144289054965814) (lf 12416589985) (lf 12416589985)) (node (lf 122610177982670) (lf 846767996055027750) (lf 122610177982670) (lf 122610177982670)) (node (lf 3473693) (lf 999889283538255892) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 999907975236206612) (lf 77978150488493595035746308)) (node (lf 8486322024707362447494) (lf 981897977524863054) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 56630151028807) (lf 9298086856935755857978) (lf 56630151028807) (lf 56630151028807)) (node (lf 125909249589412) (lf 1022435875017654328) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 10403029131) (lf 3277145) (lf 999881587628425238) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 1144052852877934716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 131955757547606) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 6493929530858903093260) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 95666571690014) (lf 7969822190140798730272) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 98967589650476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107586627) (lf 1022420478901846028) (lf 6107586627) (lf 6107586627)) (node (lf 8121131061) (lf 846754799297921038) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214764557) (lf 1135002772669693998) (lf 8117414170323392626744) (lf 2214764557)) (node (lf 12550824107) (lf 9372026949020989390894) (lf 12550824107) (lf 12550824107)) (node (lf 104576584825608357357961290) (lf 1130491477735243802) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114783983) (lf 7674692289463813898254) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1089541) (lf 3424565) (lf 7969687076654419230742) (lf 1089541)) (node (lf 11879653541) (lf 1117012563281772634) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 9150611983537613340730) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755017) (lf 1022425980218163268) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112709673787531) (lf 3539301) (lf 8191102050933888303130) (lf 112709673787531)) (node (lf 11745419407) (lf 1135006070465789982) (lf 11745419407) (lf 11745419407)) (node (lf 44535523106831) (lf 9372026973210245202010) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 8117261023746805940236) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517546404981246148614) (lf 136348502523934) (lf 936836690403262496) (lf 84023517546404981246148614)) (node (lf 12416639155) (lf 119858310889516) (lf 12416639155) (lf 12416639155)) (node (lf 14765719762) (lf 1022407284896333838) (lf 14765719762) (lf 14765719762)) (node (lf 16712130791) (lf 7969669057857863204878) (lf 16712130791) (lf 16712130791))) (node (node (lf 52229017165847) (lf 1135006071204577332) (lf 8191327255104513048646) (lf 52229017165847)) (node (lf 12685107373) (lf 113261777895476) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 999883786316136474) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 936831191234035732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3473723) (lf 6789140491931134230550) (lf 1630343)) (node (lf 12550758539) (lf 16912523388) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 126457528238156) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 124809066119256) (lf 614443) (lf 614443))) (node (node (lf 81605370723237347941498886) (lf 3539307) (lf 8191201130125690634266) (lf 81605370723237347941498886)) (node (lf 16174686383) (lf 1135020364117164062) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 139654620758136) (lf 113813078204559) (lf 113813078204559)) (node (lf 7583965233) (lf 6936714439023520940044) (lf 7583965233) (lf 7583965233))) (node (node (lf 3825475609) (lf 981879285692973100) (lf 8191246171619522560036) (lf 3825475609)) (node (lf 1515577) (lf 7527091332868290822190) (lf 1515577) (lf 1515577)) (node (lf 135804653084887) (lf 124805307432980) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121032761) (lf 6051252710184853962766) (lf 8121032761) (lf 8121032761))) (node (node (lf 2617548835) (lf 1144014369836744758) (lf 2617548835) (lf 2617548835)) (node (lf 17114292407) (lf 7527109351664846848054) (lf 17114292407) (lf 17114292407)) (node (lf 69825364451407) (lf 1022439171941974048) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 747685501624123412) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187973) (lf 3440973) (lf 792716004769005590) (lf 1187973)) (node (lf 95119232770189) (lf 1080990363332509798) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458688525) (lf 9298122896727891165262) (lf 51132458688525) (lf 51132458688525)) (node (lf 9224444023323630321834) (lf 738667307118788620) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957261) (lf 3473789) (lf 7674584212968361459744) (lf 5435957261)) (node (lf 12148170899) (lf 1080990361923141662) (lf 12148170899) (lf 12148170899)) (node (lf 12396716465226540187664) (lf 9372081028500401651824) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811091) (lf 7969840193544191967244) (lf 811091) (lf 811091))) (node (node (lf 102264984453258) (lf 1144008872412823596) (lf 7231970450385677025328) (lf 102264984453258)) (node (lf 16711622837) (lf 117659421818926) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061472918) (lf 1130488178931875862) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056379) (lf 7231862345302922264590) (lf 2056379) (lf 2056379))) (node (node (lf 6641602578041397330052) (lf 927853682350473292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 125356540198966) (lf 13624729795) (lf 13624729795)) (node (lf 827491) (lf 1022431475763118118) (lf 827491) (lf 827491)) (node (lf 3490079) (lf 936845484885409812) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 114356189265940) (lf 1597573)) (node (lf 3288670247) (lf 1080977169327194190) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 9298122885732774887482) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 891816086956720188) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476787339) (lf 3391835) (lf 6789122479731647971354) (lf 11476787339)) (node (lf 11142328842871013457934) (lf 11543085086) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 130306155323533) (lf 8855473100950141190230) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 8117243009348296425484) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 100064484048926) (lf 7674692299359418548256) (lf 12013723795)) (node (lf 103916265447589) (lf 100067101294636) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728707) (lf 1022435872064864268) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 999877188910219278) (lf 2023543) (lf 2023543))) (node (node (lf 6241394701) (lf 918833285130780677) (lf 8191327247407931654200) (lf 6241394701)) (node (lf 1548349) (lf 100067638165556) (lf 1548349) (lf 1548349)) (node (lf 104576584825607806998102042) (lf 1022418280818081818) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523849849) (lf 8191246159524894654478) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 565253) (lf 3424567) (lf 6125039690877872898070) (lf 565253)) (node (lf 3154485291) (lf 15301910628) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 9372062984415078187066) (lf 5436416069) (lf 5436416069)) (node (lf 108807751488355205487591464) (lf 1022439174357893188) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 918813498284261508) (lf 3506535) (lf 7674638252865355120666) (lf 918813498284261508)) (node (lf 1450033) (lf 12482723870) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 131956697071716) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 6125039685380314759180) (lf 17114718439) (lf 17114718439))) (node (node (lf 963853893275631750) (lf 139646903238686) (lf 999887085186564128) (lf 963853893275631750)) (node (lf 16577405111) (lf 136350985551916) (lf 16577405111) (lf 16577405111)) (node (lf 1761367) (lf 846754801915494414) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 5903651735997144842254) (lf 17114783959) (lf 17114783959))) (node (node (lf 52228882915343) (lf 918834388467810358) (lf 990906274210873424) (lf 52228882915343)) (node (lf 139100906021037) (lf 125356405981236) (lf 139100906021037) (lf 139100906021037)) (node (lf 6241869901) (lf 1022407286104293408) (lf 6241869901) (lf 6241869901)) (node (lf 3227913) (lf 720660604922314772) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204817) (lf 3547567) (lf 6789149499130388987926) (lf 204817)) (node (lf 26941055082509) (lf 17046757502) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 139651667968076) (lf 13893214411) (lf 13893214411)) (node (lf 2056429) (lf 639588114242846732) (lf 2056429) (lf 2056429))) (node (node (lf 783705509597364358) (lf 3391859) (lf 8117504225823265783834) (lf 783705509597364358)) (node (lf 16174686381) (lf 1080983764853276702) (lf 16174686381) (lf 16174686381)) (node (lf 131405532684431) (lf 9371981942711529554020) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507124990128) (lf 7969741114352389636108) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12416393367) (lf 11543830572) (lf 6936768496512700645414) (lf 12416393367)) (node (lf 11511025036863824265240) (lf 9297978763947629002798) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804250415255) (lf 124806918242324) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712122584) (lf 6936696425724523053070) (lf 16712122584) (lf 16712122584))) (node (node (lf 11476983971) (lf 12483338298) (lf 11476983971) (lf 11476983971)) (node (lf 1548465) (lf 112162400469046) (lf 1548465) (lf 1548465)) (node (lf 52232641437727) (lf 1022413883442593828) (lf 52232641437727) (lf 52232641437727)) (node (lf 3162391) (lf 936836688792256532) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 3178833) (lf 8191183113528157863958) (lf 1253521)) (node (lf 130304007577765) (lf 1117019159478976519) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458639373) (lf 126457662455886) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194605) (lf 846753699786293260) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 3383707) (lf 8191102054232423186464) (lf 9731956877)) (node (lf 12550824099) (lf 1135039055815114782) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595529) (lf 124803965157388) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056439) (lf 8191237151226128269324) (lf 2056439) (lf 2056439))) (node (node (lf 981886983751221386) (lf 837765197128482862) (lf 8117414165925346115632) (lf 981886983751221386)) (node (lf 16711622809) (lf 8412697177994545545262) (lf 16711622809) (lf 16711622809)) (node (lf 12691900403601495359512) (lf 1022418280549646358) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389501021) (lf 8191093037137563779086) (lf 8389501021) (lf 8389501021))) (node (node (lf 8412526040113757855876) (lf 13691297868) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55530505183301) (lf 138550679928886) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876195) (lf 846773493613166640) (lf 1876195) (lf 1876195)) (node (lf 3277089) (lf 846777889042399252) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 972880879511109652) (lf 90119)) (node (lf 88859811084653856798556166) (lf 1035940073407561804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758931139) (lf 9150620988537844842550) (lf 13758931139) (lf 13758931139)) (node (lf 57731139018789) (lf 1022438073504071728) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1646761) (lf 3342673) (lf 7305793441184017317910) (lf 1646761)) (node (lf 130303739076749) (lf 1135039056419192944) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 9298239990318203011150) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389500973) (lf 990868890009632780) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456909) (lf 3539327) (lf 7305703374689027883040) (lf 11879456909)) (node (lf 33538661834773) (lf 95669054717996) (lf 33538661834773) (lf 33538661834773)) (node (lf 941365585509941392) (lf 1022405085738827788) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056371) (lf 8191345237617185357836) (lf 2056371) (lf 2056371))) (node (node (lf 6241394715) (lf 1026916381478387758) (lf 891809490222497840) (lf 6241394715)) (node (lf 11585104750433446215706) (lf 138550143057966) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 14564384921) (lf 1022431474689376278) (lf 14564384921) (lf 14564384921)) (node (lf 139105000063164) (lf 8191147080333092323342) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1204363) (lf 3522863) (lf 6125012669280108625942) (lf 1204363)) (node (lf 7046766629) (lf 1080981567373705302) (lf 7046766629) (lf 7046766629)) (node (lf 127008023044291) (lf 125356808634426) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846534) (lf 990895278759051324) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1155085) (lf 3162463) (lf 7969714100451206758426) (lf 1155085)) (node (lf 11879702695) (lf 1026916379263352862) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898132676) (lf 131956025983066) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584210991) (lf 6125012663782550487052) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836929063844724740) (lf 1089566) (lf 7674728328156437577760) (lf 10182836929063844724740)) (node (lf 103366442524836) (lf 8855274919476792344620) (lf 103366442524836) (lf 103366442524836)) (node (lf 14698569923) (lf 124804099375118) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 6124994650483552600078) (lf 8523800679) (lf 8523800679))) (node (node (lf 6241624077) (lf 12080685108) (lf 8191291220809935880252) (lf 6241624077)) (node (lf 68723570860077) (lf 7896044232040197341236) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733439131) (lf 1022425977399590938) (lf 121510733439131) (lf 121510733439131)) (node (lf 211114555015280) (lf 693636807732150292) (lf 211114555015280) (lf 211114555015280)))) (node (node (node (lf 122887) (lf 3211577) (lf 7305631311597431685142) (lf 122887)) (node (lf 11611234467) (lf 16107217008) (lf 11611234467) (lf 11611234467)) (node (lf 7047159881) (lf 8855401037858544992332) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 1022439174492110918) (lf 893003) (lf 893003))) (node (node (lf 25840603766799) (lf 3309929) (lf 7969822186842263846938) (lf 25840603766799)) (node (lf 11216124826914795094032) (lf 1144016568389681182) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912858300559) (lf 136354877866086) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 7674566187574735667212) (lf 16040714415) (lf 16040714415))) (node (node (lf 1677910037) (lf 819749699107340332) (lf 7231916400593078714404) (lf 1677910037)) (node (lf 12282388631) (lf 9298239971626505338924) (lf 12282388631) (lf 12282388631)) (node (lf 52232641372183) (lf 1022431474152505358) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372063017957162926262) (lf 6936669404126758780942) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10551960966121102950414) (lf 12214902838) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1135011022429913260) (lf 8855464075059188760628) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139103053766861) (lf 1022420480244023328) (lf 139103053766861) (lf 139103053766861)) (node (lf 3244301) (lf 891797393312530452) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598057) (lf 3342661) (lf 8117315072439892623382) (lf 598057)) (node (lf 90673421184014633310388236) (lf 1117018059967332357) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698537163) (lf 9150621000632472748108) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 6124958620587021942796) (lf 1958091) (lf 1958091))) (node (node (lf 1187857) (lf 3449251) (lf 8191345245313766752282) (lf 1187857)) (node (lf 1466419) (lf 16107044894) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 9372081021903331885156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974965) (lf 8191147079233580695564) (lf 974965) (lf 974965))) (node (node (lf 1269787) (lf 1080958477495304236) (lf 7969840207837843128358) (lf 1269787)) (node (lf 12416639145) (lf 112161863598126) (lf 12416639145) (lf 12416639145)) (node (lf 122609976533143) (lf 124808529051668) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024123) (lf 8117288046444081840142) (lf 1024123) (lf 1024123))) (node (node (lf 88255274378863047984037892) (lf 1080966172666970119) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685090993) (lf 113261912113206) (lf 12685090993) (lf 12685090993)) (node (lf 140202699612375) (lf 124805576458276) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326231) (lf 747687700647411732) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286731) (lf 3309863) (lf 990899676335603732) (lf 286731)) (node (lf 6715398561535624495238) (lf 1135019265344110668) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369609413) (lf 8855355991966666555450) (lf 15369609413) (lf 15369609413)) (node (lf 130307497435301) (lf 1022424879901212728) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812045835) (lf 3178841) (lf 936831192845123606) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 1135043454599921784) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 8855419057754612645974) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 5903633720499123699724) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027202705) (lf 138547525812229) (lf 792721502327144480) (lf 14027202705)) (node (lf 31339638464533) (lf 7600869300864496861228) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080978823225868432) (lf 1022413881831981068) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1126035161941164210) (lf 720654007852498958) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 4093861901) (lf 1080959577141149742) (lf 990888682024828976) (lf 4093861901)) (node (lf 12685107371) (lf 9371981913024715604014) (lf 12685107371) (lf 12685107371)) (node (lf 16711884953) (lf 1130525562327777302) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 7674674275065304383502) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3309873) (lf 7231817313704694988822) (lf 1597587)) (node (lf 11342766245) (lf 14630838362) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 138550948364346) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 1130525564877914172) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5167521805) (lf 3424613) (lf 6936714446720102334490) (lf 5167521805)) (node (lf 131403519221903) (lf 837768490630152222) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 9298194960918998990938) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 7305604284502109274124) (lf 8523735119) (lf 8523735119))) (node (node (lf 47832447049751) (lf 126452763508766) (lf 891800694129475616) (lf 47832447049751)) (node (lf 11437512781245968695318) (lf 8855355984270085161004) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 14832787653) (lf 1130488178395004942) (lf 14832787653) (lf 14832787653)) (node (lf 7986798647) (lf 7231799294908138962958) (lf 7986798647) (lf 7986798647))) (node (node (lf 18144022454287) (lf 1080962875541815348) (lf 999902478349353020) (lf 18144022454287)) (node (lf 8389107765) (lf 9371783757939645825076) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 1130522264061280282) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3416479) (lf 846759197344448532) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1171591) (lf 3359035) (lf 8191075027137100775446) (lf 1171591)) (node (lf 12550791339) (lf 16643981319) (lf 12550791339) (lf 12550791339)) (node (lf 14027399365) (lf 9150566957436944203852) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 1022439175163199568) (lf 909355) (lf 909355))) (node (node (lf 43433863667727) (lf 3441003) (lf 7674692296060883664922) (lf 43433863667727)) (node (lf 132503030849709) (lf 13825064990) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609573945487) (lf 138554572243056) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584161873) (lf 720652913172807692) (lf 7584161873) (lf 7584161873))) (node (node (lf 2214797333) (lf 837764097751072812) (lf 6936804524210208047140) (lf 2214797333)) (node (lf 16577388695) (lf 6715425586424339398702) (lf 16577388695) (lf 16577388695)) (node (lf 122610110882003) (lf 124804100063246) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131065) (lf 8117261024846317568014) (lf 8121131065) (lf 8121131065))) (node (node (lf 2214846481) (lf 1116992772072472630) (lf 2214846481) (lf 2214846481)) (node (lf 1499311) (lf 9372026952319524274228) (lf 1499311) (lf 1499311)) (node (lf 52232909938767) (lf 1022435873407041568) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244303) (lf 999883785980035092) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253511) (lf 3293511) (lf 7674638250666331865110) (lf 1253511)) (node (lf 97318390292645) (lf 1135032459349426276) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 117661569302606) (lf 1679437) (lf 1679437)) (node (lf 2056395) (lf 675616911396077580) (lf 2056395) (lf 2056395))) (node (node (lf 5435957263) (lf 3391869) (lf 6493992592248802672672) (lf 5435957263)) (node (lf 12282405043) (lf 1035953265466703902) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434573) (lf 9372063008604333998182) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 8117396131735627300876) (lf 974947) (lf 974947))) (node (node (lf 50031738740763) (lf 1135001673023848492) (lf 8191345251910836518950) (lf 50031738740763)) (node (lf 136901614297241) (lf 113261375242286) (lf 136901614297241) (lf 136901614297241)) (node (lf 8191327264458147414166) (lf 124809468690452) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 6493992582353198022670) (lf 2072827) (lf 2072827))) (node (node (lf 99517413531813) (lf 1135009369605242938) (lf 99517413531813) (lf 99517413531813)) (node (lf 103366442483872) (lf 119858981978166) (lf 103366442483872) (lf 103366442483872)) (node (lf 139652943790294) (lf 1022420480646676518) (lf 139652943790294) (lf 139652943790294)) (node (lf 3490077) (lf 90166933094420) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 108858631045140) (lf 1138821)) (node (lf 8486322024707295297670) (lf 13825515598) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687948871) (lf 117660227125306) (lf 56630687948871) (lf 56630687948871)) (node (lf 1062975421309026468) (lf 124806918635576) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 11476770955) (lf 3293529) (lf 6051252716781923729434) (lf 11476770955)) (node (lf 1433647) (lf 810742494416699422) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 136353804124246) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 6936651388628737638412) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812111379) (lf 98959536406533) (lf 8117396142730743578656) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 8855247897879028072492) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107586579) (lf 1022424876948422668) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 891790796242714638) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093911061) (lf 1144009971790233646) (lf 8191201146618365050936) (lf 4093911061)) (node (lf 12550824091) (lf 9372062977818008420398) (lf 12550824091) (lf 12550824091)) (node (lf 104576584825608357357961242) (lf 1022407285701640218) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114783967) (lf 7969840194643703595022) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 106501) (lf 3473717) (lf 8117261029244364079126) (lf 106501)) (node (lf 12416524453) (lf 1135026961187028997) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 9298239979323086733370) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 1022431477776384068) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552835723) (lf 3408231) (lf 747682207518474266) (lf 112711552835723)) (node (lf 131403384938639) (lf 1144013269854748702) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232238784527) (lf 9298276025712291807322) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114734831) (lf 8191048000041778364428) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782161559) (lf 138546786844677) (lf 8191327234213792120864) (lf 118209782161559)) (node (lf 101717107957911) (lf 9298140892434703007788) (lf 101717107957911) (lf 101717107957911)) (node (lf 14497235140) (lf 1022408384407977998) (lf 14497235140) (lf 14497235140)) (node (lf 16712130775) (lf 8117243010447808053262) (lf 16712130775) (lf 16712130775))) (node (node (lf 52229017165839) (lf 1144013270325116980) (lf 8191345269503022563398) (lf 52229017165839)) (node (lf 16980091067) (lf 9298086853637220974644) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 1022439171539320858) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 990874387567788052) (lf 3383707) (lf 3383707)))) (node (node (node (lf 139271) (lf 3506491) (lf 6936714444521079078934) (lf 139271)) (node (lf 6862972516324592599178) (lf 16912449543) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302231115) (lf 131955086458956) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 1022439175968505948) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81605370723245044590043142) (lf 3285391) (lf 846761399320805402) (lf 81605370723245044590043142)) (node (lf 11879686313) (lf 14362001438) (lf 11879686313) (lf 11879686313)) (node (lf 122609439694991) (lf 139654889193596) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507191877809) (lf 7231862344203410636812) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972959257) (lf 11543085061) (lf 8191291207615796346916) (lf 5972959257)) (node (lf 31339772813337) (lf 8043600166933097791534) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610110881943) (lf 124805575901204) (lf 122610110881943) (lf 122610110881943)) (node (lf 8120901689) (lf 6125039686479826386958) (lf 8120901689) (lf 8120901689))) (node (node (lf 11208532131) (lf 918836587491065914) (lf 11208532131) (lf 11208532131)) (node (lf 17114292399) (lf 102266795671606) (lf 17114292399) (lf 17114292399)) (node (lf 52232909873183) (lf 1130525562998865952) (lf 52232909873183) (lf 52232909873183)) (node (lf 3227925) (lf 792721498568917012) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253509) (lf 3457357) (lf 6936804516513626652694) (lf 1253509)) (node (lf 103915460059277) (lf 1080990363466727526) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132727140421) (lf 119860592590926) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 747674506507747340) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 3506557) (lf 8191093047033168429088) (lf 3288604689)) (node (lf 12550856883) (lf 1117019159478976542) (lf 12550856883) (lf 12550856883)) (node (lf 12396716465226405969936) (lf 9372081032898448162936) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811059) (lf 8117414146134136815628) (lf 811059) (lf 811059))) (node (node (lf 119857170497674) (lf 810743599364210734) (lf 7305757426680649449520) (lf 119857170497674)) (node (lf 136901614280873) (lf 8855401021365870575662) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798001593970114710) (lf 1022405086409916438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 7305649321597894688782) (lf 2072701) (lf 2072701))) (node (node (lf 8412490009117514285188) (lf 981896874993221637) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 126456051843126) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 1022435873809694758) (lf 843875) (lf 843875)) (node (lf 3522847) (lf 990888681219162132) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 999920069864292372) (lf 1138823)) (node (lf 3825541159) (lf 1135020364855738446) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768226848774) (lf 119859250413626) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 1022425979681292348) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624270987) (lf 3440987) (lf 6936696432321592819738) (lf 13624270987)) (node (lf 11142328842871013425166) (lf 1080958476085461022) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 130306960629957) (lf 9298239994716249522262) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 8191029985643268849676) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 102263507337246) (lf 8117414157129253093408) (lf 14161207443)) (node (lf 846777897163571364) (lf 9371765739143089799212) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1728659) (lf 1022438071088152588) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 78072305057806) (lf 8523817079) (lf 8523817079))) (node (node (lf 6241624097) (lf 927840488210939956) (lf 8191345261806441168952) (lf 6241624097)) (node (lf 33539064504365) (lf 8486322028001467220020) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610379350227) (lf 846761398985261082) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523849841) (lf 8191291195521168441358) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1155205) (lf 3473719) (lf 6493974572352735019030) (lf 1155205)) (node (lf 3959791659) (lf 15301927012) (lf 3959791659) (lf 3959791659)) (node (lf 5973286981) (lf 9372080998813587701818) (lf 5973286981) (lf 5973286981)) (node (lf 108807751488355205353373736) (lf 124807723941956) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7527046280383705464964) (lf 3539303) (lf 8117360110635189665818) (lf 7527046280383705464964)) (node (lf 26941189365777) (lf 1026922976333217822) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644900102929432590) (lf 136354743648356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 6493974566855176880140) (lf 16040911055) (lf 16040911055))) (node (node (lf 7896026202252887867526) (lf 139647037456414) (lf 6936723459416915230756) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 138550008840236) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 1022420479036063758) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783927) (lf 6051225688587089690638) (lf 17114783927) (lf 17114783927))) (node (node (lf 52228882882575) (lf 927841587722567734) (lf 999913473465630800) (lf 52228882882575)) (node (lf 12685058221) (lf 131953475846196) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 1022408385615937568) (lf 8389369947) (lf 8389369947)) (node (lf 3260681) (lf 747682203089190932) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335889) (lf 3178821) (lf 6936723451720333836310) (lf 335889)) (node (lf 33538393350157) (lf 1035953267547095140) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 8486529206778466173004) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 5534662810227242549260) (lf 1941707) (lf 1941707))) (node (node (lf 927820697673220230) (lf 3424627) (lf 8191291202118238208026) (lf 927820697673220230)) (node (lf 132503030833297) (lf 1117012562409111582) (lf 132503030833297) (lf 132503030833297)) (node (lf 131406606491791) (lf 9298240002412830916708) (lf 131406606491791) (lf 131406606491791)) (node (lf 1085498367919390896) (lf 6789194529629104635916) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563877015) (lf 1026915279751708677) (lf 792724800862027814) (lf 14563877015)) (node (lf 11511308765289750265880) (lf 7527109347266800336942) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122609976631495) (lf 103360737280020) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712122552) (lf 7231844330904412749838) (lf 16712122552) (lf 16712122552))) (node (node (lf 12013854883) (lf 12483354682) (lf 12013854883) (lf 12013854883)) (node (lf 1548449) (lf 8412634131997808754742) (lf 1548449) (lf 1548449)) (node (lf 69825364418591) (lf 1022418281489170468) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211543) (lf 972865486348091412) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384593) (lf 3211601) (lf 7674692293861860409366) (lf 1384593)) (node (lf 103915728511117) (lf 1135033558861054054) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 131955220676686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501029) (lf 882782497342128140) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715087) (lf 3408255) (lf 747685506053357600) (lf 10805715087)) (node (lf 12550824083) (lf 1144046255204073502) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595473) (lf 1022399588180606988) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023651) (lf 8191246158425383026700) (lf 2023651) (lf 2023651))) (node (node (lf 981886983751221386) (lf 11677319173) (lf 8191201142220318539824) (lf 981886983751221386)) (node (lf 9150418326558640242840) (lf 9298140893534214635566) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12691900403601495359512) (lf 846759199962005526) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389500989) (lf 6789149494732342476814) (lf 8389500989) (lf 8389500989))) (node (node (lf 1368103) (lf 13690830855) (lf 1368103) (lf 1368103)) (node (lf 11953832472922519257092) (lf 139650191573046) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892579) (lf 1022420481317765168) (lf 1892579) (lf 1892579)) (node (lf 3326241) (lf 972878680487821332) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 286727) (lf 3211559) (lf 990895278289027092) (lf 286727)) (node (lf 88859811120682653817520134) (lf 1080976068271767559) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369543875) (lf 9372026953419035902006) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076773038304280644) (lf 124806381764656) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7379454317793767374980) (lf 3408215) (lf 8191237156723686408214) (lf 7379454317793767374980)) (node (lf 130304812884109) (lf 1144046255673950320) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301387) (lf 9372026966613175435342) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315497005) (lf 999876089398591500) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 3277185) (lf 7674638256163890004000) (lf 14026940557)) (node (lf 29140480991253) (lf 8855220876281263800364) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855378520966094717072) (lf 1130491476795719692) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1859795) (lf 990868890815528972) (lf 1859795) (lf 1859795))) (node (node (lf 1812111373) (lf 1035923580733145134) (lf 8117504237917893689392) (lf 1812111373)) (node (lf 94905178115550791936065562) (lf 139649654702126) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043081) (lf 1022435872735952918) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104999932092) (lf 792711606722494478) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1335435) (lf 3211569) (lf 6493947550754970746902) (lf 1335435)) (node (lf 3825606697) (lf 1135024762902249558) (lf 3825606697) (lf 3825606697)) (node (lf 127008023109831) (lf 126456320278586) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720846502) (lf 1022438074309378108) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1140957195) (lf 3318163) (lf 8117288053041151606810) (lf 1140957195)) (node (lf 97318524477583) (lf 1035923578652311582) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 136354072559706) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735143) (lf 6493947545257412608012) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237015) (lf 245767) (lf 882793494874718240) (lf 1237015)) (node (lf 1499191) (lf 9297996777246626889772) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 1022399588314824718) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 6493929531958414721038) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478164998020239933452) (lf 12080701492) (lf 8117540273311982485564) (lf 10478164998020239933452)) (node (lf 8389107771) (lf 102266661453876) (lf 8389107771) (lf 8389107771)) (node (lf 121510733373595) (lf 1022431474957811738) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 720658405899026452) (lf 3162371) (lf 3162371)))) (node (node (node (lf 188423) (lf 3227961) (lf 7674566193072293806102) (lf 188423)) (node (lf 12550774955) (lf 16107233392) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 119860458373196) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 124807858159686) (lf 892971) (lf 892971))) (node (node (lf 43432789811215) (lf 3342697) (lf 8117396139432208695322) (lf 43432789811215)) (node (lf 11216124826914660876304) (lf 13690830878) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609573945543) (lf 138553901154406) (lf 122609573945543) (lf 122609573945543)) (node (lf 1974385) (lf 7969714092754625363980) (lf 1974385) (lf 1974385))) (node (node (lf 2214797335) (lf 819749699241558060) (lf 7674638258362913259556) (lf 2214797335)) (node (lf 100617327796375) (lf 9372026947921477763116) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 1022435872199081998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 7231817309306648477710) (lf 2039929) (lf 2039929))) (node (node (lf 10551960965571011592206) (lf 12214919222) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1532087) (lf 9371972909123995729972) (lf 1532087) (lf 1532087)) (node (lf 16980353229) (lf 1022424878290599968) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 936833390257324052) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605869320014184452) (lf 3162439) (lf 8191102048734865047574) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 1117018060839911524) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893197963) (lf 9372026965513663807564) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 6493893502061884063756) (lf 1958059) (lf 1958059))) (node (node (lf 1140973581) (lf 3187075) (lf 990876587396923418) (lf 1140973581)) (node (lf 3691421747) (lf 16643981342) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092566125265038) (lf 9298240003512342544486) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958563) (lf 792710507210866700) (lf 958563) (lf 958563))) (node (node (lf 3959676955) (lf 1080958476085460999) (lf 8117414160427787976742) (lf 3959676955)) (node (lf 12416639129) (lf 8412634127599762243630) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068439) (lf 124809065988116) (lf 135804653068439) (lf 135804653068439)) (node (lf 1040507) (lf 8191075022739054264334) (lf 1040507) (lf 1040507))) (node (node (lf 88255274414891845003001860) (lf 1116994971095728186) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685090977) (lf 8043744286519220420662) (lf 12685090977) (lf 12685090977)) (node (lf 140202699612367) (lf 1022413883576811558) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375389) (lf 792723697592205332) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3326247) (lf 999906875724562452) (lf 286739)) (node (lf 8486285992611741450374) (lf 1144026464464650316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 9371864826031473524794) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 129757741859012) (lf 1022425979412856888) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1812062219) (lf 3211609) (lf 8191327228716233981974) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 1144050653720461432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849485) (lf 9298140915524447191126) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177901) (lf 6051207673089068548108) (lf 16175177901) (lf 16175177901))) (node (node (lf 7674638256168252850316) (lf 94566925828126) (lf 6936804522011184791584) (lf 7674638256168252850316)) (node (lf 33538661720085) (lf 7896017206044386557996) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 1022418279878557708) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 738668406630416398) (lf 8389599349) (lf 8389599349))) (node (node (lf 6241345549) (lf 1116988374025961518) (lf 999895881279586352) (lf 6241345549)) (node (lf 12685107355) (lf 9150666020136072118318) (lf 12685107355) (lf 12685107355)) (node (lf 1117012018962432152) (lf 124804636934166) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523735135) (lf 8117396132835138928654) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1597603) (lf 3326257) (lf 7305604289999667413014) (lf 1597603)) (node (lf 11879653543) (lf 1026940570734198874) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489772093574) (lf 139650460008506) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500755045) (lf 103361073143868) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5167751181) (lf 3457381) (lf 6789149501329412243482) (lf 5167751181)) (node (lf 11745452199) (lf 12080021534) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898083468) (lf 9371981937213971415130) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 7674539165976971395084) (lf 8523735087) (lf 8523735087))) (node (node (lf 84022336846697872777953286) (lf 126452897726494) (lf 8117504229121800667168) (lf 84022336846697872777953286)) (node (lf 11437512781245968597014) (lf 117659287601196) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 14832836805) (lf 1022405085873045518) (lf 14832836805) (lf 14832836805)) (node (lf 7986667575) (lf 7305586271203111387150) (lf 7986667575) (lf 7986667575))) (node (node (lf 52229017165851) (lf 1116991672560844852) (lf 8191291225207982391364) (lf 52229017165851)) (node (lf 8389107757) (lf 112162266251316) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675162) (lf 1022438072027676698) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 882787994900283412) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 3391803) (lf 720658410730946582) (lf 1237127)) (node (lf 11745452171) (lf 16644104312) (lf 11745452171) (lf 11745452171)) (node (lf 14564270277) (lf 9298140910026889052236) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 124808529248336) (lf 811083) (lf 811083))) (node (node (lf 81604190059559036492267526) (lf 3457387) (lf 7969840201240773361690) (lf 81604190059559036492267526)) (node (lf 11879702697) (lf 1080977167783411742) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967695) (lf 139654083887216) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584161841) (lf 6125057699778824273932) (lf 7584161841) (lf 7584161841))) (node (node (lf 3825410069) (lf 918828890909671468) (lf 828752498369429540) (lf 3825410069)) (node (lf 135801968320663) (lf 98967723868206) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 124804636262420) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528305946681) (lf 8191048001141289992206) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1297054836638023696) (lf 1135007170581987382) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 2089143) (lf 9372062981116543303732) (lf 2089143) (lf 2089143)) (node (lf 69825364451415) (lf 1022438072430329888) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 84669374873620) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384583) (lf 3342663) (lf 8117360108436166410262) (lf 1384583)) (node (lf 97318390292621) (lf 1144039658604183652) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458688581) (lf 8855401038958056620110) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056363) (lf 693631310173995020) (lf 2056363) (lf 2056363))) (node (node (lf 2214731789) (lf 3416479) (lf 6789140497428692369440) (lf 2214731789)) (node (lf 12550840499) (lf 1080989262411497502) (lf 12550840499) (lf 12550840499)) (node (lf 12396576851988690042896) (lf 9372081023002843512934) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974931) (lf 8191183108030599725068) (lf 974931) (lf 974931))) (node (node (lf 120409073868947) (lf 1135001673158066220) (lf 6936804530807277813808) (lf 120409073868947)) (node (lf 12416622761) (lf 8855364992568851546158) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 15234564116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089211) (lf 6789140487533087719438) (lf 2089211) (lf 2089211))) (node (node (lf 125905692598437) (lf 1135009369739460666) (lf 125905692598437) (lf 125905692598437)) (node (lf 4765294659) (lf 8412697182392592056374) (lf 4765294659) (lf 4765294659)) (node (lf 139652943790286) (lf 1022424878693253158) (lf 139652943790286) (lf 139652943790286)) (node (lf 3408159) (lf 828759092217905172) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 990906273405468692) (lf 1204357)) (node (lf 1384489) (lf 13825531982) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 8412679170193105797178) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 882808887701962812) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3342681) (lf 6125039693076896153626) (lf 13624254603)) (node (lf 26941189316623) (lf 837764092583575582) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960662733) (lf 138552827412566) (lf 130306960662733) (lf 130306960662733)) (node (lf 16980484301) (lf 7231799293808627335180) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812127763) (lf 98964972404766) (lf 8191183119025716002848) (lf 1812127763)) (node (lf 101716973740197) (lf 9371756731943835041836) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761491) (lf 1022425976460066828) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 936826793187508238) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241394709) (lf 819754097153851444) (lf 846777891995222072) (lf 6241394709)) (node (lf 12550758555) (lf 9372080992216517935150) (lf 12550758555) (lf 12550758555)) (node (lf 104576584825608357357895706) (lf 1022408385213284378) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17114718431) (lf 8117414147233648443406) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 172037) (lf 3522869) (lf 8191048005539336503318) (lf 172037)) (node (lf 12416589993) (lf 1135026961925505114) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 9372026955618059157562) (lf 5973286983) (lf 5973286983)) (node (lf 108807456308923179341512744) (lf 1022435875822960708) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552868493) (lf 3424615) (lf 6789194537325686030362) (lf 112711552868493)) (node (lf 16040452239) (lf 12214255646) (lf 16040452239) (lf 16040452239)) (node (lf 43435743043599) (lf 9372063002007264231514) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 693631315408535564) (lf 16175194319) (lf 16175194319))) (node (node (lf 118209782145171) (lf 138547391594526) (lf 8191345248612301635616) (lf 118209782145171)) (node (lf 12416639143) (lf 125355869110316) (lf 12416639143) (lf 12416639143)) (node (lf 14765670596) (lf 1022413881966198798) (lf 14765670596) (lf 14765670596)) (node (lf 16712130743) (lf 8191029986742780477454) (lf 16712130743) (lf 16712130743))) (node (node (lf 17044242358287) (lf 1144013270459334708) (lf 8191327260602071187536) (lf 17044242358287)) (node (lf 103916399665325) (lf 117659824472116) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810525) (lf 1130525562596212762) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 999881586956746772) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204807) (lf 3522875) (lf 8117306065240637866006) (lf 204807)) (node (lf 1417261) (lf 16912539772) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 136353133035596) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 1130525567025397852) (lf 1958125) (lf 1958125))) (node (node (lf 113811198713999) (lf 3482023) (lf 8191237158922709663770) (lf 113811198713999)) (node (lf 132503030833321) (lf 1080981565829988382) (lf 132503030833321) (lf 132503030833321)) (node (lf 131406606491847) (lf 9150621013826612281444) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507057660081) (lf 8191093036038052151308) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5973155865) (lf 11543814188) (lf 8191345250811324891172) (lf 5973155865)) (node (lf 66524279136309) (lf 100067235512366) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415303) (lf 124805710135316) (lf 135804250415303) (lf 135804250415303)) (node (lf 66527500640313) (lf 6493974567954688507918) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11476967587) (lf 981886982274367546) (lf 11476967587) (lf 11476967587)) (node (lf 139650460467374) (lf 9297996782744185028662) (lf 139650460467374) (lf 139650460467374)) (node (lf 69825364451359) (lf 124805308022816) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277077) (lf 828750296124751892) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384581) (lf 3490125) (lf 7305739397988488773654) (lf 1384581)) (node (lf 103915728511141) (lf 1117019159478976517) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 9298140911126400680014) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 792710503452540940) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436088337) (lf 3539325) (lf 6494001599448057430048) (lf 5436088337)) (node (lf 12282388643) (lf 1144040757645852702) (lf 12282388643) (lf 12282388643)) (node (lf 132505178595533) (lf 138001326563388) (lf 132505178595533) (lf 132505178595533)) (node (lf 679987) (lf 8191201122429109239820) (lf 679987) (lf 679987))) (node (node (lf 119859250946194) (lf 819750798618968110) (lf 7674692308155511570480) (lf 119859250946194)) (node (lf 136901614280857) (lf 9298122879135705120814) (lf 136901614280857) (lf 136901614280857)) (node (lf 1777753) (lf 1130491477466808342) (lf 1777753) (lf 1777753)) (node (lf 8389566557) (lf 7674584203072756809742) (lf 8389566557) (lf 8389566557))) (node (node (lf 8412526037914533249156) (lf 981896877879017548) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8338874188302428700867) (lf 131953610063926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 124805710676006) (lf 811075) (lf 811075)) (node (lf 3178785) (lf 999895880608120852) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 120953259130900) (lf 1204359)) (node (lf 7046766631) (lf 14362386518) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821735768159698950) (lf 8855419042361449857082) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563297027211302) (lf 936852083230507068) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476885643) (lf 3473755) (lf 7231844337501482516506) (lf 11476885643)) (node (lf 11142328842320922066958) (lf 1135001672419213342) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 121509793800333) (lf 9372026971011221946454) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 675616916899020812) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 113258757996574) (lf 8191201133424225517600) (lf 12013756563)) (node (lf 103366442524850) (lf 7527109346167288709164) (lf 103366442524850) (lf 103366442524850)) (node (lf 14698602707) (lf 1022439170599796748) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 5682272792713718054926) (lf 8121147495) (lf 8121147495))) (node (node (lf 4093812749) (lf 981883680853491717) (lf 999900279326097464) (lf 4093812749)) (node (lf 4094124085) (lf 9150404814656219037748) (lf 4094124085) (lf 4094124085)) (node (lf 122610379350219) (lf 1022420479841370138) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523817073) (lf 8191327224318187470862) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1351813) (lf 3506487) (lf 6789122477532624715798) (lf 1351813)) (node (lf 3959808043) (lf 15436128358) (lf 3959808043) (lf 3959808043)) (node (lf 7047028805) (lf 113263388508236) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 1022431477910601798) (lf 909421) (lf 909421))) (node (node (lf 918828891447050372) (lf 3178857) (lf 8191147086930162090010) (lf 918828891447050372)) (node (lf 62125695688749) (lf 1080966172666970142) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644899552838074382) (lf 138553766936676) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 6789122472035066576908) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870386017198214) (lf 783720902088310828) (lf 7305658340891777351716) (lf 963870386017198214)) (node (lf 135802102669479) (lf 139649520484396) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775720983) (lf 882783598934523918) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 6125012664882062114830) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551681742394114621454) (lf 963870384741597238) (lf 990910672257384536) (lf 10551681742394114621454)) (node (lf 16980091061) (lf 136351522422836) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 1022413883174158368) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 792718200033984532) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598033) (lf 3195205) (lf 7231871356900223533078) (lf 598033)) (node (lf 33538124849165) (lf 1035953267681312868) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698520779) (lf 8855464088253328293964) (lf 14698520779) (lf 14698520779)) (node (lf 1941675) (lf 5682236762817187397644) (lf 1941675) (lf 1941675))) (node (node (lf 7600842263877932630150) (lf 3506547) (lf 936833391868379162) (lf 7600842263877932630150)) (node (lf 16174686377) (lf 1144034160575987742) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297862) (lf 9372026978707803340900) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1085498367919390896) (lf 6936768482219049484300) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12416458905) (lf 1026915281966759980) (lf 6936804525309719674918) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 102266258800686) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976631447) (lf 124807186710548) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905708208312) (lf 7305631307199385174030) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1351717) (lf 1026922978548154426) (lf 1351717) (lf 1351717)) (node (lf 1515697) (lf 8486421108292781178934) (lf 1515697) (lf 1515697)) (node (lf 69825364353055) (lf 846766896543399972) (lf 69825364353055) (lf 69825364353055)) (node (lf 3227927) (lf 990879885126008852) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646737) (lf 3244369) (lf 7969840199041750106134) (lf 1646737)) (node (lf 130304007577741) (lf 1135033558995271782) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 136353267253326) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693645) (lf 891789696731086860) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 3441023) (lf 6789194540624220913696) (lf 11879456911)) (node (lf 6863008549520194945170) (lf 1144050653250650142) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178579145) (lf 693631315072991244) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023635) (lf 8117504218126684389388) (lf 2023635) (lf 2023635))) (node (node (lf 2214813717) (lf 11678031918) (lf 846773493948710960) (lf 2214813717)) (node (lf 1531963) (lf 125356003328046) (lf 1531963) (lf 1531963)) (node (lf 1549304248486395928) (lf 1022420479572934678) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 114852565098911132447113276) (lf 6936723447322287325198) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 56628003282983) (lf 13691314252) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681079912863791333380) (lf 8486529194683838267446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 1130506872374657072) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 990893079265738772) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548871) (lf 3227943) (lf 999902477677985812) (lf 548871)) (node (lf 127005875298467) (lf 1117004866700378188) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758963909) (lf 9372062982216054931510) (lf 13758963909) (lf 13758963909)) (node (lf 107598678076773038304280612) (lf 846777891659677752) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1138699) (lf 3424599) (lf 8191246163922941165590) (lf 1138699)) (node (lf 6936768500368374268044) (lf 1144046255204073479) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 119861129461846) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177957) (lf 76972793430028) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879587985) (lf 3342721) (lf 8117360113933724549152) (lf 11879587985)) (node (lf 33538930286629) (lf 9371729710346070769708) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080978823360118928) (lf 1022407284762116108) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1859763) (lf 675618010907705358) (lf 1859763) (lf 1859763))) (node (node (lf 4093861909) (lf 1080959577006932014) (lf 8191291214212866113584) (lf 4093861909)) (node (lf 11585104749883086422042) (lf 8855464071760653877294) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136903762043033) (lf 1022438071759241238) (lf 136903762043033) (lf 136903762043033)) (node (lf 1139548160517701820) (lf 6936804512115580141582) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597579) (lf 3244337) (lf 6789095455934860443670) (lf 1597579)) (node (lf 7046832169) (lf 14630469637) (lf 7046832169) (lf 7046832169)) (node (lf 7896134315035445444742) (lf 131953878499386) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1071983720075411622) (lf 999902478013808700) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5167489035) (lf 3514795) (lf 8191075029336124031002) (lf 5167489035)) (node (lf 11879702671) (lf 1080959575597105182) (lf 11879702671) (lf 11879702671)) (node (lf 8707800064226900869260) (lf 138553095848026) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 6789095450437302304780) (lf 7449927759) (lf 7449927759))) (node (node (lf 30238650343447) (lf 1105950) (lf 7674737335355692335136) (lf 30238650343447)) (node (lf 31339772698647) (lf 9371783753541599313964) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832836819) (lf 1130485979371716622) (lf 14832836819) (lf 14832836819)) (node (lf 8523800631) (lf 6789077437138304417806) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164998019837231116) (lf 1026919680013271092) (lf 8191345264005464424508) (lf 10478164998019837231116)) (node (lf 4094074925) (lf 8412553066105004310580) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066907) (lf 1130517866014703642) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 792716001010696212) (lf 3195139) (lf 3195139)))) (node (node (node (lf 319495) (lf 3277113) (lf 7969714098252183502870) (lf 319495)) (node (lf 11611234443) (lf 16643981317) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 8412697194487219961932) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 1022435876628267088) (lf 909411) (lf 909411))) (node (node (lf 43433863553039) (lf 3359083) (lf 8191183115727181119514) (lf 43433863553039)) (node (lf 11879702701) (lf 1080976068271767582) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 139653412798566) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210993) (lf 8117288045344570212364) (lf 7584210993) (lf 7584210993))) (node (node (lf 3825410071) (lf 837764092583575557) (lf 8191147092427720228900) (lf 3825410071)) (node (lf 12282290327) (lf 9372062976718496792620) (lf 12282290327) (lf 12282290327)) (node (lf 103367511432038939215151126) (lf 1022439170734014478) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147449) (lf 7305604285601620901902) (lf 8121147449) (lf 8121147449))) (node (node (lf 1318945) (lf 1026920779524898870) (lf 1318945) (lf 1318945)) (node (lf 1532079) (lf 9371981916323250487348) (lf 1532079) (lf 1532079)) (node (lf 138553297944780) (lf 1022425977802244128) (lf 138553297944780) (lf 138553297944780)) (node (lf 3162383) (lf 972862187813158932) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1106053) (lf 3211591) (lf 747680008495218710) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 1117018059967332359) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504387) (lf 9298276018015710412876) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 6936615359831718608908) (lf 1859787) (lf 1859787))) (node (node (lf 2214731791) (lf 3219847) (lf 999883786651680794) (lf 2214731791)) (node (lf 3959857203) (lf 16912449566) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092016033906830) (lf 9372026979807314968678) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958547) (lf 6936804511016068513804) (lf 958547) (lf 958547))) (node (node (lf 6107160603) (lf 1116987274514333740) (lf 8191201136722760400934) (lf 6107160603)) (node (lf 16711622839) (lf 8855355985369596788782) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 124809334456340) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007707) (lf 720654012684435470) (lf 1007707) (lf 1007707))) (node (node (lf 99517413499043) (lf 1116994971229945914) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685025441) (lf 117659958689846) (lf 12685025441) (lf 12685025441)) (node (lf 140202699579599) (lf 1022418281623388198) (lf 140202699579599) (lf 140202699579599)) (node (lf 3440925) (lf 846766893925957652) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548899) (lf 3375405) (lf 107759119400980) (lf 548899)) (node (lf 8486322021408760414342) (lf 1144026464598868044) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 113262180548666) (lf 1630279) (lf 1630279)) (node (lf 129757741858980) (lf 1022431476971077688) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 9597722763) (lf 3227993) (lf 8191345243114743496726) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 1144052852743716988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 125358687682646) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484325) (lf 6124994649384040972300) (lf 16980484325) (lf 16980484325))) (node (node (lf 1204243) (lf 95666437472286) (lf 7674674284960909033504) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 8043591158634331406380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107619411) (lf 846753702403866636) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 792711602964168718) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241624091) (lf 1135002772535476270) (lf 7969840217733447778360) (lf 6241624091)) (node (lf 103916399648923) (lf 9298239972726016966702) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 1022405086678351898) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 8191183109130111352846) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 7674539171474529533974) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1080983766262743130) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 8855464078357723643962) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 124807187071036) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017446539126980612) (lf 3506533) (lf 6936723453919357091866) (lf 81000834017446539126980612)) (node (lf 11745452175) (lf 1080962874132037662) (lf 11745452175) (lf 11745452175)) (node (lf 1695823) (lf 9298239996915272777818) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 7969687071156861091852) (lf 7449731119) (lf 7449731119))) (node (node (lf 84023517438318590189256710) (lf 131950321729566) (lf 8191291205416773091360) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 9298122878036193493036) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120960776290500) (lf 1130491476929937422) (lf 120960776290500) (lf 120960776290500)) (node (lf 17114800375) (lf 7674521152677973508110) (lf 17114800375) (lf 17114800375))) (node (node (lf 18144022421519) (lf 1135006070465789957) (lf 8191345268403510935620) (lf 18144022421519)) (node (lf 12685107381) (lf 7896134304032744914996) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 1130524463084568602) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 891795194289242132) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 3440955) (lf 6125057705276382412822) (lf 1368199)) (node (lf 12550758563) (lf 16912449541) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 125358016593996) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 1022439175700070488) (lf 811051) (lf 811051))) (node (node (lf 81605370651179753903570950) (lf 3506539) (lf 8117414153830718210074) (lf 81605370651179753903570950)) (node (lf 11879702673) (lf 1117005965339246622) (lf 11879702673) (lf 11879702673)) (node (lf 122609439695047) (lf 138555109113976) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129454063665) (lf 6493992581253686394892) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 981879282806915077) (lf 8191201135623248773156) (lf 5972893717)) (node (lf 9076626847213796245654) (lf 9371756733043346669614) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 124804904730644) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121032793) (lf 693632414920163342) (lf 8121032793) (lf 8121032793))) (node (node (lf 10805772432) (lf 1135007170716205110) (lf 10805772432) (lf 10805772432)) (node (lf 2089135) (lf 9372080995515052818484) (lf 2089135) (lf 2089135)) (node (lf 52232909938719) (lf 1130524463487221792) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178773) (lf 738678302235164692) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646727) (lf 3375437) (lf 8191147084731138834454) (lf 1646727)) (node (lf 103915460059301) (lf 1144039658738401380) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 9150548944137946316878) (lf 42336231399437) (lf 42336231399437)) (node (lf 1663147) (lf 720652908340871180) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 3441021) (lf 6936714450018637217824) (lf 3288473613)) (node (lf 12148170915) (lf 1117018059967332382) (lf 12148170915) (lf 12148170915)) (node (lf 101553901283135817486237712) (lf 9298276037806919712880) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 7674692288364302270476) (lf 974899) (lf 974899))) (node (node (lf 120409073868939) (lf 1144008872278605868) (lf 828759095439196208) (lf 120409073868939)) (node (lf 12416622745) (lf 8043744282121173909550) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 1022401787874983958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056411) (lf 6936714440123032567822) (lf 2056411) (lf 2056411))) (node (node (lf 125906229502117) (lf 1144016568994218042) (lf 125906229502117) (lf 125906229502117)) (node (lf 13356277955) (lf 9298140897932261146678) (lf 13356277955) (lf 13356277955)) (node (lf 139652943757518) (lf 1022425978204897318) (lf 139652943757518) (lf 139652943757518)) (node (lf 3473695) (lf 846773490995822612) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 999913472794427412) (lf 1335429)) (node (lf 2751782949) (lf 1026933973664432206) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 8855401027962940342330) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 1022424880169648188) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403045515) (lf 3359067) (lf 6493974574551758274586) (lf 10403045515)) (node (lf 11142328842871013457958) (lf 918828887084204062) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 121510062301325) (lf 139652339056726) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484269) (lf 7969669056758351577100) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403111059) (lf 98965106622494) (lf 828750299346173984) (lf 10403111059)) (node (lf 103915996995749) (lf 7527091331768779194412) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794259) (lf 1022431474018287628) (lf 1794259) (lf 1794259)) (node (lf 7852564533) (lf 990869989521260558) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093911053) (lf 837768495663366196) (lf 8191291218610912624696) (lf 4093911053)) (node (lf 9224218816401005428890) (lf 8043600170231632674868) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584816600607743361050) (lf 1022413882771505178) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1148555360443678942) (lf 8191201123528620867598) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 303109) (lf 3408183) (lf 693636812966674454) (lf 303109)) (node (lf 1400875) (lf 15301640197) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 9298276008120105762874) (lf 7047028807) (lf 7047028807)) (node (lf 108807751456828358694338600) (lf 1022438074846249028) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 774698310208405636) (lf 3457383) (lf 6936768489915630878746) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 1026920777309929502) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104501263) (lf 126459138850916) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194287) (lf 6051252709085342334988) (lf 16175194287) (lf 16175194287))) (node (node (lf 819738705199775878) (lf 138547525812254) (lf 990879885931806752) (lf 819738705199775878)) (node (lf 12416639127) (lf 131952938975276) (lf 12416639127) (lf 12416639127)) (node (lf 14765719748) (lf 1022418280012775438) (lf 14765719748) (lf 14765719748)) (node (lf 17114783975) (lf 675618016410648590) (lf 17114783975) (lf 17114783975))) (node (node (lf 52228882915351) (lf 837769595174993974) (lf 8191345275000580702288) (lf 52228882915351)) (node (lf 139100906021045) (lf 119858847760436) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605901) (lf 124804905369626) (lf 68725718605901) (lf 68725718605901)) (node (lf 3211529) (lf 82470351585300) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204805) (lf 3350935) (lf 8191093041535610290198) (lf 204805)) (node (lf 33538393350181) (lf 17046741118) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107553867) (lf 138552156323916) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 124809334554716) (lf 1941731) (lf 1941731))) (node (node (lf 113811198697611) (lf 3359091) (lf 8191246166121964421146) (lf 113811198697611)) (node (lf 11879686289) (lf 14630469662) (lf 11879686289) (lf 11879686289)) (node (lf 122609439662223) (lf 9298194966416557129828) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507124990160) (lf 6936723446222775697420) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10805780631) (lf 11543085063) (lf 6789194543922755797030) (lf 10805780631)) (node (lf 66524279136297) (lf 8412535048407959912494) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441649815) (lf 124806381305876) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775325369) (lf 6789122473134578204686) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013838499) (lf 12482723845) (lf 12013838499) (lf 12013838499)) (node (lf 1548473) (lf 8043699250522946633782) (lf 1548473) (lf 1548473)) (node (lf 69825364418639) (lf 1022408385884373028) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326229) (lf 846764694902669332) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646725) (lf 3457359) (lf 8117396137233185439766) (lf 1646725)) (node (lf 97318390243469) (lf 1117019160351539302) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140365) (lf 125358150811726) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389533805) (lf 828739301008375820) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436219409) (lf 3359103) (lf 6789149504627947126816) (lf 5436219409)) (node (lf 12282388627) (lf 1117024657037197342) (lf 12282388627) (lf 12282388627)) (node (lf 114912858316945) (lf 1022395190134030348) (lf 114912858316945) (lf 114912858316945)) (node (lf 111830139851395718072385586) (lf 846753702739410956) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 119859250946186) (lf 819750798753185838) (lf 7969840213335401267248) (lf 119859250946186)) (node (lf 16711622825) (lf 119858445107246) (lf 16711622825) (lf 16711622825)) (node (lf 1549287205854838808) (lf 1022407285433204758) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8389566525) (lf 8117306060842591354894) (lf 8389566525) (lf 8389566525))) (node (node (lf 8412526040113556504708) (lf 13690830853) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 136351656640566) (lf 1613893) (lf 1613893)) (node (lf 811043) (lf 1022418282294476848) (lf 811043) (lf 811043)) (node (lf 3244321) (lf 96764002959380) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 122052770775060) (lf 1335431)) (node (lf 3288670245) (lf 14362402902) (lf 3288670245) (lf 3288670245)) (node (lf 118211393151171) (lf 9150566947541339553850) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143297191) (lf 1022431477239513148) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624369291) (lf 3490139) (lf 7305631313796454940698) (lf 13624369291)) (node (lf 11879702699) (lf 837765192095219742) (lf 11879702699) (lf 11879702699)) (node (lf 130305886822541) (lf 125358956118106) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523751535) (lf 5903651734897633214476) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161240211) (lf 119855827861534) (lf 846764697855688736) (lf 14161240211)) (node (lf 101167217918116) (lf 7896044227642150830124) (lf 101167217918116) (lf 101167217918116)) (node (lf 14430134467) (lf 1130525561656688652) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 5903633721598635327502) (lf 8121147479) (lf 8121147479))) (node (node (lf 6241296397) (lf 981883683739484212) (lf 8191237177614407335996) (lf 6241296397)) (node (lf 68723570860085) (lf 9371765743541136310324) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610379350171) (lf 1130506870898262042) (lf 122610379350171) (lf 122610379350171)) (node (lf 8389599345) (lf 8191345238716696985614) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1613957) (lf 3522871) (lf 6936696430122569564182) (lf 1613957)) (node (lf 3959775243) (lf 15436144742) (lf 3959775243) (lf 3959775243)) (node (lf 5973352521) (lf 8855365009061525962828) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 1022435875957178438) (lf 893027) (lf 893027))) (node (node (lf 918828891648401540) (lf 3211625) (lf 792718203792261146) (lf 918828891648401540)) (node (lf 11215841098488869093392) (lf 1116994970222805022) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912858300615) (lf 139653278580836) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 6936696424625011425292) (lf 17114718415) (lf 17114718415))) (node (node (lf 963870385950048390) (lf 810742494416699397) (lf 6789194542823244169252) (lf 963870385950048390)) (node (lf 135802102669463) (lf 9371972904725949218860) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1022424877082640398) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 6493947546356924235790) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960966121102983190) (lf 981884783251111990) (lf 999917871512141912) (lf 10551960966121102983190)) (node (lf 16980091053) (lf 138550545711156) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 1022418281220735008) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 828746997589819412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335897) (lf 3260741) (lf 7305658333195195957270) (lf 335897)) (node (lf 90671650296583557193433100) (lf 1080989263820882020) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 9371972922318135263308) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 5903597691702104670220) (lf 1958115) (lf 1958115))) (node (node (lf 927837190414786694) (lf 3539315) (lf 8191327230915257237530) (lf 927837190414786694)) (node (lf 16174686353) (lf 15301640222) (lf 16174686353) (lf 16174686353)) (node (lf 8191291231262545068174) (lf 9298276031209849946212) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507124760752) (lf 7674638245168773726220) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14563942553) (lf 1026915279751708679) (lf 828753597881057318) (lf 14563942553)) (node (lf 12416639157) (lf 9297996778346138517550) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 124807723646996) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905708208312) (lf 7674566188674247294990) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 55528894341157) (lf 1035930177802911802) (lf 55528894341157) (lf 55528894341157)) (node (lf 1515681) (lf 8855355989767643299894) (lf 1515681) (lf 1515681)) (node (lf 12913148743045081579550) (lf 1022420480512458788) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277079) (lf 999887084514967572) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384601) (lf 3260753) (lf 8117414151631694954518) (lf 1384601)) (node (lf 103915460010125) (lf 1144040758115811430) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 138552290541646) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693613) (lf 936825693675880460) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940559) (lf 3473791) (lf 6936768493214165762080) (lf 14026940559)) (node (lf 1482805) (lf 6641611587432091074604) (lf 1482805) (lf 1482805)) (node (lf 132505178579089) (lf 1022401787203895308) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 8191291194421656813580) (lf 2023603) (lf 2023603))) (node (node (lf 2214813709) (lf 11677319175) (lf 7305793455477668479024) (lf 2214813709)) (node (lf 11585104750433446281258) (lf 131953073193006) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14564384969) (lf 1022424877619511318) (lf 14564384969) (lf 14564384969)) (node (lf 139104127525053) (lf 6936768483318561112078) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 56628540203047) (lf 1026932874152804428) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940559313576148996) (lf 8855464076158700388406) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859747) (lf 1022424879364341808) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 999900278654697492) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p37307 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3a411c6b705a21b6225ac7230d561d940ff8f69227a12d4411531b86ce1cd43ad531986e20c7a98bc5810ad14c5646a88aca6270d9c18f47b991c21ee403252d589e24b5403253119156238c477530f82b20212986c58b0eb90a8e151820ca6170dac0424d27a616352469585630352349a985c1af035635c42b18db49aeb374c6c88d2f0ac606d46ba47d991ca1f6246cc8ed11b21bda977d2ef0fb91f4647387d0a61316d42985307873e2c82593cb15073e2c9a982c5b713f94c0e088812ea6034c0464085cb192d4c062e685d118d54bfe65492fd98e6175c64352fb82b604da97cc845104d4bde21584e6a5eb238c41c52f38e2e4bc647188db0ded223e470888e8f8f23943e352ef91c21fda976c8b710a11f0647387c0a5d7057c0838084a5cf198497386d8a5d30e8c1cf8940a5cf1be4972c3dd0eb54b8e2278758a5c3042404252df838e0faa96eca391476021296dd1d9106d4b662be87bb80ca1eec44852d5a5aa1ee296bc88f25ab238443e43e387c61b623ffc8e10ffd29be5368a6f01094b4e07f8084a5a3058404252cf8ede1dc40ba41778b0215b20bac177004605d2966c2df05ba0212965c23b07460e0a964c38325861662963c2fb05f249e2962c76705d205ac8f385932587215442c88a0a55f1cb4957525b8ede496a443c8e3110d470628b91c0a583058411a92bf8216021290bc76902d216e490b52bd90b2215295dc83b116f235445b525f8ca6497c42852b9884a188a95bd20511d14ad617492b38ed20dfa931c5f324c54ac633387050b614abe095832ea55b1a243c152ab89ea1382954c4590945471e22e85170b7e16c28e2c771238a0e5c8e382f905f649f2953c7bb00c947163b8866f049e09448e2484591c22112952c8931093229442452a38a1e151a3d9c7b3101d4a8634586d6a53f1adc36e48cd919a194a94ec6b30f2d4a6e346929988c64a2a93dc4131f3123ae3b8870905f20bec93d85b28f571eac475424b849619c294bc40b09454a563848530912f23e444b52938d5a4842900c77102de11a490092918ee209440b78396a51f01f404081ce84131094104528d8d6a48e2925c06524960d722b8c117027d146628c851b005d15ae2b886fd0ad54a2e35a8670a5131194230802e8c3b17cc30e52878e721e5a942c68911914a0e2fd85ff04194a063d988c70ca5473e1ec86d8913f473c90847af8f5e227a93fc8ed113149f6234927b88ce00ba93cc45f08b600ba283c507113149de0158172a4eb18ac30d5273916a23f2938c5fd0bfe00ba439c8d510e549be33c84eb08a602b423f526d8d3248e2464c77107661e0a459c5f90d1e183a426c5f90d2648e2411c5f30ca623243d5881b116623ec14e861d096e1e3a3d6c5f3109a21443d587ad103622cc466829d0c3a12d432947b18f62208a935c61b24d3207445ac8e31169499e11e8296a4cb08e415e8296a4c7104c30e52618f1e494414b525f91aa23328fec767047a05a48fe878ea4bb08f41748386a4b717043c0486f8b2211fc44b88f910dd463636886cb2319496644b88f911d1495e3b2878f24a20a6a92ac8d5103d494e3b2823d053a1e3c928c81f11aa23fa927c20b0d7a083a926c35b00ca492e42387bb91a61eea924c3ef0851491e01e822b03a607d2922c04f045a0a8c10540b7807609ec05b52438d6e02fc05b868b012a093433842098e7e0822920c6ff0e1215a291fc54b0aa21c2a88bd11721fa08a48855117844a089c88b523d8bf6187c338512783a607ca891c04f0482090c1065121a24210cc2189122a243449c21c9120a477371c2198dc8899f133c89584312249133e21b843d22410fc626783f1084d48e63b882450ce148de027822f010948d62d48670a4671dbc91280b904821a64918c45d0ce1158603e807b00d2083c016842a8ab715842ad870aa45f111c2628508a2631b343689130a45b047c28b8172a45709fc9125229a44a02e434c8288a44f0e340b85225807602da3fec8e70ff948860279220a44708ac02781d3041d487e151921ea443083c00b8084a43f013c116821090cb2394432521d870e071442688ed0fd9486e3b192190b2a0e0444b86e90f6623a43be52198ec6212c42987b30f5e23a444f85930b2a1b9c321877ca42f0e1437a8596a42b1dac3478782a4270ddc1bc8084a4231d94393878ea41f48343be88e90f66212c46b837f0c9e1bda906c63f0c8a1bdc1bf920b91b6238c42752098eca47b48ed878e90e3204443891d70ca21202903c51d0ede47442d984670851481647c884aa4071dbc28b85aa8a0f1eac47d45018a0201f428352018e1216ca8e1d1c30b65475e34291d6a3ff1a5c1df828ca3fb476c1c151d38be21c5c33f91d2a3f71dac34b83bf0f0547e61768320a3ef17e430651f58fba23843e551f38e821c2a8f8c1dd057209828f7c76f08ba16c23c4c76b0d2a1e228f6c76502ca0e8411d8382a3d70dc418e51e9889a1d628f3c16b070d479609581bea3c71dbc28e85e108c616aa8f0c76f0a3a178423185b2a3bf07bc8eec5f90816184a8edc8fb23b323b442651d7815a099a8eac2e706fd474e0ef8608a3a3118c28e85b2a39f194c47d88ed119147361748384a3971d9c0b58382a39323e447b51c78b621c241cb51c58b62470e2918525005d08262fd86bd041218a28e0c5c10b55) (ReplayFast.packedGroup 6 0x1dac3c347838ed61e0a3c0c76b0f013db60258f6ca38f1dbc8e353518d0e47da996c68d26594ac63b792b0a507013c941534f82d648648e55349879205d23d2c7a500214ca607b9322a5ef1cbc3ad4b7396e607fc97b532590fa13ca991c43325a94bde578812b19312dce5b9812b154d4ae60ff8cc0a4c3036404c9251813619c28f4c59f02e947467458fa5030a40827f1c70b02423f8a874c66904a2093c38590418a3e14840174fe38cd2199c05092709ee345648b6832720d13db607f84c31eb53da637d87589eb7026c06d4f218096013c15b4f0d8d5a1774065921124a20a72766c67f03be098275bcca70baa2b9a6bbc7330d6a28f62fd92b893bf277c028856a8f1f1aa4391878e86d70b6c456436986d60da2306d1e90c19285e39985810eb9280e013846525ed27c62c0856a93bf1ccc2b5856d07e610a24dfc5150a6526f60be81911d6126ee0ad81590eb914ae295870a93531ad422c84e2934f145c385436986d202124cdc99b032a0664742499ba036064478149958e6a0da43ad49939e72397c0c28f0a930b3d6c82081b5213925e67a68f19030a39a24b9d0a5209206d47b1492b803600740b949098d6a236e27a86dc918f16243ac48ad8d6a13ec36e47ad8d6a13e436b4019807a294400c83c70f5a0e64456884b86e20c8a3d6c019265a294401f91f70f5a4c64171870912aa28e43418713103e08ec3b1884b0efa4c94474484b807e0dfa40fc3c713b11eb600c8a51007e47dc3d68a39078e1a0c35b876313b2268c11d81df05ce4c949a447ad80324cb44aa401980320dc498c84b58dfe1d6a0fec5f303f90dfe2da853483fb1aa4395890880cf25844a1893d129217cc354872b03fe08f4994403186a20c3a00cca5125ce07f44568763007e47dc033801700ea00c4192820b267a00644b989a7132e26a433d823d05d20dfc0ff872b0d5221443d688d5096a266a00cc06700ea005c9738a5103fa22b4018832504164cf43b1803f23ee24ac34180191306277452d823923aa07fc39586a910a21eb446a8a17096b207c35a9347052d006652892e703fa22b4018892b0d060b9438a806700ea005c192820b267a1d8c01f85f1003225e44c2823b06fe1cac425884f11f2238c47488db118d00669738a5103fa22b4018892b03be17c400b80130d061c540338075064a082c99e876300e200ec00c803d007e01dc11c899323aa212c47c88a9101e23a49a4860904ce1df433186b30d6a16d423c80dd085212ac50189f1096a28324c9c1df04aa4cf452888ad007a277c0ff83c3227524ae48a8954921307fc30d48ad807600f41cc82bb25d2265c1d4894885770b64148403183fa24ac4d186830ec600fc8fb80310e8a1c5445689b7138e24244ba823d05ce47542f881df109623e4454880f105e181c3048261061e0c4c113843d057625060a6924c915b00fc8fb8a3903be1cd438a876313b222b4173884b11f223da3d9c7b3109524ae4d1895513860d9c0fe803b007a01d416c828b267219a43379123007e47dc51c8015002605c439a807300ce24ac1a781390e1615343ae492b8cf61c2438a8763125623a447c884b115924ae3b1803b007e1df42da84ab0b6216ec2de89f492330f344e1491585b24c8a0fec1fd05da4c62487d269052d231e3be86f70b6a143429a41fd80ce01d400b8073078a082c99e803d00764d343b1803f23ee01c400a80130e8a0f2406c8137132607f439388c7121e0ea44b9891513521ab411c81ff1232413c7b48ecd0376096c930491984721ab412b825d24c23a3c0dd8e62921f0eac4a048c7807e47dc51c8075002e019c03983c5007a00ec9a6820b267a005409b89551346004c038806701b200f40ef88c7269e28f40ff897c91ef20bc18783510eb5231e01d803d121e24ac0ff913b1fc63b341ed819121d107f601e803b269a0f244c9801500e6019c09b801300e2036403a801704161d8c0188019007e01dc4e38909132a25d44a18919139219ec35683a90472077c391934f03fa231c35a89bb0852032c7b78f711e423dcc78683db07ae050c2188eb7249a3db2463c03d2692231c47c8d771a6223dc0dd878e918f17c49a488f9118e23dc329878f08a217242ed85d50bba19c44de89bf13760e548e84993802a01cc0338137002601c406c8075002e082c01e8993136629b44e8893912de29fc1d481df03fe4d3a99ec5fb26794d3e89d904f1ed20f6c0d790e8a69b0b64122828aa6974cd47e04839909e238c41c832aa693203c130934785721b629a2d14b20a60c9c89d481391aa204a9a1c1851b1d4d0635a86d8a67f425c7e981851d75475611e91d49fa3425475c81851fa14cf6398931ea6770ae414b53398d621b6299bc50f0b9a164a43bc8d510ed22b645682e713b122b64ec88ad12f94cd69998ebf030a426a999c17d03223aa298cc03d26314cc617e870aa65f1da4456c23d06fd20ce45688d510654cb601d803d05960904145532b9156238c40853298c364bb41bf5313a4aa2142905d20b0ded49ae01e82eb26250a6e354872b03fe49ac14d481991f22062993c1df1bbd3d4610b8df49d6f3adc01d803d1cc203b47a84eb7807600f475b532591f2212c1bf5323807600f436c866505153ade07380e51d6d12d611c867f03be12d2990c1df22754c7e3588624a63b0f7436c513d8eca)) (q (ReplayFast.packedGroup 6 0x2be456c93d787922af41e78aa70ec605a41d293d6a5bf0fbc29952c586a24b7a467d2c50b26193c46753e98cde0a329f3c12b0e5a4a8a9eed3dd19454f961748380a7bf1d9c9ef53e3a4320e029f0c15b02794f762da83c90ece2fd41e7816727ba4f7e6658b7f27ae309a9eecccb074a309a9edc101094d2f269ec8bc9073a30ca9ecc3ab074a2ea29ebd21924b94f56287823d25894f4e22c85e8a7a308bc10853cf80f601fc0e753cda79a0eac1d38b42a79b2f241d68b12a79705740e7807b06f54f2603e840ca78f145429853c5a5f20b129e1c0790a154f060b28380a77f0bb418e53bd871a05d2846d08d035e3e72140c2810ce14eee0ab8136a77307bc3498612a76f08ec1c153b585da1c2a9d9c09901c14ec61288518a75f024c91253ad8b7216529d5c7eb03494ea68e0865b24b54e9e39b86b90f2d4e9601282fc8a5f145c29746bd8d7a188a9d1c7310d1e48543ad860f077e0ef41bb93a183ae07c29cfc40f0c514e761f78426a73716fc28b840b0a694e6635c87370c454e5e28a852ea72b4e2c469539387561df29c8c3fb10ae01929c7c68f0f014e3639985850eb14e2e3d7890122794e262e08784919f1ebc46753878d1e47da9c2c09701b14e0e2c4875ca703045c932c159026d277e39989df02b204dc932802b08514dfe1228396a6fb221c44d537b90561eda42ac85511314de61738380a6ef0bf40128170a6eb077c47b5373812e038292cc40b0a6546fe3db882b058546763a9874f233946668df9198a1c349643be50c3a1861d4487047c98f4e1f229b8c3cf0bdd4dbe39985870eb94a5e3489296a6db025c06d536b8d824da639787968a8b1ca42a288fca6cf0b3c16680848a8b221c2a285750ec14d962df9202a6c71b0494353618d22102c8fb45c38d2a170c3c0535d847a4d729afc3b324294d761d2877d256e0e0a9adc0ff01bd4d6634a8782a6af1afc94351bf8ea246fa9aac54f0b194d4e34a85c50f014d3628785b7266f11542c85333844a4932994c23103f14c8e22b8590a6070b5c1698084a597045c09b52c982ce11542ca52758f6e20ac16252658ad615a42908136a4c319ec3be5257847a0e1a929c72f24871afc3cb523381fa037a26fc66309bd48a61f7842aa44f1e943d4521d87660f5247bc71711ed485e0249328a41f0124991520d8ed24b22437c76710dd481e3b4921ca3cf1d8c9074d7580964982501c01b1405349e6938d74a3ab115490b51cd8d5a495a8e1c03b248526f63b791c2934f00ec9194907807648a2320c641241918362fc860c853717cc14d48f98d5a494a473c051240d23963b491e68f1f1d943c748e38ede269a470c1951379237e0c9933291bb1da48ea48d7808a4c0a15dc68d05752356346934c8547013c15148d38eca4cda468c7692595233635192649197024491343838ed20e0a302c5f10c0918662f9861883c700dc0f141e5806e07920f0c03703c10ff601c83fc87f700e41fd43ff80720ffa057c033015d04c60228130825f0114097412d808a04b2091c0350245033602180cc81a3010c06840cf8086033a069c04301a5080e0238202840b011c1024201808e0802200c039080123063b491cc882f012420b44198092106220ac04908291076024841c8837012420d461b8be6186a453c8f91195217e469885e9013234c404487f91a62302414c8d310511f3646987cc90d3234c43f485991a621a2403c8e1100d1f7647087dc8fa723843e9483f90b220fa41ac8591069205e42c88168fe721643f94875914e21d23f8c8a70fe11fae45387ea91572354466483191c620c2431c8e31155215e42b8862918b215c462489590ae2252441c8571105230e42b890690db215c43648a5914a230a415c8a51055202e452880a9003229440047a791ce1e9a42ec8e710b91e9647287a491472394451480391ca200a37bc8df0ded233e46e86f69197235c37b465391a2194a3dfc8cf0ca51ef6465865280cb1efc03247b78f7a01923dac7b700c91ea63da806480231ea400847a78f4e00428fec6ad23f9215642a8859120644f2476c69d0be649d244cc5d502d60e0437a876507061944377864b227a23ec47688990b310e1e3b4838687031da41c043858ed20e123bec7630ef916563b385948b331d9c2cc45918ece16422c9c7670b25165e3b385968c0f17c430346098be218227adc04b1eb50dae346836aa5f7013497d531f8bf64c7a4d4c4f5135124263458908a55b1dac956529d8eda4a72943c76d250d493e027924e816f040c05b524980a249222b8c04d0ae10fc602883f0a24f08ac893420b809e082a106c04f0419083e027820e8427013c109442b80a210aa214c0510851109e0288426885b014421647978eda1e5a108c04f042107ce01e81f28b5f1dbc2d745ad8ede16b22d9c76f0b6516ae3b785aa8b631dbc2d851c18ede47023c4c5c30f111e163b58784817b00ec05e40b9807602e21fac5fd07e9037602580dc81c3012c07046298bf618a209cc04d027104ee026813a827f013409f413d809a04f206fc04b01bd036602580d881b7012c06d40bb807602ea05fc03b017d04de02681368c1f17e430746118bf21842313c5fb0c4d18962fd86248c4717ec31141f1807a07c20fcc03d03f107d601e81f483ef00f40fb440d807e10321cbc771072d184e2fc86128f0f) (q (ReplayFast.packedGroup 6 0x109439e8568982f1cd460b54eb8d260a32a74c5c10f0d539e1fb8604982f1dc460b54e583de538e1dd831aa9c31acc94354dfa502203aa6ec3bd0f09151e37486e30dce4bd4443832b0a8e0d442ba875ca9b71db439d94d985d61c2aa6bc23b2565535634a9430a9a7102c9a854d183a6082a9d8c709296a4ec41cb51df8d32477aa67c45d08ce1032a66c5150b19532e2319202a8071a4ca0154c983fa07fca63c8bb107e0cbaa62c5010a1603fc27354c38212073a0f0c30b03c1530608d81190e1552fe04780f9244a02e4a3c80d9297b1164361941ea977056c2ab8138a973044409144ad8caa198c25344a5895a196c25254b78942123433854b585f2093c1cb54b38c2e080aa58c6930c1d52be30b8203083621b440654ad806603c43d454ab90da1f8a272c3ed07f5137e26f84e4a95301240229086a94f01fc2c654a58216142aa51c0790b19528624b850aa93f0414284549da91a142aa4dc12d001a08029b2c45d26c9526637e8530a92f195433184a8a83f1a64a0f549582be1632a49c08300f61422a48c4370f71523e34b8786a91b121c24c8670a9171634398870aa91314a43855487823a1c2a199c33f06661c2aa42c4c50ac6109aa41c0910171520604e8172a8ff3254a3ec79b192d51ee04480d0a8f3023c07c80daa8ef1c1c37d834ea8eb024ca39c105017151c611881f4a8ab4a24a2a546f8a3a15b2a36cfef1fce096473c546b811a033aa34c43f1c99519e2e284a8a8cb0cdc09e463b914a18eaa31c6ff0e1215b214cc23d053148a62229228a8c307440f0545f84ee07ca95ccd6d061a378a786c1ff1e19233e46785c12571511603e81cea8730bec1cb52b9a572332aa0ac73511c54ae61e492b928b2233c2cf85b519221c94a0a83af07622eec59b8b7311d24724a269438a82b1c941e38b7f289a23fc47d88130f564fec2da85bf18a61a049c98bbb05da0dc41cb831b046e09140ee8b37075a475a95cc8cf079216d42f092b9075e0ec46658bbb166e2dcc47491c9288a0f145fa52b9a8b2233c2cf83c517ea17841e3941511f61eac3b885b51996290c5228c7b16fe16fc629868127262eec176839721d208dc39e92b91e19517608080bea8b7055c09e545987923332a2bc0fb01bd515635d8670a8a702440b9545183ba475aa27c0f9017d233e4678ca2a89b1ab489e544b876e0bb4a24c7830cba0e5aa23c223254d5116666941318f5510e22a8480a87f4a9ca1f5441977632e40ef8b36a87f22442bc542b8e6a50aaa1ec117027150ee172832aa84708e49f652c982560caa632c23d2395305e179870a965707741fb8612919f305c46792c90b1e16d42f585c502ce47eca1d8c6528461654376864908aa302c59583a110a950ee45092bd199a50ec1cc8899184d50ee45092bd23f614543b587830cae309c9f88bf50e821c2c175943b23da2c4aa1dc39d11314b26a1d85b50b8a059c2ca845518a531969648c64947b1aec39e8a3ca8771ebc48083c517ea333490886ad28730f1c5bf542d83be1c5c30354218ca20e1a467cc17119d4fd61af93f385d60c729eec39f11b9320e39a93f4919f163c46785eb199650a49fd4c17a85a0c942c785b527ba0f24a1c8c830bce305c0b585c527e5305e2da8c170a1e5082641c77302ce320aa1cc3250b1e4f743b388a1257a50d4174816b24ba0e04472839904760f3c58294378d2e1e0aa1ac3c9184d320e2da93f30b2a171422b8c82a8671c749785431877a1e0aa17c23d11c950b61e68bf4a8570d843ae542986ce285aa13c6450ef95096120828ca83f0904338540783be0c3a9fac3670eb94fce9fa85950bce4fca9ffc38f0e154fc61749406919f233c66553e383fe4aba9efd2890ce1233e4678ca2a7b30e940b493e2919f2b8c4678bf50b6a059c9f88c26a1d343a41cb48cf919e4e345fa88cf0f1616d49fe93d727b21c545dd53d98ec62eec64882e502ce143c3238592a7af0ebc17691eaa71b1e6466448cf97ea233c57d85b527ad4d8e39e870a919f233c6664b738e2a1a0c9ff48cf97ea233c1e48b7299331a046294b73879e16d40b393d927bd277e50b8581271a277a467d3dd16e6233a5c6c08f005d233e1e783c9274e2fd49b18c99283e1d8c2da942311424af4613816b24ba233c3868b8ca84716d4a10c1670b25507e2878c90a6c74e9c3b69363250e1ce49ab865f0792507c28a856d0e1615a408c813701024924299541f97ea149c2c1857f0e160bbc1788213026e15cc214802701c205ec0b38f4d216240d40d78327214e0f7c8634b738eda4f7439783cf28220dc49d387970cbe0f245fa8a170a4e162c385813d05de084c0b38175206a2dcc858541d81960a6aa0dc2e9074a4f02a0cc73328154e4e38a9392a82f0e9490c8898a82b4844a0986ad16d9504e3559210a8231cbca05540f8d021df2a06c68121c1502e1b8875c99331cac3968c98a8130bb41cb53dda7ba332aa03c8a10f5e4af448088e50c964842a02c9012421500e0f7860ea7bb4f749fe85ea8c8f1c9c44d87af25e224043239210a8031cf431252bba5760ca29ffc3a90ef94ff69fc93fb99921e6466653f98b024fde3998758a7eb16542c984550a1e310a9f9c45708aa30fa9f8c2e9074a4f8a9f7c23b07464ad29f6c0cb0d5e0a62467c16b05d2233a9f5c8a711d14f769ee8bf50b6a) (ReplayFast.packedGroup 6 0x45c48ba95fd2c0e562443288790d9613baac4c3ed2b6a105c8ac86152b1158960ab815d1ee1588e185835cac43131c06d429181c603d4a41849722e90a1e143865d0521587e00e8117216e05f40c290ff1dba055cad655fd895e12c4afe5601abb63b72afdd48b0855521e08f94868f9f057c08495d0818b14fc0a18045006a018c087802300520fb43e794b905fe07d430083ff10b6217443287d9018a1ed23e7c53f008a018c08780230f9e1f5443287d9254e031620a95a901c612bc06295fcabef52ac20c406380c658048b651f5a3ea04b2af3c15f2b59217e178831c867b09c4a5b80b880c745f411191410052085403181f103ea1a4c19e821d22b2082c120828d26c2008c107885f2bce01e405c55e786f61cc43ac485f805245f41119141042a018c0fa9613081207c4349833d043a45641058241051a00740b0852d2b5a3fbc8bc8315832a43fa031c215067a00a48be821d22b2083c1119141003a0054011851900c6017c0878dfb1bfa0bfc178831529ee3fbc310812322e61f543eb885f112a57ec8bb8161291601f4226844f22e245d41f683fb08d6579cafb55fbabf641a4031805f0a7e15dab0ec02324492bde3658af6ac37082c8ac5553839a0644aee8edca5df554c97781ccac3322542bb433dac320cf48ac821d22f9586617b8dfb1bfa146c3855617839a43fab0ac74f0af1584e0f8951703e9584636584f2ac1f0404b06c49d017157ee7f78117216e5804afd916cac17007400a844b25c158260be90feac0f11acb02c1010171580e29c813cac0308a48be55ff82024892afec0db1efd57ee0be83df21fd57e623584752bef02e476e55f5841e4562af9c1af035641a408b90b6abe3124c28155ef89d245f436f86cb17e957b657495eb95ce1e6457255e98a2e16c29b8d37101bd579e23b847522f214b48b855e58d0e1b62af1d4c1027157861a1834b0e15577e2248426abbb37ec6fe81af2bb752fc7bf55d9811e03e405c55d7892602e249dc5170b5924e649d893901095756227858caba70244483549180925242ae8c015003a0212ae7c1d705f95736009801b01090c5618a870aab9701e403e94ccab935304ad255c7898254a2ae2c7330e6210aa9c8c04907da4e42ae1c31503e957060d89552ab7f1aec31255bd823e145c0bc55bb8126025433855b98aa656caa89c22b2a2556de25880cea8d706d4a3555b587da185c20b55438d1a550aad9c15b287956c607c9224ab5f14542b955ad8076040404255ab89861334338548f89be116426e94970d8656129abc5e726ad13461e0948e8557134426c867085430a84155867089cb10bc03e885b09ca11ac05c55a98a7e04baad3c259015d09a603c80810a121a2c281425f84be191413455a582b6154c09c55a38aba046c09c55a1822e4beaacfc4d7084d567610b81d103c9566e26b936cab3314542c085328003216495380010829565e04c82a101b9565622284d72739564e152820d004a037246fc8df1cda060473c4d8d8a7e3632ac8c09724e1563e026804f28ed56366a98ddb1c120c346ac558b81ce350aabac70507ee14caab9d5731c7610e47264f51aaea3d446f15461861a5182ac4c33b041d561e07c9585811e0362147c03d00760a3aabec6690e0e17e42ff957d0511560e9538755108e0d72ac0c5f90bfe51c2abfc5c5081955f618e81f4aaf7020c0fa4d53aaf635741838d52aaf70c241858ddeaaf337ac1848d54aaef125c05c5575844608746eb5573888210f47195571aae2064c0c08d4eaae335740be8d9caadf03b407a8d16aad355a468881911ab955a60c99568aadb006c03480b8aad7023c06e5569832e33e26f2cde51c0a08646fa4de5844e08746f2553f889254faab3c17d1b6555966e2817d1b41558e45588510709558672981831b65557e3f58852aabb17e42ff9522aab7556465b863319815566316862f1971555e01180b8aaab180c6e25553828a04baaa8c0f324e9553e02480451b01553637d87050bf617f42b7856d098a10a2aa5d54b0e9e1d44708554b9c261d4c7285549870a551e3288596aa8b132ca3c554385b61b72aa0c8a50f6d54fe2fd85fd0a9e10aaa9ec48f2a77112c206553985aa1b62a9bc6970f0154d61938d72aa67112c08284930a1554c647d91d9070154bea8e8dd49a37346c0ca819919f154b6a968dcd1a37346c0c88d66aa5b54b4681819519f154b60cc819f1aa1528608294a0a6f74dec15f552b9c9a1b447025529820a140a971c6fb25c5549e2eb8acaaa4b17746355523846607d2a90c7170c060c3a97ec78b26024bf2a8fcdbf1b720c2c6a84e4f9c86393c29f8d88aa3b395c0ca8d6caa37228495e83808f771eec2bb52a586b64a942bc5519a48e544ca8bc69323ed159e23184e28abf157c2b3870aaa2b08bc107551383a607c2a88c1032449543e6cd8d0f030a356aa86c6650cba1b6aa85d0ab1da206147f355078b7e541aa84c699051d541e38484030a69541677a914f04b245ea9edc10927b5540e34584ff020212a2a80c0fb270923ae38488eaa9ff19bc1278251137953f622e85aaa9f708cc0fc54f98b025062a7bc5fb0e7a5032a7ac533093a14c21dbc689076e1e0aa06c5150e154d369a685b728191b8696686df8dc2195436f54f382ae04e2a78c159027923ae2d9846911d553be28e8568a9db)))) (q (q (ReplayFast.packedGroup 6 0x14f48b9917b084e0a44acf84c51efe45d421f8fef006a4a9c3fc87f7279e585a3fbc0592be64f3c87f47d58d224772138c2710ce1034e069857da1fe4f3c02c40d3808a016403d8063021e008c0a2857d216e3fbc01a87f722ea03d406992a70f521f7c43288d72b8257cc8bd8f7f270a0ac406d959b22b212bc8b987d508351fdea228fee8fb3523405c47d58c2e45f22bec17d1fdd10062248084867b0234adb40d3888245f2062d559198101662be80d3018a045c85b917d067a45dc22180591fde00d4031810f004600a46fd8dfd2c3e06140c4807d1dba45e4b0294bf2c1a11ac7bf917100864a9c3da87d510ba1004091457d818a045c277d0b72c123fba069c0c51fde587c6fd8dfd01a63dc48ba44e58e9e15f2069c08109de45cc0628117216e45f419e9177088601647f78063004600a4225917107da061476e84e510ca1f6420c861701a64564192833b22da1d5495247d99fde0cf48bb80c5022e42dc2779173030a3b74071853b22f655147bf80e7295913be0628117216e3fbc6fd8dfd030a587c76e94bf088e13ba31dc7550af90a4657b844722ea03c40758edd1efe135ca3c413190da0192069c6150c2e57d2062d069008a45f419e9177088601647f7803500c6043c01480d322e614fc14890ff018a45c431d80e3020203ec08494910f523b747bf91750f9621943ec84b128f6106c09882930c2e0c94b0d40c5867a45dc29f917d088601647f783ed018a450430183ff10ba2234b0a463ba2fa0cf48bb844300b23fbc031802300561fdc8ba960b089605748b687552bae3b740cf9179091e142c20685790d8a180431d88928fef45f419e917700b23fbc011924f0102507c76e960d0fee45e2a0fd17d067a45dc0ae916d0eaa011422180591fde00d403180f1287d493e2218063283d0a468be917708860a42069d0690046034c03e8447088a45d48b895f9249e0cf48bb8fef008a45f42218059006a018c01492a70f6a1f5442e94b90803100417f86010c0607d48a0541f808a00d4a0f94ad839e43faa0fc0f50f75493e6fd8dfd1ee303c4b1340d3a0d201148be833d22ee110c02c8fef006a018c00e801501a614e414890ff1ee245ec92780591fde55dc46b4291806a018c0be8191032a42dc76e917905221eea7b8c0d30a7241a4022917d067a45dc22180591fde00d4031810f003a00547b8812f249f1f7c3f192a7112a038ca5680849ee3034c29c90691fde37ec6fe87f722f23dc485b8185036a58027b8c02923d20f1c8f4859f07920f141ef85ed041613147b895ef22e91fde022917d067a45dc22180591fde00d4031810f004600740148dfb1bfa067c76e94bf2b5a04047bf815d244a02e48b687550af2222c44887d9254e04c407583252c4a45d4927820b090e507a069d069008a45f419e9177088601647f7803500c6008c0158427095e1fdc06995530f7221f4abb917b098a567c8ba8f7f2be606d487f90b72ba245e40cf8edd2c0e13b2ae8c59f23d257161e485eaaaef0cf48bb8059021e007400a853d036206dc0dd813121fe42dc7bf80fb270a0ac4b128084aaa71fdc19e917700b2043c00e80150056038c0e58af7010a43fc8bd853d036e06ec09890b71efe589415893848fef00ac022917d067a45dc22180591fde00d40318023003a00543ef87e3254e2254071808515ee45ec29e957722ea1fdcaa95577888603d4aa9d0ff295b15ec0ae875522d92bde21384c52b3e13be8ba80eb1efd034e015842b084e1aec2579069008a45f419e9177088601647f7803500c6043c014812f025a14f4192917b098a567c8ba8f7f01d61ea43e380d30526082c31295c50dbe1d3c57b433d80b245f47f7803500c6043c014802b1bf637f427790ff067a45cc22494ad22ea03d4220961f032241a476e80452bba1ea43e387d9025e04b429c8325084e10ac25786bb2aa6082c14980d32bb5554e7b8862502c21d5c2c654ad9fde13bc87f944580461fda424c6c50a010cf627790ff1fde008c19e91750fef06440ca8edd22f21f3e0829576867b3fbc27790ff0f9e01e40ad9069067a45c40ca852d22f10cf67f78035009245f421b806300b203d43da885d00460fb4afc833d07f91f3e7f78035009245f421b806300b213bc87f80f50f6a217401187cf2ba211348b883ed2bf20ff419e9069022e05f485b433d8092018c8be843700b23fbc01a80f50f521f64432810f004600a46fd8dfd0c02180c8a081f30322065476e91792bba52fc19e812d1efe0c94258924f2b6a45623e7c07d1fde1f3cb0f90688f9f3fbc02c84ef21fe45f407a803500c652443fb84ef21fe03d402c95531fdd13be02c917d1fde00d4031801d002a00a40af84ef22ea11043e79069008a57f48b994452b5a021476e80e301f652b43db8f7f0f8e2124258947b05260f7c8b6875106b60c941058f70a88b057ca22562781d65802afec7cf20d201148be84ef22ea11040af80591fde018c00e8015005637ec6fe84492b5a021476e80e301f652b47bf87c70112061485b811f023a57ec8bd81bb0966033aafdc44902be153cafd47cf9fde045c85b87cf2b13057c43cc101039d01667f7814320d2045c85b80590f9f061476e44ef889e1f3a02ccfef028641a40a6916d029e45dc0a590ff00b201840a0917d0046007401481012b5a1124226844f22e6) (q (ReplayFast.packedGroup 6 0x5b8e23185aeadc30d443af56df830a3b1a964c72d25912cfe59f862b16815b763988622adb71bfc3af56d988a622aab6bc1b51f3d5b5635788aaada7013c0288628901319bc1454201840220243ef56d181060832b67c1ff11991c7634e862f0e3a186ab66c1a7062620c43f3555780f2555a998c02b005a4cc230cc71d0c315b2e28e870aad930bdc01756c78ca20e0ab62c6c308c619c2b61c17f11bd552644b92052a915b060be90c4ad7f213c2cb96bd8c9a4bc256ec16915b95aee35c87370c495ae698993ecad6f1da444d88a125e24af43278386a41b05ac90656b5a2723d9c0dd904cad6700f401d8286ad63009c0158170ad5f116425456ad8de622aa918c68b24615aae39e931ead5302b43428264ad4f4014779819122355a968849097036e40ea823c68511553d8682381bb1ec15a8e7ac903f03764472b50c11715ed5a7e0ce819f22355a767b19049037644d2b4dd69721025a660d98f28ad2f06c40d78f96ac6358c488a903d03763d5ab18d63120f206cc7935695864e43d2b49d099222a06dc81e5691ad1a0674b47cfa51fbe06ec785568d9d92397c0dd8e8aa9ff061c84c43b5848a0bb41da83969e4b06cc7924cef8c5e0a6a672d4ff11d60e5a66dccef19b618b46724ce98c6633a2b45c6fd0b6542ee7f990bb030a3b82245c48b093e19c2b44c7330ad95a1e0c981971d0d5a1622a8596ad0756ec05c567f8326065c73b567d820602fab3dd67b2cfa0654b3f507f9f2a446c0d7907ea4ef009c93b568180ca220c276567facfa062484b567d9f7a060c7e9567ba20e3fcc0be90baacf304148b956778c5633b2b3ac15b027159ce3178cd8813f027c04884a8ace3490497d8572acdf19e4132566d916e1872b35cd0f2cca366ab34c4550ca622ac95e889d23a9599e3d78594accb024405e566385b2598634686dcacbf08f417481ff06520a5cb2ed2551075596e04c8396acb3519418e56578d6e0b2cb2ac68d0db149f638482f124fa16cab29c52308ce16aab28c6990955593e22e926cac9b01449cc564ba3b20e1ab24c68d2c8f0914144539fac8252d2487c1ff121e4e7aab1c7692ac5591633e85f103be08e41d39281101e475ab21c62d03f95426120868d0ce14a363468463251946d635685dd019646d489e54718d325424a38828cac8300940148172ac7f1da422a81691156165434d85c90f2d58f63b286ad047a22ac428889d070e1bd42cb54df857a08e4a6f8264ac7702b41d38ed0a5771cac0ff92bb273f18ac0fe44bb90ee495435180cb27da0a7436881fb273e12eab19c2e7073a4f02a6bc2e70736535a303c71710a2213c98a88310c0e1d44187549d820a5272a45c5fb291551562fd9454a1d31dc487455fb8cd658caabed53f2bf54e462189390a993195cabe400180920002323c7650c8d21be22a886ea3eb06d48fa47f38bb61fca8f2c5db23c9519e39594c8a7b31a54a33519d8b764f6242ac5d510a946668ce9198ac730ba4a6b43fb88860fea970c04d25c152b61af94ac867b03ac19e55a781de569aadac43d2b6958de2fc94d8ab530524ad451b188ce46c2ae3c4872b8d518610b9460ab2703f4ac955398d1a54e2a59c21d2965078611081e0919f172446753f18baa4fc29c6c79b271958d6265935a8c17112c305561782be5752ae1c2332b8552162239484a8bf08c4a2f546582b25192a09c5dd2825235e0a188d6854708b4151525d8ed24972ad8c0f92c2d534604795b0845708aca68556b81f255aa9cec44527394b9e32c92e6a49311149245127807a449ab19d487013e05eab18c1af03623e3aacfc2f12b3d58be0c88ff8a84b0b2ca12562d8e5e4a72b15c5d10b294e2e9c58594a9cb0bac1af94e4ac53125c36e56278e7e18a2968c23525a1589611881f0ac3f041405f561b888e13142165617811e51e436180d8ab2f47dc0f9525181fa0374acb9250856709341599250ac2b471c2f6560b81fe132c9b656098d6a1b6cb03c65b09c518ee36184e087f7055431d4007800e0feab00c10322e557f607e9384aab340fcaac8e92abf3041424b9482abeb057ca6155f399521e6465355ef86162edaaeec15f039d576e32a86650511575e39985728afb04142be55c1813e027433855bf8212142aadbc1052bad567e177802eab371a64338460b8922182c20655778216140aaacc1911f55554e07f8502aa8b1ad422c94e38d1619c223dc68108aa16dc23d52e182ae4b82a57c2e9065e4b6c95953b58ee24ed2150c2a101fa35d2a56c2eb29c54fae9c982e527d5528e37e875ca8d7111c21446c18eda1b043cb86fb0ce147d6a35811523e9524603e94a2a8f71a3c3c354458b5e16c428e85eea87f1e7466547f3a3ca1fcc48192109ee33dc4251541f8a4a16aa952d27107de1c2c17c802ea36b46d40e0524f81f64db28eec51d0bc616aa8dac7f1120146c6013802b0a4605c42d85177873a0e028bac10122e702449125171848e02828accf9d236a12c48d84f718d3248942524dfd8d62188a57bc159066e04da2bcc7530af11fde343860e8afb124c05d405980b241a47f78117216e05f42be406381b603642578293295d016602c81431fdd016602c806301a74f3c1f5406381a614e402c808300fe018c8bb858d00f6007400a92128523109cadf842a80c7034c29c804500b2020c031802b0a7e) (ReplayFast.packedGroup 6 0xc44a1f83bb167658e442987af0a2631fc13c8ca7047e4a8462b427983c61e642898c7f07320c441dd8b3b2c724af448188530fd6213c97a8851116e204c98a823b14a6293c17f879d0e420ba4192858f0a2e0d5c29c91e30bc24784ba685b50b7e315c13c91d7015a1a1410f81a7034a052c07985df29da33143529753241246fc16181b10c62209c195832f0ffe1d2cace83f90c09177e07981cd0fea1fe445188290bbe5134161435783c61e642898c7f07320c441dd8b3b2c724af448188530fe2213c97a8851262a294c527878b287e1e7439082e9192a19042e4913d15ce18f435686a502ca04ac8f281cb03922e0c662832b05a25db41ab874b0ea2242465e8c570c0a09e41fc91be8c8331fc2318517167658e4428887326ca16ac2d98c570b6a599413c80ad0d0a0ae4320853307ee120c27486de8c8332541928ae72b42176c0958e9a8a270e643cc81e306220eec59d9639257a240c428823b0f1650fc39087690d565e5c89e95f30b924d9462b8279208e0ae42f885f3197a5db466243118f321e740f18ccb0f32078c1cc872106222cec16c868d26820ba463f953115cd144692485328623078c1be8255078508fe2dc816908aa50cc378859683c71e741cc83bf077a078c372870f0e2208fc2e0864c847f4e3c3c086891785078e1df879d07325e6c32086f103c6328c59b963926a6214c62987af0b7250ca0f1c399077e0ef4bcd86410de219341aa872105d21da434493530f0216d4ab18b3112ae254c59485130a22143c0b484550702213c429883125ea1ebc188830f06560ca42ca81d1042e1e342ea88d70fc21f6c40087a703c608fc33e9668aac716d41aa86f105d258e442788530c0e20c43d7830f03ba558ca19860f189d50ce0b4823b0ed211543429432aac758e44288c9f188a5df434d86b52e8e31ca326c2e916222edc9a98169047658e45d688530b72115434287af0c9a558aa19d6690c9b1e342ca46418f3a1c84174864119464d4c0b4979d18a519061748721077a5e8c34493530f0216d43208b31165205a4bd046418e420e6417486410ed258e4b98884f10a64bc4a1987af0c9a0f64bd2976d2dce3282bd2d6e7193d5e8e5db935302d25e745d657a188aa5adc2cb579f82d25a12bced6b72d0b16e4b42579b877e0ef43ce839905d25e6459b8bbb2c72181c2e0938f19715e66344925a8c0f077c33f8606a5431ad495057978d56174489e57958d56175c89e4279847609e4bad5793af160faabc8c241056d5e3e32d978d8cc61b629d5d3ab10a55e2e03d807906f509e63d996a884d709ac13c8670af131ecc1325245a48a0faabc3c6b10c4d5e161f5978385a20f52a11c2bd284553ae12294eaaf030e9c11c82bd2d5150ee1aa943aae335c64b7f577f847a0e8405682bd25661eccb37577daeb608ec056868510a221cc40996a923ae0ae40ee86dd0c2613a41fb8482aef7118c2d55779847a5dc29b1c5fb26c55dde90288dcaeeb05a456b56bf8ee20e5c3839544a6fb0ba43b3816b2e865afc9be568b8bca118cb459702aee7046409f5771a56e4acabb7c3a327de4ade95b877caedb1ac4af2576b94b21e6452a57698cc60adabb3c831061d5d9632a94970956112c284576380f20b82bb0c6470b255d2e20f83f4a87f5d2ca1f8cd2aebf07fc4c0575d82ba073a9b1c51d26c55d6e1d09638aa7308ccaed9538aeb307fc42792f506515d5e0148170aeab14742f094ed23c14a8627a92a0acdb530409f4889acda2222ba4d74918555d4e39081ff03fa1d441945427a3b21eaca1392b2aea318bcba7d25d25da07f2ba6c16515cd3c3611c8f0cae971d143cf93faae931e6461655478d6a1b729bed547070d4a8e09585cf02ce4a8c9be8592ae8f1da411d904788a6411aa76c73d084a53b4ad08572ae8b07fc38e520b8ca2193490588e4ae870ba40b596b6ae830b44484573f85b22422b56c3a1047619e4b5646758cea0af4a16932b1d995cf60489604ae770b9c1895739877a4852419c833062554c635581650bba54c489e573783be0e9c7f3529f85a24a7aaafd55f034d5cd6ae08170ae672404a26573185ce0e6ca6b81df0c0d5cbe3448786ae5b481445456bd82d61da4a1796b7109e5af42cc572b8d5e114c94056d588ae5b52b94c66505195c9e346828aae4b176c5b857238d1a0a32b90c5cd15a532de3198cb6ae3f05ac90c8c64ab2708b4ac9571d81f6036ab8dc22d05c15c5e62b8c7f09d6332ab64d71717590bd617a96c887831a5c1e08782ae33198cb865717977613ac5d857158bc65382b89c7390e155c463448780ae1f0c5c385570d8a3a178c2d951dda3ba198cb7f570ba392203ab84c03d06415c1e39e90e8aa4f176c643552583fe1872991d3230bb6549a991d52515a5141e2839322ae0b5c14b8385dd0baa31cab83cca90ba63202b82cae915ae1744565424b8d6e092a057c08901ca02baa84c6b72a115c0e2f29242ae0355142f456ff8bc64a1ab57c68b09ea5abab7ecacb0bce2b4ab7dc4f508b2129ab7cc681189d5bde0ce8e9eadeb00fc01e86128b2317242c856f38e7215a2b78c0fb1ae9074e0e9828aaddf117425454338be650ca8f8d1f10c1d20d641a88f4a0830144820855f02415bb6add80bcadd749f4b74c6670e155ab6b568384a4fb0bbc93e56e782d2165ab72d59f0e15))) (q (ReplayFast.packedGroup 6 0x1a9489e88fb24fe1eac2ca8643272512e625c97f88c631e6cbf944b9806232ec2fc84b919a21acc426964f076218c225cc031197617e49468c7d17ee2b940e08bbd282623ec3d5841f26c2315220fc5bd0d024e4a018c3b115ca00c46678697083e53a46524031883e32941e28bf7079233440188c550cfa07045de8a4d149212e40b6816f24e216f49c9879b2ff512e620f8ca50792334401881c10c020914a5a83970e0e1e6c664868d05b24a34bde9649051a55eca94441f878a2fdc1e48cd10e4e00c462a867d03822ef42ea83c71702513447d927f0f56107c66785b72725107e34b878702ce5fa2018c1c1177a1c5c1229359199e0eac1e48cd1078a2fdc1728727083e0e5c1e3816317021e6c5728cc905b22424b248c7d03ba504c8da88fd038e20c401883ea883f0f2466883c517ee1c9c0e08bbd26b2333c1d5867b0ec61c5c30085f1048a293452487070e120be496382fb28e249b4059869b005e541c2018ca507ea16ec207877d27d623c428788771926107c63e84570ba212e4bf0938caff73324474928d2392504c63e41c183820f0466797f9a71a5fcabfbc091005d5fd62ea8ae48383144c3598cd10d62330c39186b518fa1adc5c083b502c62b942ee80cb289a23fc45b83c517ee07fc0e081fcafe70f2466857f1a3f6333a476c23d074a52ba0e0c6ad289a23fc45b861d086e24043f892551496291c8e681c1053a089c0e482392aa22ce447697efa80632eabf6c3c7289a2e02bf5c72717ed5fa62da859508aa171462a56cb8ede5b2abf3c23b25660e641d192ad199d5f962ee913cafc700f418f56d58ed25b52bf0c4e92f795f7e287816b0b315b562e9816b08ae5b54428889d285e1bd42cc57dd87760c8aa12c68d28495f6e0ea8252afb305941c256298cca1a2c04980b72c5155de36b95770db1499e92a9266a2f3099c0778260a2cb45e47ca829522c95f5e0819482adab08f4b6a57d58b9e324ab5bd6b70b315f4e34695db0db95f4643987e8a56f0e9495b488991121522579c62b15e55f1e1e483cf079a30a45c097c717ed5f3eb818ca4af9b04ac90357cb82161412be4c4210c455f1e0b5925caf8b1794be057c38d6e48c2be0c4630b65092e345824aaf7f03ec06c53958b9a4e5266fc62f0c56337abdec2d90dbd5eee172883106251836359872f0c195ee635f84dcaf6f1374bdac44908555ece23185e50b555ec604b8170af5f132433852c185b25c8a306c6872bca1d6430686d725821d6a0bdc09702f55eb61df92acaf57112ca6256c584925b12bd4d4972f4f14b425641778a2a05daa4dc025005205e225ec8770979201e3ee880729355e9604480ccaf4704f409b873329815e8613d9600af3b115434280ad08fe10e4a21579b9d7a067c7ea4871815a1a14438579788b213d42515795817a59941288396aecf2dcc1d481df2ece23baa21c5b928855e161fb8534a3e31a1c8f8976caefb22cca898624aa730b54a9c424b8ee2092ab4fc1912d3d5b163b796c4a4631dbc91853d98cce4f62bacc7252f294d8e3b79362adf71a2cb7d542d8cfe50b2ae1c6892861075e0eb95c2a7d71c549f552a580a24a92031c21d00c55d4e34586d8ae9b18b466e52b7a56e4f92ba2c39d07422c524cdc99b226a3f7c0cf8ec8a5db411c9769744ae630ba4bac9046adeb0ae4bb656e78cc616aab6cc44f0a055ae632a8782913708f4b5c93dc8c9f226c45092f1257a193c1c255f3847a5ae482355638d065dbaa76c6b32cc551ce11883eaa8a356ec16c9510a8670ba40d48386a8431a3cb7a53f18f66475a9efc0790a054f0611d83a128a14b0e17493c0a4831ec414e51778eda1ce438585732482056ca608136a08f0ba49974eb7a38232f632d878696570fbc20648a3a3b249fc4514b138d6a138256cc6b527bd255e0b49176914750842cc47f98d025b623fac40d0a691f8633184aa8e1f1c3c174835503be535c1cd9767109d1e362ea8ade8c832cac8eb45078ed208ec33c88aa87f3059456c423f889a14d20f3d7970ba2141a0f1c23f0f32078c3c5872105d250fcbb58a5107f2329c0b486410d161e34bad93e5070e497459d839d046e2e0c16c8bbf051a0a2494f81e70166125c24985190a691e3634592bd12065e5c63f86b509ea1b5a320c23f0f320fe4653816918ae11542dc8eb70bbe2b9a1fcc23f0f321e2ca1f872107f21a2c8e3936502c617243c6913d11f64764320478d8d161ab43558b8318fe13d494f464d8e0e0c721fcc78b047e50fc3cc83f92eb62cec3468ae702ca190692e8823170518c634682d90cde198c234828d28e6598a1fcc23f0f32145c3c5943f03c61c84427885325ea1fac3f8863118fe1ad41fc851385b259521fccc57167602b4573816515ce0e84231878b05d20df419283f924121a946629755192a144c8f243f985d20df419285c90b5616d40d281c703620fe2318d2bd120608fc3cc941315cd177e9f885948a2704ac0e383f986560d44bc243578baa434213cc68d04f108fe0f192ad23f608fc3ce83a1166d0c461d0839d162508fe3ce81e306220d5ca1891fb255a1a5459b8ca318a658e4961823e86af1e740f18357255a47ec59b427985b20a1caed827886af078c90a879d05d258e41ab8607255a32e21abd2ad17750c460f1938884f30a24a3a966283c7078c1cc878b0f32) (q (ReplayFast.packedGroup 6 0x23a490288992f8e3342410d35718f9120e11e838288fb120c321847c8fdf595c9c645af8bb631f48f18c928a931e6c66841c3948e333c2a4938d19a2070c25dc3cd17ed070e0188c291f2a2e0411e8549148e333c9c68cd114920e642d78cc9117220f44108853052e330c39b86b9274e172457297c7194a5f3c2f18c7d1926032c25d93ed0e5a04ac3f782b906564b140e142978d4607f40ff86cd052d3e562a48a47199e4e343134a49948e333c2a4938d19a22924525c3cf170129262d7885300624cbc6144a47902a214c0188c2914920f045238b392eb62fda524c853006230a45de963315c9291e0188c29077a0bac1af83c129aa0c6c59c93c118a916be0188c2905d22fdc2d783cd19a116be0188c2905ce2ef437785491992240434f913d271a172466794310b5e196c8e08ca491e719f438987bf8b6e1df2313c3cf19a115263138b390a92214c0188c29079e33448f68ae48c4f595c2a4c853006230a45c0854917ee49740b28ae48a932404429803118520f3466886ad0a9232942d7826324ad16be37797f5227915260188c29079a3344356823d1202214c47987690a922ce4a6b97e7177a1ba437986ef2b8644f466785c90d060e8c46887bf0efa058c22885b50b5d15260188c290a920b8c1738bbd06be0eec18e454985b21a340188c29079a3344356823d1202214c92b932f02c61524661878f0b92145cbc685b28a930b641e68cd112025db465d854919261c9489e85db15c915261cc803118521da48f08c7d0a9231543c483a5199d15262f8867d08a61efa131c03102d230a2061d04703fe4c4c14b4031afe600c459c826324c60f1c5c08239078a2fdc35680c3198607fc2a482ed072e19743328f9511fe49544668297268e33222a4c26324c60f145fb8bbd05ca0f1c5c080c3198607fca5a82130e4e1ab40188b390472152497a832f1f2a2b9447f9255053a23340da8cc90c4e42ba2a4c3c717021ab42a44627a55a0ea4667454991fa3e52061c26324c60f141e394b501862ef417683970cca1524313822b041608bc18d454995ca098c93183c517ee030c5de82ed14922934b838c930256176c1e38b810d5a3e5447e888725ea1c9c20785490dea0cac1a893be8187098c93183c717021ab47ca88fb0f5623fc92a88fd15ca00c459c93eb197619fc2f883c517ee1c9c3b28a4d14920b9438b92f10186291c37f873d072e324c32e850f194a4714a7485b52726333a523c3c7170200c459c931f0c4a332435d942318f9030e9f58cbb0e2e00c459c867f04c6498c1e38b810d5a3e5447f931503be1824a16843d078a2fdc17288fd25ea495457286150e4e52d45258a4703f6082c93688cd065e0ca410a80c30c72051caa053eb84c6498c5268a4928e22ef417697072cb24fac931826305da0e5c12886650cba292452683c5296a0f1c30791f704564c7c31386fd07de04840175471878e2e043568f9511fe4facb7a8687102600c459c9263078e2e0411c92ad0c1e333c0ee8683075209829f5d2632ff24854667526d878e2e043568031167208e40fd829d24aa23fc7ca5263878e49b447491c924c65fca936c3af177a0ecc667826300622ce420f8b7318aa16ec8e38ca4a4c72e043568f9584c60f145728bf72826484463e85db0baa324c8f08ca4903356ec05b46e3815a3a7a131c38d072a1b8c6528a49149a05b40b7927100622ce43b883c9078a0f1c6688bf70e4e098c40c80ad18aa4fac5c08ae502c631f49b985dd019646d47cb81990b3e3e5240cc3c717020f145fb83c919a20e4c3718ca515ca00c459c926d103231f478693631985206601886e3194a05bc0b6838d24c607741e283c704560f24668876504c620641ca8a49149a49c43b893ebaa8a4fac664526d80621b8c652816f02da0e3493181dd078a0f1c11583c919a21d94131881917022fdc1ca8a49149a49c45728b390ee2324c2b885db0256420474985ef2c02551483482bd1991206659c8b8104722fdc0b18c552cca59ac34291d71dae51c440781ff1dce5cac661832718fa3a4cbaa857084c700c459c83c7170208e41e48cd1078a2fdc393926303ba1b8c6528ae5075a0e9c9368ccf177a3154ae18685015a332415e8263101e472440c97ed282623342ed8c7d03fe324cbaa8cc2a4c70e4c1c686e3194a05b40b780311672498c62a9665015a0f141e38bf72af60e9c5de9507063555ee5fb94711dce3b441918e7906162ef2a38caf707be51c2a83c6e3194a05b457b8031167231540569665071a05bc1e383df28e20eb49c48ccea8e32b9475f8e93025606c40d78c931dea399c2f080e0a4c70e543718ca5149229340b6816f24e22b940188b390ee20f241e283c719a22fdc5c09471199248c4aa286b124c631f2a38c6e3194a0e341e48cd127d71e6c3c48ccea58f3eac0d78f10a4db0eb42e18ccea4c73c3466148779f0e06bc83946e3afe65fd437146eda6a63152371c1630dc6333c1d9935318aa16e422a85950f5e24049568cc90d3e0f14bf5913c8dc700c459c8683075a16ec35388e90efa1b9c3718593078e1ebcb998b808d4f225c8e485950b261924376913c8c6359040fb44b98d4e498a0e0c4572c5500c60188cbb0382333c1dc921483830f1457284b9194a059c2dd8bf7006232ec0e08bbd0c62332416c83c919a21c9c2ea976d1986) (ReplayFast.packedGroup 6 0xd9c666931306be55746f193ad0cae4f043c193eb99c6077c5a453c18cd2195c1ee8288a75717e42fd93aaa76f4c6c98953ada6364d1a9d5cbc50c562f1a9a3c77323cd4c4e2fd9312967f17e42fd8b3ea6274c4c319862b19d54c4e2fc85fb2ce6338213ac5f90bfe09d411881f2968b077c5a252d38e0a4b162268530a5573714689817f1b414a96aa58030a4db045cac8526387964a0a92ec44f0a1119d611c8674a40f16fc8e3845d0d16128c25584ff22e547ce5e68bc50c5a2f1a8f6c65d0cca1b628f3d43f0061477e22792d2840f00b41038428a3971954b034315862a3fba857c2f523e53e568db8f9f096246ca668c51d29f92b5639c851d15a9098e2318262999f1afc22c84e699931ad4028804b08b24aaa661c449089e1372636c22f041500360a6835d10861f443fe8123001a0792566cc910b9a328a0b6d43502da33342e48acd08c647046654acd95c6177463d416d984e50d40b68acc95ab0134028857282db2b8c66685c90bba31ec8f0816f02da290c66193fa959b50d46668c910bb62b8a2ebcad50bb6175c5664ad595aa17746364cc38a3a1dbc39985812b324a94a7747c98dfe59c2067c7c9019d3296a2691db24ad324e05c80bf0d1a56ea200c051080131f622c849307de138262ac45908065d2a5c0c3a1015a4eac5c04c29892a19c214ed2af2cba0a725fbc2e92f992ef6065920692af0b9c4ab4b8187424eda59cc8fb23b223f441888ff10264c5433f823b05ce0e6c38b81df285a4ad4130830f22f20c4c304843d044e2502572d6c7243523b622a93ac8fdf531c30e40c38d52030a313c23b07421d9cbcf86850de259a22e1c683075a1df21dcc3b90f0d098e35f84e68387192c89e41a5aabe0e12018c1a5199e098c65285c3034a333c0188cc90d12098c92d8ca4806331540d28ccf04c632943138b3900622ef42e094dc806302b40188c29074208ec0d28ccf038621d4a6b8851102659bc8eb86d103ba077c65d868f0c264e3c1fb85b508f9189e0d297f08b5f111c21545498a2e16ca25dc2e70e2a5dc20d2c4bb17ee16bc25d8bf7079a00c46148ae502ca0e9424192bd11ea152462a890310a2495411e81a5167233449c686ad2e7e31f4bac80cb2fca23b4649454989762fdc0d28b39006230a41d286810b7a107c3be8bbd0e26539465d44bb834a2ce40188c2915ca05941d292c3257a23d425d8b810a9216d43138c550d02107c3be8bbd0e265fba313cae5006230a40b284bb1702152413185bf194912ee31381a50fde2ce20d2cae5006230a40b283a504761a0c4688851257a204c47a8903097633449c681a517020b446618bf7282631f44848c550b7a475c3be81dd0e261fdc65d4cc3834a16be1e58b80834b12ec668803118522b940b288d1257a240c35681a517ee16bc6498a4b8e4a176c89e45af99a21ab49c680311852059446892bd120623d4428925504c6329428b868304761d042d785b523c631f406597e511db0a7439181fb2d56330a2d7c03118520e941318ca50ede1df49c98713177a58dc65d41a589763344356803118522b940b288d1257a240c1d28263194a070c3f5832528261c9c90885af18fa176c2da85bf19263154baa80ad198606940ff81b111d912ee0188c2915ca059446892bd11ea213c97a88511026098c65285170d0608ec1d284bb18aa16f420f96a90efa2ef43748713197617e4a6d8bf7079e2e0415e8cc92e2a47c464993e3198512ee1318ca50b7e292c0188c2902ca152425d4a49825652ba25cc729097122e63b7866708d25b92410c76f2dd216ca376c76f0a3a178c39c96eb2e1915260188c29047a098c65281c30fe2497442892bd24aa240c2d78cd10a9231f406586af053a07fc66193a70b92178c0e2812b192516be1318ca50d5a504c2d792108b331c8c89e4549af661bf4be743878e565cc2131c263199e1bb422a838719a200c461481690b7222e21c3c263199e00c461481c30f5e152434a8c55070e226464943879042098c66785490d2a315422a868f197617c40188c290d2e2ce411d86891992070c3d786a12e8e2144572816b0ba6166437a83869133143cbcf483d8ba616522c8c23d27da4c4c8e545498a922ce413197f08a9315241318ccf006230a411d9431177a0b9c1cd883d0b22292463e8899109e4aca524c0311852098c66781c30f5e2b940b585d32fd21e0244cc03118521da49ab8c930a1e4bc439684ba907b098c66784550dd916461318ccf03861ebc2f885f30de232ec661938f274e16d42c8454983861ebc0188c290dce1524bcf8c548a93098c9a98cce84c716ec57280311852098c41e8bbd073e0b9c0b5854911d248141c04549806230a40b58263107a2ef41cf871503861ebc3be86430d0219dc2ca8c551992174c44c42639672098c25d85bb006230a40b485491992098c1d1823b1182214490c9255116e17249d383cf19860a5c5c0454984c600c461486b3079a2fdc174919d0b924a1cbea8ae484c716ec2a48cc919a200c461483a303861ebc13181c118fa2924324845518aa242415c82d117022344428921924aa172414c80c11351292634183a30476165c37386f52ee1291e37886e50dd61bcc8f348b983861ebcbfa859491335cfc63e483d8b7600c46148169074a0eec3b9858f15ca05d486785c723be32ec33d87130efa))))) (q (q (q (ReplayFast.packedGroup 6 0xf641634add8bf617fc116820e94ff29fc6df49b3afc626ca540cd73036a34b233ac16515b907ae0f586750df6508c3ad91e68c9b08ecbb841eb858e0ef45408675058e0f6c6df85f923f617fc0fb8bc107b20ecc0f5864d0e8a2c6ca638e12963719d46ed8df7043e03cc3b986c5058620b457ec8c30f412a0616383b317820d54326d1fb06fe0f5433a86fb0bf2195c3ad8823187233845a394c719c50b1e0f582c716362bf43838669072e19d4704864d06aa0dfc37d85fb0bfe0f1c1098b930eba37acad08a808c9b19d432683c7169d2bf633a8707063a2f0433a837f0bf62bf46f592232b192bf633a8e0906aa0bfc1bf85f90bfe0c9c6be8afd026e01fc0fa8d5295fb0bfc33a8e090df617e42fd85ff0bfa045c6a98d9d03ea38bc04186171c3610a42158cf323c21d7c57e8cb502d630e258dcb1b03d64fec59383c7167f2cfc5e783a517552cfe1d5839d18752c9e5ca83ab169d2c6e33a864c95eb36546b783271b3129fea9a8dba858f17ec9fd8ced03d62e2c33a870716360b1c18e8a7e95030c9c6be4a7f8bf62d042fc8cd90bfe07dc9938bc6858f17ec57a86751c121c1c1e38c2514fe2a041bf865f0cd217e432b85ff0bfa0b1c144828d244637ac15b832728f2023c6be802f022e0c746ce81f502d601fc65691e102792c6e2fd83c7074a30920f5c5fb0bfe0dfc14982130cea19a4383865716362c9c0f58b3f1bd60fac1cb8b89051a0404aee86751bce55e437d875d1be61d4c9df8bcc971345d4684819d1aa92cfe1c683db1b2a36ec0be8d5483d72c9c58d85f90bf617fc0ff8cd903d60e341d783b107b62f1c0fb8b4103be37646dc8d93052a05fc69894d11a0d07ae2fd82930cea19a438386570f060fac1cb8ced2a0207ac6fd82951a7507ae33a87070bf60eac1d68bc716820c6c0f594c8964f2c6c149867506fe1bec2fd8b2703fe0f641f08b89167e1d6c6034b899c1236fc0c98d58967f17ec33a8355277e2f1a593c5fb0bfe0dfc10983d907c237ac6dd81931aa92c6e1bf8b0785260f5233ac3dd07ae195c3c1865f0db219d41b891e68ceb19d470283d71c5e0dfc9db8df50cae1e0c33485f90bf655746f1828904ae317c5a08b1b078e07fc583467587ae0dfc9db865f0cd217e432b85fb164e2cfc1ee86d9298e339c602837103fe55746eb82890ce92cfe1ee8b270cae0f5c3c1865f0cd217e42ff86d9298e33c45c8837706e20f1c0fa8bcb186a0a241cf86751bbd2c9e32b83d70f0633ac0b086690bf217fc362931326ba0ddc1b881f525c62e241e38b3f05122c9c3668dfa967f4eac2ff85f903ea195c3c1935d058e0b3c59f8b271bbe1b2c0ef8e1f089e29ba971d31306e24eac2ff85f906ee07d432b83d70f064d741ee86690cae0a2459f92e3075237ea678d35d19e14b8e15e8b3e971317e42fd8b8b172218ac5c44ceb87ae1bec3ac92e30cae1e0c8f34c0799d6301c0ff8b92a86b50d46e354c7a62617e42fd80312e9a339aa56c7050a6151a6a3484430882391aa34d4691ca151c62fc85fd2a7950fe72686171be150d66dd86171ba94fae21e84431c694ede2fd85ff2a294eb62fd85fd08561784214535d8bf217ec9d64b45a76e375233accdd168a2f2a1bfc67506fe4ae49565343902e099a95cc65f0cae473a671d42d2e5a535a5e2d5cd24492ace55983e3832205fc6a7437f86fe338c33a92b906be0f8c5e28e2ea5730dfc671867525720d7c1f18e2f078a2c9a95cc37f0cea19a432b835f05b20f8c694d55d05110f8e32f865707c5317e59393eb179d2c9e59383a907462eaa5e2d55d25722f3a5a4c07d09fa02e258acd6f1a5206bc6c74ab3a68635421bfc37f07c250d2302c157039d0dfea1f8707063e0dfc12a8b15078a0f0a1bfcb15287e338c1bf8605167a52b41e28bab0bf22f14389867b07321c141e58b4f156608f40b2838326ba21442da931529ce14d2302cbcf295a2d221bfc3c519a619d432f94712cc60dfc1e58b8486ff30b43348657287e19d416c828b19c617e49ee823d10a24af498a88f506fe107c62f84972a5d0dfe38a8b150732338c382867b0c0a12ec1fb837ea8e30bfc1e18b15a87e19d4383831b07d60b64a38958d162951c61e2943f2b1a50fc383831b19c62f3c5d583a31c5d50fe33a85f90bfe50d411882d903e520f622b883ca63b0eec1f5530b844a03cc1624ce38df64c2c3ad8ce2a3e7124c2064cf38bf617f42ab842a99c719d432f86570db217e46718ce114da4c2c679867499c74c2c33a85fb263a50d46718ceb19e750fcaa54ce3a61650d4671862d0cea1c1c2fc85fb0bfe0b7416c81f319e60f141ec8c3906360e8c99391f2a87f4f040ad958f0cbe195c966844f0dad50d633a94238cbe195c36c531d94fe18b4546530b8cea4b8e32f8657263933ce5a3862d1681338e33a86fb0cbe17e432b85fb19c62a445478ced0c5a33cc36b86d9132a1d6c971810b26154f062fd85ff054651da9dbd5551b7119d666693b70ce94eb6b3b8ce28ceb4f049d68ccd0bf217fca1182ff1c2650d48fd81f71bc60c1c1e585f919a647ec65f8b850cea2cf2a11d43f07b2508c8fd943f077a2c546668e05057a0f2c5a75423a87e4eb46668bcf07762d24a1193c10e0e09d418f543fa7f650d698d91e6a8470f2c70282bd17294fee32b8782a7830d7c5e083d70bf2) (ReplayFast.packedGroup 6 0x14fc6bc817d173a36621fdc217295a51c45318d5f1a7e1bec3af809f18b651a444a94ad042e51c404f8a751c8e03d41fd4a638df61d7c2fc85fb006a35943aa8a62912b085ca568d3f0df61d7c2fc85fb008622543aa8a6706fe29e244acd191a8a1274aec43fba95a027c10b8065112a0fec6b28d1902fa30ec6d44d5f9abe089c11482231bee2d1c6ed4d5f9c2608941108e05168e378a69fcd3f013e354e0c88d6c9a7f027c69f81911ab134fe37d875f1a7629d46b24d3b8322027a69ac753006129d63aa803094c729d41bf8a629a274a9c44884e49a17342c688cdad02fa359a685c183032a353a678ce49032a358a676c43f09da4b5c2bb433d83560cf2675c4b1142932d607980ed1a15318e02480471bdd316e0a981511c2130e607a958a8f7339446c68e44816f17e42fd8c6118c618cc62d409f813e085c05b8d2d0f7230e46a84c058ea200c23dccdc9009600fc33386570bfe17f46ea8c0508821b2c2968d51186a37342548189034211ac0478d8f1b8600bc93697a1021e35cc6de814301ee01143dc9324816f085c05b8cb499cf0f1c0ba4ce18d9654aa638c3df0eb502de05b852d18e133663cd8bf8996b32d407d8f692eba4a9265dcbcd006132d66a58f69179e3512656c3c923d102de2fc85fd089a02dc2064bb386764eda5d0c3a30ef92c2e5d08bb307462c2a61ac7050bf217f4962840c813f085c04f8c351b1e32b46e681891aa132b62968c04986b027c6568c3507b632d40c381851a2132d667c818b1ab930d667f8d4f033a30d2638c10918e132b610b85f90bfa32b424e928f081932b60808c71abba52b2634cc730b7631fa61ac3db1b392b262fc85fd089647ca04fc0c1042e197c33385fb013e30d465680912b6e138c9248c070df632b45ce87050bf6085c32f866701820244adb84e3249215cc61d917523f62b246348cb518e21e5c0f54cb59ad606841ed8e2898e31e2c10b87050cce16ac65a4c699ca639042a18d869593197c33380c109c61c142d58c6918e216ec7298d8703762b22656c2170cce1c142fc86570bfa32b4969840d0a6257d42544cb583d61bec38285fb249215cc97e4cad8182085c32f86670bf651c42719249195a301e6038e4b0962390a656c2170a5a17ec92487050df615a462f8c6b1c9e32b429d853d1b0132b671f85431b09317e0ab943c986b027c06082170df6197c33387050bf637446a88c3909c6372492484b31b8e30d42968dcb0ad214ec6354c3b8bf217f4048849d2792583261ac5fb249235446e886670e0a16ac6e6819f186a340a5cec04d173930d637d8705186a28542b98b9d822e2e7261cc5f90bfa112ca38840d1b9a124c61c409f842e1c142fc85fd013e112ca38840d0a62124cafa8d511b9a30e60cf8d02813f085c38285f90bf617f404f8c3924921114914953f081a179ca7a93d90df60f841ef89090eba479a61cc0c10cbe199c38285f90bfa1384947840d187202dc0ab8117026e14c42cf91e907a217b261cc6fb0e0a17e42fe928f081a02dc2b785310b3e17a205bc6670cae14b40af8c38813f010c10b86670bf2195c2fe8d511b9203ac602844d0a5a54fcadc840d1b9a48ec6e38d7308d612a404f81a10962050c0888dc3016e36f43dc887d09d91ee601a85f90bfe1f4c3dc8123042a087c17f81f51b7130166ea8dcb0df6301261cc879095130d66358c730b9e2b2a603c4b3096e38f2602c759179f1d3c0184b8d80962e3210bc2171abd2f362fc85fb2ab52f2e2dd85b918ad2f1e24b961e972b195c3c04b8b8bf617f42d748cb81f6073a1f3c1012eb9085e5c58dc50326385c0ca8e3707ce37fc07982171c1655945e38d13029a0e3446591e9021e045c71c8d7f03622e549774bab82be14ca5c5cbc71a26040410b8e0b0df61c1c2fc85ff279e073c5d583db02ae057c6f6831d1afe51dc71a875d03ea0c9c3a98b8a978f06440ce8dc507b6385a5d5c5fb0bfe498c10743e79756344c0c8819d07ce37125d5c3e11b8a55940c997a11c2d2e762ff85fd00765fda5c9c2a72bf92d0611682a5250513c638295f90a69085e1ef8dc509e2085c0c881951a2657e471b4b27854e4e12278cda12aca061c5a04217842e1ff401a8b4f1bda011c59383dd1bfe08641ef8dc502962e4c14982951a7e561c27883df255513c61ee8dff169e37b401a8047042e1ff4593821907be37140a58e332ae62e4c14a8d3f05261b443dc887d26e612bc2784b939c661b44ab991be96830f9470b4b279c6617e42ff80f701d603c46ff8d3f1a262c9ca2f8b411c2e378412a9460842f085c5a7c335276d1ed6a598617001e106210bcded169e35fc0a18217006a011c3ed8b9d0f6a0f745c98dfe973b35fc2fd85fd085e55cc71d84371c6210a421584c5098e14e471c8d3f0376235a5a7cb4f07ba37fa5a7cb4f172703cc5c94b4f9bda08640238035169e1ed40a58b9387be371213ac0f70da20b0a10bc5f90bfe085c10c8de11bfe09d4a2f8b931a252e5629c85fb0bfa14f42a18e352f6a38c25c9c19d1c2d2e2e6f083510e0e357c18f830b17392d3e5a78e3a97130a9c04780e301b12d3e21793eb086e33cc7184b478e0e09d418e958087cf0f9c70b4b41811e5442593c08f016d2c6e07380f31a692a0665c879d19750dfe3168030858f2a040d481ab1a4907ae1bf8bfb03d6)) (q (ReplayFast.packedGroup 6 0x38c029c00107ee1c14aee85328023027c02e80e307d2017420a8d8f022a1c14383812100ba363c04f803b01c600041fb85f90bfe0cf469682c701d202346de945f1b722d14029801100a22e2c22380ab25a24f0453f8ab680a717fc2fd82a28023000402e8dc707da3754029805b007236eca1a81d100221e9c43688052b6a031c10144158002017404f84f1082a372210bc3f7042d13c602e80e301d603dc6968b271b791396000841587ee13c21f4cdc901d603dc69684e51b790cf601d85ff0bfa2e3204fc09f039902ae37d8705082a15ba04fc09f01de03c402e833d1b9238041f486fb013e03c419e80ef1c0203946a18b411be2360c2fc8e0f27820c9c72680ab0eb61d441bf8c008157027c07880ef1c0203946a18b411be2360c00083f70cce195c25385fb1c1e4f0419380ab17b90cf607195dd089e027c07780e500ba038c00083f70bf217ec6968dbd00960cf45a08dbb286a1d7c968803d168a296a3afcdd51ae61bec2fd8dbf27821d6c193875118051056223954c839b55d4000409f80ba340c04f800107ee1c145d5409f80ba340c07181ce80bb0734076841519f60174ab780e719ee027c5a08d091a420cf468a86170f7633fc0d4875f00020fb402580e30e0e17ec67c87b90a7e346422792d1168e343418f93c11a0e0c2c1938b9a8f77000419e8d1507da582c67c8d1d0362150c3dcd5f711ad105607681cd013e55bc69080e719ee2d04684833d1a2a185c3af804b24da10523afc0010bf217ec01e8a5b0c06341a20ac0ed039a080667f817d19f107360e6809f171230e20e6c5ff013e17ec15180e7039a10546a282011a82000404f8d4b0bfe17e4a2f8d310c061bec2fd8d330c2e1d7c3ac8cd48ebf1d3c6a5441581ce07341008d410002027c6a585ff0bf2517c69886030076038c2fd844f0ebe349420a8d330c2e297496893c11a6e0c9c5fe475f889e000407381cd040235041f6809f1a9617fc2fc945f1a62180c01d805d01c601340ad92d1010a34dc1168d330c2e13cc43083fe89e7074402e805b1016200445282052b3a0d5431b4415809e2b7496893c08403000404f80e7039a352c2ff85f928be34c430180e300a22e2c2238201098a1054000844707ee1c146798532882b351c01d86fb0e0a17e4692856d03624b449e08d3715ba34cc1938ab6867b131c10042178e0a14d2100c5fb0bfa51aa0e6c08f013e038c1fd412d87da105205bc2010259027e07980f5163632d4700808f013e1f3c701409f81e606546ab4001813e085c000852d016e2b2468d40b78cbe195c19e86db039a32ec05b8217000214b404f81951cad073610b80010a5a027c67885fb042e00042c092290cae197c19e86db19c23244660809f016e052c01a833d042e000429681952a3a380c72082270826485a05bc217000217ec05b92290b0214b40189249067a30d432f86571ada236c5e640b7813e085c00086570a5a30d43338d610ebe12a405b8b9d1a9a0514048846b067a355c0798d6308661ee427988830ff6220441581cd035e348c07c80d929a20a4c12a82c08f730cf43688d568ebf085c0008ac9013e14b468d44e5811e0fee15380d8867b085c000852d013e346c05b97a1067a359c0cd8d5c867b085c000852d013e06540c98e24816f085c000852d1a16027a000c00107f602dc5a785f90bfe3794a2f8f50816f000405b821d013e0cf45a783fa867b35540c88d08816f00041fd809f1ada02dcaae8319032638ba05bcb4f1ea100060008d65013e085ca56817d1b5202dc61d8d18816f000404f81911ac900061fd8217295a51c4a3487b90ebe027c000846b016e0cf443e8153111e344a19ed4ad042e51c4a3483fb0f7217f42fc800108d602dc44a840d010201f443e875f013e054c61d95d90172008c19e803502fa1eec6d185390a7e04e46b7433d82a635846a78d23067a13943e5489590fa027c0a9821728e2299c6b180350f7502de10b9471013e30e4aec956e8003085ca569471013e2254a56821728e251a41fd875f0f72000443e809f02a602dc53a888f14c60194441817f1ac251c42578d631a9e13cc25886cf1a46355c07e936c94c721f404f8153111e01944418a6294eb085ca38849d1ac6358425895d91a4502dea56821728e251a41fd875f0f7221f404f8153006a01944418d3b14c612743dd92d914ce1d1427986c50c5e02da531c21728e2584468b488f806a00cc67c487d98c62eccaa74001813e054c10b94710002298c53384ed10fa139644784e494cf14e404f821728e238f429f8d8302b250f46d2817d1ac5298e10b9471013e22560718c392ade023cb06400182a615dc4458865000203d40798c391c7a380420d8b41287d00062bb889119da000471e47b9842e52b4a38809f0bf217ec2fe9249088a48a4257840d0a7211ac24e956f02a633b468b81911ac51d7e04f8153042e52b4a3885f90bf617f472680f50ebe49242229229095e103429c846b19d91d7e04f875f1aa634823afce450092027c10b94ad28e2393407a815328d235b401a875e87f7085ca56947128d2027c2fc85fd18b6357c69f83fb1ca2393469080f5093a35b42068035088a3914024875f8f761ee45ce817d1b6d0fee10b94ad1abe34fc04f8c5b28e251a42fc85fd07f638447078d0d1ab203d424e8035081a111470680490f76) (q (ReplayFast.packedGroup 6 0x1a14056816919fa258a303c9971156181c4a8876513e9181e4cb82e702d20e1433e8607129919f62f8867d12c5265e147823d047624f24b1c169070a214442987af2c7d22ae2378a56915318cc3168a70914f1d9cb3446278d121acc36c44bb8d121b72237c4bb08de294225dc8a90c4e12ec8fd8962897712ec4aa47658742077c9f894d68c4f50843b2862714711d969a989f88c4f19fc2f8896511aa08e43568765114e267c22a88ab113a189c4f289ab250a265a4f2d5c3136627824cfca2f2b86267a453d35312ca08e4356876503be59141d391d708aa203cbbb88a691ab0a3c4be44bb85b212ea454c28f12fa22a43628b1a915323544f288a8943b0ba4bbf49e587821e7450283bd136653544b3970913ca281c171977e91ab1b14147807100ea47ec17048a98ca612ec4aa4653a8421b14038803b007a00fc03b82bd1472268c0ef8ecf22864d4c28589f908ea451225dc3bf2d6511c6186830b1dcd11be56e88d508de1dcc52e8a110d021dcc039807100ea01dc93580190d1a25544e192dd13660dc438989d9111e16d4bb7446f91aa0a3c508847108de25f2238c7990d021dcc3468019135a16f425d446f934625543568765047228e4236c3a90d0217c40ef847123a611b45b988f1102611bc455446d88da11e49a1865288e30ea434088a91162218c940881711de099c2388b7288df11bc1334a018d625b7246ac77314ba1dcc58d80190d1627e225dc03b007a0b6415d88d505160e644f282370975212e01e839910964ba24d9c03d075e47e247bc03f26a24cf452d481f87760aea348c3710eb50c3e01e803f0d22184a147c3cb007e29844d9828f061e25543b98683075a2c6c4e19351003228e4345871313f216f43be88e9240a4fbc40f430f94c20c3c5288a0513450c3e593828f007e26cc01d803d05fe0e9c187851712ca14d458d85bf0d8a282454380ad03be3b441e383c2861f2c9c52883cb138600fc5309599061e28742878a28914f00ec01e89f513aa0eccb1d430f85ca26cc393803f14c2566453381df0e2e17c41d38073002a0f2c09d876500e200f403a80771402229c427882f11ee5d6c187873106a248849a283b313b12c9e4aa828f93664cb41478b1a923f00ec48f93351fae00ecb614b1b94a22b763cd8a42940b00f45024ac983f64cf2543c03f14d64d44541496192c64cf44b04a7f8ea61d448de4a798b9a4d3253ad52123a5298653a8a61136629744b28031136600ec00a8013007a1e744fc8a2914864cb495695c312aa0ecc4d180ad13b205e40ef81691d4129d64d98a5d14cf508451c4a6194c226ca531c62f14b529869a98a5d80621e645284a2180e600fc03b8537299a14d2508c03d007e1a1c30949658a2e00fc4b24a05877a212a500c5f125e5278e0ef963a93670f3c52b498984b6451a48ec073007e01dc48e49658b8214d24afcfdb1d8a0614851491f80764d2a48ec6fd0e721634299491b837206d482548f99eca06dc78f48db807a3f5444ad0ed061a4432447c03f2fc6220e384853491031bf429a487d8e1214ca430c16b1003546c2c947fb8256151a3ddc16902ce246a3dccfdd2dbe42923afc6990515187e73c8fd702fe3f022e8c1511ff5085e171821689e31ce4a3744d993ba50844f5442585d65f8a20ac6830c990fa6214857285ef1d0417596ca854b0bac1af97e2851f0efc14742a385d65c22147c2410d2e0a3a10bc2e71365081e10385d50bba2842103c91d0ba2247a0e8c0470086419479a8207054a0fa474d821705461a2c348912720ae424417b906f04b225944af81d10c064224248908485ef03f4b8d42a3840e52a4151868705ee1054844804720ca085c10382a30d0e449c82b83e91d3611d45008603212110560239065042e081c1518687224e415c1f48e9b2952111c36a8b2b20de424484282590c06257a151c0431e6a52a420a908901fe0a8a20ad09103a2085c1f48e9b12ca02b4502421787d23a6c10394a90d321a348488217088e105484481d11409085e10386930d1a1a640218f3529522cac8428425211203fc10b4425840e1a34848869907d23a6c0e8847514090fa6152820700863cd4a54956b098e4224212869905061a343499057212207441f48a60884b010ca688f34882b111c222908908ea42121f4c60305ef421415fc4451655081e0218f35008e419415880431e6a0afc07f908901f23a6c07e906f00f6011c83294a9040e082c108822b03b2187c82b828b21221b6c12c81d112c9081e0218f35057e01ec03e804720ca52a46c58d8905ee0aac103820d247a0cf604d80e085ef010c79a82bf01fa011c83280ff211201eca54866503b2083484886db03a226241e283cd2766278c543842511f21c9451042bfa952010c79a8d8b008e419415282bf1b1213646ba41d183a21b3c83742bf81ba009c0128099013648f4b688428854b010c79a8047056241920e8c6c500863cd402390652952362c6c480fd045a0a9417082bf03a2448c023906500863cd41528d891b1652a415f861f24a2131c3659088857f1b14023906500863cd4152822d01fa0b84a5486990d964224151c447042f131c28241d1854a0aacac9861f24a1045614a82be818f1b3c22091be8157490c9d3842c80bb0bdc090405b84da4eba008c05d0022016c6b9409f842e0002008c01100b7) (ReplayFast.packedGroup 6 0x16f400b42a5829a0c2c1ac42a388ea569a147c03301e21eda130d5b70f9e14da10bc5150e664c5a0eac77105da53da0a4c035006639ba06ec5bd19a5035e33c8239057a098203bc39b04760b9c0ef87170cfe23c447788e9102620c49028267062606141c24075806e511a039c149025d01c612680d70141019e2758c0e807f1a5c01ec287051a07540fa403b80264b443ad40198026013498740178b76312a00ac23b2f12411a009c01900260b8cbf183d72e11004e00c82a500260054389867b051e005c033803b12ea08f4bb88019054a00ec00b803f00260e8c48e89428077019c00b8013002a1c4c33d803b0746193201dc07100ce005c00980150e2619ec00c828f007600f4039877d11d21e7c9029047127a207c4c34073802e0e94009407180ce005c01f807100260054389867b051e263411e9771074624744b340678b6a01c4510403f80ce276400c803d06460eec1cc8013002a1c4c33d8997007d01c600b8019007a0dc419183bb132e0e6498c82e300260054389867b007f0374bb8401780ce276200ac067007a00fc00a861113b9005600c846f051e01cc038803b002e00f401f807500ee235410b93b914de0a941dd80150416271c19182bb05720d4452f96bb0d46180c52d421780e601c401e803f00ea01dc10b861325b9085e10b895d007a00fc3084217842e004c4258a390d0e290a10bc8d5003211bc1b882a3042e29b41878687141a5dfc54242a38e5e1a4400c40dd8b6a223a009c01913660a8c06e8015002625aa00ac8ab0031004e15189eb11ee01cc00a8137126a004c147807101b2236c504803b12320f6c0b880ad02ca3a7c48fce89035e397248cc91900320054009803d06460f7c0b8891e92330a8c4f580dd007600f41cc8287074225aa47bc2a5003103761518019007e037415c82a311b62824147898f08de2a3c00c896b13660f344f589cd04720e84b5487b3208d03769dc80dd05b22a0a46dc019007a236c1ec83dd0645236e151830f01ba2a0c2378a8f0d665d4a06ec2a3051e263c00c80dd05720af44b588ab87765aca06ec2a314d60a8c147898f0d4611bc5478019002e01d44d982a513d6082c4e6823d2d76243c53d4019851e25f406e89f900e201dc47b80190a12268c48c82e511560f2446d82a3007600fc25285b514a2268c33b89d912471c544914919923222aa491c39f2ef1037606e88f71425037606e88d4923b00ec01e83d707ba0a1a48ac12b21111fe6065812b1e5d03760388077003223dc235850500260a3c06e89a3007a1fe448a8f751e2a0c341858f9107ae3e2a48ac0cb12451fe600c84eb0ff2032c49747f980320a8c2758a830d02268c38a87630d5e004c038828f11ee037401f806713c20b9c1cf823d27ba5dc442884731a7a1fe2486c66f094d23de2378a5711b6268c1518a510792212c39783cd24a65c0c2e489c313b228a4172919c91b7006452148a98a1e4df2425c79f0061194eb5e8547109d180e395965e89b30c2c87543358a1e165a00cc01900cf0f24455401980320a8c1e1868d1229006619a89a305460064345803f26a200ec01e82bb08de13640338603151e25ac1e4839b13d5180e237884b075225241e4896e89b300ec01e82bb08de0f344b78a6d13c62832033c2a300321a2c01f9351007600f415d828f002e01d4105933d00ce27344ba8943138e26e44e4876304721aa4236406780ea0a3c00b820b267a00fc9a8803b007a0aec1518067131e25ac5358a7b03fe4c82033c2e500ea0a3c00b820b267a00fc9a8803b007a0aec362846f0ec613644b7893d12c225741e481ff00ce44ec301916089b301d41478017041600fc9a8846f00e601c401d803d00ee136453788f713060f240ff89dd1dae44ec12c80c289b300f403a828f002e082c0ef803b1da23f9c38a82e500e6005409b934506a2067cbb34335807600f415d82a308de0a3c0398015002e01d419a8a8d135a259c54483cd0752082c1bd89cb142229940ef813726890cd64d1803b007a0aec151828f00e6005400b807509b20f34105837b14220f2419a813713ba27ac4a489b70752077c9a244d9807600f415d846f12de13641e2846f007600f415d896f05462a3c1d48015002600fc5088a6d03be58eca858a0d240e05e226cc2a308de2a3c1d4807300e200f403a807713a20dec1aa914b03be28445374335851e005c01d803d05760f340398015026e01d410589c300260a3c03880d905460d5419a896b127a24341cf887722ba3e1c46d829507c245b219ac03b007a0e6c9a28ee71ff209648b683e103224432151c65313460f044aa88d509b200f48fc8323002a004c15183df057a27940b883a1123d0a8e26c88ab00e24ab4147807507820b8415194210472281419a894d123a00c44548a5e923b24743518a651396243c53b465385fe01c426c92ad051e01d43c1869705c225f4521865312a9253601d803d22923b9412e917c89b30ef426c4425832205f47524335851e005c03a96bb04160cd421240c3847a030a48ec8a914c51eee38b940689b322ac26c867d8e5e181e1eb875a89b30efc1cc8a210b6a268c00a88ab0792004c4b28179123a4d4ca1084d905ce265c3038a65140e19f451844d98ee600ec01e84d913a627544a481df015a1eec75046079156508401d82e7132e181c4ff895d145a)))) (q (q (ReplayFast.packedGroup 6 0xc061818301060a401a181cfe90606453a11fc23f0a6120462c080308e7f1d0439f9228900f08d41198286819b033418d82ef04151f66add87d88fd30e5ca5a870705f627923e5c1770b020494b70832a819b0bac18d40c7806a052c07987a8816f089c063400b8432201c3e580cd0012002c05b47e784620c6a3f2c7310eb5070e0b481c28f032e1c9498bfe87031cc446341c39202214c1c086f503851b9e48485c68b331a942cc41c390020e0c37781c28c8356ec05d447d815a21cc409864108f9182634386dc8903116c1fa41a58a320fd206bc781073206941d883af149e27e401b8039006a035c24089a112a627dc38a931b10e25eec4e04481946e534c52040d7806e26844a98b7311e2204c06b83c712f506964eb878109021f941dd81a5073218240b1816902ca1b9c3f38811105e20c490288ef2726191495947e7a38e2672373c2e7122518260198035034e1f9c4188811134106961cc8033006e00d44f489af05ce20540d381a50fd21f9c3229315106218241898a690dce28cc2df8a04902b059449941a5806600d40d247e58f020e6452789530fca08ec4eb47e58d0600cc01b8267101e204c90288f110661df2240c78107321f941dd89f7149e254c4eb8681006600dc5098681006600e440788151026481443a88f109021df432888338dd2275cbec89208fcb1e043f289f690231c5441947e5949e26844eb8715083e20d44194781873200cc01b91fb077a0ecc9a9893f0f024e3c33987e513ae08ec133881110c600e44d091d3146d24fe1cc85c113ae00cc01c8035129e26744cc893f02d21a140d397d12885253e1738033006e00d44f98a09129d27ce0198037007200d451087e710e2069c0b489f294430b9c01b803510620c4c3738a26942708ec1334a118e5e1d720f4c1e9299d2836048817093f319ec4fc8982941305a437396cc940f040c170495b882617647cc49478c26285a419c037006a0e7cb9d47e5806e00d449f895b128e1c5c17388330c1300dc01c87170c111b9e37486e7006600d40b481a72a921f92502c039006a102c80549ffae1644f24fcd311006e00e4389860893eb179492949f19796329a009c01323bd1bb600986ec9173004c45c4401802610024f5c013215d1836009860c8dc3004c37049e580262b624f0c01319c90bd600982f493bb004c82049d9802649f24eac01325c1274e009959e93a3004c9d848eb802623aa4e6c01328a9272e00990e89393004c9b349c780263f8a4e1c01326050da60098368937b004c97549b980264b324dbc013238926ce0099288935b004c93c4519802614624d5c01324e1268e00989bc933f004c91b402f802600ba042c0130109265e356896a931f0f6c1ef84b5896a47aa25cc1ff0971263612d9274930f096c12b8e6093071c4c930497d8eda5c4a25cc4b924e65d6246cc5f10e2e0b9446c49758e0a1bf4380966c92df004c22792be92931a8c4a442bb82be0aea08ac0e902291d9611d876488db1d8c236492385ce248a3e4c7090f9125ae392939492cf1c54bb3493d8e5a24f2187c049061d25962748ce092c71a0c5d049618b9e4f9a232c5b92f390fee07f9620825b10c4096407188ca01c207ec0fd07f513c62f184f08a3f147c62a42638bca098a4aec0e52f49180628a860083a301140e849558bc62b524a8c2d9076259224a6c7692d59252633c94de80c710dc03149438cc65d9249ec50f2545243e34e890e926b199cafd491d80724e423c7c2772c01008602580510042137c3c785eb08c6138435a891d148924be0b28482923b008452c878f00a2012c26f85eb0a5e496c48cc79b14a923de0d58f328f1f23dc01091e314b2012c028852f09be172451589fd125e291435a84e10f1e16dc48e478f923228fc22a8927126a26043c788fb24fe059c2ca49358cde0b44790492f80960144297879b123b1e0452a49198e7a5b4a47bc02114b2332428a860111ed23563ce8030903f14542c085308a5f195432d84e08043008452c420788ba4a5a010c207142a207c2f7851d11aa008451d86010a5e00c2300c051009a1604399856e8a5f1e649c78a54804300840378601081a14bc2c080310f3a29143cc979914a9235628e8a150d56249c2ee806b00d20144026806d00de117494b92dd11aa15bc3a087330e7a27140188a3f03c6484447f88b72c86276c1e3898091ab160446a88f780621e7452248d588ba471c40f876f003a006c34584a307ee000491f839302e1207e49385dd00d601a440f88d5039e223a46ac5dd009623547cd936513fa11dcab68e6891b70144026851d2bad2356028804d035e22ae84384b12111223e028804b225e3d942589128840f17b452c8207124e29640358069003e01b40378a2b142a207c4558a552a6e53749c7888f12b207cc4d292dd03be454a455c051009e012c02687990f364c145268a450d164cf494f89f1147e260450f80cb24f5223e035806900a2007c025806d00de54dca6e938f12b207cc4d292dd03be45442588f78903f01440258f9489b70d0c38544d389b6134c33845658aa64f82199c1592b460ccc09b813d0aca53023dbc4ab0952112c07f850888df0bac237464d811e5812309c0132425180e7b680df01b6142428180990d6e538a237c74128190c3e21b807485774a3c2c64017802e32cc2dc8c66802f) (q (ReplayFast.packedGroup 6 0x2ee45cc8b4d155a17c411c85d5113d191e1d381df2e6e42aca85817d28ba43ba318c4b526b207060e08bac860318c41808163096a1e142da89a10c8e2eec437869f12d616045da46478c6212d45db46318c620c042c089f28c6318c418091fb0f0a4d64b328163096a16d490a89a10382160432384550b2a228495e8a13140a535c4c48c2313c6323a502cb2d12ae2c844f1c82f0d3e25aa4c4d35913c60702318c4b5242a47ec31846479662327c0ef86312c7505e69d2817886030c042e486470f0a16d40b193591312070422a85950f5e240490a84b523f61d841bb81f92cca2684509886f140a1a7c89e4a13966e5104b1d4a058e321d624c4c647060217243c284b51906058c2da9359134221bc5d68bbb1732115434f893f8e4e4e2a437c82f02e9191e25a8bb7242a12d48fd876106ee07e49ac966503822cc44f18c9e8603191c18087830caa485425a91fb0ec20ddc0fc878526b25994339865b0b6a24fc2748a0507be262427382bf0a6614344fb8a1314122c244378b0e942727dc5048ed5061a3a12504c19d032e3f7a502d359242a24544f94647a42a12d48fd876106ee07e49ac96650c8e4fdc4f9c175119a20ba4c4c0ff19ce4e1249fc7830cb6195490a935909ba138c15f8097245a14ca48ad599057e085a466c8cd2a4e2b5a466c5d52e41191e1ee8379aa0a0de412b825d1dc50de64c48ed486031e0c32a93690ec20de464186570f0a1dacbd188cd242a4d644f982bf0f06195c3b58c830ec20de4bd184b523f60ddc0fc81632b3226849ac85010f0619549b484b50f0a16d490a8915038224fc1808a0909d6114c65c8bf51946333464885950e2e143c32349f38f06195c3b58c830ec20de4bd1865526d2485425a91fb06ee07e42b589f313d200d401b8fe893e71e0c32b876b19061d841bc97a30ad626849ac8501242a12d48fd837703f21e140b185b513d228149b983c7122a070449f8301114e28242758b3719720e6c4f94a058ad627a40e889a126b2320c25a8a05122b1404b648b99176a24545564a0593d226849ac8501190612d43c285b5242a47ec3a281c1127e0c0450484eb140a51045718b7f01963de2504c9e918ee31cc6408be318d61c5c2879760940b13ac1e38b3719722fd46138ae3199a2ce4a0944b586e212d2472c2e9047623924fcc5f108a123063d988c093ef3bd480381912239261e59a83a7178523f603e808305c123362e089e902ef1ccc0bb48a7984e019e0338c0890e321c436886cd21b921c685c86cb217d1f2e4c38f6f04b2399a2d8c6cd230d14ae34f84518742229a194c039006e00cc76941c1838223ec19491fb23b2535c4fb4329838223fc19482e508a214ac98d8bd08a574c544d083b3078a0f1c3c1921517be2d4432a8bdb10e216c45ee4451a3f62c741e28b16865347ec594832918a20704194845111fe4c542d88c0907664854627445191fa4bd44d08c0b18c20ecc1e28bdf08a21ccc1e38c43158e4f8c5b34451a42a31748e483a726e90ca60e088fd25ea2684398850708a2302c41783b3078a1e0c5ef86550eb618941a881fb0651141e39885fb0ed64e3c9d1852b270d11466278731038223f497a88ff24aa47249ba83990f064c6c3ad865506a218940fd88cd08a22f64194c727065111464178c0d079e2d6a0e0c451105e07044fc89a123f6314c6048c5905ce0e6ca6b83cf240a2d8c50482bd079a31440618bd888a307044fc89a123f62814173839b29ae2144427920525ea314c34f8a0918a217cc2cc850708a21f2c3998c4114962b123e5c5c905ce47042e48723188a173462094290f962f62504c2ff0e621aec9ba8c4f0e625df2502c9a118a6302434f83b30f0a0f145ec8727227a170462285d5158907064fc8c3d140a070460483c517b2504c56241c1987a27e4502975918821ccc173839b29ae214c90287af26ea313c347938f0b6a070492d8c44838305a40e04a059342314c4178c5918120f3c11d94d716c6214415e925527da2b124fcd1fb165127deb198a9693e70b9c67194d710a2213c3b0931510620d4453a49a1a55a1a244d08823263648724f4d30125fd275e015802d05f9270639391fc935f40d40d78f4c914f08ec34288a693434ab41ec8626933b0f5c50b4999855e3db433848d9a85a4cac8eb48d391f649fc3b38b3526a62ca44698b21078a2c6439389992d0a23640b1944b16212666018850f12a5234e018816911a6254e9fc8b2c91730e94590483585de07ca3dec46711710e164178c2d07360b9c11d869d0be619e41c28863114e32a42e0938f197e16c6315942c870b1da442787bd070a114422a81631952145c2e085b0905f0f244178835178120be41782ed07820ecc90a939f12a647e40f9836d28e5254e9e783df03e60c6a4a7c6a92a4920d61d99215106924fe8d19017061a454a499c19d1d7920d641783c9195247ec1e48b3d076620d42f8935923f64ab417f882f0792077c1e3939f03ee333462c83a70ece1154b1d80ad2cca25244198aa89227244c10548718e6249544388624922708bc3ad487183f6233241ac3c9197d20ce0b383a7215520be1d99388902b43d4193903a8c730e9c235825521de5174b1d461da95e150c30e400f8c2e18e445e88651006105c0078204860b02049e143038a5e1b72164c43b07fd035606a82c92f21) (ReplayFast.packedGroup 6 0x3a92587c7f503522a0a563c84b170529de5638a76960b010c78f4a5f8452297a2e8c96b0ba12b769ab8a5095b3212c5734a8d951a00c256ac14d0296050c81e4ac7958e06ac0d48f06958f3e940da8f0a95871b2c8384ab79dca1b2c76f4aa9955203b407a8ede95533aec078910481cf039c7aa80e51d751ed621b87b4954741140dd912e952f06bc0d88f82828b05440a28fa8951f22cc3fa4a8d8c5e32da544d1050d96442a543cff70d963fc2542cf55207606ec88440e781da039c7324a839f4e05f481d4833906644f22efcb3115322c6459e8b21165211542ef4a7b9fb23ec40d78f148c831904add806913a529de7848fb9035e3e8a53acf4914e306bc8174a6f81e63edc7f5900f2026051410f891c94db010c7964a6b81d203bc72f43f387e614d2534c1b3035e4242533c1b3035e3ed2532c1af1d35298e2ff86570e0e565c18f4a6181e603bc75e49e381fe278a09dc1170275001e01c835d1086211c42e8007254d297e221958294bb04142854a5ba94254cc227853294af1b447804a518d8a479a526c6d12031290e3459796948311242ab815b0b1928ee3b7866b0cb21dac2e3852d27b528e63b6876f0bd528de32b8667094d28ce5198a37044e08648af4a379466455c10e916e9467086c114822522b515762ae897494630884b11441b8a7e56a4a55841a945f0bec3e448df8c3e065c46f4a2d88aa4832515c6cd206d28a67ac909b036a40fa513c187031639ba30fd3350c3d002e14a800a89b7153426d48b391f222cc0d481ad1e69288615793b291f3288445988f894433ce481081bb214d284e0a281431fa50e1e63c8c0f16d60e1c5f147cb9cca3c3c0c28f3e84bb1f2c7bf8e6504ba3daa502cedb1fda061485a49ff880600ba4fcd6bb18490a760ff85d908260a724f9c6ff0d21278e225850a840f16fc10345938a1e173c2c949d78bf21a4c33849c1838200c24d0c5170b825eca25ec5150afe14ca14ec0cb0d5e4abc14e883b0ca212f2009c04b002526261539232930f112ca52496b829e054c0aa8fd492a7198433584e0929b199c32f84e09293008c06c47b5900621943da491b893a520a46cc105089657c2469cbf5119b0d5401848b38356246a43ac07f2ec51fd679f9097035e4092377d63323b6292a318c7250bb648222e6c0250b9907069a9830107664c6c0e085c10a2e21d49c791b10c621d842c487f48c631d5c29841c1860219f40e0452b824a25cc0d481af1e950e165708c790ba632820e0c301076605d431885eb0d9207043c6931b0c620c0481a83d727c21d820e0c6310d924c6c3779353038217ac18083b302ea26848fd878d07ae0f6c86390a7070a36c44598f4d035e2b8c56b8ab90a562a62459d44f05623acc85880ad064e2c62458c169157922be33a8ac2913f454c1859196913b060c0be901a90eb496c32b85c1271e4d4c18083bd0766238c4eb8781118e10323c0c5170a690e169a9838518b11bbe9a981c1070a0c041de83b3134247ec3778b5d174a2f4c6138b210d4621d2377d35303820e1418083bd073247ec377878116322cc44e08b028f030c041cc823b25664af4481885110260ef44d091fb23ae077445994410f025dfc0ef8b4c8f031e04bbf8b7c870b0c041de83b323f60e1465f8bc1185a1d9459e486f8b82496c32d95e89073528c29948338e4e1c8c3928be886af0b9c1ab46ef8dde0e6417382e916962e7c8fe8b968a0f1cbc3644385a6a607042838301077a26848fd8bc1167a331c1c28ccc83830c041de81c0902f521c0bc478d8ece5dd455c476782ca059c60d46c9919a2ba464b85cf19510036110830b001919ce3398f031d0a062475946738ce6438c0cf8fca8ce706140c6901a8c8f0ba4393883927c918c64ce83008b9b008c17e44b5913a22844398813257a11fcb5486c912990d5e1728bd286031e142e08357242a327c2e6886f03be0d5c3188301096a48549ac89a123f60e9c3b28647183a19cc4a9865111b1191ea5a81f70c8d17361ab91fb16610d5e8fd85cd105e0d5c3b385d515311d9e8fd89a10b9a20bc1e383570f1a0f143b3478d8d3e1ab45824767a3f61d9c89e872716311d9e3c285b5242a47ec3a288d286af0d5c18085cd23f612d490a94b503ee21bc0ef88330b9a18c41ab83c7105e11543b3886f15421ab4b2243578b9a0c041e2882f10de18c425a87850b6a48544d091fb166a0d5c3c6882f0d3e0f1c40b8aa3156e21d6bc0872713fd205e417869f078e11543b383a7015a059c6cd859512921ebca028b5686af261c5768167119e0d5a2e6c5cd113e21bc3188301242a26848fd8c2308aa309c339c0ad074e077c3c186730f0a16d44a9942d115e22c443a881708fe1b4412f49538f06195490a93590c5630943238731224e189244fc86f0c621e0c33987850b6a48544d0839b29ae214443988130eca08ec22a80ad2d5211fc3688cb88b9b1e142da886f0c62115444f896b0b9a070e0b4839d2cce070a2e6c5cd23f6254a4b5d1fb1641227e8fd8b2123f62cf4318845510de1e0c32a93690b921e142da889f02d2165244fc8a1257a255a437c4b523f62c4425a8bb70c6212d490a89a110de2eec44f84550ece2ee45e08ba50be20f3c05683a112922d3244fc69f177227e45d2486f8c6212d43c18673242a268441783c5078e2eec22a87670d3e))) (q (ReplayFast.packedGroup 6 0x335e66f8cd722352b3e5448871159e2b4267ec10300752c6e544887103522c6c561c6d115852c6e5448b1b0d9a33f2568c18102fa4022567c6cb1a6d2ade568879f159d295e55b86cd14ad350e366908a970f0f645c34d4180de01ac2c64b87970e19f43b694910d8a2a1c4b28d410efe21bc2f486bf2d06350c674cce91511350e33e82ba9a832e1c33e94910d8a2a1c2e385e50576353456c937114e92e1e1ec8b869a2b0f349f04b87970e21bc362867d150e21c41d9878c950f113c182858c949b2a1c3668a4c970f1b1433e94911a9e1e5415d83c9170e0eec05f8d40970f1b146a7809f0eda0f0c6a080b9050a56ea587cd451a8526164c28b87035606a47954a83820655b401d4a758fea352c5418b0f14e923de47b8d151fb1354e13d967c9a8b1b446a24d4f889e142a67eccfd10e135364b28a2691ef23dc4b94d4b8da21fd26a2c6cb2315350e8c286cd23712c3e0d581a90da23cba541c6d11a791fd63fa8b0f150606d47aa4d41acf628163688d2c8f9705143e58425140a5a548e84d3f8a5629dc0cf819503123a7a69ed0451ebe06d48504cfd8352422a5a7ca870d9e2932430c50f10c11ee667e87b892e7436480a817d225923de0ca81831f891f2e21287cb207647d484b452b969e14ac47b89729a771b44b3d4d3790e22a2469b817d0d9a40624b2d52b12ca1b347004d37a1723fc40be91049a4b405477e818521b12a268988a889987145cbe04c35a1c606a48474a37986a149c2968a370e152bae0ca819b03063f024d9d641125605cc4d98aea99771afc3b68aef1aea036432d802719865ed465d4ce59a4a339473a81971fdd349687f8ebb033a3f4a683c5172f6529a65348d071e6d002e0a3800a99cb06440c98edc8177024405d490d8cba243222fc45f0141337e66f8ce51de605fc8674cdf8302066c66f4cf99eb616ca674c4251a5a1b3c6784c0b981640740c88f04980330046928199032a39d2621cce9188533c61f18d371f99109667c842502fe39d2537ccf114de34de0c88eb49a67434c80481851ded34c68bd90ff036241a2696cd2d1a6239fc0bf8fc49a6305f40c88eac9a5b428476181851fb1349677081911fe5348e32b86670945348632b8667095520d641a831c9a3714b4a4b4c5d98ba447a611cc23013e14d424f8c3893ff26b44ff81a4986b027c61a4835906a0c8a68cc59f0b8d27c64f885bd0b7631124d5c7070e0a26aa68bc187214934560c490a09a27274c18e430da09a44e40db90a886132ff41868309227d343618e83230e0e09c2685cac509d62b2a005c32700152f2e6e4951f1795342635f8cc3178529b60228a6c9a0f06c47d04cff85de0c7a5a7c52b20652d1e39581ff0c3904ee0ad813a96732d3c0d881a92179088e59c8b47227e088c8b74b89971244b267ec8e11f9205fc7414cfb82c20dea513c15b18cd237e7ec819d1d85187e46f861f144e5bdc7dc4cf9884a3ef267bcea703223efa678c17d02fe39ec73e8e7719e239d2679d097213a426484f8cf1844a2472674d6871dee06448044ce78326065c73f4ab38106529a1f1c17d02fe3a1a100cab31a060f8c1004ce58332060c7544ce1a452220266fc1971d61335e763818b2149335674c81911f6532ee35f94c52f7132dea9f894c996b1164b284c01a20e30047e94cb382a2492a647c26d04fa19c263bc6570cd20a32633c76d02724f8439d94c098c73dc405c4c61a00205f48654c5b98b631840c9819b203931868d481952011317687f86cf2231316e88f8fe1034244da62ac65b27d1312e32a97288347316c6258c551cde068c7ee4c5b98b6065c0c9819b1d05316eb538195033239e262ac1a12d3e3b1a625cebf2d3e3f5a621d11f1fc206747654bcd979a30ee872817d20392f360ca81831f9905160a28bcc98731db4a439734885b3f84765818521510a06224842c84df09bc1404c35a9121292611c0912b79303634c84a8981706540cc8e869803067c75d4bff833e3b2a5fed14122da0c2c7f74271850609c2404c65b10112fa654a839f153906960d2802e912b22547e78fd5060e3f5a5eecbdd1fb113667e984d921f92f7e66f8ce919ad2f76887830b21e12eae01a8039006639ea554caa9175529b60248a6c971b038c5c680e697b7153ca48922e97a310cc21c9082979b2b547d281471fa92f2e36296c8978710acbdc4b39968e2ce25d9d48702f52aa60798aa897572aa407b80ef1d852e8601a8037006639c21a0c1db06820bf25adcb5b035206b48484b5ba06e06c48734aef89be11245ad4aeb812e138a537ca6f1fed18ce3198aef0c5e2baa5cfc44926a92bce5628b9f15ad18ce3198af2973f16dc5734aa395463d7a4d5c12113552e6e2fe9330972f23f443a858c971b132c2844b8b94d23d3a5abcb57035206b48444b89a20e1b3c89b4b879e8a06bc8154b7d83663c725adc6bf08c3138c26f846108552d5e86d81b1205d2cb60228b2c966b2cd47ec4b4fa04a06b48374b4ba0f206b48134145829605125a3c227043e08945a0914c968b2d148c0843123052d1621e843722fd2ce659c8b41842a54645194b39844208a48a44b359fa61b3c7f04b2d8092011c82f4b05808a2c12595c04f045a0212593cb1d20a20c348394895912a0c2418590ee963b0c2418590529637441485c81a920d52c5e7328e91036a) (q (ReplayFast.packedGroup 6 0x39a49ac9352d225a8a49ac935032e064c5338e58926b5a5cb4c89f68fc32a5c792906e8f6f266c3db969d036233523dbc7b7036606c40ca8f068f6f5a340cf968e8d9723e453886cb16b519f667b817f02fa39da180c06726d24e9c92982810e5e1db4362858b06024d943f0867d05da05d43db481798861b3467247b7926a1c2433186650caa1edc29684a707ea497400988168f6f198c33286550956250c3db8403102f01a422f89d28cfb019c9b483010eda1cbc3f093650cbe19f41c988168cfb19f497b8a8f87be187a4f9c8b311f22a3c3668b8a926b01eca498bd4902f1db41e688168fc3197ca4487e08603019c9b4865f0e5e1db41808a93126a149c4f9870a9527019c180872f26d2197c3b69487126a149c385839302e20f342e64935a6d2198c90193488603019c9b483010a4e198c2d98a928f972ce4b52430180ce494c180897303450c06362850107b61f2a153d10b20e206bc7c2410d9f2206bc83d406780ce2d3c086960b054d09ae1358bfc821b019c5a78091021a0c042cf87cf2922520c8b9848d0bd21afc65b8bda86032d3c03386c5013e2f2c27b8301089e527c35f85e517b659e2180cbcb021a027ca488b4f00ce1e4c3ca8301126a308a180c795179613dc086809f1566524403386c50bd24ef42708449173e52540b08bdb06020faa5edc699247205d25e5c10d00ce5244a418b4f80ce2d3c2f29348969f0434a48806705761b142f4925d0b3e2d3a5c6cb8d15112ece6a1906a971b295c0c88a4c969f068c1ec8b3394ae2a240cc8b0e965f1b2c368917c821b019c086872f0d8a2cba3f0c70b0a4e1f82597c795079205d48f485a70bca027c29a8501092230e258ac59f277928b611e8a2c95630e4c506417b85f200ba086c72f0eb60434033876d07920f744b29487141904364b9872f00ce1db43ad931b06e204342d3859f0a6a027ca44948707924dda086c72f0eb60ddc033876d0bd21afc1e483dd02f625945d9810c926b593c8b9438f81220e3c0b8417b8eb624d40b0840109c22e4c0bd8965290d2a4e0e085c694df2f8c0658b54927b0684575818921351f2e30f88f707b234ea348c1d9041513de22e93d289331a641398670884b2ac454983a315550c26212933e860f116431d426d951221c469b817d169d09ae1848fed060e3f92033c4f71a82524403391c70bd2116435f876d0d8a09b42278bdb0b1a056c13584972a66126404f88830d22146c090426b89ee09b4227858d02c2056c03391c70bd2132c6a08ab329221e4c22c86bf0eda1b144e387cb127a0c0413597dc927b1db43c984f71a82019c8e385e904da132c227858d02b6271c3e5816105760f341e783eb0776113c2c6815b238e4d4c2ba884b15b2114c5638d3f0fea0af42da8b33127a2cba4e3c7070e0a271a3e5c4f705761f2c51bc3d90c3d1f2e27b826d089e16340b0815b0282019c8e385e909961b145ed82bb1566116435f84af26a61db45c683c9079a0f3c1f583c304de2f2c105846b0f962b643668d3f148e123c537426d89ee2acca488067238e17a422c86bf0eda1b1451b82a709c209b45cf8161162a0c041dd8d0c962b13dc03391c70bd2116435f82a709c22e7c0b09491196e0aec3b68b15296e4c749d74b1589ee0aec66f42a78eda52fcac382a712c909b651b84f70576019c8e385e908b21afc9a9876d0d8a32dc2708b9f02c20f241e78d5907d621d4136959a946f13dc15d8ab329221e4c03391c70bd211649a9876d0d8a28dc6a687070602289c58d8ad88d235274add93af04860692163c2c71629181e0a291d1132606d467944f78b16019c8e385e90d2213dc0e7879308b21afc3b686070c3e125c24c809f2b7619c4912826d2cf635163668c5a971b29ac5c64cfd86163a82470c8e10f72060c0cc8e6c94d703cc53546918f26019c8e385e91a8a1a441e483cf0b121e4c22c86bf238e4d4c6ac861f2b0e13840288cfd0f1a21c26acc4590d7e1db41e186991a9a561c1398cb70ce1355602594bf011e26aa6a6c699181a352e29684a69a8b1e4c6384d3d833e06847544d1b985605a46534cd79f9a067475a4c678d320a325ead7a712852f2e34c8b8784860a2a3f0c6550fc12c5e33186550212040468d93da959f0dc418d4a719a7a2b3c0d58a70959f3d240d48f2e9507086c8b44a479ece42a40da904c8ff33dfc85b81b520d1114e4258bf886030f3c17040678602335c03394910d8a2a1c5c3876d0c3e576405c80bf004602548fd85c70bca59d456c8a750f2a0f7413b827d1a1a5a0cab88bca86030aec033ccd70a4e16d45c386c50e5e16242c583010b8e179428080670c3e2a0c56740678d8a1404397876d039e041c08080fb12ca319c38582e30d8a140418083cf08a60f241e680670d42291c3fc81651d5a06747e247f998222d7c5ea87f91831291e1d28c0f18262f4c3fc8b5c8d4341ec7c881b52195019e03386d102ca2c5c7de819d216d114e18083cf07922b9c3b1867715962b1455c8aa10d42114c1d28a47047a497c9974cd79a8a2e1c3b6949119ae57a495882bb0cb6198cb4181a299af2e1c3c28d45057627c455994910d8a2a1c66b95d90172009c0128095079e0f342f4820b0d7e1384b5d97b49a8b16243978b8712e6068c3628a5d1506337a4b9c72f18e123de47b897299bf2a244388183161d) (ReplayFast.packedGroup 6 0x2c6c56c4319829215642a98a57149a15349b287cd057905265c58319029215442a595890b7e1f3413643199716295c0a485510a9616fc3e68a4d057b06144384149958604b45c585b10b02562454481b1096d04b61ed8b8c80eb05240228a890d8a04b48858fd31426440446b843d0fbe216403a80e301ce497425784c71a2d01d68858075254e43ac88b821d0632491c87a412d8d8a34543668fe1224a235c3ef82bd10b23d9c5ed84af098e04b48954d0b861a342c5234d17825a440a68ac6cd1d952ce63668ecb030a3f824a1c6c51672250c0d586cd1a292ce63fa8d0b167134561868d0b1e6d0f8e1848d171a2a1b341f14d17832205fc3668fcc9a2b1b3475a4bb38d9a3eda561cac317652e2e5c5896517162e54362844f0b022b7400083f7293e34842804c3ba3ba05d25c5cd15171656242c08c3b0df21ce42ac8031297e1e745358ae89a2b154461dc5811716562428a857f1876337c686d2cf197530ee3628105293e30ec56e4b8b87b62e2a685c4cb17b533f608b945299ef14748f74b1b951221c458d81ad0aa616c2518c7390eda056c26dd4c109b604da517d69b2d4517460a585d09167058c45942a585e628ba110c14d1461086611082a4822b086408a4ce5828652e21c7c11d071d32de65b8b408ddb255437649dd8052277205bc0f7016d13ae64084eb18b12d3e6b48b4f1b9d336666c8bfa99c306c40d98f328f9b1f340ba4ccf835a06cc7a54cbb8e16521c1c74c17982e5e8a24cd5bb093130ee9a983bf017d30d65c1879b1709308e34a867098172d8c2dc8b7697fb04242844bdb81fe49725a0c6670cbe138a4aec4490851088e5a082228f9b1dc49ff4617a10e424430b9064857b1f6c3ef87c10f9a02bc15e895c893312649124919923229622d8d18d0b6246ea5e6c79b15d12f2e2f585ef08c657a254ed11d226a06847ef447388e646dc7818475235d2a5e13f922b00f607ca543d1fb29a111e62fe85fb0cce197cbdb4477953a2a1c54b94be88e711dc77c84731dfd11de23b847923592e7e89c91090d9e44ba5a7c19502fa36ba543ca87169e060c0cc8eb2969f429c0c68ec895df39b467e8ea695d72bac57790a70336438a577c181031e44d2575d11d21a2060c8d3493d95de24f45758fdd03023f22575caeb031e3ee249ecaef127a064c68b4aef95de3f5c575900495df24f488d817d219d2ade7fa901f0d9e405a558d17b23561b3c8d1489d9562227485381891fbd227644e81951f952ac6871901b02fa44d254ed5611ba12a5e6e98e55030636d2543cf0321c605fc89a48e1a38e14023dcc7b911c22a1c74f819f1f712a1e0c681891cdd250601a8940950b0e8454e4a03906a07e2365c1891a791b067a78295216514162828c35035a06c48194505a14a41240db9134890f03fc9c243018746030a055c37107d5019e68a830100ce2e7c05585051406125c250848d0d82561c24386cb079216fc0ba44879406141424384b694070c0403393a70d8a280c9298a8715de0f3cac34a03973e02ac2828b4f00ce4da433186550602141405581032906354c3c1899b8a92171a282c3010156040c03393a71336280c282924294072e7c2438067274e266c055898926a64d8454b499b9406121c18080ab173e019c3628a850206019c36289891336520c3654a03860202ac0818067274e280c921850500ce280c3628487150b490c37d93a7150e0f3c54246c1853e1b02501ca03173e121c03380ab274e0f6462d93610c65280e05583010206520c5cf86c50156266c68588f6890f1cbc97280ab973e0c043628ab10156280c24380670eda2adca3c95b101f2561c92182af0df652dca418b1a956f019c5354a0380ce0c045cf80ab0eda027ca5f8a6a8a0b141424988808a0b3384a474487892e2a1a055c0ab1562121c25bc5c515b1121e5588301292202fc8fd8ad88157019c9d38bdb089e121c67080aa890f2f6c227806706022ac4a4893a7079e561c24386bf1405121e5ed844f00ce0c0455894910d8a141424384b707922f2a25bc6c517b6019c1808ab1173e52442278505079e561c9a98ab72cf61b345e684b697b72e7c5448a4d032a2c3a501cccf140602e2558c06724a60c0439793690cbe1db43628bdb17fe2ff4293948715621c2a5ffc4970a012ff65cf826c97b7019c9b4866324a60c045cf86c507922f2c66f844f293d2f5661d9136979702440ba941f02e12e7eac48300945730ac1ce8bbe944f2934587818910e10c06033830127c21cec3cb865f144d0c061808a2b173e019c1e793a70eda4d4c9b0949105762a5c06f80d924861afc22c80270df635d4bda849509b92e7e03383cf06024e9c515935326c22e7c5e59491270a2b644258bdf06192f2e5cf8a2b0602019c9d393610f6e18cc5494b9f8602585c1f08b9794ae29340cf8b0e971730045adc6cd1527302c89b8bff1fc128ae68a83010d8a2a1c03393a706020f3c51592430df61b14542d491197528ae1808a2b150a2a4c5a7c6c500ce26241e793a7172e14b48fd9517152f212c56c8bdf14d12a4e54286c51456019c4c483cf06022e5ca9b87b715b12a161f08a2a896f44e47b384b7225528ae51583010d8a2a1c5c64a6b8fc21b34534ca692d6928ae18082ba9337113cbe5430d96b60c324a1ca2b2049247e0c8891e8fc31f8454240e794d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x475225ac679047605a444c85b908aa02b425a445188aa11441d085969beb05a422a85b92c7a165e372859699b7187c69686d107b20c225efcbdf19b537ce37e853286e70dcc3ae48c184762304b54464f85d24f9496d832e866b115419a45978de21bac379864f0b2d37c61ce88b29bdf4d4c20685329bdb4d4c5ec4deb9096309a327c7690c9d282635b82d12bc919f633e8a089bcf02fc9128d79296e122c34580950945377e6ef8181030e3f826efcfcd032642a2568d0d315a2447a6e6c6b51bbe5952688cd111b993796ab88dc291bb1adc1659660916722cc46e4de18f36309a2e5c5cb18f534766e88d6b032234726efcd2105aa4a84b3e4d21999255b2504cfd51d7a061484c49f79a424422489ca0913ed076e0ed89129413282476481931d09376e64c89229bb33b6c0c88fec9baf21bc8f34dd5a6ca520c05c80950a91352ea81868b1a95373e174919c89571c2ca4485270955002e074800a9b9742f477181851fe93726771819f2311371e330866b09c537162e08eb6975317045d44a8d9dce3fe40c290c094af00c454680c4857b293415e8a569b7f16f46294dbb994616e462943f3af6a48a41f94db982024ac4af48db78ede196c331845d2d0536c684d81b7207d31b67ac81b9213508766369244801f08740074dada9b259b2128c251014136a601a80331cf1263604080790a1111c673c84711da11b5686d91a3030e405a369c22513191096a5a839104a2048401742a19eda1b5436982a08523267c14843a98752109247cc68b11f1369627a86b52bca54ea6c5c73529b136168bd8f97052a459a64cc67719310d0e08c8343027d2fa60d581a91e510ea65f4839b07522b02575ca671e312a763c28a9d0d92362c54e94cb16212a766c58aeb1b16361454e91a69b472b9c2dd8ad69b0b068c0488d851b464e7c28c85309b47368c6c593649b4735bc4f84da1848a4b02532cec914ca39a26c2cd8b1b0a368436496e3162136866c28d8b15d536664ec831c9b0b35bc0ba4c8181220982588d323192e2ba42ec8c80875736141d583ad162122e66cc83ad1171366659d83a1185528ae51583a507562e926cacb850f322e0a6c9c67b2df136366048c5903c62f62248c4912f5d362e6b785ea9b0f037462c4d8596760e9c5df4d83977e2f043cd8bba9b0336046bfcd7f07524c1a6c0cbbf174a0e8c5884d7f96760e6c6154d7d84e235e60828d792c3d1346a3d84d1007d35e69d7948c997b3de482b81af21e52ea665e95e8953b2a740c9901a96471a54b77431186222c8c1d38ba89ae711742318500966b06840cd8b349adf145c2984d6d820a520a6b4cee91d2e0c9c76c4d67a31e458c193907c94bf055452f40bb820a02ea6b2c8fd2949358ea0586ff23d5358633895bb2fb5357e27c84fb0c261d82348c22f0d2135761b283630109356632e82b69a9b0afcbd54d4984b243ba1bac79900610dce1ba83729a8713fc27e80849a7f02049ef4d3d848600ba2d6cbcb0b5934ee3b7929a9427284c6154d378d1a4a2a697d4d1017a587c04a84e29a57171c29696fa9a433fd40c88ee29a2f523436e4d15ae921e64509ca1319a5343662c85b91951342e62c80ad167933ce6668c2703c62fd25edcbdb1fbe3b240c290a699c31ad425d4cbb9dfe405c0c290da97b72f6c7e5817f1d092f6e0c8817d1d652c26185825916112e2e5fc8355177d2e1e32f86570dad2df6bc291d28c0703fc30148098d6659823e6d08f2dae438a17ec2fd0f9a2e1a0d2c8090516091c0d24b39a04e3d040d7909896372614679891d1eba06d48214add8d6a139a076c0f301da3b8a518c001087a10c47224a1383c62fe2256c68b095927ce025805109bd0b6e7cf81ab21c50b5616a82db010926be32d86630db9250e34586dc923f121436e48f9a92e1b6a256c4ad0db90dce1b980849167476ca26485985ce1c8ca2691db265d2046012975687d318941f4407587b201d23efc57f0b065732154cc810f3631fa14fc29f055219c20a4d69d19c2423c0d78f9e80eb1f7c03a896517161b142e281490a024d5c0f547df971601d43ef865f0b02294458a92868fbf1b1403a8965089e2e2ca508583298608021f6c3ed086210623e6d70f2b9d18ce43284188c0f152c7ae8555a08606d484f454b8a963d1c0d7902c8a9706ac0d48f2c89b722cc47c89af03622df225bc17d123d0f8e18c8dd31b2206e46974319825a36d40d98d2a825b06ac0d68d4880eb04b42c194c300e905263ce881080eb160c5c58581025a113c36294a100ea353c28080ff147a052456e876b0b820c641d9817507c6156426d43e38d8a1fd43668d0b128606a40d78f4e86332e2c2e08633076605d41f18309167242a20a4c5010a5a1454227938723ee184418c85c70caa196432d970f0bc2052218ccd4f00f6145422791f70c22545c32a86590cb64e8491f870b02931554a624075971614542c085c50b7e01d43e6873914a101d65c585810b8a01d45188a5080eb1b14096844f17161604a50846b26c21714296814901ce14e403a89f30a9e0f5c1f1860682931b1456e8bda80eb0f8c03a91d0825b14540a48559025a5624686826c82932e2c28a81490b0204b4aec958904da4b3c1c78cbb247e25f42aa85b114d6137cb8285c115b105265c583190b0205242a985590a9a56242e293650f9a) (ReplayFast.packedGroup 6 0x202201ec07b0d320fac62a81091b2e12a2005c0b3007a0f6c059803d0d3211ac069876d007e09540ba867d061208041e68795079e1e4c6ba800b0c1e04bc53b84b723a2264c0da8e9f015e1f0c3e287d31056339408a830b173e08ac849400b81ce05d433e8309044a1ee43b682550d8a202448481d3058a121424785e9173e209c3ee800b025f1594146400b8a2a14e4073867d06120894100869908d60514146854f09560bf4087800b14ee12dc58d400b844a04bc0058e45123a3eb40c88e94851b34d44af403d8d320fac14693cf2bba073c1238243007a01ac28c925881a702cc01f81750bda034c2e387b9251e479c346836b1cb1034e0598341007f0efc069803e8683390c2f640b3816612841e18e7306811a3e0b48ada868302cc25083c329a20d043b68175079a1e543c989ab017e02f4b0f807d00f2009c01185cd097604dc16395bb0efe1a3c385840d2b9614da163c5f9058e09b454d8aaf157a2bb4018870f17e926ae0598e6f094302cc1a0817509420f9c3b6893d079a1e54bc593af017e52dc6f293591b0112863b683eb0f2a04049d7945d2bba128404f8e0289430734a5b40b3a3f602cc1eb80b307b602cc14283410eda05d41e68795079e12842e3967b1bfe027cb4181052a8626aa250c273050a05d4250967b1bfe027ca468d17135723dc3eac6d10d23234c5dd44a1ab0e05d424b94b70dba127e0e68565031f0b1c30740b3831e0f9c0c7834102ea24f41e68795079e171cbc580b3093e19a4aae8906893f24f425084970dba12343b682710ce21f54348826d15a25aec0628030831f05d41f581012bba127c2e389f11356063a24fc3eb06821e5424f49ab94fe00c224fc101039e01ac0ba8605016626acaee876d093d183e56c8ae2868317b41a0860f28ba242473991e68c1f0d0473985ed23ce1ad4b2a434199ba0f5c2f68b4f19ba0f0c68894d102ea39bcab680bf017a587c01380250046025404983412cf637fc47b86d1006236ec3a88bd4868301ec0f8807d07861dac2f585ed02ea1dfc28a89cd0c1e09b46f7854f0aa632dc91f863b06822b8c3c68a570fea1b045bf4d1199c22424b0f4b4f99ba17b40ba83bf050a09cc8f389091a4236f42e389f1004a008c5a78d1113c939de1df91e699bb17ac2f681751cee48548fd893d178e338451e8ad104da33041bf8a8119b939de2f68175127a171c73ac90923cd390eb9f91e69b7b0dac48480b89b2f171c9b0803c9aaf355c6de817d1b2d2a367218a8c8adb171c4f88d811c19100628a95af080215b2739d35323f65172738c3d7034538a60e08e292b3139be9a983c29cdb0f5c30f4e65857a39926cacd95006100fe90a803e9c6f53d42e34e339dda431c0c28ffe9c372b4401887511c1f38cc70d418f9c6e383c0c781a11f7d39ae3a791949cd309149d7463991aa51045dd8b370c72314a732c3112882542a48cc9191489398628a92df0ad5397e66585bb194531867558fc30322427a4afcc6112bd33c66798030885b33c42164e598dbe1b6435a85029caf1ccca51856e91830e844604e538b0615b2728ce5119ce00c41ab974914261d2c20a4e5199ce233458c4e4f80f23752726c503089614ca725c3db255939263cc8b8a9c8f5dac01841d38d1a074a722cfaf02fa40b20e9c1d32672084a005d1d10016264a541c2291505076608181d89c87390c0c5819d1f7d390e73b81871d4d335e66b818703163a1a0ecc05b2d05074e0ec81d29c83145429a4e3f80f2587271ecff91dce067c8c84df7a036067478147d9820a1f624e5c56d0e12272a499cdf72cfe24ca601c71b0e4e300a473c51d0ad615b439e88e69c6738cc0c994fe9c4b38947ff4933926644320aac155029a400a71dc14d028e3eaa5cfcb9f1fa138e613982850ce1048629082fb024138367798e0d219d38de8c88ffd030e4312601c723180538be04f923e9c2706540cc8e6a956303fc55842a39d3a06447db4003808e0114001904f1d1e4184151905c98c33184740817f1f8d31860c8817d1d5d2e7e5cf8e7302fe3eea5cfc19102fa3a8a4b5ce2f212d17466ef8c6082a317444b581509563131c70945878b0e2ac20a8d111029a05447ed41e183c23dca55bc035007240322c3cab703262e7a2c2c5870b0a021271ad0cd1de206148014c6198c24462673c03117822e640f18ba491bf339c46f493392663f526a4cebf1a9243fa719cfbf03023f52718d0cb200206147774e2f830e3f4a6efcddf0302064c7e24ddfa142061c7ec4ad19bbe2b42714c49d0b8d144628a85112de5389688a81911dd9387e02480431f11386e8608ff902fa443270bcf1102fa3d0a2bdc43f0af5384e22385089c23566492482169c1f464486081891ff138168689007030a3bd202dc10300b652da24fce050942127c29b4e0d830a4012244c531091214ca705c48f0a653816a7a95bb1c0a57fa704cfef1dba061485b403d8d3200f2702c519048619c40e6848d1c07122c29b499583be19fc133436986d22654986808495bb012c0288adc9c033ffc776819f233537266e48ff49bff37fc700819503063efa700d6c11ff937fe84c911303123f526fdcdfb1ffa444c0c88eea9bf75e6c0ca81991ced37de773962f221934be35a94d1135234ba44cc5bd1305203e34584a88cf3029c3d2459784765aa44078897240a)) (q (ReplayFast.packedGroup 6 0x21c4307884b02ca30aa163d1fb000a1e540d283db0016179401f9479079e0404302928f04462ff42f1949500221dbc6dc85b50b3a183c0188a2b2a961a8413891c729622cbc45396c92e2e2dfc6c98922807f00fc0058005034a4a3c2f1949500220f6c5d48340807f002c00285e5034a4a3c1118bfd0bc65254008803f07b60f341e7828728b608ac15e805c844706949478011001600142f286b304460404163815510125d4ca2e42c78ede4ac4ba98c928447002c0028011034a178c94794950d6617941ed8223101212ec1a042238bc2530a0d2c00b0022471c00283eb0f2a0f3400585e5034a088c1948bff28f2167400885e30ede0efc1e180bf017a1dfc03c95bb027a0b1a1dfc3bf093e38e2194c00b034a004400285e5079a238469683090cfa1b4446991c72d910bf64698aae8447004400592b1034a00142f285e30ede0fac1e687950f7251e411195e90cb613dc6db96ed00f20efc09e828914ea183a144cae318a6332c2de852a84471dbc6b98e391af1069600286b307d6189cb2a83c282ab125ca94401180160014008928f0bc652540d2405d80622f245fa8d671cd600c45fa87531acd00461f588110016167c2d480050ede01740488795079e00441e180bd04a62e54611405d8016167c3e24011813e38e2002c005001621bc00891e6800b002c02e800522ea167c008953723cd024e2648bfc80bb002c2d3859f2d620044002928f0ede088c02e91e728f6024a02ec00500160044111805d0b4e167cb58928f0ede0f0c9c7809396461034298928f292a220c194405d8b3e4f3c73b84d123cd004600584bd0022001436f8101039e01ac94793cf0ede571c02e8155178e1f3c24b868d004a008c049952913ca0a242fc81f482ab1dbc95894450d6a13d4649405d8202073c03595dd251e01741df8bc71a22511202ec76f07861a34139805d0f9e125c01280232a5207344f2405da56234eca22401180165e6425e800500161dbc0088a8d00ba36043e086cb1c1a16742cd815501f6577417e41559b02382471880f7151a08946d486c50faa1f0c02181551c6a10fc8df829307aa0c943a9924c8f8736043658e0d251e5254aee85530a9e14b42a8806907ea271c3e147d59e22399c0c28f428f8736043658a8d2a1a02844f58e508d971b2c73c818d1f811f0602e8011097a00146c094c302be1cfe71a8d35151917868e38d3e89df0404aee8c810dbd12f636f8223800a57d400581a58b4e167c298405d8022312c289401187b6001600580050b3e1f1400580050b4e167c25e85e1002245cca4885308023002c25e80050f86283400e859f0bc21ad400891732cf2524425d83c31539004602e86b508c61dbc3468e39002101762cf800107ee290ca418d6d2bb201f49d6894c80231ad4506811d003a02442cf84630bc21dbc54e9491013e520c4d38d7509ea4aa41ea8b130e7e5222002c00b000a1ee400885c123cd0046002861f001612f400897990785004635a86c5061219f411287b90b36080430f84630bc21dbc12a868d04de542469d8243002213e426584c501ce0b14413884507aa0c94277858d0a5a35040ad805d034900463469546800b002c00283eb10de0f0a002c7c3001612f423185e10ede1b1435a87c109ea13e426584fb098a587ca3a80b9192609544eb802500461c1400092b11aae51c4299803915661634ad281f5028200441118a3100091f0625e86b509760facb3083c2897b002c25e859f0f821f166fd8c0515251f0600584bd0f820faa3e1ce7707d51f061c7859f0bde1dbc19444bd897a375c00544bd8d8a0fac00585ef0a3a1dbc8e3886f0786095425e87b904020c2433e859d2a1208941ea83250dbe4d6c0739171058a209c42284ef0a9e5b6429683f500d227aa277c67d02a2257c3a9835a897b002c8e385ef0dbe236425e9528865338bc9e341e18aa252220c0c4ef12d606040c98fbc800b0b1493a88270ffe012402180051c3e0784789400386522aa416191bf104a1f04001456d844a087c8a5400b80160f742b6468f8d1e2afa387c07500cd15b600583e107b205d470d44ab87c228da059c7df29e9002e00583d701650c46a49898d06f5074e5598cfa8167002c0598175151d005e35986b50bd9002e00580b3002e12ac18883db03a50c460ba83eb151a042415e803106221d4469944ab802e002c25583c30d1222b431385ec8957005c25083ea8953156c29744a182121b7a00bc00b0166005c94795dd094212a41ed850b02ea2a3415e803106221d4c71a44a98942005c00580b307b64ab40ba856c8943005caee800b01660f6c9a9817506832a346c082fd9a6a38d200bc017001602cc0ba83eb0cfa0c241e183cd05fa189c69a895f1a9e1f5469642fd801639bc1f54017801602cc2f681d3279e4a3caee82fd0682142c1ed801702ea48545018e64868302cc00585ed26a6005a17ec0b3001617b40e995dd1c96005e0ba83c31b022a3471a91e70ea6242400b85c71c19074e0ba80b3015d034e146867c815f19f401887510859002e0598175007e034c00585c713e2074c3dc90bb0212202405741d3816600fc00589f10b8e034c0ba87b921764a3c01e850b015f34943688bc907b6383201ec6b30a25002e059803f001600f41ed80d3001602bc05981750cfa0c241e68691022b1b3421640af89fe) (q (ReplayFast.packedGroup 6 0x7e41d9800483f300141e491e7094e024c0fc80050ee20b1c02d85bf002d0b1e25381f90b7e0bf20fcc2c7000a0f1404981f90943517405f967d2f2507e68f382c703f2001412284a70b8e16742cd8093078a1dc469b82d90d1a12841f5928f02023962250d5392f1633ec0d286de858f12848f380050ee20b1c04981f909a65852163c00507620f1404980bd017e5e2ca2e81f9000a1dc4a5f8079004604dc16395ec894f00141e484a709de07e4049800509a217840818e692d7e479a2f0c1f9094e39d426844a7800a0f2404981f909de0014ab689b70ee252fc25385ed23ce091434687e889df00141e484ee8aa31acc3458d7910321b72277c005076207e40498771297e129c26891e709a71a2c35a8819121113462f68cf70bdd129ea2e80bf017a01e401195ed078a5e2c09b82c7858e127a1dcc6b31a2d0af636e96610d165992130c7712cf235b4122948c83f3024c048800503f24f3c080973d22ea39a434c83b104c24d7c1dc859f2c8207d41f0890684c300141e491e7012607e48ba82d909dd07e6002826103f21342130c093000a07e426982bd07660f241309537094e233a15ec00507920af2269c3c500090af68f381f9800a024c1e2838d03f20986b00979322e507e6002838d0126024416c83eb2a7233ec13086de812707e43838093000a19a41cb83db040107e615e81f9000a13461e48ae3094f479c19cc8d5105d0af600283c90672129c0fc8093000a4a3c1f091e70f0a233c15e93532b7d12f6625828718aa21340fa44a787b60ce60fc8093000a187c1d98338867b19c4269833c83f307e4250c3c9000907e60fc84bd000a024c9e783c5251e0f8425392ad0941129e4ea81572a1a50e409b44a1812600141e38da107c213441e294b5279e082c25084a689a3024c2f682fd121227c41d58e0c89431284aee44a7a796129c54644bd83f2024c30f44bb8bd64a642f743898d6a19c426086dc858f00c45c5879917f60d545e041f9800a0ecc1d883c5078e0e241eb83db07b20b1c0fc82fc894f471c25344a9810210a2253c03117161d4c3cc8bfb1a1635a224fcb39093e3d5c0da903c893f06ac0d48f2685fb1b9c2f641f9812619f46ca80050ee2166c385828d012619f418482252bda1b142b28551028a17bc3a18ab32eda14b40fc82fd07cf132c36f43419a5a2eac90792d518c22f440d4912085fb2eac18480e714ee12dc8e88b05132606d414a8e9f212a424c3108259099e49d2163c0930f710836ab48d031b8606746a84093800a024c1c686570f060014049800107ee08341e4859f0bda479cb7d82fc841b00141c680930cbe195ca9683e10db20d02049c3e7251e08342cf9277058e00143b883c72ba20f241c983952a0217b41df91e726be55fc24f869508b2024c253449f8f0656fc2544093812630a21f3c005058e08341df859f0ee20f1c1e483930bda17ac1f38b9323ce4d643c191fb0ab6359429743e7800a08341df83c923ce4d7c2cf85eb07260f1493b87710a2a48fc1f383311bdd0f9e16383ea877f167c17e877107920e541b2d5450bd90bf69428d18841b0b1c00282fd041a0d021b1c109245d0d069e781c707c20f241ca91e723fe4d7c417878703f21a5431c420d858e5cbc0028da105fa1dc41ef83c507c20f1c1e48393075638f41b1820d135e0d94407834086cb34d48d2420daa020e549e7928f0ee20424a4c820d2a8a35bc2f6420d8a6e365428184c51b4a37f4016820d068245921b1d28f247e52521a0c0311c92361a19cc3c923cd0bf60d182c7871a0012111c5b5119e2abc5768a9b15f22fd417e82e512cd081e56285bd15cd01763a890d28023009400d8023048e2792005c8772219001600283e100160014008803f040e088c103801100162ea4002800b002200fc13e8207058e01742f2876f0c1e471c49e8bff0ba2229cb648165073a36743ca81d880bb002c0028011007e081c02e82c785b2088e8e3967c840f00140058011007e580416c859f0b521dbc163809f0f2a323a01fc61f0b3e068a008c3d9000b001400883e700220014005803f040e5e2c11191c7017d088e002820700160ce400885e5079e0cc401f8223127a06040aa880923f6174449e85b50da2332c5dd8c2716fe471c6ed4339800a081c01f800b0ede088c49e83d50b3a50dc8f382410d1a34a4a8443318102020c1bd43299c2e3d62103c005007e004400583d7079a081c02e893d178e1b7a188c165213609e681481af1e85081e005803f000a0f5c49e859b00220cc419c83cd0ede017410397d32aba1c2a103c36506c604143e78497004a573413c844b2c2507861fb800103c2524201fc011141a0244005859f0b52001401f85e30bca0ca41e6978b0622520c8b98c632a6e4e740188a2b27320f5c02c820718b61b340624329879a1accbc59753290500fe005859f002200fc11182c7a3ce1e24a9b9664807f0044506801d0016169cb5880050ede088c01f978b07aa595c8b9403f81220d8c1b282c7065259944848b87007d0ca6be98dbd2aba00fa163cd431ad9088e1eb8004834b471c726405d9752479a008c00507be004201fc9eb0bdd00460088e6d00090046002800b0b3e0f7c7384005834a00fc08086050446002c00285e3251e525400885e5058e57fca2e8025251e2ff49e783db079a0f3c3c4820b00ba) (ReplayFast.packedGroup 6 0x7aa11fd3f9047e1bec3ad8261013e07342cf91e90bd217ac1e99587196d09861eb818e834b17ec2fe97b508f251e49918d471ba235ac603817d1b662b2c5ce81a4847f0834a9681f9962a08020d2c1af1b11063e6f295711b1e061c6a841518742165a097c06f00d2142a059c117141902c60c780b10d661db4059810319261a2ca2840b3816602c43598943016602c43b6818f0d6655b4649807d00f21b82059c0b10eda1acc0c7800301660a2449e40b3800a000c35980b304c21acc15e82d92c0102ce04886b30eda05d40b885a905e20c843c78d7d057902c60fc818f00060014058877105da0ed41cb94bf2f2a199433791c71af217ac2f6855b162502c60c7823f016204bc3b5876f1472171c380810305b20b740599510825f02c40fc818f05b2040cb3e93af2a8a5852058c23f01621dac09740b1800a09a42378003255a063ca5f823f03f20f5435b828902a2470c03482fd0bda171c05883070a3e069217ec46f07aa470c03d94bf0d6e4ab42da91c7017a009412682b7041e4d8c17188b900625d245098d150e1a105459e4151aa1209042ce81508513041424b8c9284d3063c0fc85eb0bde471c35a8c93020a1b7a11fc003127a07e611f818f000600148fc878f277e1dc4a5f82ed012248b40fc95f90b3e17ac2f680170ab60c0a11fc18f0122000c00292cf23d205d40b896b10b4e00741788d1303f314c411f816103f106964e9855a831f000c30f81a3077e47a2001c3db031e000c0d283d7079a159495241a584d206920c7c3d9000617ec134818f000a0ebc1dd83bd0bfe25948f383cd079e2fd41eb82130512178c0ba878d15e90a26018954b00020fdc0028ab314c5063e001818f000a09a4a4983bb00020fdc1eb8a62831f132c1348005075e0ef400191e70bca05d40c74269a572000e1ed800283f348fc2c641a584d20012001c3d9000502be3598608800700141d7828923d2000c0fc82fd0eda534405783bd07ae1e54a5b85c7017e02f42cd85e300f252440138023027206943078031093e29dc6028d35218605f4523428987b20cf4b3d82fd0eda000c0fc82890aa253440578005077a1e4c3ca83cd091635e447b86d11c82183c3b6800509ee57a472f852b0aba36b219ec2fd0eda000c00283af141a1e4ca43428985fa07e400194d1000a0ef4b328d53017e02f4b0f967b00f2008c47b833d079a04dc3688288867b587c6a986de85fb0f6417e4317947212ea17ec3d703f2000c00283bd05fa2f1c36f91e685fb00141de82fd23ce0c5c48484d0862f479caf694d1017a587c04a95e90bd617b44f88b130ac614aa17ec005075e02444089665071e05d418f939b152d0b1e3b686b3058509a61de91e6834b167433884a10a6505461b285c6800700141d784a323d216d41de81f907ae19f400191e7079a129c01887530e96257c3878b371996558c613400387b2128c00283bd00061db4097c76f05f9000e00283af094647a41eb867d015e0ef40a880030f2a0f3c19e868b0b8e178c2f2937129220a32001c1510d8a00141d784a323d20f5c33e83d9077a57b417e826907aa0a4c158812f173e166c33e8309044a001417f8145058e17bc0d28aa91a5a0d6469a832712be48fc2a7852d062e2f4400141a58c0603fc22781a4858f011c1848225095e132c26b8aa91a6a257c296834084d30bf400282f707ce17ba0a8c3d907ae00141d784a323d202bc1de81f902a21e5413486ed0b8e0b0e345891f0ce109a625180af000a0ef413497010b8d09a600283bd03f20ebc05784a307ae0f640a891e90f2619f41e684d3079e1e5407382ff0b3616742f2970f0e1619c45d082ef0dbe09a4aea81a5085a257c299807b14be4e741058b2c82a3039c36291e90cfa0c24112800505fe57b417e859b0b3a0b1c14986b7056e0b0c33888270d0e21143e99127063e0bc427795a502a113be53b84b719ca4742251c3d70f891286343868b2a761b7a111c6650cba26e436b844b26a10786b0d950c815f07e40578005094207e405786650cda1974b7681e1000a0ef4b1491e683c307840fc80af000a088c250c6650cba19b4add866f075e0f5c1e78d6109dd088e32e86650cda35e433796ed09464ebc03494d12b76001426884e118fa274c2ad95e90bd507860fc80af275e1994336865d2dda35e43378005075e47a41c78175094607846b740af800a0ebc11184a107ae02ba277ccff04a5134eae4828c815f47a405744a788a62fd2250c6650cba1ee43c98c3886b3089416192f906b10d2642382ad90520b0a111c005075e088c8f483bd23ce0f5c1ec82fd2a1a166c15684cb14410ab6af6867d061208948f386c50cda001417f80e7058e0a4c1e582ad05862e7c4138845069215940a8c95f02a21d4c1ae43498cfa051453b8359096e0c9c8e842c7abda0f546ca94d9069257845cf8a77052a12dc4c942238f7200141de83af0cca197433695c123ce07e4408882304a507e61dd800481271dbc91a4005812607e43838669000a0b1c1cb84a72cf2197c32b96010bf21b6c250979526b225948f383d10445129e0fc8005079247ec8f3865f0a25128600083f72cca59e469142c7800a0ecc00283c903f20b1c04983d90cbe195c04f8bc70dba479a163c3b100090606368818083f30b1c0fc8093000a129c1e293590941129e8fd81f8858f)))) (q (q (ReplayFast.packedGroup 6 0xae44d080c117260a6c4f58751144341640d490ac93d71d4487b49a183fe0ae44bf8751125125fe87b8f7b035e4162494c1ff12510cbe1e4832f13b524a614d90fb035e419a197c3dd07b20f3c1e683e112fe2714b2692f7074a01a403689a1065e24a44c849a180d201b453e8929a55a50dc170432f847a0ba439581ff0d52119440e881b25ea22d48ec832f24ae268449b8931242a590c49449a1809e012ca1981b51ea525feb2683cf057225fc4c080c3147d25fe1e689c492f74c349c189b89183000c2a445c38e1a16f42e14465a6760faa19ac5150efd087e5b1897f12f60f245ae91fb079a05945818b550d0a0e84056823b11824ad4428885310e6204c3d78267043e26845c08335039203cc5bf91bf2f3211945bb49a1838216d460594dd000a4ea219ad26f16d626849ab8b77066a2dc24f1c4e713c613724f2d3930d4e23a24eec06728211c16399870493af4c7ca8987f6938f0b9c11d97d891ef4ecc47b80e093571ccc302471d83fe1c7493496ce8e5308f439481ff149122261b8888889a32b342688afa82a316e40a849a78e0214c2123c2471a7926660d98c6c8ceb19d47ef8f0b03723ee233ac6751e3206ac7e54675836606b4784438f8cea0e3c610497daa1a0ada4b5c6b509c525962b384df0d765ed206fcb9307d5026e06f80d9004e026c68444d189a217542ed8c8a929b1dcc6c045638d1a158a4a1c6810cf6311a48fc50d0fa92476390943a920f08343ae48f781361542471c6dd08fb13a423e48b182ce22c20a8c4510d8e0542470d4f1082910aeb459357274e0f3c1e49385115e10ac13148afad62134a444c2d926390d6e11293c506b50c661a087532c6104b618c812d1ba50ad69ad82b50f0d21de08b92cb24ca4dba426c0ff26d920ce1c683ea904b05ac90d4093a1be1d4c86340018002024a008c00100211f6600087d88587000416142c780020b1a1dcc00107710c5e000831690470004b7840b1800202c21c4c0010711016e000805a83b300040ec4821800238e240cc0011bcd203e00095e08543000415048098002362a248c00109211ffe00096c48fd30004be147df8002323a3eec0011a6d1f5600094d88fa70004b9a429f80020a7a3e2c0011a2d126600084988f870004af147c180025a0a3d4c0012dd909c6000827084df00041374641800219023c3c001133111be000846e8497000412546038002180a3bfc00112f90bde00082f68e970004649470b80025052383c00113d51c1600096ca8df70004bd146e7800245da36dc00113b91a5600095c08ce30004a5e4669800248c2333c0012a11197e000928c8567000415946578002551231cc001276918ce00095ba8c430004ad5461d80025722304c001290d0aae00082aa8abf00042af4605800250322ffc001298117f600094be8bf70004a6d45f9800252322f0c0011ae9169e00088e28b2f000491f4563800248e22adc001134d154600086708a9f0004385451fa77a244a1b9c73306e513de00085150ee2285c0bb8159182d0c6618c8d9089df032c11e8bf689cb1a7c377445182d21142269c027005a119c4d144d19962173c64e44bb86e21d8225ac3af277d073637a81cc88370eb420d44a3847a08e454a448b8c3e57641944479871a3e5a20dc3a5152910564af87530cf90d3e175834e87cf05940b38c1e877f20cc2cc86ad15490e3e0b388ae86cb059495b435995d65a3a1a1c3dd14e90d061a08f61036606c47984341a11a44ca19ec98914e10cce113937a860f36c40d681b120510986aec826109b50c0e13e967c84c304f4aab813e841b00041994201874212d20fcc3432cb107de1d88da083d71cb430e41cd8e5222220bcc11d02f1055621a841a801f10dc007409f8c661ea2000c001013d014e2cf892a80030554000810700a5000632b81cd0f0600040fb405380a605520e6c3db02ab073410683d902a90736000815503f2197c32b81eb2cfa2f1c36b9359039907ae000865f0cae47ec0f586d7039907e6000815504f62f1c38387050df65e8441094d11682098437d865f0f2e5c120f5c10503d5055600086fb0cbe195c3cb81550f0608020fbc6570cbe1b6437d8797060d055632f800102aa1bec3cb81f906060ecc0fb43038cae197c100c6d9060d07de2e0820083d7000424b8dd50b8d055632f86570dba25942ff81cd23f617e432b943103ee17ec32f86fb0f2e33040aa81eb15020dfca208de2839b055432f86fb0f2e479a000c00107c200040e681550e0e17e42ff8005041a517c19042fd82c2004a0e6c3d90001063e26593708003000432b82fd0f05000617e81cd031e0c0c000958918ed000638385f90bfe00040fb430782aa479a0c7c2fd031d0c0e0aa8707064200120c7c1550cbe195c36c818f195a479a17ec155000508060ba82008003000418e42bd87ba0c6a144c3a3082909a60358069039d08fe22794a483f3197c3828a5b092e2f1c6a99654834b01bc0348502800300041fb86570bfe08ccacb415582aa1bec6384155834a055410684e5031d055604f815503f234740d2865f26d207ac2fd85fd039a1604bda844f0cce4c8c273804b01fe1bec309875a83f307e40aac1cd034a113c5e394a102aa162c6e641a5839a160411f81cd0cbe11e40d28d1d26464da40f542619ba2559c6b541a5847e073432f9369034a) (q (ReplayFast.packedGroup 6 0x17439781c1142e4c349c1897b1422270c2ba806701be494cb8185c905362cdc64893ef109e221c4b08ca285370ba45a18c9b171e32bc472872d0256143c32940df83820ae46658b7f18f6037c59b41d98cc616749b440df874657ca02ec05d01be0f641e4876d0f0605d432a81d880bb01741e7809b04ca037c14d8b8305724d5c18c823d05d250bc428925527da31fa18cc2e916f631d411e93ed0632206a14dc0df00ba0a6c653829b00ba026c13283cf192a05ac174872d0256173c28788a3106e221419589610062143c2e7874d2d7a2e0a18cd1d902ca495a14dc29b0d7e037c1ec83c907c21db43c2805b02ea187a14dc29b079a4f841e7923301be0f241f081750bd2136a14dc0df0bd2037c01883cd079e48cc1ee83e1063215c41ec83c90f1a383c3a990c281bf0f3c1ec809b04ca017406f85c90bc6179414d43038256247214dd389170631fc64a823d019605945fb40df824a0174132809b065e0f741ec83cf079a0f241f093a701be09f4018842b1b8a128c6628b83199628ac976427d8d7e0a6a092c3cf17265a2c91940df87b24a7495686ff07920b641ee83e106060f34b8a86b30eda15c40ec405d909601741e6827d01be47744ba93e10a61037e02e80df04fa0f24254812517760f343b686b32e2a016c27341258b6a049404d826505d21c54a138837123a00c2273c571095512a63b98bc905b2253213ec05d01360cbc1ee83d9079e0f8413e84e724660e94517427d81be0174132809b07ba0f641e783cd07920f8415c85e30bca48cc13e84a9073e2eea254c00b11a6161213ec5c905720b64254816304fa002c4668585976257cc5a6427d8ee60e7c1d1827d161613bc58644a98ee6127c6c08585025612a4af98b708b0b40a45f4903e89532ebc1aa8c6e81bf0174132809b065e0f741ec83cf079a0f241f082b901be48cc1d284a3145e02c463d95f316fd128e0fc831d2dfe5c642f182f10f921ae496596b1095110aeb18875114d1037e35f85e501bd0a6e131842b0acd017604d83a507921e3402e42998e5a22a202ec3dd07b20f341f0803100ba4d2484d90c11e8626643a981af21a243342b2902880bb2e4c02e90c084fb0e7c1d18afe84cb09f414c84a301360f3c1e682b905360b645f58031156a2d5458c816b0e1a08f41d1868311a2164442892bd17c6204c47a826512c6028c2da85b72d5e2f6214dc27d09461dcc14d433d8bfe4bea13ec2990946026c19783dd079e0f3413e8bf505722fac55a8b55067a0e7c1d18b991632504416b82d30b0a019a19ec59117c64d5c19e44a787ba285a14cc4a301360f741e783cd0532129cb16925317ea185450b8066894f0a642518773065e0f741ec83cf079a0f8427384a7274e48cc5f98ab516aa00c45f38be314de17647c787530b81139e35f80dfad16118c06f84e309ce10ae08584470855129eb8a84a68533128c3b9809b079e0f342f185e505322fd403384a70c2b0ae4a088ab516aa2f8c44d8b9885331e4c19783dd12f60b641e785e52466178c251809b07ba0f641e683e105722ad45aa803116322f8c53786af07460a647ac8f8710361d4c8ec8f9311a24f845f445c1895e032c20992331f3a0a047cc44a387b2128c95683cd17f1128e1e68bf501360f641e78b5517f21a8c3c28ded23f616d42e08b1908a22faa14dc3cd094d026e1e683c917a60f741e4809b0536309c232ca17067b1cbc19e437f879230aa19ec0670eb90a6e197809b07ba09f6397897a81370f241f0827d013627aa066c3c91571026e13e83e101620f2455c827d253a1bfca70861505be0b6406683dd07b20f3c1e683c907c2026c5ae8615243e0b643b983dd07b207fc14d81f9006236045d2835522b90a6e0ff83dd07c225fc14d832d863200c214dc2b90182301414d409b8eda4f8419682a101350cb63b98303945e0c746c0427d819a0f246f540cd87b20f3c1e482b9019a1cdc612827d15822a7c90a92ad23f62aec55e84a3121d09f61e480cd0e6e309439c871907ba0f641e783e104fa0b649568b25186e2d7c60c823903fe1aa40958465103a4bd445a832d0ea2186a13ec3c9019a1cdc61283cd243e1e4c1ee83d9079e0f8413e8303242a0cf41bf862b185d0cf618680df14d10c0e15c8c3716be30cc4d0862f01820a6a13ec0cd0f221ce41ec83cf079a0f241f0876d0ae204f443a943704f903361ec83cf07920f8415c833d019a490c9d38c250606485461b8b5f158230cc60880cb19dd0c0e1e480cd274e1e5c32a924307c20f3c1ec833d05721e0c6128b5f158230445ef941c819b0c0c066462b8c5e18ac61843038f2a0f341e4876d03b247a461d857083b30f641f0893d0956016e0ec805b060509f649e84ab03b209f40818c3316be30dc47e8875164a2cac38e89f8867b02c494e40cd80620f841e483cf07b20f743d88c25079a28846158ab9274e03343c49703114e140419e859f0f0903369d386b912525aec11692450456526c066849f06aa2e92510c3e107921ec44f5cc2501624e9a494d23309ae188a3d8c3cf07922d741e68615243e0f641e483e105721ec461b8abf242a30c41bf892892ff0f741f090f712fe2e4c51047b18d5207fc1ee83d907920f844f58ac1242a2aecb2188bb0f62119425183c105b22aac55e835505ca4aea4f5c1ff079a185490f83dd07c2) (ReplayFast.packedGroup 6 0x7741e48175077a0f3430f973903ba0f243c68175077a570c03b935323f600c43b585fd017a587cb3e83cf004a008c1f58af7043e0874b5d88710fea031436041eba13607ac8684209879207740ba878d23f64d4c104928f28ba4d4c1e6801507b60f7c9568a8d2b7e21c4348425fa776516c39c85fe841301dc9a983cd03ba05d400280310ed6082411c825f04c2238212fd3a726ae144211cc33d0ab24f82104c4db150e187c1eb867d040f1d4418641eb8366122a0eec207275101de03b81eb03b9081e001938883d70f3405141e78b02019a051c07701460776574879b0f3a270457340a38f16077457380a3105e2ae2051c1dd15ce028c03b81c1000a000c9a983c127122b1454c815115ad07761e48ab9074a01dc42583cf15421cbc3b68ab5014617241be82e9047a411c8ce885115ae495445b85e30bca0a5c0338ae128221ae41c085171736109cb6e40a380ee02dc57381dd15720e940f38aa1047a07ac55a904710a2495445b879b15d20a5c05141eb816e2b9c03b879b079a2ba20f3c0b715ce01dc1e78bcc83bb07741e48ae883bb02dc573879b00ed02de03b81c1006202dc3ce8ae8819b16e422840b780ee47ec1e483cd26a62a6455c8ab5079e2b1450e8aa081474e9c570407780222ba41e78aa1019a2b8c0088ae9079a2ad403b8a99065e411c95e88f5002a00445748ae300ee2a6419786b30c4e1b64ba98ae70d0e081c4c18ade80ef2b8c008803d15d100465718077016e028c346878b05b24ce400881dd0bda38420eec68d124e0dac3d6894680231a3416c933915c24b9c0518ad70382368c5738ad303ba2b2c35a973f002257945628dbd15be07dc3898ab9074a29e20eec50f0e46079a051c68d27f22b4c051865f15960b641e29339156a2b84b2b84b91541028e55c81c115ce0e949fc8ad30e4a1dbc346878b05b24ce457096571542077439a836701462b2c5889759082637c42a2891f1559028e346892706d6028a0eecaa1047a2b843528ad3156a411c0ff8851257a22dc48181eb077d02de03b8ae32f5a57aa03bc78b15c602dcaf68077250a2ae205bc1c115c602dc03b83c7157102de57380b708362a843568a99016e01dc55c878b09ee2b4c392820911d247241e281dd227908265b993d71559077655a84f715322a8411c83ad07462c449b28cc31a5e2b1405681dd04561fdc56f846d155a0ebc1768ace83bb4cf457081ff071a3b5a05bc5c915320cbc05b8adf0fee4c6c50481dd156a2a8439382390d5a44f447f881323ae534c56240b795320cbc0e0807715721dc43c584a311e223bc98a8873102620c405b8aad075e0bb41b883c7063626ac55081dd095208e48eb8ac4816f07045738683065e249449081df285a4fe498d84a9156a2b1410382e5015a475c3dd825f0ca208e41a980b708fd01de54c878b074208241d4842b08022b7c25188e9240a5d6c55a92e700ed12a695085ee80ef01dca148aad0bd6145c40444a395ce1e2c4c185b5040e4a8440f85ee88032a641d0823b0fee10040ee8ab52c72214440991d726c22b12215c3a9153208245738683074208ec2008ab52c72214495e8813116e23d4481841b13062b7c8f88a0927f22b845508ad3077e1a945a3441b840e4d946d14401a6360ea6af58209a6a60704344876b24b62a645628685015a00c40f18ab507420df43c581750f1a2b5c2dc84511bea1a6c35586a515421ea45658ae11d52082400186c91d650e8e2e484f70d910da6017840526a10cbe1d383ad155a570c5734319822e4eea180c15710be04da15cd5330d6a54a214dc4d5273909f6265860284cb124cb9e4169898a4e72099d5871eda199ca2741258d1a004206fc1330e82394a051c7350f5a0da204dc8ab1e690176295838d20fd016e34584590d6a242431987df2a2100ee28f8bda802b0174132809b07b20f3c1e4805b002a00ec05193a705724ab40b440a3a74e0ae409281c102d100ee02e83dd07b20b64a1b803b01be2844307403b87b250dc16c805d07ba285c307401580b64e9c00a805d04ca026c1e783cd07921db401d87390c0a4a1c17886552862028c16b82d30186080609b84008187160c28840a38572028a01dc0c300b60174132809b065e0f741ec83cf04020b5ca1b860f0e5e4e0c01d941084034e9c15c8125038250440338aa715e22a6c1808af8824b4e9c0188ae315422a6438e8ae08187016c9d3805d04ca026c1ec83cf07920ae416c92ad0147030c20d8a8480b70cbc1ee83e10f26016c4bd80b080b71e4c00a805d07ba0f6402d875b0bd24e24307405b80ba0f7450b860f07c20f241ec805d0f2a2b8c00a876d0f0a4d4c8f4805b0a02336a00ac3d9024a0f3c00a8875286e0f74197805d0536183a00ac3cf07ba0cbc04d826500ba0a6c1ec82d9255a0ae4174803115ce2a8454c870d07461a0c14480150b6a028c68396af15e505a61d480c39542030c570412582d20f74197809b04ca017414d83d905d20b644dc84f9024a4a84956803115ce2a64579870d0511049635f81250bca159a0b4c05d065e2b8c0b481250bca09f20b4c05d15ae0cbc1ee809b00ba0a6c25783d902d2490c3079353286e5bf45628201153105a619783cf07ba026c132805d05361cdc018816915c25d44550429ba6ae1cbc4bd8a1101bf019c571405d84ca026c19783dd079e))) (q (ReplayFast.packedGroup 6 0x1be00d88ea80db006c4e6406b80362722034c01b1379014e00d89b680a3006c4d6404f80361462026c01b134500be00d802e8097006c04240218036184a00fc455188100762d385c6803701dc00e83c90035007600d8069003e01b400e83c705c247ec48c401d803601ac03481cf009e007c025804d003a00844678a7500a6013a00ec01f0a3d006e00f80510036070448c401bac9a007400d817100d601a40e780b680a3014400f80250a21014602780050006007400d8171009601a400f805100de2464a1893590caa196c28584e1067a17ba0bdc33d0bd504be26487d8816f0f341e780b681371ee41c681a2809f013c4f9801f00d601a4025804d039e04bc26d93651255013e028804d009e15ac04d8a1f0bb2285204dc06900de007c2848051009a013c2b58a1f01362852051d0db0da242f204dc04f00a2007400d804b009a456404d853f02563e6406581b521ae05c41e283c712ed01761cb83df2db5013e027936500d601a400e801b009601340b981cf09b5013e02e801f00d601a4028804b009a01bc13484db1256142c2c684df12aa013a02ec01f00ba04bc4f9405d809a012c13484db1256236c00e801b02e2007c027964d03ce0f4c5398a23131612e450c404f80d2013402584db003602e40bd81a514b1007e0358069039e006c00e804f02e6017405185b52406007c05185bd08ba27f2051c07700ba028c0278069009601340a485a515ba06946ea801d003605c40348051009601340378a650b7e140c50a809b111e06bc0cb8478834b177450a417b803a006c0b8838d1225049e31c83c50e8501761d0801f016201742de89fd199218042f7405d824e014402680b11402013c2d4859f0146058c362801d0036012c51f89fd0e4605c40088cc9049628544c0805d236a032c0c98f16824f013c2cf80a30742007c362801d0036012c026846b02e20694008865f12b20eb402e40a387422962027c3a114b2049c4e2804b009a049c05184db0b92007c0348051009e006c0588a01147e166447d91d90f56506c4ed81f7017227f40bd841f12b226941d680ad078e0ebc1bd8ed683ef049c051804d0096136c1d08cc92c2905ee1d0854503ee0f52093c3c500ee049c0bd804b009a000c26d417b809a012c4ed8165064a007c3b986c50e8a0d3c1e18a7706ce0b6412a8ad5093e1fd41ad81cb01d23ce2093c3a1003e049c0bd831113ce1e644f74311809601341d2831082f70e8400f806b00d201b403785b91271049e251804b009a0d3c093806b003624f430f87cf0ba201bc034806d178a151469083a1003e012c2e489db074a0ca40bd8939125a245c42c891082f733ac0bd43a1879a01ac0348077039e593400e801b079e0f240b880b793b6059405b837b947e5d7c4e240b7809e012c02680b7204606bc79e412789b601da05bc04f009601342c240418d66154200fc01f250a007c05b83c5139e012c1e3899107922a4439381f71a42286c12a890b0d8a01ac034804f0082013449b80cb0bba504c47f88b70a5629f426a894f03fa47347918411044e049caa881cf1ea502de00f83c91c8e25b4034801b244a012c00f83c7132201ac028804f009a28041e483c514fa2a444e784d5126e3c3450d8cc9141602b47318e8f035e073c75c401f816e070400f837b12d9007e00f80b7038226440288a0114fa1aa401e8a910e4624dc548899113da0f541a789b1073a22cc37788550b92289446d8a34816f02dc1d0896d007a391a1d0c0b706f7007c4c880690036095491289ed074208f400e804b009a05c449b8165125e2144409837b1416332450d80cb1e860f6c79c84b71e110dee034801b04aa4894027804b015a5aa472e82951d4502de00e801b02e202da05ec7af02ce02f205bc0b700d601a4025804d039e02c426d401f879e15141e5837b003e276a1bdc97112da25140e08574803f007400d817100d2151491283cb079e01ac00f806d0b222a4427381c12b8605944da81f106f62bbc05685008b2316440e08a548b2301ac03481cf0096007400d817107960134058859109b602da2dcc799126116464e789ed03c62a2a2c2d0391ea606d484a45759296078c4b4454584820b2c35b8f20869f1cd41a7452b80a2013cbc3451f80d201bc285935312311446522884b14a914069a98a0e89ab13544c844e780d601a4036806f1271135653e81ff139d12e606580510096256a254c5b710490d3e027804d069d0d8635b897c869f0d841a744a380a2013c358962682f70144025804d0c0d047608e817b02e1122eb498b4b036206a4863447fa452278a123c24727711146354845088db274c2a744518e5607fc3f7442b8d6619a2213c6ad1495106e1748727194910060b5850f05d20a643bb880087831e3c0d143bf820e13ec36f425182de09421d4c1770d910dae1ed90a6840301f4040808304010cf61c0876b03820014237807706d60cf42e285b5065e17244378767006233cc6c6879d17f630b465488ed11424af447285df03820f040024381838200921b5c68910de005c8e792ac848f10141234353841a285a038c63300e10cf63c281c100050cbe19782ed03820012197c3b3289106960d28020852f025c517421f8576024a104d08103524472062d0a721a2064c7e540bd8baa23b2012c02504125ce41de91fb279e0f7c41a40258412) (q (ReplayFast.packedGroup 6 0x17dc1fd80631c3100de71680230a7233d42fa85f30886036c45e886508321b6c70c401980aa112c00c8e07020637044ea8215046238b46ee80371c42036c45f87fd026a356a01bc057006e4f82085c5711b35040e02a81031ab500de085815b069e2cac10a82311c5a37a401b8ddc803308d400c414b805615da081c19102fa06546878d9b2bf2388a02ac0551b82356c0c8817d032a343c6cd8e230206246a07ec08f01f901a66e081171b3601860d5807680ab0f74703805702963884226806900c238b454182311bd237749f08037806e17cc2f8805500be13cc435414b820e055c1ee8e071c3a00ac2fb85f3087e052c595804b1bd2085411880471c5a377406d8037117a2314452806510060a3c07582031a1e34e41499584829710fc0ab80570bea17cc2228e2d1c32036c45e88652c06106202bc33700ad0066225810b0031015e1928e07068e37a410d85f70be6081402b8e21101a23140a0c0db1c5904d62fb85f106160792098c5f50be20b2206dc5f30be21d5411484430c6d032e2fa85f107fd0186116806880bf155c70c80490056015421b813080af33d402b8529101d015e19b8e071c2a018402b832519ea17dc2f9805f0bea17c4402885d01870ffc05bc43d1c59015e67a821b00ad018608d854d2ce9017e10280579bd20d141a6854e80ab17d42f985390aae386421b8418805700ac6e0814b1ab500ae6ad81431af6053c710802b19ea08e2015c02b1c42053c6ad402b805635ec0a18d5a80570c9402b805500be17dc2fa85f3005634e4030810f022e366c6ad808d029a1e9c7038805067608146f44061864a018402f85f70bea17cca7994bb0a72386420c886b10160814061402b80c2017c2fa85f301f600aca7994bb0a72386420c886b101602dc061cde90676381c0a68d5a8057018402f81410bee17d42f9802b004604d44a480db0526356c257814d1c0e0cec19f8de90406203443684171c32112414840b78bee17cc101820505260c9406c802325f500961e483cd0b0a05d403b876701964fe428a8031004a115c14987390eda005405b860501860f7c94793cf0a2a0804546875119ae434a103c90d08bd080619e8e370a61030e17185c900ee02c41f5820d0c3e24f4ac38a5b068615fc66540b7a6ae1ce422b8293253a00542c2817501964fe428a8031004a01dc3b68207145622e430286e705e208049d380c3085204dc01380e109b64f3c05b8c4b250d081e0ba80770ece43449d380770b720e142e98ca317d64bb460d40cb8b0a4fe4018845700ee1ce43b6839900064ef494e935707920f341ed83d7274e1d9c2dc80cb0c0a030c1788137040e0e1a065d3f9004a0f0c2c280770ece000c9d383990a2a115c1498387019603842e6877e819701dc06586751e7206442c8827f1cb916e663d8c7917c64bb4607459181963d3479d85d32bdd0e1e1498077070e19f406595871e8116169ab85e30a2a1ce43b683c9079a12e4b8c93a70c121b9c10084288b0758b42f3851f2c59115e1e784568aff328c8ce8c2688af115c5bf86b3250e15fc03b85e30bce2ddc5b581670b7620f445092bd079a0f245aa941b16b9115e22b83cf07922d7222bc4570aff160c012857e8b0707042bfc3cf1705115e03b81650cee0e942bf85c90bc6179c1e78b7716d6115c2dd921a8aff4e9c3cf803126ae0f344ef4575847a2ef20b7c16f003515be0f39410882714dc29985170b8d073614e812b0bb2104c0e6425f8a3a1ce43b687d504bd14962ac87352ba9108e292802e87d3115c2e9816b2daa1bc437286eb0de65ada19cc2cb04825c9a198c5cf2fbd0cbe28d82fb0a9d08be6fb91a680d708bc1e2806a845f070419c406b80d607044178c03250a08bc10e8cc1078e07049428031105e1a945fa913d11fe22dcb218b7e845f4a149af8cb8843b328c0eac5d500ed01ae1d9821d03aa01ac116822e80d74d7c10e81d50ed6145439e854f05f60ecc1e29359250a01ac4648697137e1cf415f85750ade21d409b406b8ed6087428a873d0a9e0be40ea83b3078a15fc2c1806b041608beb5c940083ab1dac10e85150e7a153c17d82f903aa0ecc1e2935f03821e0c32a822f07d60f1c1c993bb279e4a3c3118a3d065e082c21183e8845f1cf428a83312802188c117842319f637ba10ec3c7043915d615f86bc843b0ecc9ac91fb26be4e7c3c186550cba0874b3283c90d9215d42f589128aeb4d7c1d9939f0f06195432e821d078a070493b82bb279e4a3c6f7820b0dfa189210ec3b3078a4d640e08085078e0e5c37f8623057e087415d8532843b0874312454582ce23b2295c09d238d146628a85188a3f4fe42f44519901e05da288c39d26f1061e0c3911c8a13068451745018c12283206ac6c301a9139e35d97c889ab1d043ea40ed81da44240778ec889a7199432e80ff0bc10d3e0ad834e823b0e6c459401b80360472123c01b048d11b600d846c86d3006c1b444b9803622ba251c01b128d127e00d84d288f3006c6cc437380360dca111c01b0445109600d89ca8823006c21243d38036357a1d6c01b15390e8600d8d4286f7006c6ae42d580360b521adc01b13fd0d3e00d896e867b006caf3431180361ef217ac01b0e0d0b8600d86e084d3006c306424b803627820fbc01b05e9069600d89d8832f006c4e940b7803656b2042c01b13a1) (ReplayFast.packedGroup 6 0x411c3948063109e07ec2a3933d053232aa07ac0f517c22da49ea8c4c81eb03d45a8971f17ad03d607a8b6516c21c4c14c40f5825608f4394934f00c62b2462440f38d665d4c078c2dd07ba0b7c046876081d703fc0c740a989fe02a2053c38b014d039622c849081bf4b3c3e940db8f16345203dc08300f5033e0ad852480e31a5403840cb8736271a064c66d09a5031e3b8832e8187145406f40b781de1b4a054c1011a95029e1ca8410814b12643e0409f8e061902046c5890b16012a045ccd917e902265fc837517f5021e0ee806a80ff4ebc40c407b8812584c30840739b025174034c6cb1c1901961f3868e80af0e3c02b8d1a80c71cb4a574061826e04f429081190efd017e6d787710ede1e3202bc79b009d0156266878709a61882027c8b107f23072024c109251e140a023c15301ea33b2003c43b000d01161b69473063500e62ac8604806f1b14182402b820a112c24982b92a66269c3a54019807238540158d5b009e01546e080191c4600dc68782650312366a01bcd5b0032067c71140198056013c02a8dc1021200e470a844b19ea123c28195bf0d6a0064013840d0d0e1a54319950e803300ac01c8e150896013c02a8dc1091e56fc36281090a0612bc0248e21006e00646bd8d5b0222011c0228cf50bee17d42f9960f1a1e015c70c841d10ce21ac3d3882b00c234e426580d9054215ac1498df9188203bc05482c080af00ac262805f1c4d013e2fa85f7003235ec6ad8111008e01140248e21006e01cc3ed87a7010e00e470a802b089633d42f98057095e055470c84c5098e12fc7138d3900be02346878d9b092615f452e95f90a621f74121804e80af17d42fb80191af6356c0888047008a1e9c01c8e150056112c46c8d0f033e02247118d39091e554a024c0391c2a015c0248d0e80bf00646bd8d5b0222011c0158045095e131c69c80e5011206ec031405780723854015844b19ea124c0828a5d05721d2a01bc539005600e470a80191af614f429f8e2702d23862015cd5b005600dc711402b8056388401c852d1c2900de01b81951b8100de0158e2102be00dc0158e2100723854024c52d1c46067c6ad402b803235ec01581111ab500ae0248dc100ee011c70e843f003235ec02285f70bea017c02b8d9b005634e4075814b111622443d28869019202242768d0f08d65cf2015ce1d0092370402f80571b3600ac67a85fd1a1e493c2578047003235ec02280f1087e17dc2fa857719da19e444540579ab6011c02b81891c45015e21f80391c2a00646bd8045005617dc2fa83df1c0e15e444587a5010e022c02b405f80ee01246e08e1d0072385400c8d7b0a7214f429f805f1c4e386469c8445273a0a6c1f881b5095e366cae88e23008e03ac21f80191af601140158cf51ab6067c687973d22ea0f7c23582710fbe5a042b68df880bf00646bd853d00be389a031c5f70bea033a030c0391c2a021c0448057ac1e343a024ce1d087e00646bd8d5b0092389c29e81b100ad012601a81911a1e012403b4057803235ec46b80610fc5012600c8d7b035e012469c886d28f2015c26b8e1880c300acb0c405f8072385400c8d7b0a7214fcaca8e1880af17d42f9853f0831015600c80551af500e601c85f50be2030a02ac1a9035e06c46cd8d392c16389a024c0191af6011401581a9035e366c69c8b931bf203cc03282271c5900e601c8dc1003235ec67a8d5b0322343c2fe8d39035e01da01cc0b710ba21ec42d8865007200646bd80450bee17d42f98d5b02221e9404380491b3601546878089014e029469c924f095e105c70c83fb09da387202ac8570fae00646bd8d5b0bea00e442d80450bee04443d28ce50092366c0158cf50bfa45d469c887902ba381c1858ddd04ee37e411280e900c901266ad801919ea058c0c2808d1a1e355469c40199ab6015c02a80191c2a00ac2f9945b0a720124433888d07da38642ab8e21087615da024c05700aa0c646cd81130032385401c85f70bea17c442e81311c42155c70c804908621e9c1fe808d011611ac69c864d1a1d01566e0805700be0154710405f80ae356c00c8e15005610ec065885d111a15dc0be8539021500de43c8d0e803300dc70e80191bf217cc2f8805f10fe38b411384410d9e18d202fce2d1122015c030945b0a72356c01a80191bf200dc70e80f70056089c02f8e210e9e15ea030c0611ab6366c0be8dc080c3015c01b8e1d270256842b88e071c4214e421f814b112622940a04037806e370422593cf13a900de01b8e2100ae0156ad085651b3601ec7134037803237e42258063006e011c02a81591c0e08946e080f3005633d40348d3900fe386402480610a7609f4713407f80d234e40318dc107de52141fd8e27012e366c03dc1ad00ed01a600c8df90896018c01b804700aa056470382251b82015c079802b008601a409f853900c238641f794851c4e06cc03b40618bea17cc21a809e80ab370402b804b259603fc6cd80611a71011e01a8d5a806f085403f807b00c6370422580191bf2015c2fb85f5259604dc09e8d9b0046043c08c85391ab600dc01a8e07133e38b46f48443008e01540638d39011a1e92031c44b003237e402b802b0bee17d40ab89d50632042410a8d9b28b64eec29c8023021e04646ad8035006e381c4cf8e2d1bd2110c02380551a7203a4046922680ab))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec673963303ba214c05e8bea82f705840358bd282c301ac04380cb0f1607044e081e3174a0d540ee878d02f6306c0ba81d5218e0f7c1eb80c482a34eec93283ea810f070404380cb2b8607043c581608217042c3b5846f06be0ef4065878b13820704364878d02ea05ec10f80c4821707040ee40cd93821e74065c381040211ac41781c1185a077403b8d0d1952054466695c30d1204c4bd68bc12e8a2cf4685810b019608ec0668cbf10a21a6c4714151870207040ee8ca9105e30b410091fb02a22cf20bdc1dd02ea05ea0a9c3cf26ae1afc231968b0972054c2b385af04c5080e1b590d084030e049a98c5883eb187c24b85d080d70ecc9c4806a83e74ca4a7d83ea824f049c59e416191aa33c2093c0311632078c59040718d8601c2088d78f0b65004e09880130dbd01160c9814e80733ecc0d78f1680270f1c95683c903ea00e400982ed03f20114948831d06420dbc1b683df075a05841da8397296a19bc0f98111024e088cbb64161890e57e42cf820080970dbc1b6804a808b07d41e492ad00260bb402293bf06de0f7c1d08160808b4f3c02241f587920bb40098039040607d4102810901fe0edc1cb83c5259602c4af68a69179e0d02102c20305da0814a618044840b080c17681f5072e0f1496580130096112c22384f90ad617b42cf939683eb080c1768245049e47b40fa822303e60af2101c36f096900e61b8803882c3171c1d640398ec2004e17691eb089e0bb418e8161064208cc02581050212004c3b8858d0b2e00e419a92ad040324d4af641fd829e064c0ce968c83eb08d43f341ed82021f020f2c6f913561cbc1d641d785aa59820d4c6c51319067e247887c831f372c3688cba83173d2c0dd9032830f08bc803819f1de905ce32a8d5881073dfc3688f9080f70f1c105405d829609140c3807b00ba5cf41ef94a329e901ee0c3814b020209140b98397031e02e4013807b010606a40f6818a8353020c12283972c8e1a4c0c5c40d10f901ee0a58101031e02e40138187048a05cc1cb86ff078a0bec9dd8425076a092c03583df07920f1cac394b500f6591c349887d057e54ec29789e9031501ee38481f500f608020c7c187048a05cc1cb870929ea052a0b9d3cf0296040412295d307be5cf40c384b502e600a408f925903e9062e8cc803082e7052c08080911baa05ca0c4d08f22d60c9c8cd4187ab12052a0bec2e508a105a60b684d082ab464c83981bb1f0d054e9c29373090e01f45e1414fad1e299c78381b106b1052e1e482452e46319c8fd8c55189653ac143877123ce053c40381d706e226ac25e83df273e052c3988757082611fc5888912829f47ec1229723078a479c63383eb142e516c045814f28fe32420a7c3eb251e071c1e380770256053c5bf8ccd0d5a176c3f9908103163a6a0a7c3eb2b7e2b0a0a5c24b02830e4c2d340418eda0102098c07702620f8416c80f12c020f641ee8c43180a24ca098c3e101e202c409883d9026a005416c84ab2cfa34bc8e39704826b031433a817d030d04c616895870955044e058936480db14dc08995dd00da04c43c085ed0bd6207c1df91e68263220444185a70eda01b429b815f29864a3c9e7833d094a0f840898881110627c41e481751a4a42ec36881310c0a0aec1ed91ea826305d4002801f179201ce1ed806880db14dc0af94c3251e4f3c19e84a507c2044c440888300da1e5c1e483db07be198c625831d240605d4039406d8a6e057ca61928f279e0cf425295dd01f60f8408981310f0227c409a84df2396479c40f86c90a6a0fcc3398e550a365904a40806c826b12944f89705236e462423986d118a504c629b815f29864a3c9e7833d094a577407d83e1022626bc4b592032e0a27c433984731b923c0c6fb901b234e05d4b2083e5075e0ec470081f116124552089c5371c82070415d405b80b65aba088c59b0099043e7098cd4821708ec06587b3132903de1b880f727e60dc400f8293020712d41ea40f785260ebc98d801f07a903ce174823d0d5207fc0fe974f28ce22ec0da9240803f25cc00f872f253a179407980f10dbe231ca94875b07ae00fa07ac52307e9007e97b81030792070400f8c2b01e60d441b880f501ee13a460d8c090e5e4a742e485b7021e23cc08588e90dea225c99b410f8e5e4a742e48269174e160c38a934d1829042e397929d0b9216dc38988f3269a23c4439847b07ee042c2c18ba28217259cacc8b1e81ef03c436f401f879203c40e0801f073202ac07b4103879203c41cc80ab038203de6c080f58d6603c4b2a401f803e070407989f0803f070407a80f7003e160c646401f81ee03d403b80f30e5e4a742e4816b0206319442987af0b2a160c00f4103879e07042c18b7481ef01dc079872f253a17241e683cf020605ac07b921909064f945a8410381ea03cc1e68269079e250c2c18be519122dbc17487132ef103de3408455095103d60e083cf04d20f34397929d0b9203cc03b80f502061bd4174810b01ee28b45ac410b82060ba437481c1079e09a41e6872f253a1724079807701ea1a043be934d11d22d4c902892e820701dc079872f253a17241e68269079e03c4973886101ee250c0818b790e260a24bb88b01046e1a341c4851e8207218411e932f2ee2213c38987fb17d903de1e683cf03822dec5f7812b0e5e4a742e481c1047a) (q (ReplayFast.packedGroup 6 0x8441f6403385760f7c97b815f039e03eca61804f2d6205d44b28b11009e317c0af81cf01f65ac4a61817512ca577c9b282bb0202038c1f081290b62062c03b8a6d07be00cc7428e9b1dfe3bec7768035028610cc1128b07237d00ce536874507be00cc1ed818f028e061c0ce8fff202e404421980b6830f061c8d09193234614b42198225049e49320c7cfb5033a42020a3c14702863ffa0c5c3e11fea3b8c0ce83db22f504a698d82ba809f0aec0af81cf0202530c1f083df009e1dbc49d849f0a92330c9b282270a5a076423489af03ee04a4588818e8253062c5fa807707b6093c23c8344809f0aec0af81cf02024f3ca6183e107be0fdc094876d274e007c1e683cf24a6089c108804f17ea0e8485890c7064e40d2094c3e102be530c0e7810107ee0aec3a280fb01c60f7c36486731b9632ec4bc8e33147614b414d8043044e12b455b804f00ee324486a9035025210e4095933287ef019c364818e8317175c0c543f18a5201b21f6cd851f2e468c8d084b116d9041e084810687473ca482d829520d1093e84091a3233e3bd4095824e83cb1bfc3ab81e4833f2aa4b0580e682d309ac1c24053a96a4f3c1f084bd079202f41ef819f142e014c1a181691c11014e0298bcb074619ca0cfc08507924f3c94783df2bea2754adf83ed014e0e5c0cf929487db100c41c80bc82d30df471886d100ee05a44678e0487cf233c03b43e58ee21dbc97392cf00ca367a083c10701f658221e1c66f2ed10efe1e688772e310936b5d822b0fed0926124824d0715054e2f2815284f328a45f4827885b701dc65c8b7f18f6328c1df8c2683172bec64e85d9190904763e6811d03150a3e14790a51ec606e489a428f999e0b6a120c241051d0efe33d83e8877b4d94620435b85e20bbc0cb83ef06b50ede2db8b6718120fa461f43b38e120bec240802e86731adc346824111ba1f6419c41cd83fe1aa40e6421d843a0ecc9ab8ccc876701dc65185d318f50e864f480672c5a0e821d7c32f00bd062636f8b0f02d206221d5c32f0d9206221d0cca30b96324214ecc7b19822dfc14e8c90873b1d4c778439b8d66005436e42a9855231ea1c7cbc10f320b62183d4f505350826183820921a10e2e3b7842308d9007612680a08023004400e43878022104a02bc01100ad022e008808a870b00446c143818022266a1bfc0111b290226008808886db004472f436b80222cfa1acc0111afd0d3e0088a12869b00446954349802222e21a3c0112e2d0d160088bc8868700441d5433f8022360219dc0112e910aa600882a881b7004406d4337802230d219ac01119b10cc60088a2a865f00444f840dd80220372189c01118d10c1600893cc85cb004466542e38022294a16fc011149d0b760088bf885b300445df42d580223312168c01119a50b260088c2a8583004464a42bf8022315a15ec01118fd0ae60088b82856b00441e142a180222cea14dc0110b8d0a5e49e8501034506663b7860902e2167c14b418d87764fd2032c011071e346c3cc80648307060c6c8818d1a09060e0c181991a010a66060854b0aa9017e967805e85230ebc009428f8d6e23742fc942484cb004466980110bb63252131c33702b21bea127c4751881015602a82b48487049432b88ad017107d60fa893c843f17bc588912e809b087c2a880df049a0924026422782b6089a11ec34906b908deb8185e50e6e054a11ac73109cd077e0ef8ce281cb32d40728c0c81971e2c0658bf9003e2fd429c89dd1732007c5fa853900ce0f3c1e4867716aa2f4c49182338b6a35ba117c1310d6a57920fbc1f70e15077e0ef867f0e2e08ec1cd82e710a2213c98a88131062474c76691790f760c4c21e8225128108b64318b7c84531d043024227a7c21cd43e14223935617aa10fc0290046182402640f38d3a0ba49f180f303fe087c41d41c1838200c210fc6cd24cd08560e089c114a1082e10588e8841b16ec0b390e10b25082e9029632840b0f8402e420184ee281a0e0c79d01961e7c528837f0f3a032c52883cd08a601dc3cf816503824e9c1e78cc52ea22b1a0e0c79d01960804528802500ee05943b4837d0f3e32541e6845302561c7c033800303f208142f28ca702ea07043a49030840b1e740658a51004a0f342e4807708a60ba40b2879f192a04ac63f83cf0aea2b1a100c79d019629441e7879d01962b1c3cf879d019608046158a51000a01dc1e693a702ca114cba88cc484031e7406583c914a1078e2e7872d0ec610043ba81c083bb03ec9278cf883ab0b9c38892f083870f3c5ae41c185d2143c90583310a1e5d0a0bdc1b3213105860b08f57035a3e3a0b0c1ab0372445208ec1b703723cca085c5f91ad903361b880bd8022479a043c54d09a901ae1b39380802301ac043810b019a032c0e089c10e36004461386892f325eb49a98c1b16423024056800502ea1e340ea88ed1d661ebcb0f8901253e51345ae4011819a032c0e089c10e3600440ee878d017a328c5db868902625c44bd68511073a0b9c9a985b516622144a988c45047631cc3b28ce108fa327a05ec0cb0022021c4e0871b03aa0f2c05e95372e222cdc5dd811d16fd02f606581d513821c6c2da85c5017a23ec89e944d0c92070c5a640bda4fe47642a285111759021e043806b01961e2c4e093531b19021e03b806b010e032c3c581c102c2) (ReplayFast.packedGroup 6 0x1b7c00a41799ae6121414d40e1a0de42f40da8f8280f704f409f80791291005603d83c901c201dc00a807b079a2fd417281e3184d05ae1ef802d0eb90386648807b0eda01dc00a858f05ca4d5c1e7818902d637ac1e68581142e50644d583df07ae098c0bc85cd01c20d1413c416b85ca05ac3bd807b079e4d5c03b801518f60fa45bf418980f60f3c9ab8077002a163c1728779076e4d8416d416b80ee00542c7821d05ca050e0b5814282831db40a041878dfe076a0c2c22504e905fe0059338815f002c057416d801647b20a1d2190706191457241418d160ee2098c68b0f8901ee6668077002a0b9403d80cd82ce16ec2ea941680f7050c03b8bf5002a17543c582e50b76059c6e786a711d202f49c98bbb00f603341e38c91132e061a05ec5d50c7a190c49f401580ee050405e817f194600548e38c9126ca17240b185bf1a0e31ec1e48c27079e13bc5bf40158262062c0c482e5002a00c438680bd00ee0d946134141802a0612098d45902620056651851700ee00541be816d02fe02f419283c90282471c2d688cf020209845ed4141802a0e340bf8141005a063e1ef87608283002c00a8141078e1cc46608ca3017a0c940bf80770ae2145c1be816d031e233c0ce875727a214cc9148617025632420cec8330029063e0f288328283328c0a08015984e01dc00a8ca3079e27d40bf8ca30e5e02f417483250b4e0a740ed86b90c4900560788ccd017a0ba4651817f05ca1c9c64880770256176c1d2941b02ca54c4323864f10a64af465280150552061c1a881fb0fe2240c0e386c3038a166400580c119820facbc882b70e620ad412484210c5103369a380cd142d05fe01293fd05c902f60bf8bf5079a02f20c5cdbf05c902f65fa9429017905fe0bf8ca283130b9433d8c9926c232e20bfcbf519220f343b7851702fe2eec03b8ccd0bb61c940c2870b05e6309c6f883cb16fd06160988ccc82ff20242fd80bc82fb002c1f540ab801602aa0b4c3c913ea1cbc1df851d0bc613c49d3857309722572098d38d05c9023637c875c802b47943f987ed0c96592a005c13107ba0f6400a800b011a040e9f98102811b005405e800b07b20b3c166808d1ac503f616880db006103c603d8c2c80e30b4421382c08017002c00a80708017002c253817d01e201dc00a83d907ba0f841c281890c3e383c07e8329030a05a40bf83cb0279061644a818503560c2c7e04189801605f403b83d907c209e407e84aa8017129c0be80f100ee00541ec83dd07c22e4c0c48a2f0bd6167c0054189894e15c4ad98c8280170e141e0800a830f0cdc5bf41859ede06ac855400b912a002c963830b164e06bc7b7417f81e20f7413b81692c4a0f2c014936f027d05f61ee876106860b5c169808c82e70bb418d416f90ee15c20b4c2310401057ea3e82c0828f0b0415e81cd05a9050e1e2807a82531b241e6813c82030f6c12540f58bfa187a071c49500a903566e98db502fe347a05bd4f9044e50aa045c6d7089655da03dcde1059101c609880bc80df01946da404f8bba00c43cc82bc806730246208bd90256193a016c2bb005a00cc4b985ee806704a40278517005a17942318033057628e4113874502be073c08080fb279e530c1f083df00de0f6c1ea829301aa18ec1b0817300e21ffc03d8bcb0a5a022c17f835903e205a48fb8e312a161b44a20408b951a0d247048e311c7608941ae92f904e901eeb58801b2af901be027802d0bca118c01982bb02be073ca6183df01f60f5431d87e50ac1013e15d802d07be4bdc2f54033805a571415d802d1472089c1e2815f039e0f1c07d81010066530c2f2804f0d362c5c35a806f0b3e4f3c10883e100ee2e5c0b181c717ea33046298c9102561fcc5c880dd03fe418a037cbcb00de0f9a027c02d08c60aec0af81cf01f6040401994c307c213841f9859f009e01be1ef84b500a71b141ed8052809f1b7c1f340338e62139c06383c90bd6118c2d382f904a200ba016c2bb02be073c08080fb279e530c01983c9009e00b4364806f0e621aec06384e31366116414d867280df057ca6181cf01f6137c947846107e62c5c14d402d81f6137c20791cb07c258241e38771044e0f141ef84b507920df408089650ace4d94016823507de199403b9613051601bc0b68bf5060a0f6c127406f87c216c40379725170901be132879b192e331c5fd8bc1025605f2027c077009e149c1f8404f82be530c0e780fb02020aec0198771044e0f24588808b2bbe062c03781d1078a1d1407193cf07c20f7c05b964100f6013c700822501ea0cbc1d591b7203646cc219894081eb1dc411383c52c8201ec1e4837d11f216c45fa836d0311013e019815f039e03ec9e7806f298604041e48b110116577c05b9641251e14b414d8393121a0f843b883c507922c441ef84b502be522c25696130ebe16c4182804e816f19cc296829b121a081c05b83db072d02de17c83b2811701bc15d803307922c443b88227078a057c0e7810129860f8493b86730536116c05483f7011632440958e9b1f6a061481a406f80661dc40af928f0a2e01bc2339653093e14b407a82810726522a037c51700660f24588815f039e040407d93cf251e530c1f095df00de16c405b406f82de01ba05bc3c916221dc41e283df096a0f840af948b0dbe0f6c027814b0609013e1f083c707b6))) (q (ReplayFast.packedGroup 6 0xb5c1ea401b8036009405e80331836016c3979703181e304c03b83cd079e032c5ae81cd184a1ae42d381870c49016e00d80250066304c05e8c1b00ee00140e08231274e1cec61281c317a607340a98c0e8067006c01280cd066201dc0b2803300b60844033800504624e9c39d8153079e002c07283b70569039603b90d1102215c49b9821321023e5c6c28a6f02562dc2033c01b003e016e019807702ca006c01280cd0662019c0e0872f2e06016c5da8bb1079a0f3c5cc84ef1699016e33b87150a224af447a82330ef900ce03b8165003600940668331017a05d45db8c8705ce0f345f5941b109e00cc97a801f0e5e079cb7092c880670014018835521a20f5c863401b819a0cc405e80770286006c60d876719524de43cd92bd11ea240c20f8599188a3284100817e80370cc4066814300ee006c61680f106ea4c6c5e98357006620fc02d8c09083e23a48e4859928263094607827504ee07ec9578c1280b7006c078805a80674c6c5e9807711ea240c20f941318120b2c607401b866203340a180330036039495e88f5083e016c62c40e582ce01da02dc76f26ca16fc002881f00b5006e19880cd028600cc173807702ca1dbc0e0801b0e661cd43988c9717f6331c288812b01e6213c42992bd066e4bd43f888f5259206fc20f8351038e31640be9365056a19c42f7401b838219dc3b7871500ee145c2d39633109e4af447a841f0efa31642da845d27364d948e391b1103e32fc304801b0bde08b4506809d01ca2cf2019c07702ca1c543cd83750f324de495e88f51206107c2cc80330e4e07540ff8201040e313c4fd81df1651075698d817f17e500ce2cc83750f361dbc03b913d0c7a1df42da881f00664d9402dc05b0bdd00ce628931b07fe00ca0a1c077174a2f040b2838506ea4c6c5cc941b0e4e106c17492bd2a622d3447a8bb107e20b2c5dc8899175903362e480bd00ee03342da85bd028607549b292031882118c2ec8c3c83ab16d42e48077065e321c36485d90eda0c4c02d92530381050e06685bd0b6a172419880bd004a08340a181d5065e32a4b82879b0595050e5db8cd1175903362e4833100ee0334012820d0286082c5e085dd1761082eb8285c903ab01dc9b293f906ea07520a1c025066201dc0a1820b1781050e3cd814306e9083601285c900ee30b407885dd06ea303c0a1c2cb045e2452066c5c9017a01dc0668c1b1826176c2ec8c2d181e4e9c0a940cd866202f403b80cd0bb6050c5e08b1104171c54106867704161df2106c0770596075662c841f11d248140b3c92f25862e141e58bfa828701dc2ec85c9066202f49d38143176e054c5d8414382ca144438a85c9274e1d8c428884f257a22dc97a88f50efa18f431f867704220a7411880310e321cec0ea83030a82002c5f984010c3103362e48077190e2ed406692bd11ea107c1de40cd82ca4de205ec077017a009419880cd0b92174c2e78c6b176a304c38a925303820b2c4ab8c41257a23d41f240cd819a071c19880bd004a163c0ba85bb00ee059c0a180050382438c868800b05360b1c15a827317b5050e2dd80770286007a066c331017a00942dd8077019a050e33b8143174a304c38a820c819b163c0ba807702ce007c0028202817b01dc10a80cd0baa1e642dd816700622e9498d8bd3017a279210ac40b042a102c078836b1781102e616840f17810dae03b836b0b76059c2c7851102864af436488f5083e260cacc8c59081632fa207c07706d616ec0b3858f0a22050c95e970511ea107c1658c5888130e242f644018c5a062c0ff8bf087ff07ec13a43e58d021efa0bcc6c502f100561f280148117022c00a4107820e0052126c24d002903c636280f087fb275c00a4339867200520bfc17f00290e6e1cd80148487090c00a429185220052120c24100290fe69a08014845f08bc00a43f788560052020c0410029044e08980148027004c00a41118222005202dc05b0029075e0eb8014803f007c00a40578d8a015a07bc0f700290e163628384807b00f400a43f38ac60052099c13300290fc6504801486d30da400a43ef911200521f6d35100290fae46e801486c71b141b141e183c200521f4c4a1002904960928014815f02bc00a42c385860052163c2c7002905060a08014862f0c5c00a4017802e00521f3d78300290f763628bfe847f1b1411f40b1816200521c4c38900290f4ea86801487831b1455843bf8d8a2ff21dccd2f002902a6054801480ff01fc00a43b78a2600521d9c6c51a990eae3f48014874326bc00a434d869a00521c1d2c100290df61e98014868f1b141a3436dacaa0052098c13100290d96b30801486c31b1452d4359948600521a2c6c5130d0c6eba0801482db05b400a4305af1e0052179c95100290bb6a76801485cb47b400a42e19692005216dd57700290b5eb2b801485ab509400a42d3aea60052167c2e1002909a61348014859b4a7c00a42cba542005215bc66700290aa6b318014853b58b400a428b8d8a54ca140d543002909de6bb801484eb4cf400a425193520052127c909002908d6973801484634a7400a42278d6e005210ec6b5002908463598014840f1a3400a42018d1600520ffc687002907de362850a83cb0b2c00a41e389fe00520edc4fb0029076627c801483a313d400a41c589fa00520cec6dd0029062e36c80148313) (q (ReplayFast.packedGroup 6 0xa14506811f006600043ca8384808701dc00392cf02ea0ad405985fd04e65e841428a0d023e00ac01980010086016c264913080b701dc00392cf02ea0ad405985fd04e65e841428a0d023e0f5c015803300021e540668002808701dc00392cf02ea0ad405985fd04e65e841428a0d023e00ac13f803300021e5419c805e80671f8401a8033154500d608595f92dcd00ae1eb82b5050a001cbd0827f259e17f4059817500ee00d40d981af00861f840a79631197a065484785a52bf24224368839b0055010e03b8035035e0f5c00382b5050a5e8413f8273016605d4967859f0b5200043ca805b032a41dc836804320a9016e15a8285000e05d413980010b5201dc01a81af01665e849678fa717661e54041403580ee001c05982b5050a5e8413992cf0bfa05d401a8195029e3c3c2d480010f2a016c041c2b700bf0f5498d800480b71b3478d403580ee0f5c00382b5050a5e8413f8273259e17f40598175006a167c2d4800100723e047c68f770f2a010e18583850057095415b930b07aa209c192802a806b1f840a495f9006a06c40198f2e806b3e6c019c6d1031100ae4228218800f00ac019805b000e0cc403b808300be00d402182090536070424e95990d925194232405f810600ac00382b504f609b4041802b0066016c003806f00be17f423b83c10eda1b2410b81c080bf01dc01580070066016c037808309b6017c44e4083805600cc02d800700ee002c0c4806f006a0ad41398083065e5764147408380de050424983592e0a2272037c497053500ce2e48043000e0ad41428273006601bc3b687950fb101be00385c900860ad41398285000600cc034806f147204bc2f7406f800e0a2cacc4069803e4fe418b40338b92010c00182b5010617240218003056a001c13d802b19be00cc3b7859d10421a6c3ca802b0b92010c15a800704f601dc2fe8a75000603c41c2801b05a21bbc1a982c080670a1414d848d093a02d4acc8a390bd217ac35f80a4800f00ac30f82b5000e00cc01587b900b62f6c005829b00e6123c02f81d12e0a1db411883cd047237ca02fc5c903824fe409486c924a606a2019c02b006601a42e4861f0016016c15a87b905361a640398055091e1c043b685332e0a1b2403a834c806700ac30f82b500ee136c003c5c9011e010c0018745005601a41ec80e700be0ad403b803314ee0f5c25b8ad50cfa264c03780cd14ee12dc8e88993036a0f6418483d70cfa089456a87b900061d14073801f0f2a1c3c0bc884904de257c235848f21262614185800680df47440da84c109921314137829921260884423830f085900de98d8002806700ac3dc80430006017c15a803300de1594067861c80670a6c1a980bd0bca00cc01b87c30e6a1bea05ec5ef1092007a037c02b0f72010c02f8003091e37cc483405f80d2010c01580770e021db43b78183025a017c2f6800314720a6c2c08d271c16254a034c043056a00ac034876d0ede03542f684cb011d01a60158bdb008601bc034408f87b2023c001406f87b2000c15a802b00de023e6748082811b285c16884e50581020e00f931b07d60f52039cce9031101be03b801b05c60b7c0e581c907b20ad412a802b2c6a09f4149842f06120ccc216406987b2000c15a802b00ee019c0b2909700d21b348544069803e00ca021c02b066201dc021909b02ca019a021c02b066201dc30f804300d204d419481ab000a367c0be836706a653c2034c0f90bfa51e4ac3808f2b6253442ad876d1c56367c265805707d5010e015833100ee09e42fe806702ca367a01ac93d00570f8419883db00d20f7c03b802b008606e40dd90c1216e40a411280e902ae3f04a618035029a432c25986d1242e4b54864843f219a03cc520402b86620f6c034802b00ee3d0c0db8f2902ae530c041818880d302f40e38331040600ac05e833100ee0f6c7cb81b52102055c43c8e04805702f4039802b011a1db43b7806e805701a401580bd07c2023432c86610cd61db43b7819d07020744b82408d80e603ecaee83df066217f41ed873e80e703ecaee818e80d300ac07d95dd017a0f7c19881c129460234039811d21a20ad403483e1014504761ef80fb2bba0704a5180bd023a515c0ee936b2e0904761ef80fb2bba0704a5180bd2f82494c94784a30d9101ce03997c124a6015a039d45703ba4dac02b4069a98606a401b8495099a19c4411402b866200ac1ed93cf251e0cf4034406d865e0472015c33107c201b4039802b144e0622079c3df142e00b205ec3df000a02f41ed80e508ca0cc407283e100ee0f540788165216e1b4486595f51905039698d801f07a9033650b85ee817b0f6c002928f279e0f7c1988077017a03341b195f513aa0f3c1e58e5701e20cd40af8165025640a2066c0bd079e0f84198807701e2059485b86d12195032e1f08077005a57742a980fb0ff21b4435040bd800a0f841ef81892bea1d82033c01b0591016e3b791c700b6152423486631276330c8e3876f00ee0ad403385fd1baa09fc3e7867500fa01e41eb81d700360d1c16c82c917ba227c0b281b31e91019e15a825507b2330c8e38077017a039c1eb8bdb0612019c33e8849044a033416282bd105a177457e40bd8a923db4033c2b51986471c03b8bdb1a5a03341a382bd05da1774168405b81ea0cc403b813518da06b40f54033a636) (ReplayFast.packedGroup 6 0x10a040c085005f00a41e486c90ee201dc1ed84db0bfa2f6a014c549010e02cc2318469093e1dbc9e783e1251e5c740808001032e0204473825f05ee53dc0178029041e0f0c1ea408187c2023c05a808128b502d603b804f074102ce059802d010d02ce04780b30002092c03a800b074102ce04383db07be11e2043c08f08c61dbc05980b50102021c0ad813d0056000205ac07709b617f44c4808d140a1f2a059c08f08c6198c32d876f00ee02cc26d89891eb6023447b87cb00fa07049b586d111ce2d5c10f40b3811e117423486630cb61dbc04380010166187c23c80b90f52098c0e082808167021c00084bb011e0f640e083a0811f118c7b6808e810f1dbc01780810232118c22e8077010e26aca2d83c904c22c445ed40878382021a052c3c500010206017811b0ede203a017c469093e00bc05980b500020bdc09c96750102056405240b5878a02ce932813f026e4bec9dd807927ee375406940a588ba11a40cb831f03d20e1a047c45d1a7e01dca6184db0ede117469f94c30cb619bc33187d917b61ee42d0808f027a2c441e885fb0001023e22e876f1a7e023c28c86fa811f196c33786630ede1f6422e8d3f2986187c22e8849011e00c41eb8414811f1174331865b089e0b6a046cf6d0741021e00585170221020e005883280e3007c4ee803480cf1724364977b1621017e0e083d2808b055c465403d8ee201142e480250016052c2fe807700be0f14122817d007a136c1cb82fb24c900f61e2803d00be00940be978b0ee201142e4800b02960f2412295d3050607041218dd52e09017e01280450b92081202dc0770b9219f42fe816102f63d02022c00b007a01dc1e28771004a0f241e3800500ba052c2fe813503820bcc11580451eca442487c829506fd011603b805b008a28ba02dd2cb1c9e33f202cc5090291013e2d88871036e2b0a01ec1c1052100e618a819b03423f4a012c3bb004900ae0438238804b0ec400040218002063401e83d48037006c00583df00ee00843e586cd0619008603b83df0016006c0108001078e121c535402186e2070200dc07703b6076402581db043a07640e8800b07ae00841ef80250df21bfc00d805502660edc0ff81f3005608246989385079e010c1bc8d4903623a4c12c9052805708741db800b05ca076c0159385072e0cc2015c3c7067d006e0ec81db0042006c015403587920002015c3df07ae28bc00587e109b6087453483b707f200ac0ff81f3006a00e4021cb3d06ea0a8201cc3df26ae00c40e9874f068100d612b825b06f209740dd8e8c804b002c18283df004a006c92183d7145e07640ed802100620e3c01a821d07e60d0a012d24307be07640ed802107ae006c0e884c7098656bc0e983ad004a0e0201ac34f073e0cea012c0310b6a4e14afc83c705aa339c0938357069e1c44144833a8037076c0ec837a800f4d946854001800200e402180e5000a001c0ba8077006a019c00d80312c660ae495e8903004a0f5416880710d5a1c6c061913d039e041c0274025857201dc1e68025046e4e9c0a382dc8087010c3a28007102200049e7803905ae07c48ba833f05260f6c1f083df006a016c238826b120a03bc2b682ac80870f2c1e7801b01f900e60008039005a0f7c01fca17038100e600083df0382284401c81c119060f5201cc00107be0704a51800700ee0f3c1e58319066a0e140789633257a240c00d82d10d3e48442e4968904c900ae169818906da02ea000c001000e05d4015803f00b2001c50692cf0bfa02cc0488175005616a42cf800b0002204403b817d0086548c138879500be00e4adb951680bf002c0c482b705c204141bd83d480b3001c0ba802b0b3e002c00080432bb600040038a0d18b60edc366833100b1010e00392cf0bfa02cc50681750056167c005800100ee59e40c4803998b6010c59a8b89032600e2021c05918ba1b3c086403580360b62015c00b000e00040be96a10086017c0038001005605d4967816300ee062418282e50b5600d42da838312260cc4033801b0226556415082bf03622e0202fc00b000e00040be96a1008601dc00f931b06ee0f5416b833f031228bc42682fd06f9010e0038001259e01dc53585fd102d00ae0ba92cf0dfa168c14b4001800e00ac02183d70002019c00d82d907b201dc0e0805f011a0f340b7405f83821f8450b86c705821bbc23282d0800300ac0e0800702ea000401583d900865ec408f808307ae4b3c02f40838b563db4599405f971a1d8422780ff01c607da021c3d90002001c0ba859f18022d6c015c2b5040e001c015811701be084411392cf02ea0f5428b880e80570f5c00392cf056a05d40008043001600cc03b87b70b4a0adc2d180e704aa00acb188225058a20b446183992d62017c3a2874700ce006c3d082d90572036c35686ef11660b04027812505e9017e00392cf056a0004021800b006601dc0738255005658c411282c5105a230c02dc01b0f45010e00392cf056a05d42d482b7076e1e5402f402b800e4b3c15a800b006601dc01587e08067081c02a83eb055208749b9402b8016000400381750b3e3002000c2b5000e05d49678077141a02cc2fe827304fe5e84142811f07ae00ac01980010f2a010c87e805b06720f5498d80310ea20a9a02dc2b504fe00ac00397a100860f5c26c8077259e05d405985fd04e6)))) (q (q (ReplayFast.packedGroup 6 0x23d40e083eb009a010c2e18d8c809f009c02d817c804700040e080290162000c1ef83cf00424f3c011831d106a1c2402780ae8053008c0144027879a00041af82eb004e000c18e40278062000400e817526ca06340218349004e02b46858375057d009e00e800105d64b3c114818d02ea4d94b32835f004e05f477382bb0739009e00e800103824b3c0c6817526ca599428b807700160f2c40783db008a009a02dc0250382000c00e93bd0046010c0448031069e0cec9b280db0e1a363406e956280af376487e405580ee29d42fe8ce880a704fc09e8e3f0c3d01466b18000809b0804166404780ee5ec450695a103fa066201fc04d003a011c01e9175078e54041e2831907b60f7c0288173009a002c1e4803f00860de412e83a728da06ec58e815480a3013400e83c7078a08ac02383c9007a010c044837f07b60f7c081803f00a201341ed83df00160f1c1e2920102025efc18c83a702aa36141d1832703763df2028d3cf2c8207c2026c04707be12d4002404787be03cc3b04045890e062201fc38f006100d62cf8222805f2c3c0c4402982ea0072013d68d14ca06c40d98e5a804701dc1e7800b00461e4c9b2873907921cbc39d86ff000208dc00e93730ae2009c01483d7031234fcaea832c8053008c37f872f079200043c9801d004e1cec39c8571079e08dc9b9807700160844517817d06de00a41b28348805312e400093650a2e575419085330c16022a013c3db07be0c72011c76d0a2e009c2a781ff042200a400083110bf60bbc17880410046091c017846d04a6101414f804d07ea178c0f0402f804e07fc28b876d042209a40148001062201049cd854f013a5f140d280b1009202ba014c5170a9e07fc06382f907220da42348550804f00d428b8311004e00a437685b30a6600b403880b08053009c28b85350b3e08c2013c76d0a2e153c1888029004e57a42d9852d005e0f7c3ac80b0805f145c2d997c514222304058832300924f3c1768a02804f1db428b854f005208443cb802f004e103494788c7016100be28b876d0a9e0bc431c81708057089411e402986b614ac1fb40238a2e1cdc108876d2d7607fc126936107da153c20280232806027c236831104921a5415980a080471cdc16b83fc8037006c0be401d808e008c022802f007e17fc015802900a6014457b801d0f861b244dd8065012600c200ec29b000214544df860508de0c1c244835b003a0f52028c029008e0a6c01f802b0046000402880450bfa2f6c36497050a2a26fc302856909360d6c04c82aa80a700fc0158023000250440e08230808f00bc01580510052227429893c712ea0f34364403f8056526401f86fd0056008c0008051005e0114014829b060e37cc4af8bdb080e123c023807902b2016c69a83730a0d00fe0288045005217f430f87b90536038c1ec8ce900a900ae0118001005e01140ad823900560d2c3e1402380a200bc01483c900a6009401f86c9078a04f409f8079004648945ed403f878a14541e48051005e01140148057047200fcb82830717b500fe029802900ae011414d83d900a200fc2fe80e319d20b2a01fc25107ae00fa02bc053004a0f240288029103e22743dc970503820ee2029c3c9078e0f140298051005e00a403b86c900f604d2029c00b078a00bc0299265023213dc1cb86650cba07040c5405382fa01460178045279e0f84947815713aa01441ed83c5027a04dc08c89ab00be0e5a028c02f02ae011402886fd0a2a1f0a028c02f008a203c017800107be0f6c1804047808e1b24b82802b09aa137c9e38533026e157c14d802306b5011e2fd8060808b00a43808045009e01dc1f1876d0052011ca3c8084808f01143b88029098e011c3c68db4808f0114274876d0e021be401486c90ad201440e8807503e901163b6866b0cc21dc401780290f1a36d46d386c92e0a14e42578dc709ba155c6d580451b22011c235805185360eba027d5f50a66015c298402f80a200bc000802900a6013ca6195f502ba0c7494a887d00af123c14d404f80ae014403b83e1009d015e02883e10311014e1ed8051805e00a403b84db00a2002c029805d038205dc03886c900ae11dc07180a280bb01b43b6805300ee136c014802529a207041d480d480a7002c03b802900a2136c100805300ba020401294d1049e0216b8280d4810301dc014805100ba01b6017802900ee1e340628d710362364202ec07709b60156100805500160622029c76d00aa0e6a028c29b00b900be3b88077005e05dc02884db0bfa014c07a83d7051a122a029c77100a200bc029877100ee014426d85fd005e0f1c014935b0192131c152839700ea0b2c1a6805d865e1412029c07709b617f43dc807709b617f40058029053614b407a97a9121a01d41614051805e002c28a802900ee0f6ca5a805300ba57d4aee812100a20a6c036405180a2013c054405d805e0f6ca3183970a2a3984053405387b60f1c07d95dd01b2014cb2d402f8ee201dc017805d01ea136a02ec3c9005e002c04080290d9201dc01683df010a038402e81090016014c36a83970da20f4a02ec00b00ba0f7c9e794b5079200a425a81f100a60e5c05393af06f2010c298883908060a6a029c3df096a002c94a887d05360c1c24780530311021602e93cf078e52d41e4877101f617f406c84b5013207c41cb83792db6) (q (ReplayFast.packedGroup 5 0x441e4872f0e1e006a003c011133a00240038bcb0039002600883db000e00441ec8025001200b43b78055178e0032016c01107b2001c00e829b005a01d4acc8515060e123c674402d80e217aa004c00900220f64003800d822a0c22004c007003a009c2ae856500220094183876f0b7e009c05f80790df5001e0b1801107321d1401383d9004a0f6c1eb838d00020bfc03b94f900e215c49de83d5028a0a4c01682d10cee325c59e8c2d17f61cb49f7823b05d204ac428884f10a64af4031881325ea1fac3f888f50656086c1ae88411086211c3e387d1105200240038bf7018200340a78fa7030a2c5453d9679021d00360ca819113060032003c517167a172403385b5000e260c0d3800d801a099a004cfa5037a06fc81d812301d2176400480d0805b00441c6800129f2009403b869f0f360b0416486310541006ea058000802301dc01c802d0022145c00d85bf034614d4145800b166a00ba00dc0310076011c016859f004e212402185810276006a021c03b005a011c2cf95f90022010c02585a5070e013c0088d630685013e0a58287189600040f783b280975f5c46f8345047e0e1a023c03b034635b4018404389d200c6008800b006100ee30f893d005a004428b83611bbe002c0c0402d80ee00b401cc03f07be000418e86ff142e05aa016c02d079200e41c9800b27ae1dc44d585eb0d92010c01d806f0b0d00b600081750ade00e2008c011005a01dc01380ab00021dc41e480390726011c4d586c90ae200ec2fe8a2e808700043b881a30bfa010a023c039006a207c2f54039803a24f430f8e290bd500b603b8011007e00040ba801d1ac657d406540118ede009c03b8011005a00e430f85fd04f207e4bb9805326fe000201cc039005a004403b804b0ede009c2cf8571145e17f4aac83350256057a01cc02d002201dc3b78027127a068c2b885fd20fe002c6a28038805b004403b803f005a0142008c077004e004401f928f07be000418e8301103e011c00e91e1077e032cb6d40478b3e05da008c81f009e1ccc013859f002200048f582f1008e1d62008c3930b7e0042027c04b127a478430f83dd0ba216fc1a3879b09d5012e0b48070808701dc04d8cfd006f01640a740319512064c5264027814a4fd41ed8037078a00041af804f00ee0f14000801d02ea2044b5892cf0e6a202405b838b0b46025c04887b6803300fc03b4015804e008c1ea805b00ee02240e0800100620d3c19d80db0e421d8c1d2941b0e1a0ba400a8019257a1bdc47a850d00ba017c6c681e3038a0904025804302fa0a24afa930880bf0374a07405d804e008c0448031067601dc1a7941b257a) (ReplayFast.packedGroup 4 0x1c1038003071a0e541c992cf00ee020c0058033070601ac006803708121c1418b400d8006001cafc8188800b001c001838d002601dc013800d000a020c1e3978b27024e1400b400d801a001c001838d00260e4c96780770106002c0358017006a026cb3c8188802f0d0c517400d800e000c5c983c70089000e00b801b000e000c00683b5004100360068017000e000c103802d044e07940128383026207b2006c7710019005e00e80070162000c103802d00d1000e001801d003e0f5c01380170aca1d8200bc01f00ee005c1ed87b90b6a000c1eb80070fca035c50b801d00160c2433e8225028a00bcb0d80eb0ec229b40738a770a5a12dc4c991d11636133c0da86e324e900be00b800b00e5005e001801d000e08d401780bf00fe471c00b402f80f2001c03e8105059d000e00f80030039008e0558014803f00c430f801d005a00bca04800700160f7c18e8703003e00e40c48049279e0e240ff8834803f001c00f802280630074016802f2812001c018945d2bfe080404a80410073001c01383d506360eac2f64031803a00bc00380ab016100be0168027000201dc1cb82fb005e534400c800b02a20d0c13c402f80ee000401f861e805b001c0b6401b80320002006c00d002900463a28014801b001c11a4009803e02c2003c1c1000e))) (q (ReplayFast.packedGroup 3 0x140ba8007004e0f541f38227001602442ad810506ca0134b32400b800a00040118027000a0f54149800707ce002c00082ff00ee0f5c0a2800d2c621f8407380150e8a00aa006c00b004e00141eb800707aa089c14983e700020bfc00196b1259e01dc04b82af056202342a8818907d221341fd84af00220514003800d01da389401589f6801b2cb45198bab028a001c00681cb03620a8c00791bf005610dc83a400f9756015c5a28cb2801b28cc5d58145000e133c006805721ea2054885800f2205003659691bf14c203bc1ae8e8b1d823b2c75c88410a861ed2005c027000615c4002800129f20052002c005007a) (q (ReplayFast.packedGroup 1 0xc000c001131e0052001c007001602c43a28003000a47a400082ff004e0f9c1b880f707de53e42b885ef028a0b2cb32819f180200ac6fd400b8006) (ReplayFast.packedGroup 0 0x2000c1e4800480070064000c0070002000c00480288007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37307 : (runProg 6 (evenMask 217) (s37307,get4 s37307 0) p37307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h48 h64 h74 h78 h79 h95 h96 h106 h112 h116 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37307 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,(R Z7131 u74 74),(R u1 Z7 1)⟩,⟨Z938,Z4491,Z938,Z938⟩,⟨(R Z1738 u42 42),Z5496,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2560,Z6470,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z172 68),Z3694,Z7254,(R u68 Z172 68)⟩,⟨Z1120,Z4708,Z1120,Z1120⟩,⟨Z1949,(R (R Z5737 u48 48) u112 112),Z1949,Z1949⟩,⟨(R u53 Z2761 53),(R Z6743 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3885,Z7426,(R u68 Z371 68)⟩,⟨Z1293,Z5065,Z1293,Z1293⟩,⟨(R Z2077 u112 112),Z5968,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2940 121),(R Z6872 u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4228 u48 48) u112 112),(R Z7665 u116 116),(R u14 Z655 14)⟩,⟨(R Z1470 u31 31),(R (R Z5295 u48 48) u112 112),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u106 Z2271 106),Z6206,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3205 u122 122) u128 128),Z6978,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3542,Z7173,(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z4607,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1803,Z5565,Z1803,Z1803⟩,⟨Z2659,Z6549,Z2659,Z2659⟩⟩,⟨⟨Z225,Z3741,Z7301,Z225⟩,⟨Z1158,(R (R (R Z4930 u48 48) u79 79) u112 112),Z1158,Z1158⟩,⟨Z1970,(R (R Z5818 u48 48) u112 112),Z1970,Z1970⟩,⟨(R u53 Z2809 53),Z6765,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z436 u74 74),(R (R (R Z4093 u48 48) u79 79) u112 112),Z7461,(R Z436 u74 74)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z5108 u48 48) u112 112),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u121 Z2125 121),(R Z6022 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3003 57),Z6903,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4285 u48 48) u112 112),Z7751,(R u14 Z671 14)⟩,⟨(R u14 Z1508 14),Z5329,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2326,Z6262,Z2326,Z2326⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),(R Z7034 u116 116),(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3581,Z7194,Z88⟩,⟨(R u117 Z1053 117),(R (R Z4657 u48 48) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1837 4),(R (R Z5673 u48 48) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2723 53),Z6638,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z281,Z3797,Z7343,Z281⟩,⟨(R Z1206 u32 32),(R Z4977 u79 79),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2005,(R (R Z5843 u48 48) u112 112),Z2005,Z2005⟩,⟨(R u117 Z2847 117),Z6786,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z546,Z4126,Z7502,Z546⟩,⟨(R u95 Z1378 95),Z5186,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2200,Z6074,Z2200,Z2200⟩,⟨(R u121 Z3041 121),Z6921,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z729 u31 31),(R (R Z4341 u48 48) u112 112),(R Z729 u31 31),(R Z729 u31 31)⟩,⟨Z1544,(R (R Z5402 u48 48) u112 112),Z1544,Z1544⟩,⟨(R u106 Z2380 106),Z6309,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3373,(R Z7058 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3639,Z7221,(R u4 Z156 4)⟩,⟨Z1098,Z4679,Z1098,Z1098⟩,⟨(R u117 Z1909 117),Z5698,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),Z6717,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3854,(R Z7390 u116 116),(R Z333 u79 79)⟩,⟨Z1231,(R (R (R Z5037 u48 48) u79 79) u112 112),Z1231,Z1231⟩,⟨Z2026,Z5861,Z2026,Z2026⟩,⟨(R (R Z2911 u116 116) u128 128),Z6825,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4170,Z7589,(R u68 Z592 68)⟩,⟨Z1424,Z5250,Z1424,Z1424⟩,⟨Z2232,(R Z6142 u74 74),Z2232,Z2232⟩,⟨(R (R (R Z3104 u116 116) u122 122) u128 128),Z6941,(R (R (R Z3104 u116 116) u122 122) u128 128),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z885,Z4406,Z885,Z885⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5452,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2438,Z6370,Z2438,Z2438⟩,⟨Z3428,(R (R Z7080 u74 74) u116 116),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3503,(R (R Z7135 u74 74) u116 116),(R u1 Z12 1)⟩,⟨Z961,Z4506,Z961,Z961⟩,⟨(R u106 Z1752 106),(R (R Z5525 u48 48) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2585,Z6494,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z176 1),Z3721,Z7280,(R u1 Z176 1)⟩,⟨Z1124,Z4722,Z1124,Z1124⟩,⟨Z1955,Z5790,Z1955,Z1955⟩,⟨(R u117 Z2781 117),Z6748,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3915,Z7431,(R u68 Z378 68)⟩,⟨Z1300,Z5076,Z1300,Z1300⟩,⟨(R Z2081 u112 112),Z5978,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2944 121),(R Z6885 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z659 14),Z4239,Z7682,(R u14 Z659 14)⟩,⟨(R u95 Z1474 95),Z5302,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R u106 Z2282 106),Z6222,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3209 u122 122),Z6985,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3548,Z7178,(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R (R Z4622 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1814,(R (R Z5569 u48 48) u112 112),Z1814,Z1814⟩,⟨Z2665,Z6558,Z2665,Z2665⟩⟩,⟨⟨Z238,Z3775,(R Z7305 u116 116),Z238⟩,⟨(R u95 Z1164 95),(R Z4936 u79 79),(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨Z1974,(R (R Z5822 u48 48) u112 112),Z1974,Z1974⟩,⟨(R u53 Z2819 53),Z6769,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z500,(R Z4100 u79 79),Z7471,Z500⟩,⟨(R Z1363 u31 31),(R (R Z5131 u48 48) u112 112),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u106 Z2164 106),Z6038,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3013 57),Z6907,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z706,Z4294,(R Z7764 u116 116),Z706⟩,⟨Z1518,Z5336,Z1518,Z1518⟩,⟨Z2336,Z6274,Z2336,Z2336⟩,⟨Z3327,(R Z7042 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3586,Z7198,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4662 u48 48) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1853 68),Z5682,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),Z6658,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z296,Z3803,Z7355,Z296⟩,⟨Z1211,(R Z5003 u79 79),Z1211,Z1211⟩,⟨Z2011,(R (R Z5847 u48 48) u112 112),Z2011,Z2011⟩,⟨Z2869,Z6790,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z555 4),Z4134,(R Z7510 u116 116),(R u4 Z555 4)⟩,⟨(R u95 Z1385 95),Z5192,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2215,Z6092,Z2215,Z2215⟩,⟨(R u64 Z3064 64),Z6926,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u14 Z759 14),Z4350,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5413,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2401,Z6326,Z2401,Z2401⟩,⟨Z3384,(R Z7064 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3647,Z7228,(R u68 Z160 68)⟩,⟨Z1102,Z4685,Z1102,Z1102⟩,⟨(R u117 Z1917 117),Z5717,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),Z6728,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3873,Z7398,(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z5041 u48 48) u79 79) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,Z5866,Z2030,Z2030⟩,⟨(R u57 Z2918 57),Z6834,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4180,(R Z7595 u116 116),(R u14 Z609 14)⟩,⟨Z1429,Z5256,Z1429,Z1429⟩,⟨Z2236,(R Z6156 u74 74),Z2236,Z2236⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6946,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z899,Z4413,Z899,Z899⟩,⟨(R u96 Z1649 96),Z5476,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6409,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3455,(R Z7092 u74 74),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,(R Z7155 u74 74),(R u1 Z18 1)⟩,⟨Z968,Z4524,Z968,Z968⟩,⟨Z1771,Z5540,Z1771,Z1771⟩,⟨(R (R Z2610 u116 116) u122 122),Z6514,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z206 65),Z3729,(R Z7290 u116 116),(R u65 Z206 65)⟩,⟨Z1128,Z4732,Z1128,Z1128⟩,⟨Z1962,(R (R Z5798 u48 48) u112 112),Z1962,Z1962⟩,⟨(R u117 Z2785 117),Z6752,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4056 u79 79),Z7439,(R u1 Z389 1)⟩,⟨Z1311,(R (R Z5081 u48 48) u112 112),Z1311,Z1311⟩,⟨(R u57 Z2100 57),Z5990,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2950 57),(R Z6891 u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4248,Z7693,(R u14 Z663 14)⟩,⟨(R u95 Z1484 95),Z5309,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2316,Z6236,Z2316,Z2316⟩,⟨(R u95 Z3255 95),Z6995,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z7183,Z35⟩,⟨(R u68 Z1008 68),Z4638,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),Z5574,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2674,Z6602,Z2674,Z2674⟩⟩,⟨⟨Z258,Z3783,Z7329,Z258⟩,⟨(R u95 Z1172 95),(R Z4950 u79 79),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z1984,Z5834,Z1984,Z1984⟩,⟨(R u117 Z2833 117),Z6775,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z517,(R Z4112 u79 79),(R Z7477 u116 116),Z517⟩,⟨(R u95 Z1368 95),(R (R Z5165 u48 48) u112 112),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),Z6046,(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u121 Z3027 121),Z6912,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z712,Z4308,Z7824,Z712⟩,⟨(R u96 Z1528 96),(R (R Z5366 u48 48) u112 112),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2346,Z6281,Z2346,Z2346⟩,⟨Z3339,(R Z7047 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3594,Z7204,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4666 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,(R (R Z5688 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u53 Z2735 53),(R Z6682 u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z304,Z3809,Z7359,Z304⟩,⟨(R u96 Z1217 96),(R Z5010 u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2016,(R (R Z5851 u48 48) u112 112),Z2016,Z2016⟩,⟨(R u64 Z2879 64),Z6796,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4158,Z7549,(R u4 Z563 4)⟩,⟨Z1394,Z5210,Z1394,Z1394⟩,⟨Z2221,(R Z6110 u74 74),Z2221,Z2221⟩,⟨(R u64 Z3070 64),Z6932,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4366,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u95 Z1592 95),Z5419,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨Z2415,Z6338,Z2415,Z2415⟩,⟨Z3413,(R Z7069 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3674,(R Z7236 u116 116),(R u68 Z164 68)⟩,⟨Z1108,Z4694,Z1108,Z1108⟩,⟨Z1933,Z5723,Z1933,Z1933⟩,⟨(R u117 Z2752 117),(R Z6734 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3877,Z7405,(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),(R Z5047 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2055 u48 48),Z5871,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2926 57),Z6843,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4188,Z7644,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1433 96),(R (R Z5278 u48 48) u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2240,Z6172,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6951,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z911,Z4470,Z911,Z911⟩,⟨(R u65 Z1698 65),(R (R Z5488 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6426,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3465,(R Z7112 u74 74),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R (R Z7161 u74 74) u116 116),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),Z4540,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,Z5557,Z1789,Z1789⟩,⟨Z2634,Z6541,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z213 65),Z3735,Z7296,(R u65 Z213 65)⟩,⟨(R Z1153 u31 31),(R (R (R Z4914 u48 48) u79 79) u112 112),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1966,Z5807,Z1966,Z1966⟩,⟨(R u117 Z2789 117),Z6760,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4062 u79 79),Z7447,(R u65 Z427 65)⟩,⟨Z1325,(R (R Z5095 u48 48) u112 112),Z1325,Z1325⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6010,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2999,(R Z6898 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z667 14),Z4265,Z7724,(R u14 Z667 14)⟩,⟨Z1500,(R (R Z5320 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2321,Z6250,Z2321,Z2321⟩,⟨(R u64 Z3265 64),Z7019,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3575,Z7189,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4650 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1831 4),Z5585,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2691,Z6618,Z2691,Z2691⟩⟩,⟨⟨(R Z276 u78 78),Z3791,Z7337,(R Z276 u78 78)⟩,⟨Z1182,(R (R (R Z4972 u48 48) u79 79) u112 112),Z1182,Z1182⟩,⟨Z1998,(R (R Z5839 u48 48) u112 112),Z1998,Z1998⟩,⟨(R u117 Z2843 117),Z6780,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4118 u79 79),(R Z7486 u116 116),(R Z541 u79 79)⟩,⟨(R u95 Z1374 95),(R (R Z5175 u48 48) u112 112),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2189,Z6061,Z2189,Z2189⟩,⟨(R u121 Z3037 121),Z6917,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z720,Z4322,(R Z7838 u116 116),Z720⟩,⟨Z1535,(R (R Z5397 u48 48) u112 112),Z1535,Z1535⟩,⟨(R u14 Z2357 14),Z6294,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3353,(R Z7053 u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3620,Z7216,(R u4 Z152 4)⟩,⟨Z1088,(R (R Z4672 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u117 Z1900 117),(R (R Z5692 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2739 117),(R Z6713 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3835,Z7384,(R Z328 u79 79)⟩,⟨(R u96 Z1223 96),(R Z5032 u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2022,Z5856,Z2022,Z2022⟩,⟨(R (R Z2907 u116 116) u128 128),Z6813,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4164 u48 48) u112 112),Z7568,(R u68 Z580 68)⟩,⟨(R Z1415 u32 32),Z5220,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2225,(R Z6126 u74 74),Z2225,Z2225⟩,⟨(R (R (R Z3099 u116 116) u122 122) u128 128),Z6936,(R (R (R Z3099 u116 116) u122 122) u128 128),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4394 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z5447 u48 48) u112 112),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2419,Z6354,Z2419,Z2419⟩,⟨Z3422,(R Z7076 u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3689,Z7245,(R u68 Z168 68)⟩,⟨Z1115,Z4699,Z1115,Z1115⟩,⟨Z1942,(R (R Z5733 u48 48) u112 112),Z1942,Z1942⟩,⟨(R u53 Z2757 53),(R Z6738 u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3881,Z7420,(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R Z5052 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2062,(R Z5958 u74 74),Z2062,Z2062⟩,⟨(R u121 Z2935 121),Z6860,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4198,Z7648,(R Z650 u78 78)⟩,⟨(R u96 Z1439 96),Z5286,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2266 u42 42),Z6190,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u64 Z3172 64),Z6956,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z916,(R (R Z4486 u48 48) u112 112),Z916,Z916⟩,⟨Z1724,(R (R Z5492 u48 48) u112 112),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6453,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3472,(R Z7118 u74 74),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R Z7132 u74 74),(R u1 Z8 1)⟩,⟨Z940,Z4494,Z940,Z940⟩,⟨(R u106 Z1743 106),Z5500,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2576,Z6478,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z173 68),Z3696,Z7265,(R u68 Z173 68)⟩,⟨Z1121,Z4714,Z1121,Z1121⟩,⟨Z1950,Z5748,Z1950,Z1950⟩,⟨(R u53 Z2762 53),(R Z6744 u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3886,Z7427,(R u68 Z372 68)⟩,⟨Z1294,(R (R Z5066 u48 48) u112 112),Z1294,Z1294⟩,⟨(R Z2078 u112 112),Z5970,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2941 121),Z6878,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u14 Z656 14),Z4230,(R Z7671 u116 116),(R u14 Z656 14)⟩,⟨(R Z1471 u31 31),(R (R Z5296 u48 48) u112 112),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u106 Z2272 106),Z6210,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3206 u122 122) u128 128),Z6979,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3543,Z7175,(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z4608,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1805,(R (R Z5566 u48 48) u112 112),Z1805,Z1805⟩,⟨(R Z2660 u116 116),Z6553,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z228,Z3750,Z7302,Z228⟩,⟨(R u95 Z1160 95),(R Z4931 u79 79),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z1971,(R (R Z5819 u48 48) u112 112),Z1971,Z1971⟩,⟨(R u53 Z2810 53),Z6766,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4094 u48 48) u79 79) u112 112),Z7462,(R Z464 u42 42)⟩,⟨(R (R Z1340 u74 74) u122 122),Z5111,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u121 Z2126 121),(R Z6030 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3010 57),Z6904,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4286 u48 48) u112 112),Z7756,(R u14 Z672 14)⟩,⟨Z1509,Z5331,Z1509,Z1509⟩,⟨Z2328,Z6266,Z2328,Z2328⟩,⟨(R u64 (R (R Z3290 u32 32) u48 48) 64),(R Z7037 u74 74),(R u64 (R (R Z3290 u32 32) u48 48) 64),(R u64 (R (R Z3290 u32 32) u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3582,Z7195,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4658 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1838 4),Z5676,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),Z6642,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z289,Z3799,Z7348,Z289⟩,⟨(R Z1207 u32 32),(R Z4978 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2007,(R (R Z5844 u48 48) u112 112),Z2007,Z2007⟩,⟨(R u117 Z2848 117),Z6787,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4130,Z7504,(R u4 Z548 4)⟩,⟨(R u95 Z1379 95),Z5188,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2207,Z6078,Z2207,Z2207⟩,⟨Z3050,Z6922,Z3050,Z3050⟩⟩,⟨⟨(R Z730 u31 31),(R (R Z4342 u48 48) u112 112),(R Z730 u31 31),(R Z730 u31 31)⟩,⟨(R Z1551 u78 78),Z5404,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2382,Z6310,Z2382,Z2382⟩,⟨Z3375,(R Z7061 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3641,Z7223,(R u4 Z157 4)⟩,⟨Z1099,Z4681,Z1099,Z1099⟩,⟨(R u117 Z1911 117),Z5699,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),Z6718,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z334,Z3861,Z7392,Z334⟩,⟨Z1235,(R (R (R Z5038 u48 48) u79 79) u112 112),Z1235,Z1235⟩,⟨Z2027,Z5862,Z2027,Z2027⟩,⟨(R u57 Z2914 57),Z6826,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z599,Z4174,Z7592,Z599⟩,⟨(R u96 Z1425 96),(R (R Z5251 u48 48) u112 112),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2233,(R Z6146 u74 74),Z2233,Z2233⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6942,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z887,Z4407,Z887,Z887⟩,⟨(R u96 Z1643 96),(R (R Z5457 u48 48) u112 112),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2439,(R Z6394 u116 116),Z2439,Z2439⟩,⟨Z3430,(R Z7082 u74 74),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3505,(R Z7148 u74 74),(R u1 Z13 1)⟩,⟨Z964,Z4508,Z964,Z964⟩,⟨(R u106 Z1755 106),Z5528,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2605,Z6502,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z180 1),Z3725,(R Z7281 u116 116),(R u1 Z180 1)⟩,⟨Z1125,Z4724,Z1125,Z1125⟩,⟨Z1957,Z5792,Z1957,Z1957⟩,⟨(R u117 Z2782 117),Z6749,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3966,(R Z7432 u116 116),(R u68 Z379 68)⟩,⟨Z1302,Z5077,Z1302,Z1302⟩,⟨(R Z2082 u112 112),Z5982,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z6886 u74 74),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u14 Z660 14),Z4240,(R Z7683 u116 116),(R u14 Z660 14)⟩,⟨(R u95 Z1475 95),Z5306,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u106 Z2284 106),Z6224,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3211,Z6986,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,Z7180,(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R Z4624 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,(R (R Z5570 u48 48) u112 112),Z1815,Z1815⟩,⟨Z2667,Z6560,Z2667,Z2667⟩⟩,⟨⟨(R u14 Z243 14),Z3778,Z7310,(R u14 Z243 14)⟩,⟨Z1165,(R Z4938 u79 79),Z1165,Z1165⟩,⟨Z1975,Z5830,Z1975,Z1975⟩,⟨(R u53 Z2820 53),Z6772,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z512,(R Z4102 u79 79),(R Z7472 u116 116),Z512⟩,⟨(R Z1364 u31 31),Z5134,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u106 Z2167 106),Z6040,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3014 57),Z6909,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z707,Z4298,(R Z7766 u116 116),Z707⟩,⟨(R u14 Z1519 14),Z5339,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2342,Z6276,Z2342,Z2342⟩,⟨Z3331,(R Z7043 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3589,Z7199,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4663 u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1857 68),Z5684,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),Z6662,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z301,Z3805,Z7356,Z301⟩,⟨Z1212,(R (R (R Z5005 u48 48) u79 79) u112 112),Z1212,Z1212⟩,⟨Z2012,(R (R Z5848 u48 48) u112 112),Z2012,Z2012⟩,⟨(R u64 Z2876 64),(R Z6791 u116 116),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4136,Z7512,(R u4 Z557 4)⟩,⟨(R u95 Z1386 95),Z5193,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2216,(R Z6094 u116 116),Z2216,Z2216⟩,⟨(R u64 Z3065 64),Z6928,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u14 Z760 14),Z4358,(R u14 Z760 14),(R u14 Z760 14)⟩,⟨(R u96 (R u95 Z1584 95) 96),Z5414,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨Z2412,Z6330,Z2412,Z2412⟩,⟨Z3385,(R Z7065 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3649,Z7232,(R u68 Z161 68)⟩,⟨Z1103,Z4686,Z1103,Z1103⟩,⟨Z1924,(R (R Z5718 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u117 Z2749 117),(R Z6731 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3874,Z7399,(R u4 Z341 4)⟩,⟨(R u121 Z1265 121),(R Z5042 u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2033,Z5867,Z2033,Z2033⟩,⟨(R u57 Z2920 57),Z6835,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z615,Z4182,Z7627,Z615⟩,⟨Z1430,(R (R Z5261 u48 48) u112 112),Z1430,Z1430⟩,⟨Z2237,(R Z6158 u74 74),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6947,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z901,Z4414,Z901,Z901⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5481 u48 48) u112 112),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6410,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3456,(R (R Z7093 u74 74) u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R (R Z7156 u74 74) u116 116),(R u65 Z20 65)⟩,⟨Z969,(R (R Z4526 u48 48) u112 112),Z969,Z969⟩,⟨Z1782,(R (R Z5552 u48 48) u112 112),Z1782,Z1782⟩,⟨(R Z2611 u122 122),(R Z6526 u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z207 65),Z3730,Z7293,(R u65 Z207 65)⟩,⟨Z1129,(R Z4905 u79 79),Z1129,Z1129⟩,⟨Z1963,(R (R Z5799 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u117 Z2786 117),Z6754,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4057 u79 79),Z7440,(R u1 Z392 1)⟩,⟨Z1313,Z5084,Z1313,Z1313⟩,⟨(R u57 Z2102 57),Z5998,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2951 57),(R Z6894 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4250,Z7694,(R u14 Z664 14)⟩,⟨(R u95 Z1485 95),Z5311,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2318,Z6238,Z2318,Z2318⟩,⟨(R u95 Z3256 95),Z6996,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3568,Z7184,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),Z4641,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),Z5582,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,Z6606,Z2677,Z2677⟩⟩,⟨⟨Z264,Z3786,(R Z7330 u116 116),Z264⟩,⟨Z1174,(R Z4951 u79 79),Z1174,Z1174⟩,⟨Z1986,Z5835,Z1986,Z1986⟩,⟨(R u117 Z2834 117),Z6776,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z529,(R Z4113 u79 79),Z7480,Z529⟩,⟨Z1370,Z5170,Z1370,Z1370⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6050,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u121 Z3028 121),Z6913,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z714,Z4310,Z7827,Z714⟩,⟨(R u96 Z1530 96),Z5371,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2347,Z6282,Z2347,Z2347⟩,⟨Z3341,(R Z7049 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3595,Z7205,(R u4 Z144 4)⟩,⟨Z1070,(R (R Z4667 u48 48) u112 112),Z1070,Z1070⟩,⟨(R u53 Z1874 53),(R (R Z5689 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z6690,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z306,Z3823,(R Z7360 u116 116),Z306⟩,⟨(R u96 Z1219 96),(R (R (R Z5022 u48 48) u79 79) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2018,(R (R Z5852 u48 48) u112 112),Z2018,Z2018⟩,⟨Z2895,Z6798,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4161 u48 48) u112 112),Z7554,(R u4 Z564 4)⟩,⟨Z1397,Z5214,Z1397,Z1397⟩,⟨Z2222,(R Z6114 u74 74),Z2222,Z2222⟩,⟨(R u64 Z3071 64),Z6933,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4374,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u95 Z1594 95),(R (R Z5424 u48 48) u112 112),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2416,Z6340,Z2416,Z2416⟩,⟨Z3415,(R Z7070 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3675,Z7238,(R u68 Z165 68)⟩,⟨Z1110,Z4696,Z1110,Z1110⟩,⟨Z1935,(R (R Z5725 u48 48) u112 112),Z1935,Z1935⟩,⟨Z2753,(R Z6735 u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z351 4),Z3878,Z7408,(R u4 Z351 4)⟩,⟨(R u121 Z1274 121),(R Z5048 u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2056 u48 48),Z5872,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2927 57),Z6844,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4190,Z7645,(R (R Z647 u78 78) u79 79)⟩,⟨Z1435,Z5281,Z1435,Z1435⟩,⟨Z2241,Z6174,Z2241,Z2241⟩,⟨Z3158,Z6952,Z3158,Z3158⟩⟩,⟨⟨Z913,Z4481,Z913,Z913⟩,⟨(R u65 Z1700 65),(R (R Z5489 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6430,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3467,(R Z7114 u74 74),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R Z7167 u74 74),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),Z4548,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1790,(R (R Z5559 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2635,Z6542,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z214 65),Z3737,Z7297,(R u65 Z214 65)⟩,⟨(R Z1154 u31 31),(R Z4917 u79 79),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1967,Z5812,Z1967,Z1967⟩,⟨Z2806,Z6761,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),(R Z4066 u79 79),Z7449,(R u65 Z428 65)⟩,⟨(R Z1336 u122 122),Z5101,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6014,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3000 57),(R (R Z6899 u74 74) u116 116),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z668 14),Z4270,Z7727,(R u14 Z668 14)⟩,⟨Z1505,Z5322,Z1505,Z1505⟩,⟨Z2322,Z6253,Z2322,Z2322⟩,⟨(R u64 Z3266 64),Z7024,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3577,Z7190,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4652 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1833 4),Z5586,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2692,(R Z6622 u116 116),Z2692,Z2692⟩⟩,⟨⟨Z277,Z3792,Z7339,Z277⟩,⟨Z1185,(R Z4973 u79 79),Z1185,Z1185⟩,⟨Z2002,(R (R Z5840 u48 48) u112 112),Z2002,Z2002⟩,⟨(R u117 Z2844 117),Z6781,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z543,(R Z4120 u79 79),Z7491,Z543⟩,⟨Z1375,(R (R Z5176 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2194,Z6062,Z2194,Z2194⟩,⟨(R u121 Z3038 121),Z6918,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z723,Z4326,(R Z7840 u116 116),Z723⟩,⟨(R u96 Z1537 96),(R (R Z5399 u48 48) u112 112),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u14 Z2358 14),Z6298,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3355,(R Z7055 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3632,Z7217,(R u4 Z153 4)⟩,⟨Z1090,Z4674,Z1090,Z1090⟩,⟨(R u117 Z1903 117),Z5693,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),Z6714,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3837,Z7385,(R Z329 u79 79)⟩,⟨Z1224,(R Z5033 u79 79),Z1224,Z1224⟩,⟨Z2023,Z5858,Z2023,Z2023⟩,⟨(R Z2908 u116 116),Z6818,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u68 Z581 68),Z4165,(R Z7576 u116 116),(R u68 Z581 68)⟩,⟨(R Z1419 u32 32),Z5223,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2226,(R Z6129 u74 74),Z2226,Z2226⟩,⟨(R (R (R Z3100 u116 116) u122 122) u128 128),Z6938,(R (R (R Z3100 u116 116) u122 122) u128 128),(R (R (R Z3100 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4396 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5448,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2420,Z6358,Z2420,Z2420⟩,⟨Z3424,(R Z7077 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3690,Z7251,(R u68 Z169 68)⟩,⟨Z1116,Z4702,Z1116,Z1116⟩,⟨Z1945,(R (R Z5734 u48 48) u112 112),Z1945,Z1945⟩,⟨(R u53 Z2758 53),(R Z6740 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3882,(R Z7421 u116 116),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R Z5053 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2066,Z5962,Z2066,Z2066⟩,⟨(R u121 Z2936 121),Z6866,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4225 u48 48) u112 112),Z7649,(R Z651 u79 79)⟩,⟨Z1444,Z5290,Z1444,Z1444⟩,⟨(R Z2267 u48 48),Z6193,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u64 Z3173 64),Z6960,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z917,(R (R Z4487 u48 48) u112 112),Z917,Z917⟩,⟨(R Z1734 u42 42),(R (R Z5493 u48 48) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6454,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3475,(R Z7123 u74 74),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3500,(R Z7133 u74 74),(R u1 Z10 1)⟩,⟨Z941,Z4499,Z941,Z941⟩,⟨(R u106 Z1746 106),Z5505,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2581,(R Z6486 u116 116),Z2581,Z2581⟩⟩,⟨⟨(R u68 Z174 68),Z3718,Z7269,(R u68 Z174 68)⟩,⟨Z1122,Z4718,Z1122,Z1122⟩,⟨Z1952,Z5749,Z1952,Z1952⟩,⟨(R u53 Z2763 53),(R Z6745 u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3890,Z7428,(R u68 Z373 68)⟩,⟨Z1296,Z5069,Z1296,Z1296⟩,⟨Z2079,Z5972,Z2079,Z2079⟩,⟨(R u121 Z2942 121),(R Z6879 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4234,Z7674,(R u14 Z657 14)⟩,⟨Z1472,(R (R Z5297 u48 48) u112 112),Z1472,Z1472⟩,⟨Z2276,Z6214,Z2276,Z2276⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z6980 u116 116),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,Z7176,(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z4616,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1808,(R (R Z5567 u48 48) u112 112),Z1808,Z1808⟩,⟨(R Z2661 u116 116),Z6554,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u14 Z230 14),Z3756,Z7303,(R u14 Z230 14)⟩,⟨Z1161,(R Z4932 u79 79),Z1161,Z1161⟩,⟨Z1972,(R (R Z5820 u48 48) u112 112),Z1972,Z1972⟩,⟨(R u53 Z2817 53),Z6767,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z493,(R (R (R Z4095 u48 48) u79 79) u112 112),(R Z7466 u116 116),Z493⟩,⟨Z1341,Z5113,Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z6034,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3011 57),Z6905,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4288 u48 48) u112 112),Z7759,(R u14 Z676 14)⟩,⟨(R u14 Z1510 14),(R (R Z5333 u48 48) u112 112),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2330,Z6270,Z2330,Z2330⟩,⟨Z3317,(R Z7038 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3583,Z7196,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4660 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),(R (R Z5680 u48 48) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),(R Z6646 u116 116),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z290,Z3800,Z7349,Z290⟩,⟨(R Z1208 u32 32),(R (R (R Z4995 u48 48) u79 79) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2008,(R (R Z5845 u48 48) u112 112),Z2008,Z2008⟩,⟨Z2859,Z6788,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z551 4),Z4132,Z7506,(R u4 Z551 4)⟩,⟨Z1381,Z5189,Z1381,Z1381⟩,⟨Z2210,Z6082,Z2210,Z2210⟩,⟨Z3052,Z6924,Z3052,Z3052⟩⟩,⟨⟨(R Z731 u31 31),(R (R Z4344 u48 48) u112 112),(R Z731 u31 31),(R Z731 u31 31)⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5407,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨(R u106 Z2391 106),Z6318,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3378,(R Z7062 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3642,Z7224,(R u4 Z158 4)⟩,⟨Z1100,Z4682,Z1100,Z1100⟩,⟨(R u117 Z1913 117),Z5704,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z6719,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3866,(R Z7393 u116 116),(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5039 u48 48) u79 79) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2028,Z5864,Z2028,Z2028⟩,⟨(R u57 Z2916 57),(R Z6827 u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z602 14),Z4175,Z7593,(R u14 Z602 14)⟩,⟨(R u96 Z1426 96),Z5252,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2234,(R Z6150 u74 74),Z2234,Z2234⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6943,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z888,Z4410,Z888,Z888⟩,⟨(R u96 Z1644 96),Z5473,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2441,Z6402,Z2441,Z2441⟩,⟨Z3451,(R Z7083 u74 74),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,(R Z7149 u74 74),(R u1 Z15 1)⟩,⟨Z966,Z4510,Z966,Z966⟩,⟨Z1761,Z5531,Z1761,Z1761⟩,⟨(R (R Z2607 u116 116) u122 122),Z6506,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z186 1),Z3726,Z7284,(R u1 Z186 1)⟩,⟨Z1126,Z4726,Z1126,Z1126⟩,⟨Z1959,Z5794,Z1959,Z1959⟩,⟨(R u117 Z2783 117),Z6750,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z384,(R Z4050 u79 79),Z7434,Z384⟩,⟨Z1305,Z5079,Z1305,Z1305⟩,⟨Z2083,Z5986,Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z6887 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z661 14),Z4242,(R Z7685 u116 116),(R u14 Z661 14)⟩,⟨(R u95 Z1476 95),Z5307,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R Z2293 u112 112),(R Z6226 u116 116),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u64 Z3219 64),Z6988,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3551,Z7181,(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z4626,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1816,(R (R Z5571 u48 48) u112 112),Z1816,Z1816⟩,⟨Z2668,(R Z6561 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u14 Z248 14),Z3780,Z7321,(R u14 Z248 14)⟩,⟨(R u95 Z1166 95),(R (R (R Z4945 u48 48) u79 79) u112 112),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨Z1976,Z5831,Z1976,Z1976⟩,⟨(R u53 Z2821 53),Z6773,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z514,(R Z4104 u79 79),Z7475,Z514⟩,⟨(R Z1366 u31 31),(R (R Z5158 u48 48) u112 112),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u106 Z2173 106),Z6042,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3015 57),Z6910,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z709,Z4302,Z7805,Z709⟩,⟨(R u14 Z1520 14),(R (R Z5356 u48 48) u112 112),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2344,Z6278,Z2344,Z2344⟩,⟨Z3335,(R Z7045 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3591,(R Z7200 u116 116),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4664 u48 48) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1859 68),Z5685,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),(R Z6666 u116 116),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z302,Z3806,Z7357,Z302⟩,⟨(R u96 Z1213 96),(R Z5008 u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2013,(R (R Z5849 u48 48) u112 112),Z2013,Z2013⟩,⟨(R u64 Z2877 64),Z6793,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4142,(R Z7520 u116 116),(R u4 Z560 4)⟩,⟨Z1387,(R (R Z5201 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2219,(R Z6102 u74 74),Z2219,Z2219⟩,⟨Z3068,Z6929,Z3068,Z3068⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z4362,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u96 (R u95 Z1586 95) 96),Z5416,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨Z2413,Z6334,Z2413,Z2413⟩,⟨Z3386,(R (R Z7066 u74 74) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3651,Z7234,(R u68 Z162 68)⟩,⟨Z1105,Z4690,Z1105,Z1105⟩,⟨Z1929,Z5721,Z1929,Z1929⟩,⟨(R u117 Z2750 117),(R Z6732 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3875,Z7400,(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),(R Z5043 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2052 u48 48),Z5868,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2921 57),Z6836,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z644,Z4184,Z7633,Z644⟩,⟨(R u96 Z1431 96),Z5264,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2238,(R (R Z6162 u74 74) u116 116),Z2238,Z2238⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6948,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z903,Z4416,Z903,Z903⟩,⟨(R u1 Z1663 1),Z5482,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6418,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3462,(R Z7107 u74 74),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,(R Z7159 u74 74),(R u65 Z21 65)⟩,⟨Z970,(R (R Z4528 u48 48) u112 112),Z970,Z970⟩,⟨Z1787,Z5553,Z1787,Z1787⟩,⟨Z2613,Z6537,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z208 65),Z3732,Z7294,(R u65 Z208 65)⟩,⟨Z1135,(R Z4907 u79 79),Z1135,Z1135⟩,⟨Z1964,(R (R Z5800 u48 48) u112 112),Z1964,Z1964⟩,⟨(R u117 Z2787 117),Z6756,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4058 u79 79),Z7441,(R u1 Z398 1)⟩,⟨Z1316,Z5087,Z1316,Z1316⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6002,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2953 57),(R Z6895 u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z665 14),Z4254,(R Z7695 u116 116),(R u14 Z665 14)⟩,⟨(R u95 Z1487 95),Z5312,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2319,Z6242,Z2319,Z2319⟩,⟨(R u95 Z3257 95),Z6997,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3570,Z7185,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z4644,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z5583,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2689,Z6610,Z2689,Z2689⟩⟩,⟨⟨Z270,Z3787,Z7332,Z270⟩,⟨(R u95 Z1175 95),(R (R (R Z4959 u48 48) u79 79) u112 112),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨Z1990,Z5836,Z1990,Z1990⟩,⟨(R u117 Z2835 117),(R Z6777 u116 116),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z535,(R Z4114 u79 79),Z7483,Z535⟩,⟨(R u95 Z1372 95),(R (R Z5172 u48 48) u112 112),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z6054,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u121 Z3029 121),Z6914,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z716,Z4312,Z7834,Z716⟩,⟨Z1531,(R (R Z5383 u48 48) u112 112),Z1531,Z1531⟩,⟨Z2348,Z6284,Z2348,Z2348⟩,⟨Z3351,(R Z7050 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3596,Z7211,(R u4 Z145 4)⟩,⟨Z1076,(R (R Z4668 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u53 Z1879 53),(R (R Z5690 u48 48) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),Z6692,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z317,Z3830,Z7374,Z317⟩,⟨Z1221,(R Z5025 u79 79),Z1221,Z1221⟩,⟨Z2020,Z5854,Z2020,Z2020⟩,⟨Z2901,Z6803,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4162 u48 48) u112 112),Z7561,(R u4 Z566 4)⟩,⟨Z1398,(R (R Z5215 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2223,(R Z6118 u74 74),Z2223,Z2223⟩,⟨Z3072,Z6934,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z843 65),Z4390,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u95 (R Z1605 u79 79) 95),Z5429,(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨Z2417,(R Z6342 u116 116),Z2417,Z2417⟩,⟨Z3417,(R Z7071 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3677,Z7241,(R u68 Z166 68)⟩,⟨Z1113,Z4697,Z1113,Z1113⟩,⟨Z1937,Z5730,Z1937,Z1937⟩,⟨(R u53 Z2754 53),(R Z6736 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3879,Z7411,(R u4 Z352 4)⟩,⟨(R u121 Z1276 121),(R Z5050 u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2059,Z5914,Z2059,Z2059⟩,⟨(R u57 Z2928 57),Z6845,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4194,Z7646,(R (R Z648 u78 78) u79 79)⟩,⟨Z1436,Z5283,Z1436,Z1436⟩,⟨Z2242,Z6176,Z2242,Z2242⟩,⟨(R u64 Z3170 64),Z6953,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z914,Z4482,Z914,Z914⟩,⟨Z1706,(R (R Z5490 u48 48) u112 112),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6442 u116 116),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3469,(R Z7115 u74 74),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,(R (R Z7168 u74 74) u116 116),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R (R Z4594 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1791,Z5562,Z1791,Z1791⟩,⟨Z2639,Z6545,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z218 65),Z3738,Z7299,(R u65 Z218 65)⟩,⟨(R Z1155 u31 31),(R Z4919 u79 79),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z1968,Z5813,Z1968,Z1968⟩,⟨(R u53 Z2807 53),(R Z6762 u116 116),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4080 u79 79),Z7450,(R u65 Z430 65)⟩,⟨(R (R Z1337 u74 74) u122 122),Z5103,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u121 Z2121 121),Z6018,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3001 57),Z6901,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4281,(R Z7730 u116 116),(R u14 Z669 14)⟩,⟨(R u14 Z1506 14),Z5324,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2323,Z6254,Z2323,Z2323⟩,⟨(R u64 Z3269 64),Z7028,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3578,Z7191,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4654 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1834 4),(R (R Z5656 u48 48) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),Z6630,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3793,Z7340,(R Z279 u78 78)⟩,⟨Z1186,(R Z4975 u79 79),Z1186,Z1186⟩,⟨Z2003,(R (R Z5841 u48 48) u112 112),Z2003,Z2003⟩,⟨(R u117 Z2845 117),Z6782,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z544 u79 79),Z4122,Z7494,(R Z544 u79 79)⟩,⟨Z1376,(R (R Z5177 u48 48) u112 112),Z1376,Z1376⟩,⟨Z2196,Z6069,Z2196,Z2196⟩,⟨(R u121 Z3039 121),Z6919,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z726 u31 31),Z4334,(R Z7844 u116 116),(R Z726 u31 31)⟩,⟨(R u96 Z1539 96),(R (R Z5400 u48 48) u112 112),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u14 Z2368 14),Z6302,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3357,(R Z7056 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,Z7219,(R u4 Z154 4)⟩,⟨Z1093,Z4676,Z1093,Z1093⟩,⟨(R u117 Z1905 117),Z5694,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2741 117),Z6715,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z330,Z3840,(R Z7386 u116 116),Z330⟩,⟨(R u96 Z1226 96),(R Z5035 u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2024,Z5859,Z2024,Z2024⟩,⟨(R Z2909 u128 128),Z6819,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4166,Z7578,(R u68 Z589 68)⟩,⟨(R Z1420 u32 32),(R (R Z5228 u48 48) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2228,(R Z6130 u74 74),Z2228,Z2228⟩,⟨(R (R Z3101 u122 122) u128 128),Z6939,(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨Z864,Z4398,Z864,Z864⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5449,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2421,Z6361,Z2421,Z2421⟩,⟨Z3425,(R Z7078 u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3691,Z7252,(R u68 Z170 68)⟩,⟨Z1118,Z4704,Z1118,Z1118⟩,⟨Z1946,(R (R Z5735 u48 48) u112 112),Z1946,Z1946⟩,⟨(R u53 Z2759 53),(R Z6741 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3883,Z7423,(R u68 Z366 68)⟩,⟨Z1282,(R Z5055 u79 79),Z1282,Z1282⟩,⟨Z2068,Z5965,Z2068,Z2068⟩,⟨(R u121 Z2937 121),Z6870,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4226 u48 48) u112 112),(R Z7650 u116 116),(R u14 Z653 14)⟩,⟨Z1447,(R (R Z5292 u48 48) u112 112),Z1447,Z1447⟩,⟨(R (R Z2268 u42 42) u48 48),Z6194,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3183,Z6961,Z3183,Z3183⟩⟩,⟨⟨Z924,(R (R Z4488 u48 48) u112 112),Z924,Z924⟩,⟨Z1735,Z5494,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6456,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,(R Z7124 u74 74),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3501,(R Z7134 u74 74),(R u1 Z11 1)⟩,⟨Z958,Z4502,Z958,Z958⟩,⟨(R u106 Z1749 106),Z5507,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2582,Z6493,Z2582,Z2582⟩⟩,⟨⟨Z175,Z3719,Z7275,Z175⟩,⟨Z1123,Z4719,Z1123,Z1123⟩,⟨Z1954,(R (R Z5789 u48 48) u112 112),Z1954,Z1954⟩,⟨(R u117 Z2780 117),(R (R Z6746 u74 74) u116 116),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3892,Z7430,(R u68 Z377 68)⟩,⟨Z1299,Z5072,Z1299,Z1299⟩,⟨(R Z2080 u112 112),Z5974,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2943 121),(R Z6884 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z658 14),Z4238,Z7675,(R u14 Z658 14)⟩,⟨(R Z1473 u31 31),Z5299,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2278,Z6218,Z2278,Z2278⟩,⟨(R Z3208 u128 128),Z6982,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,Z7177,(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R (R Z4621 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1813,(R (R Z5568 u48 48) u112 112),Z1813,Z1813⟩,⟨(R Z2662 u116 116),Z6557,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u14 Z237 14),Z3763,Z7304,(R u14 Z237 14)⟩,⟨(R u95 Z1163 95),(R Z4933 u79 79),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z1973,(R (R Z5821 u48 48) u112 112),Z1973,Z1973⟩,⟨(R u53 Z2818 53),Z6768,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z499,(R (R (R Z4096 u48 48) u79 79) u112 112),Z7468,Z499⟩,⟨Z1349,Z5114,Z1349,Z1349⟩,⟨(R u106 Z2163 106),Z6036,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3012 57),Z6906,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z677 14),Z4290,Z7763,(R u14 Z677 14)⟩,⟨(R u14 Z1517 14),Z5334,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2334,Z6272,Z2334,Z2334⟩,⟨Z3319,(R Z7041 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3585,Z7197,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4661 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),Z5681,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),Z6654,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z291,Z3801,Z7350,Z291⟩,⟨(R u96 Z1210 96),(R Z4998 u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2010,(R (R Z5846 u48 48) u112 112),Z2010,Z2010⟩,⟨(R u64 Z2868 64),Z6789,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4133,Z7509,(R u4 Z554 4)⟩,⟨(R u95 Z1384 95),Z5191,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2212,Z6090,Z2212,Z2212⟩,⟨(R u64 Z3059 64),Z6925,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z758,Z4346,Z758,Z758⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5411,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6322,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3382,(R Z7063 u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3644,(R Z7225 u116 116),(R u68 Z159 68)⟩,⟨Z1101,Z4683,Z1101,Z1101⟩,⟨(R u117 Z1914 117),Z5705,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),Z6721,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3868,(R Z7395 u116 116),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5040 u48 48) u79 79) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2029,Z5865,Z2029,Z2029⟩,⟨(R u57 Z2917 57),Z6829,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z603 14),Z4178,Z7594,(R u14 Z603 14)⟩,⟨(R u96 Z1427 96),Z5254,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2235,(R Z6154 u74 74),Z2235,Z2235⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6944 u116 116),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z895,Z4412,Z895,Z895⟩,⟨(R u96 Z1646 96),(R (R Z5474 u48 48) u112 112),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2444,Z6406,Z2444,Z2444⟩,⟨Z3454,(R Z7085 u74 74),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3527,(R (R Z7150 u74 74) u116 116),(R u1 Z17 1)⟩,⟨Z967,Z4512,Z967,Z967⟩,⟨Z1765,(R (R Z5535 u48 48) u112 112),Z1765,Z1765⟩,⟨(R (R Z2608 u116 116) u122 122),Z6510,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z202 65),Z3727,Z7287,(R u65 Z202 65)⟩,⟨Z1127,Z4730,Z1127,Z1127⟩,⟨Z1961,(R (R Z5796 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u117 Z2784 117),Z6751,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z387,(R Z4054 u79 79),Z7438,Z387⟩,⟨Z1310,Z5080,Z1310,Z1310⟩,⟨(R u57 Z2095 57),Z5989,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),(R Z6889 u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z662 14),Z4246,Z7692,(R u14 Z662 14)⟩,⟨Z1479,Z5308,Z1479,Z1479⟩,⟨Z2295,Z6234,Z2295,Z2295⟩,⟨(R Z3237 u31 31),Z6989,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,Z7182,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z4634,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,Z5573,Z1818,Z1818⟩,⟨Z2671,(R Z6562 u116 116),Z2671,Z2671⟩⟩,⟨⟨Z251,Z3782,Z7322,Z251⟩,⟨(R u95 Z1169 95),(R Z4948 u79 79),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z1977,Z5833,Z1977,Z1977⟩,⟨(R u53 Z2822 53),Z6774,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z515,(R Z4106 u79 79),Z7476,Z515⟩,⟨(R Z1367 u31 31),Z5163,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6044,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 Z3026 121),Z6911,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z710,Z4305,Z7812,Z710⟩,⟨(R u96 Z1527 96),Z5364,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2345,Z6280,Z2345,Z2345⟩,⟨Z3337,(R Z7046 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3593,Z7202,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4665 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),(R (R Z5687 u48 48) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),Z6678,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z303,Z3808,Z7358,Z303⟩,⟨(R u96 Z1216 96),(R Z5009 u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2014,(R (R Z5850 u48 48) u112 112),Z2014,Z2014⟩,⟨Z2878,Z6794,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z561 4),Z4157,Z7528,(R u4 Z561 4)⟩,⟨Z1391,Z5207,Z1391,Z1391⟩,⟨Z2220,(R Z6106 u74 74),Z2220,Z2220⟩,⟨(R u64 Z3069 64),(R Z6930 u116 116),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z4364,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u96 (R u95 Z1588 95) 96),Z5417,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2414,Z6336,Z2414,Z2414⟩,⟨Z3412,(R Z7068 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3671,Z7235,(R u68 Z163 68)⟩,⟨Z1107,Z4692,Z1107,Z1107⟩,⟨Z1931,Z5722,Z1931,Z1931⟩,⟨(R u117 Z2751 117),(R Z6733 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3876,Z7401,(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R Z5044 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2053,Z5869,Z2053,Z2053⟩,⟨(R u57 Z2922 57),Z6842,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z645,Z4186,(R Z7641 u116 116),Z645⟩,⟨(R u96 Z1432 96),Z5277,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2239,Z6170,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6949,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z908,Z4420,Z908,Z908⟩,⟨(R u65 Z1689 65),Z5486,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6422,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3464,(R Z7108 u74 74),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R Z7160 u74 74),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),Z4530,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,Z5555,Z1788,Z1788⟩,⟨Z2623,Z6538,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z212 65),Z3733,Z7295,(R u65 Z212 65)⟩,⟨(R Z1151 u31 31),(R Z4909 u79 79),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1965,(R (R Z5801 u48 48) u112 112),Z1965,Z1965⟩,⟨(R u117 Z2788 117),Z6759,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4060 u79 79),(R Z7442 u116 116),(R u65 Z424 65)⟩,⟨Z1319,Z5090,Z1319,Z1319⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6006,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2955 57),(R Z6897 u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z666 14),Z4258,Z7720,(R u14 Z666 14)⟩,⟨Z1498,Z5319,Z1498,Z1498⟩,⟨Z2320,Z6246,Z2320,Z2320⟩,⟨(R Z3258 u128 128),Z6998,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3574,(R Z7186 u116 116),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R (R Z4649 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u4 Z1828 4),Z5584,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2690,Z6614,Z2690,Z2690⟩⟩,⟨⟨(R Z275 u78 78),Z3789,Z7333,(R Z275 u78 78)⟩,⟨Z1178,(R Z4960 u79 79),Z1178,Z1178⟩,⟨Z1995,(R (R Z5838 u48 48) u112 112),Z1995,Z1995⟩,⟨(R u117 Z2836 117),Z6779,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4116 u79 79),(R Z7484 u116 116),(R Z540 u79 79)⟩,⟨(R u95 Z1373 95),(R (R Z5174 u48 48) u112 112),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),Z6058,(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R u121 Z3036 121),(R Z6915 u116 116),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z718,Z4314,Z7837,Z718⟩,⟨Z1533,(R (R Z5390 u48 48) u112 112),Z1533,Z1533⟩,⟨Z2356,(R Z6286 u116 116),Z2356,Z2356⟩,⟨Z3352,(R (R Z7051 u74 74) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3613,Z7212,(R u4 Z149 4)⟩,⟨Z1087,(R (R Z4670 u48 48) u112 112),Z1087,Z1087⟩,⟨(R u53 Z1885 53),(R (R Z5691 u48 48) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),(R Z6694 u116 116),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z323,Z3833,Z7380,Z323⟩,⟨(R u96 Z1222 96),(R (R (R Z5029 u48 48) u79 79) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2021,Z5855,Z2021,Z2021⟩,⟨(R (R Z2906 u116 116) u128 128),Z6808,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4163 u48 48) u112 112),Z7567,(R u68 Z577 68)⟩,⟨Z1403,Z5216,Z1403,Z1403⟩,⟨Z2224,(R Z6122 u74 74),Z2224,Z2224⟩,⟨Z3088,Z6935,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4393 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5446,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2418,Z6350,Z2418,Z2418⟩,⟨Z3420,(R Z7072 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3684,Z7244,(R u68 Z167 68)⟩,⟨Z1114,Z4698,Z1114,Z1114⟩,⟨Z1939,(R (R Z5732 u48 48) u112 112),Z1939,Z1939⟩,⟨(R u53 Z2755 53),(R Z6737 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3880,Z7412,(R u4 Z353 4)⟩,⟨(R u121 Z1277 121),(R Z5051 u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2060,Z5954,Z2060,Z2060⟩,⟨(R u57 Z2929 57),(R Z6846 u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4196,Z7647,(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1438 96),(R (R Z5285 u48 48) u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6178,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u64 Z3171 64),Z6955,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z915,(R (R Z4485 u48 48) u112 112),Z915,Z915⟩,⟨Z1712,(R (R Z5491 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6450,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3471,(R (R Z7116 u74 74) u116 116),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,(R (R Z7170 u74 74) u116 116),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R (R Z4596 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1802,Z5563,Z1802,Z1802⟩,⟨Z2658,Z6546,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z219 65),Z3739,Z7300,(R u65 Z219 65)⟩,⟨(R u95 Z1157 95),(R Z4923 u79 79),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨Z1969,(R (R Z5817 u48 48) u112 112),Z1969,Z1969⟩,⟨(R u53 Z2808 53),Z6764,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4092 u79 79),(R Z7451 u116 116),(R u65 Z431 65)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5106,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u121 Z2123 121),Z6020,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),Z6902,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z670 14),Z4282,Z7745,(R u14 Z670 14)⟩,⟨Z1507,Z5326,Z1507,Z1507⟩,⟨Z2325,Z6256,Z2325,Z2325⟩,⟨(R u64 Z3275 64),Z7031,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3579,Z7192,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4656 u48 48) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1836 4),Z5659,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),Z6634,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3794,(R Z7341 u116 116),(R Z280 u78 78)⟩,⟨(R Z1203 u32 32),(R Z4976 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2004,(R (R Z5842 u48 48) u112 112),Z2004,Z2004⟩,⟨(R u117 Z2846 117),Z6783,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z545 u79 79),Z4125,Z7501,(R Z545 u79 79)⟩,⟨Z1377,Z5182,Z1377,Z1377⟩,⟨Z2198,Z6070,Z2198,Z2198⟩,⟨(R u121 Z3040 121),Z6920,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z728 u31 31),Z4338,(R Z7846 u116 116),(R Z728 u31 31)⟩,⟨(R u96 Z1541 96),(R (R Z5401 u48 48) u112 112),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u106 Z2379 106),Z6306,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3359,(R Z7057 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3637,Z7220,(R u4 Z155 4)⟩,⟨Z1097,Z4678,Z1097,Z1097⟩,⟨(R u117 Z1907 117),Z5697,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),Z6716,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3841,Z7389,(R Z332 u79 79)⟩,⟨(R u96 Z1228 96),(R (R (R Z5036 u48 48) u79 79) u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2025,Z5860,Z2025,Z2025⟩,⟨(R (R Z2910 u116 116) u128 128),Z6823,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4167,(R Z7586 u116 116),(R u68 Z590 68)⟩,⟨(R u96 Z1421 96),Z5233,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2230,(R Z6138 u74 74),Z2230,Z2230⟩,⟨(R (R Z3102 u116 116) u122 122),Z6940,(R (R Z3102 u116 116) u122 122),(R (R Z3102 u116 116) u122 122)⟩⟩,⟨⟨Z882,Z4402,Z882,Z882⟩,⟨(R u96 (R u95 Z1638 95) 96),Z5450,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R Z2423 u48 48),Z6362,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3427,(R Z7079 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3692,Z7253,(R u68 Z171 68)⟩,⟨Z1119,Z4706,Z1119,Z1119⟩,⟨Z1948,(R (R Z5736 u48 48) u112 112),Z1948,Z1948⟩,⟨(R u53 Z2760 53),(R Z6742 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3884,Z7424,(R u68 Z367 68)⟩,⟨Z1288,Z5057,Z1288,Z1288⟩,⟨Z2072,Z5966,Z2072,Z2072⟩,⟨(R u121 Z2938 121),Z6871,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4227 u48 48) u112 112),Z7660,(R u14 Z654 14)⟩,⟨(R Z1469 u31 31),(R (R Z5294 u48 48) u112 112),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u106 Z2270 106),Z6202,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3204,Z6972,Z3204,Z3204⟩⟩,⟨⟨Z935,Z4490,Z935,Z935⟩,⟨(R Z1736 u42 42),Z5495,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6462,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,(R Z7125 u74 74),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37307 ok37307)
