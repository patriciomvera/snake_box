import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s37599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 7674728318260832927758) (lf 57349)) (node (lf 89464347826477860678582308) (lf 1144030862041055267) (lf 9445777898717966041138) (lf 89464347826477860678582308)) (node (lf 59928820162629) (lf 1117009263874179116) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 950360688390766642) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110512261177481) (lf 3473761) (lf 6494001601647080685604) (lf 110512261177481)) (node (lf 16040386703) (lf 1116971880478621712) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353743) (lf 1080976068271767610) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 6272559592575707807752) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957257) (lf 1080971122617221136) (lf 9003074047650059616292) (lf 5435957257)) (node (lf 135802505339063) (lf 918821190502924318) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120967257) (lf 8855365009061525962828) (lf 8120967257) (lf 8120967257)) (node (lf 16577880247) (lf 9445831918823750402056) (lf 16577880247) (lf 16577880247))) (node (node (lf 4228112399) (lf 954870335600754742) (lf 9445777894319919530026) (lf 4228112399)) (node (lf 55531042086981) (lf 1008898681950699560) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 140751649374220) (lf 1990887) (lf 1990887)) (node (lf 70927023743073) (lf 1044931877552914444) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1335443) (lf 3350935) (lf 9002749779680795328532) (lf 1335443)) (node (lf 128104447385737) (lf 1144050657881211000) (lf 9445777902016500924472) (lf 128104447385737)) (node (lf 1695823) (lf 918834384642506806) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 1062972119954849848) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652990688889487364) (lf 3211631) (lf 8707628904894762926116) (lf 9887652990688889487364)) (node (lf 62126769446953) (lf 7600977371862391160848) (lf 62126769446953) (lf 62126769446953)) (node (lf 8855446076609906966672) (lf 927851479636181056) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 141303419363561) (lf 9002749773083725561864) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013707411) (lf 918823944785068062) (lf 9445534697741017825318) (lf 12013707411)) (node (lf 66524816023607) (lf 7600959365160463040542) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007699) (lf 9150593980134220103758) (lf 1007699) (lf 1007699)) (node (lf 136905775554745) (lf 765693303332175884) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1351843) (lf 139648916504634) (lf 7674674293757002055728) (lf 1351843)) (node (lf 1630279) (lf 8855392010868080934952) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1004400584444756004) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 1062950674377408524) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3490121) (lf 7231916391796985692180) (lf 13221798021)) (node (lf 10994736881380117200906) (lf 756683906530738192) (lf 9445669822222513602628) (lf 10994736881380117200906)) (node (lf 8781650092566125297806) (lf 9150503894947532996662) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177963) (lf 1044951125986181200) (lf 16175177963) (lf 16175177963))) (node (node (lf 87420906365063) (lf 3506553) (lf 7231925407792333471780) (lf 87420906365063)) (node (lf 100067571941522) (lf 9150666003643397701648) (lf 100067571941522) (lf 100067571941522)) (node (lf 134704470204565) (lf 1144027563506122816) (lf 134704470204565) (lf 134704470204565)) (node (lf 8892402629997261095088) (lf 7010555456314998652936) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1302679) (lf 107213658521640) (lf 6789194546121779052586) (lf 1302679)) (node (lf 1564735) (lf 8855392005370522796062) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 1004392885984198664) (lf 6510321749) (lf 6510321749)) (node (lf 2056315) (lf 882795691481792524) (lf 2056315) (lf 2056315))) (node (node (lf 10846928731713944436742) (lf 139648916504640) (lf 8560226095687728234544) (lf 10846928731713944436742)) (node (lf 99135164195684672269221896) (lf 112155286781996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 950352991003951142) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 1062977062656868364) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205138888510980100) (lf 3473749) (lf 9002839851673342902292) (lf 9740205138888510980100)) (node (lf 11879669903) (lf 1080943082922672144) (lf 9003074085033454960744) (lf 11879669903)) (node (lf 44535388905489) (lf 113254932676666) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192058063) (lf 765686706262343688) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1140973581) (lf 107212047745040) (lf 8560145024297365651492) (lf 1140973581)) (node (lf 1387172460663029780) (lf 918821190502809630) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 2023641) (lf 7822347338732888768584) (lf 2023641) (lf 2023641)) (node (lf 13724918087124272316500) (lf 9445561702846107680776) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 118757323341960) (lf 116559171977260) (lf 8560118005998136262698) (lf 118757323341960)) (node (lf 139650796011678) (lf 1008898681950535720) (lf 139650796011678) (lf 139650796011678)) (node (lf 106390194929471084095537232) (lf 122606955347980) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70927023726655) (lf 792726996127137804) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 31339370061863) (lf 1008918479804039244) (lf 8781478939281100046386) (lf 31339370061863)) (node (lf 7969930299079227113608) (lf 954873077803057196) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129454243881) (lf 1004400585250062384) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195173) (lf 8560027918612425900046) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 9002947934765865107470) (lf 1106053)) (node (lf 92919941079177) (lf 1080987066810892384) (lf 9445831941913494585394) (lf 92919941079177)) (node (lf 100344827939109294114947140) (lf 1144037459110920236) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 950373882530496562) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739467) (lf 3162467) (lf 7674593222366639472676) (lf 1006739467)) (node (lf 1071953479747289230) (lf 927820693310537744) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132505178579145) (lf 1008919572671742010) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695761) (lf 8707529810309797806088) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114908697059465) (lf 1144021517400522768) (lf 9445831934216913190948) (lf 114908697059465)) (node (lf 105015642841239) (lf 1080950779504181278) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 9150539935839179931724) (lf 16711885013) (lf 16711885013)) (node (lf 9372063017957968363702) (lf 765690004797243404) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 999903581552459918) (lf 1080971125167358006) (lf 9445804915917683802154) (lf 999903581552459918)) (node (lf 117111747322053) (lf 7527172394363048755240) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 1004392886789505044) (lf 1925315) (lf 1925315)) (node (lf 70926621089857) (lf 1153018270220419084) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 872488965) (lf 3473729) (lf 9445480644649884631060) (lf 872488965)) (node (lf 128105521160329) (lf 711647909854298128) (lf 9445831945212029468728) (lf 128105521160329)) (node (lf 100948774286038799349235726) (lf 1080963973643763766) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 1153037515432656952) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797121270329483268) (lf 3375473) (lf 6567833613938326896676) (lf 9887797121270329483268)) (node (lf 11216124826914660876304) (lf 9371864802941729341456) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 696403) (lf 1117002666804314176) (lf 696403) (lf 696403)) (node (lf 141303419347177) (lf 7010510420318724866056) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 954870333990141982) (lf 9445561719338782097446) (lf 1220629)) (node (lf 8120639529) (lf 9150485867354883948574) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608356753915930) (lf 8855446078252865290324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956283625) (lf 882786895388639244) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1351717) (lf 112161125400640) (lf 9002839867066505691184) (lf 1351717)) (node (lf 15503794375) (lf 9371954888128416448552) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 1004407181514620964) (lf 6778560549) (lf 6778560549)) (node (lf 3252619) (lf 1062953972912341004) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 8781442893991406600212) (lf 2617368583)) (node (lf 26941055131661) (lf 8264898028930557345808) (lf 9003074065242245660740) (lf 26941055131661)) (node (lf 44535523156041) (lf 9150512902146787754038) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175177933) (lf 1153037517043269712) (lf 16175177933) (lf 16175177933))) (node (node (lf 113810124972175) (lf 3416479) (lf 8781451909986754379812) (lf 113810124972175)) (node (lf 3825623077) (lf 756691602709479454) (lf 3825623077) (lf 3825623077)) (node (lf 1098995421161226388) (lf 1144030862041055296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1990771) (lf 8781442887394336833544) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 1116985077504344104) (lf 8560081977201117233194) (lf 12282159251)) (node (lf 35738356211743) (lf 9150593953745941037086) (lf 35738356211743) (lf 35738356211743)) (node (lf 778319) (lf 950367282642059272) (lf 778319) (lf 778319)) (node (lf 2056435) (lf 1071946878649925644) (lf 2056435) (lf 2056435))) (node (node (lf 10847144912192639614982) (lf 927851487487967304) (lf 9445669811227397324848) (lf 10847144912192639614982)) (node (lf 110514274869385) (lf 136347495383084) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 950356289807319082) (lf 7449927719) (lf 7449927719)) (node (lf 3244303) (lf 1099008059235991564) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205152083120300036) (lf 3424599) (lf 8707745989688981749780) (lf 9740205152083120300036)) (node (lf 16040468647) (lf 819734301314039824) (lf 9445831973799331790956) (lf 16040468647)) (node (lf 62128917192777) (lf 136347495432250) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 855758700151930888) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175854089) (lf 107212047859728) (lf 9445588739837034741796) (lf 26939175854089)) (node (lf 31339772796967) (lf 1080950779504066590) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728663) (lf 9371873840927309676616) (lf 1728663) (lf 1728663)) (node (lf 16712114389) (lf 7674728314962298044424) (lf 16712114389) (lf 16712114389))) (node (node (lf 118759605043336) (lf 131952334995500) (lf 7674701312056231444522) (lf 118759605043336)) (node (lf 8657575999) (lf 819747495453573160) (lf 8657575999) (lf 8657575999)) (node (lf 140752589668568) (lf 122607492284428) (lf 140752589668568) (lf 140752589668568)) (node (lf 115457138711701987074490430) (lf 882798990016725004) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57728185999399) (lf 1144026466477916236) (lf 7674701316454277955634) (lf 57728185999399)) (node (lf 8560262142083443753096) (lf 1144024264971190316) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 950367285326413872) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211559) (lf 6494019603950962294798) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 6272631656766815633428) (lf 1597573)) (node (lf 128104984289447) (lf 1117015865977405536) (lf 9002866893062316474424) (lf 128104984289447)) (node (lf 130306155323595) (lf 100059853570102) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150666052579048063176) (lf 1099000916571226162) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476787339) (lf 3178857) (lf 9445480653445977653284) (lf 11476787339)) (node (lf 1450033) (lf 1116971880478670864) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 1144030862041055290) (lf 132505178579089) (lf 132505178579089)) (node (lf 70926084153393) (lf 6272631650169745866760) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 114358941237384) (lf 107212987269150) (lf 9445498668943998795814) (lf 114358941237384)) (node (lf 9076626847213796245654) (lf 918821190502973470) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843417) (lf 9371954907919625748556) (lf 1843417) (lf 1843417)) (node (lf 66528306077753) (lf 882783596853706764) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6509813777) (lf 13086752826) (lf 7674647272159237783600) (lf 6509813777)) (node (lf 117111478853765) (lf 9371846801737359360040) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 950363984912433172) (lf 1597603) (lf 1597603)) (node (lf 17249067249) (lf 1044932977064558604) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 7231889370199221420052) (lf 4630618117)) (node (lf 8560118005452542083208) (lf 7600770206279531741200) (lf 8707800055974254477374) (lf 8560118005452542083208)) (node (lf 114912858300615) (lf 7822320307239519846454) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943787) (lf 1062972120357503038) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789794823) (lf 3506545) (lf 7674638258362913259556) (lf 43432789794823)) (node (lf 16174686377) (lf 9150512881256066826256) (lf 16174686377) (lf 16174686377)) (node (lf 1990867) (lf 1008918473160097856) (lf 1990867) (lf 1990867)) (node (lf 141303419347121) (lf 6494019600652427411464) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14295408787) (lf 1080971123556745246) (lf 8707745999584586399782) (lf 14295408787)) (node (lf 16711622839) (lf 8855355976573503766558) (lf 16711622839) (lf 16711622839)) (node (lf 1826971) (lf 9372026969911710318676) (lf 1826971) (lf 1826971)) (node (lf 141303956185273) (lf 1098959680723648524) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88255274378863047984037892) (lf 116559171977280) (lf 8707718983484380266544) (lf 88255274378863047984037892)) (node (lf 15503777927) (lf 100059853537324) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 1044957720103157796) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 1062957271447273484) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 7010564470111323176980) (lf 13355835527)) (node (lf 59926403964941) (lf 819734300642869264) (lf 8781695128555888640080) (lf 59926403964941)) (node (lf 53331750412361) (lf 8855446061760190873654) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856929871) (lf 1099008066416705644) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13892706443) (lf 3441023) (lf 7674674287159932289060) (lf 13892706443)) (node (lf 7852154917) (lf 8264898036627138740254) (lf 7852154917) (lf 7852154917)) (node (lf 778263) (lf 1117024657037197376) (lf 778263) (lf 778263)) (node (lf 16577880243) (lf 8707664918298619166728) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659209) (lf 10939220012) (lf 9445525692740786323498) (lf 10134659209)) (node (lf 69823216705591) (lf 9372062969021915398174) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827023) (lf 116008006303756) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 792724797103849484) (lf 2105595) (lf 2105595))) (node (node (lf 12282290311) (lf 1080973872671359048) (lf 8781713125362212110384) (lf 12282290311)) (node (lf 128107132035269) (lf 113254932676652) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 950367284923760682) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 1153055653616320524) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13490004103) (lf 3391835) (lf 8707908119275567382548) (lf 13490004103)) (node (lf 12819194023) (lf 9150404794865009737744) (lf 12819194023) (lf 12819194023)) (node (lf 101553901283135817486237712) (lf 954873077803057210) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9372026984762366017742) (lf 1098953083653816328) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44533509398543) (lf 918841536031588368) (lf 8560226089090658467876) (lf 44533509398543)) (node (lf 93696104730989123407855654) (lf 819741997895434270) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023623) (lf 8855446071655795523656) (lf 2023623) (lf 2023623)) (node (lf 8523817079) (lf 8707800026287440527368) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269907) (lf 139648916504620) (lf 9002866885365735079978) (lf 1269907)) (node (lf 11806492703664705568816) (lf 918826688061063208) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 876647) (lf 122608297689100) (lf 876647) (lf 876647)) (node (lf 9445881521099733975230) (lf 1071950177184858124) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727649128485) (lf 1080977173353726030) (lf 8560172053591711318066) (lf 57727649128485)) (node (lf 15772262603) (lf 1117004865827602476) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487591464) (lf 1044951123838697520) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457321) (lf 7231916388498450808846) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 7010501419716539875348) (lf 1597575)) (node (lf 97318121808009) (lf 1117024662070427760) (lf 9002947957855609290808) (lf 97318121808009)) (node (lf 114362968260804) (lf 1080963973643714614) (lf 114362968260804) (lf 114362968260804)) (node (lf 9150666052579047833768) (lf 1004407182856798264) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 909820593553129611) (lf 3178861) (lf 7010528450110397169700) (lf 909820593553129611)) (node (lf 35737416605713) (lf 7822320286348798918672) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353681) (lf 1117024657037197370) (lf 132506252353681) (lf 132506252353681)) (node (lf 111225898279994892218925104) (lf 7010501413119470108680) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 114361021636744) (lf 107212987383838) (lf 8560081975002093977638) (lf 114361021636744)) (node (lf 4362543159) (lf 1080950779504230430) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 8265096221399022469198) (lf 761931) (lf 761931)) (node (lf 113643749955258445950812216) (lf 1098956382188716044) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 303139) (lf 123156241842234) (lf 9002812845468741419056) (lf 303139)) (node (lf 7822338331541218279556) (lf 9150503887250951602216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 1004396186398179364) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 855785088431357964) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074084997) (lf 3375433) (lf 9445498659048394145812) (lf 11074084997)) (node (lf 58827831877675) (lf 9150296708473952649232) (lf 9445831948510564352062) (lf 58827831877675)) (node (lf 131405532717199) (lf 9371846809433940754486) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722466349) (lf 1044951125180874820) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961593097067841052678) (lf 3408249) (lf 9002803831672416895012) (lf 9961593097067841052678)) (node (lf 1466419) (lf 9371900831738748370960) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 954876376337989696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132506789224625) (lf 8707628889501600137224) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14295408773) (lf 1144021518340046878) (lf 9003074048749571244070) (lf 14295408773)) (node (lf 11584834533905444192282) (lf 8855364983772758523934) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2056395) (lf 9372063005305799114848) (lf 2056395) (lf 2056395)) (node (lf 9445854497302812229816) (lf 792723697592205324) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1026913085091496068) (lf 131952334995520) (lf 8707746005082144538672) (lf 1026913085091496068)) (node (lf 44535120437257) (lf 1080963973643681836) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 1098994318561935396) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 1062963868517138444) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3244369) (lf 9445534687845413175316) (lf 1122313)) (node (lf 59926403915789) (lf 918813493921415184) (lf 9003074071839315427408) (lf 59926403915789)) (node (lf 53331750412305) (lf 9372026953419035902006) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503521126143666995278) (lf 1153055659991761012) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13892837519) (lf 123158389325859) (lf 9002839860469435924516) (lf 13892837519)) (node (lf 7852204053) (lf 819741997224263710) (lf 7852204053) (lf 7852204053)) (node (lf 103367511432038938879508502) (lf 7822338331533634011208) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121131123) (lf 7674674271766769500168) (lf 8121131123) (lf 8121131123))) (node (node (lf 14563844233) (lf 109964249595948) (lf 8707664936990316838954) (lf 14563844233)) (node (lf 12819292319) (lf 900812289283031080) (lf 12819292319) (lf 12819292319)) (node (lf 6510321745) (lf 116009482878988) (lf 6510321745) (lf 6510321745)) (node (lf 2105581) (lf 1062940778772611084) (lf 2105581) (lf 2105581))) (node (node (lf 26940786663461) (lf 927853686511222860) (lf 7010591508201761865778) (lf 26940786663461)) (node (lf 128107668971721) (lf 136347495432236) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 1098994318964588586) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 6493992582353198022670) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13490004101) (lf 3318163) (lf 9003074038853966594068) (lf 13490004101)) (node (lf 16040583339) (lf 927820693310488592) (lf 16040583339) (lf 16040583339)) (node (lf 114912858316945) (lf 1144024264971190330) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946257) (lf 7674485120582419595272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3288473613) (lf 954870333050617872) (lf 8707908128071660404772) (lf 3288473613)) (node (lf 101717107957927) (lf 9150404802561591132190) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288981) (lf 9372026963314640552008) (lf 6510288981) (lf 6510288981)) (node (lf 17114800375) (lf 8781713103371979554824) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269909) (lf 107214598045750) (lf 9445615764733333897258) (lf 1269909)) (node (lf 1630403) (lf 900812289283194920) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 129756532932620) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 828759092217905164) (lf 2105473) (lf 2105473))) (node (node (lf 31339370061833) (lf 1008922877850550356) (lf 9445669812326908952626) (lf 31339370061833)) (node (lf 15772246155) (lf 1080977167783411756) (lf 15772246155) (lf 15772246155)) (node (lf 132506789404841) (lf 1098994319367241776) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326251) (lf 8707664921597154050062) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 8707745986390446866446) (lf 90117)) (node (lf 89464347826477860678565896) (lf 1144030862041055299) (lf 8781713126461723738162) (lf 89464347826477860678565896)) (node (lf 44535388872717) (lf 1144030862041055276) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 1004403883919212594) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13490266249) (lf 3490145) (lf 6567788577942053109796) (lf 13490266249)) (node (lf 16040583311) (lf 1143993478645497872) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573265) (lf 1117004865827602490) (lf 123709085573265) (lf 123709085573265)) (node (lf 70926084202577) (lf 6493920521460625080328) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 44533509398537) (lf 1116982327450206224) (lf 9445795905419894161444) (lf 44533509398537)) (node (lf 101717107859607) (lf 927828389891883038) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 9150512914241415659596) (lf 8120901705) (lf 8120901705)) (node (lf 17114783975) (lf 666610811518697484) (lf 17114783975) (lf 17114783975))) (node (node (lf 86441664369572064459407374) (lf 1008906383028650038) (lf 8781713122063677227050) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 1080956277062369320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 140752454680588) (lf 1892547) (lf 1892547)) (node (lf 70927023743041) (lf 1062946276330831884) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1597587) (lf 3375425) (lf 9445471637450629873684) (lf 1597587)) (node (lf 101716705222793) (lf 6198817656675055681552) (lf 8781713129760258621496) (lf 101716705222793)) (node (lf 61028331806735) (lf 927841584031465526) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960491) (lf 1071979319209607224) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887797105876965343236) (lf 3244399) (lf 8781415881189735350308) (lf 9887797105876965343236)) (node (lf 62125695639569) (lf 7822338300747308433424) (lf 62125695639569) (lf 62125695639569)) (node (lf 8855446076609906933904) (lf 954873077803057216) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192074417) (lf 9445471630853560107016) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 918841536971112478) (lf 7010591501604692099110) (lf 12013723795)) (node (lf 66524279136297) (lf 7822320294045380313118) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007691) (lf 9371954909019137376334) (lf 1007691) (lf 1007691)) (node (lf 141303956300009) (lf 792714901499052044) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1368227) (lf 139651063988282) (lf 8560118009296671146032) (lf 1368227)) (node (lf 5302198343) (lf 9371900844932887904296) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 950360687451242532) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 1098979471933243404) (lf 3187075) (lf 3187075)))) (node (node (node (lf 882795696851320965) (lf 3375437) (lf 7674638249566820237332) (lf 882795696851320965)) (node (lf 15771984011) (lf 7527028265980833103888) (lf 8707908145663846449220) (lf 15771984011)) (node (lf 8781650092566125265038) (lf 9371864823832450269238) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726093) (lf 1062965524495695952) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731956871) (lf 3539321) (lf 7674647265562168016932) (lf 9731956871)) (node (lf 133053122240674) (lf 9372026932528314974224) (lf 133053122240674) (lf 133053122240674)) (node (lf 1098997070630109380) (lf 1008922871206674496) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445818464107209818288) (lf 7674638242969750470664) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1237127) (lf 918841537642201128) (lf 7010555475006696325162) (lf 1237127)) (node (lf 35738356244535) (lf 9150539910550412492830) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 1004393985495842824) (lf 6510321741) (lf 6510321741)) (node (lf 8523833403) (lf 936838887815544844) (lf 8523833403) (lf 8523833403))) (node (node (lf 10847144912192706764834) (lf 139651063988288) (lf 8707800048277673082928) (lf 10847144912192706764834)) (node (lf 99135754527527676485877768) (lf 113254932627500) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 1004399485067329574) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 1099005860212703244) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605864921497911300) (lf 3490133) (lf 9445561709443177447444) (lf 79791760605864921497911300)) (node (lf 16040468651) (lf 1116971880478507024) (lf 9445795942803289505896) (lf 16040468651)) (node (lf 62128917192781) (lf 116553870213178) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 792708304429219848) (lf 16175194343) (lf 16175194343))) (node (node (lf 26939175854093) (lf 819744752043212816) (lf 8707718976887310499876) (lf 26939175854093)) (node (lf 1387172460662915092) (lf 927828389891768350) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1777815) (lf 8265069196502723313736) (lf 1777815) (lf 1777815)) (node (lf 16712114419) (lf 7674701293364533772296) (lf 16712114419) (lf 16712114419))) (node (node (lf 118759605059732) (lf 116561319460908) (lf 8707691958588081111082) (lf 118759605059732)) (node (lf 4362592313) (lf 1080956277062205480) (lf 4362592313) (lf 4362592313)) (node (lf 141302345441489) (lf 116010288283660) (lf 141302345441489) (lf 141302345441489)) (node (lf 115457138711704186634747998) (lf 801734195516096524) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 26940786663433) (lf 1080976071694614604) (lf 9002839868166017318962) (lf 26940786663433)) (node (lf 8560226109437932765320) (lf 1008916274136809516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 950360688256548912) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227941) (lf 8707601871202370748430) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 9003074035555431710734) (lf 1138821)) (node (lf 128104447402149) (lf 1080987063388209219) (lf 7674701319752812838968) (lf 128104447402149)) (node (lf 100344237589254090412032012) (lf 1117024657037197356) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803241) (lf 1062965522482430002) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2885787659) (lf 3195235) (lf 8560036937906308562980) (lf 2885787659)) (node (lf 1071961176731369614) (lf 954842291477413904) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912724066449) (lf 1117005965339246650) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129722695729) (lf 9002677715489687502856) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114910844559503) (lf 756694358199435294) (lf 6494019617145101828134) (lf 114910844559503)) (node (lf 7010591510958326464662) (lf 1116979577060016158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777877) (lf 9371900864724097204300) (lf 1777877) (lf 1777877)) (node (lf 2039929) (lf 792711602964119564) (lf 2039929) (lf 2039929))) (node (node (lf 999903581552427150) (lf 1116999922186387510) (lf 9445831937515448074282) (lf 999903581552427150)) (node (lf 125907840344261) (lf 7822320299542938452008) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 950352989795991572) (lf 1925283) (lf 1925283)) (node (lf 70926620958785) (lf 828760191729549324) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 6494019607249497178132) (lf 1409359877)) (node (lf 6789194545579406164104) (lf 711647910256951312) (lf 8560172060188781084734) (lf 6789194545579406164104)) (node (lf 100949364644900102929465358) (lf 1116992771199598646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 1153044112502423608) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3441009) (lf 6789194542823244169252) (lf 1171471)) (node (lf 11216124835161333661712) (lf 7822347307946563190800) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 679955) (lf 1144024264971190336) (lf 679955) (lf 679955)) (node (lf 132507057856721) (lf 7674593206973476683784) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5704425491) (lf 1008895937332641822) (lf 7674701309857208188966) (lf 5704425491)) (node (lf 66524816023593) (lf 9371846796239801221150) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827027) (lf 9150593983432754987092) (lf 1827027) (lf 1827027)) (node (lf 141303956283577) (lf 936830091722391564) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3020234789) (lf 112163272884288) (lf 9445561724836340236336) (lf 3020234789)) (node (lf 13490512007) (lf 9150666016837537234984) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 950373881590972452) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 1071961172301299724) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 9002803822876323872788) (lf 9597689991)) (node (lf 59926672416811) (lf 8855193839290336739344) (lf 9445795923012080205892) (lf 59926672416811)) (node (lf 53331750412365) (lf 8265096208204882935862) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 1062977069569114216) (lf 15906676941) (lf 15906676941))) (node (node (lf 13892722831) (lf 3359103) (lf 9002812838871671652388) (lf 13892722831)) (node (lf 3825623061) (lf 756691603112132638) (lf 3825623061) (lf 3825623061)) (node (lf 729159) (lf 1080987063388209216) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 9002803816279254106120) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546503) (lf 1116999921246863400) (lf 8707655929791062081578) (lf 10671546503)) (node (lf 69823350956087) (lf 9371954882630858309662) (lf 69823350956087) (lf 69823350956087)) (node (lf 1040479) (lf 950373879711924232) (lf 1040479) (lf 1040479)) (node (lf 2056427) (lf 1098968476816801804) (lf 2056427) (lf 2056427))) (node (node (lf 12282306727) (lf 954873085252239432) (lf 8707908134668730171440) (lf 12282306727)) (node (lf 128107132035271) (lf 139646432919596) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 1004399485335765034) (lf 16040927463) (lf 16040927463)) (node (lf 3293455) (lf 1153051255569743884) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9731907719) (lf 3473751) (lf 9445615752638705991700) (lf 9731907719)) (node (lf 12819243151) (lf 7822239221555506102288) (lf 12819243151) (lf 12819243151)) (node (lf 53331750363153) (lf 139646432968762) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718443) (lf 936823494652559368) (lf 17114718443) (lf 17114718443))) (node (node (lf 44531361898505) (lf 89619861864464) (lf 8560172045895129923620) (lf 44531361898505)) (node (lf 34638441930791) (lf 1116979577059901470) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827015) (lf 8265096218100487585864) (lf 1827015) (lf 1827015)) (node (lf 16443547861) (lf 8560172030501967134728) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269787) (lf 131954482479148) (lf 8560145027595900534826) (lf 1269787)) (node (lf 4362543153) (lf 8264961092519480180776) (lf 4362543153) (lf 4362543153)) (node (lf 140752589668560) (lf 116010825220108) (lf 140752589668560) (lf 140752589668560)) (node (lf 115457101795695841518534718) (lf 936842186350477324) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727112241161) (lf 1144026468625399884) (lf 8707718984583891894322) (lf 57727112241161)) (node (lf 1663051) (lf 954875276826345516) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 1004410480854859824) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227943) (lf 6789167509130851991566) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 6493992585651732906004) (lf 1138823)) (node (lf 128105521160359) (lf 1144037461594194016) (lf 9445588750832151019576) (lf 128105521160359)) (node (lf 130305886871749) (lf 918834384642457654) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579048063144) (lf 1153037515030003762) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624270987) (lf 3211625) (lf 6494019616045590200356) (lf 13624270987)) (node (lf 35737416605737) (lf 1143993478645547024) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353737) (lf 1080987063388209210) (lf 132506252353737) (lf 132506252353737)) (node (lf 111225898279995991999184976) (lf 6493992579054663139336) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 936845489248256136) (lf 819744752982736926) (lf 6567833615037838524454) (lf 936845489248256136)) (node (lf 9076653869361651826838) (lf 927828389891932190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885001) (lf 9150666036628746534988) (lf 16711885001) (lf 16711885001)) (node (lf 70926621024313) (lf 936826793187459084) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 6510092319) (lf 109962102112314) (lf 8560090987698906873904) (lf 6510092319)) (node (lf 125908377247941) (lf 7822338313941447966760) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 950350791846445092) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249067233) (lf 1062947375842476044) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 8560054943508725055508) (lf 4630683653)) (node (lf 8560118009301034123400) (lf 7822131135164449013776) (lf 8707908142365311565886) (lf 8560118009301034123400)) (node (lf 131405666967755) (lf 8265042165009354391606) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 1071972722542493758) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961376916589078724614) (lf 3178869) (lf 8560081973902582349860) (lf 9961376916589078724614)) (node (lf 16174686353) (lf 8265096187314162008080) (lf 16174686353) (lf 16174686353)) (node (lf 1728659) (lf 1080976068271767616) (lf 1728659) (lf 1728659)) (node (lf 132507057660081) (lf 6567806576947399835656) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220741) (lf 1116982328389730334) (lf 8560226090190170095654) (lf 1220741)) (node (lf 16711622825) (lf 9150503881753393463326) (lf 16711622825) (lf 16711622825)) (node (lf 1728715) (lf 9372062998708729348180) (lf 1728715) (lf 1728715)) (node (lf 136904835801273) (lf 1153002877057400844) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 125905424130181) (lf 116561319460928) (lf 9002866888664269963312) (lf 125905424130181)) (node (lf 8486430125394151096454) (lf 918834384642424876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 1062965521542905892) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 1071964470836232204) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 7674647256766074994708) (lf 11208417415)) (node (lf 26941055082509) (lf 79168729874448) (lf 9003056057440805912656) (lf 26941055082509)) (node (lf 62127843434569) (lf 9150593966940080570422) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856897103) (lf 1153051261139943532) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10671480967) (lf 3473791) (lf 8560118002699601379364) (lf 10671480967)) (node (lf 7852154901) (lf 8855193846986918133790) (lf 7852154901) (lf 7852154901)) (node (lf 974919) (lf 1144046255204073536) (lf 974919) (lf 974919)) (node (lf 16846315699) (lf 9002812823478508863496) (lf 16846315699) (lf 16846315699))) (node (node (lf 12416376981) (lf 10939269164) (lf 6789203553321033809962) (lf 12416376981)) (node (lf 69823216705567) (lf 819747494782402600) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 122605076070412) (lf 2089183) (lf 2089183)) (node (lf 2056437) (lf 801731996492808204) (lf 2056437) (lf 2056437))) (node (node (lf 15503646887) (lf 1080973874818842696) (lf 9003074054247129382960) (lf 15503646887)) (node (lf 114912455598217) (lf 116553870213164) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 1044951123436044330) (lf 16577847527) (lf 16577847527)) (node (lf 3408159) (lf 6051198666989325418510) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9731907717) (lf 3440987) (lf 8781695095570539806740) (lf 9731907717)) (node (lf 11476983951) (lf 9371765723749927010320) (lf 11476983951) (lf 11476983951)) (node (lf 114912858317001) (lf 1008916274136809530) (lf 114912858317001) (lf 114912858317001)) (node (lf 1974385) (lf 1152996279987568648) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 927831143100301328) (lf 8707800041680603316260) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 7822239229252087496734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1630359) (lf 9150593976835685220424) (lf 1630359) (lf 1630359)) (node (lf 8121147447) (lf 8781587002582412951560) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269899) (lf 139651063988268) (lf 9445588743135569625130) (lf 1269899)) (node (lf 1597507) (lf 1008898681950650408) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 116011630624780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099197104318) (lf 1098971775351734284) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 31338833158153) (lf 1117005970372755534) (lf 8707746006181656166450) (lf 31338833158153)) (node (lf 13758980235) (lf 1144026463994478636) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 1044957720908464176) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162411) (lf 7674638246268285353998) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204363) (lf 3440955) (lf 7674584206371291693076) (lf 1204363)) (node (lf 128104984289445) (lf 1144046257687216240) (lf 8707908139066776682552) (lf 128104984289445)) (node (lf 129756332400842) (lf 1116992771199549494) (lf 129756332400842) (lf 129756332400842)) (node (lf 9150666052578913616040) (lf 1004417078461595704) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 42332338626571) (lf 3195245) (lf 7231889378995314442276) (lf 42332338626571)) (node (lf 62126769446957) (lf 8265042144118633463824) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906966728) (lf 1144046255204073530) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192107241) (lf 7674584199774221926408) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422724115) (lf 89620801388574) (lf 8707655927592038826022) (lf 3422724115)) (node (lf 3825655849) (lf 1116979577060065310) (lf 3825655849) (lf 3825655849)) (node (lf 1007709) (lf 9150539936938691559502) (lf 1007709) (lf 1007709)) (node (lf 113643491687329514818043960) (lf 1152999578522468364) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 319523) (lf 123158389325882) (lf 9445534703238575964208) (lf 319523)) (node (lf 8412634141899923931268) (lf 9371864816135868874792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 950356289404665892) (lf 7047258181) (lf 7047258181)) (node (lf 17249018081) (lf 882806686598234124) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221568645) (lf 3408201) (lf 6567833605142233874452) (lf 13221568645)) (node (lf 10994520700901422022666) (lf 9371657637358869921808) (lf 8560226106682844512324) (lf 10994520700901422022666)) (node (lf 131405532684431) (lf 7822338321638029361206) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429734148749317144652) (lf 1062965523690389572) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 87420906365067) (lf 3424633) (lf 9445525689442251440164) (lf 87420906365067)) (node (lf 3959873587) (lf 8855446040869469945872) (lf 3959873587) (lf 3959873587)) (node (lf 102762089264516544363790356) (lf 1008919572671742016) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419117745) (lf 9445498652451324379144) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1237015) (lf 92369915838504) (lf 9445795906519405789222) (lf 1237015)) (node (lf 11585104751532957909034) (lf 9150512888952648220702) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1663131) (lf 9372063014101892137072) (lf 1663131) (lf 1663131)) (node (lf 9187586568371679461560) (lf 801730896981164044) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1026913085091496068) (lf 131954482479168) (lf 8781532981377116962864) (lf 1026913085091496068)) (node (lf 57729259970569) (lf 1116992771199516716) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 1099000915631702052) (lf 16443547813) (lf 16443547813)) (node (lf 3178765) (lf 1071971067906097164) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134925950981) (lf 3375445) (lf 7010591491709087449108) (lf 40134925950981)) (node (lf 11068532859376786292772) (lf 927820693310373904) (lf 9445795929609149972560) (lf 11068532859376786292772)) (node (lf 62127843434513) (lf 9372062982216054931510) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735787) (lf 639585914816921608) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7600770206283894702214) (lf 734173610343907344) (lf 9445561718239270469668) (lf 7600770206283894702214)) (node (lf 7852040213) (lf 86865311268894) (lf 7852040213) (lf 7852040213)) (node (lf 1777875) (lf 8265060189303468556360) (lf 1777875) (lf 1777875)) (node (lf 7852679253) (lf 8560117987306438590472) (lf 7852679253) (lf 7852679253))) (node (node (lf 14564139157) (lf 112155286667299) (lf 9002812842170206535722) (lf 14564139157)) (node (lf 17114325175) (lf 918826688060948520) (lf 17114325175) (lf 17114325175)) (node (lf 8657838173) (lf 122606552645644) (lf 8657838173) (lf 8657838173)) (node (lf 2007277) (lf 1071947978161569804) (lf 2007277) (lf 2007277))) (node (node (lf 31338833174565) (lf 954875282128011340) (lf 7231952437086679138354) (lf 31338833174565)) (node (lf 128107132035209) (lf 139646432968748) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 1153037514493132842) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 6567779558648170446862) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110512261111941) (lf 3375457) (lf 9445795896623801139220) (lf 110512261111941)) (node (lf 16040419471) (lf 954842291477364752) (lf 16040419471) (lf 16040419471)) (node (lf 123709085573321) (lf 927853678659469370) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946225) (lf 8559928836122088685576) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5435957261) (lf 1008895936393117712) (lf 9003056033251550101540) (lf 5435957261)) (node (lf 101717107957911) (lf 9371765731446508404766) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385289) (lf 9372062992111659581512) (lf 5973385289) (lf 5973385289)) (node (lf 16712130791) (lf 9003074032256896827400) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261716) (lf 900819991971561526) (lf 8707800044979138199594) (lf 1261716)) (node (lf 1663171) (lf 918826688061112360) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 129757338238988) (lf 1876163) (lf 1876163)) (node (lf 70927023808625) (lf 855780690384781324) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 57728186064937) (lf 1080980469741125716) (lf 8707908135768241799218) (lf 57728186064937)) (node (lf 8634004080183119200394) (lf 1117005965339246636) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915977) (lf 1099000916437008432) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457325) (lf 7010591488410552565774) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90119) (lf 3391797) (lf 8560226076996030562318) (lf 90119)) (node (lf 97318121824421) (lf 1144030866671910996) (lf 9003074055346641010738) (lf 97318121824421)) (node (lf 59928820162573) (lf 1080987063388209196) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899593) (lf 950363986925699122) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7379454313395251101828) (lf 3514795) (lf 6789149506826970382372) (lf 7379454313395251101828)) (node (lf 855780697633505422) (lf 900799095143661584) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132505178595473) (lf 1144026463994478650) (lf 132505178595473) (lf 132505178595473)) (node (lf 70926084202545) (lf 6567707497755597504520) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 5436219409) (lf 1116999919636250640) (lf 9003083054849314373668) (lf 5436219409)) (node (lf 135802102669479) (lf 954849988058759198) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 8265096220299510841420) (lf 15101272277) (lf 15101272277)) (node (lf 17114783927) (lf 738668406630367244) (lf 17114783927) (lf 17114783927))) (node (node (lf 999886538786652302) (lf 1008913531129298998) (lf 9003074050948594499626) (lf 999886538786652302)) (node (lf 97926681115941660810297348) (lf 1116985074618204200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1004392886386851854) (lf 1892515) (lf 1892515)) (node (lf 70927023611969) (lf 1071953475719790604) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 6567788569145960087572) (lf 7158066364012550996100)) (node (lf 128105521225897) (lf 711647908914774032) (lf 9003074058645175894072) (lf 128105521225897)) (node (lf 61028197523471) (lf 954863182198341686) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960235) (lf 1098994319904112696) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017446539126980612) (lf 3309935) (lf 9002776810074652622884) (lf 81000834017446539126980612)) (node (lf 62126769446929) (lf 8265060158517142978576) (lf 62126769446929) (lf 62126769446929)) (node (lf 8855446076609772716176) (lf 1008916274136809536) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419363505) (lf 6494001586253917896712) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013756563) (lf 927848736225869854) (lf 8560118003799113007142) (lf 12013756563)) (node (lf 4362543145) (lf 8265042151815214858270) (lf 4362543145) (lf 4362543145)) (node (lf 614427) (lf 9150666037728258162766) (lf 614427) (lf 614427)) (node (lf 141303956299961) (lf 801722100888010764) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1400995) (lf 109962102112320) (lf 8707691961886615994416) (lf 1400995)) (node (lf 6912860231) (lf 8855446054063609479208) (lf 6912860231) (lf 6912860231)) (node (lf 7852564549) (lf 1004403882979688484) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 1153022668266995724) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3391821) (lf 8560081965106489327636) (lf 1006706695)) (node (lf 128654337392778) (lf 7600815242275805528080) (lf 9445777908613570691140) (lf 128654337392778)) (node (lf 8781650092016033906830) (lf 7822347328837284118582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177957) (lf 1071972723750453328) (lf 16175177957) (lf 16175177957))) (node (node (lf 113809185431687) (lf 3187075) (lf 8560090981101837107236) (lf 113809185431687)) (node (lf 1089971177395601554) (lf 9372062961325334003728) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 972894631594852500) (lf 1080980466318344256) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445818464106941382832) (lf 8560081958509419560968) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1499287) (lf 1008898686447255592) (lf 7231916403891613597738) (lf 1499287)) (node (lf 35738356244511) (lf 9371900839435329765406) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 950352988990685192) (lf 6241820749) (lf 6241820749)) (node (lf 8255332411) (lf 1044925280483049484) (lf 8255332411) (lf 8255332411))) (node (node (lf 10847144904496058220550) (lf 918844286085726280) (lf 8781587024572645507120) (lf 10847144904496058220550)) (node (lf 99135754527527676485861384) (lf 123151745237036) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274567) (lf 950373881725190182) (lf 7047274567) (lf 7047274567)) (node (lf 3162383) (lf 1153049056546455564) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205152082650513412) (lf 3539285) (lf 9002866873271107174420) (lf 9740205152082650513412)) (node (lf 12819243175) (lf 1143993478645383184) (lf 9445804950002544263272) (lf 12819243175)) (node (lf 53331750395921) (lf 123151745286202) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735759) (lf 801715503818178568) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44531361898509) (lf 878301992559493136) (lf 8781505953182282924068) (lf 44531361898509)) (node (lf 1499191) (lf 954849988058644510) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 8855365006862502707272) (lf 1728711) (lf 1728711)) (node (lf 16443662549) (lf 8560145008904202862600) (lf 16443662549) (lf 16443662549))) (node (node (lf 972878684649324680) (lf 123156241842220) (lf 9002839863767970807850) (lf 972878684649324680)) (node (lf 4362592305) (lf 1116985074618040360) (lf 4362592305) (lf 4362592305)) (node (lf 1153045214564909264) (lf 122607358050316) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 115457138711704186634616894) (lf 828755793682972684) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57727649128487) (lf 1080976073842098252) (lf 9445561725935851864114) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 1080973869248479276) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642281) (lf 1004403883784994864) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 9002749776382260445198) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 9445795893325266255886) (lf 1204357)) (node (lf 101716705222823) (lf 1080987068958376032) (lf 8560145035292481929272) (lf 101716705222823)) (node (lf 100344827939109294114947084) (lf 1144046255204073516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789159081) (lf 1062972119552196658) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2885804043) (lf 3309923) (lf 8707610890496253411364) (lf 2885804043)) (node (lf 1071961176731336846) (lf 1008885487811166224) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132506252353741) (lf 1008922871206674490) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084186161) (lf 9445399573259522048008) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 114910844559497) (lf 878294296917508126) (lf 6789167522324991524902) (lf 114910844559497)) (node (lf 9076653869361651925158) (lf 1144001175226892318) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 8855446073854818779212) (lf 15101272265) (lf 15101272265)) (node (lf 70926621122665) (lf 828740400519954444) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 8191210140077751713934) (lf 1144021519950659638) (lf 6789203556619568693296) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 8265042157312772997160) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 1004399483859370004) (lf 1990851) (lf 1990851)) (node (lf 70926084087873) (lf 855781789896425484) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 6567806583544469602324) (lf 4630585349)) (node (lf 8560118009301034123428) (lf 7379409277394614468624) (lf 8707746012778725933118) (lf 8560118009301034123428)) (node (lf 100949364644900102929432590) (lf 1144014369366474806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 1044951124778221630) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789811215) (lf 3457393) (lf 7010555471708161441828) (lf 43432789811215)) (node (lf 11216124835161333628944) (lf 8265069165716397735952) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1745107) (lf 927853678659469376) (lf 1745107) (lf 1745107)) (node (lf 132507057856689) (lf 8560036922513145774088) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5704425477) (lf 1008913529518686238) (lf 8560145025396877279270) (lf 5704425477)) (node (lf 12416639145) (lf 7822338308443889827870) (lf 12416639145) (lf 12416639145)) (node (lf 1827019) (lf 9371954912317672259668) (lf 1827019) (lf 1827019)) (node (lf 136905641238713) (lf 1044916484389896204) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6778331173) (lf 113260637044800) (lf 7231979457584931782704) (lf 6778331173)) (node (lf 15503843527) (lf 9372026945722454507560) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 1004417077119418404) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 1098982770468175884) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3539277) (lf 9445525680646158417940) (lf 11208302727)) (node (lf 24741897609229) (lf 9150341744470226436112) (lf 9445804930211334963268) (lf 24741897609229)) (node (lf 62127843434573) (lf 8855392018564662329398) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994218402152652) (lf 1062977070374420584) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671480971) (lf 3383707) (lf 9445534696641506197540) (lf 10671480971)) (node (lf 7852204083) (lf 7379454321087469649950) (lf 7852204083) (lf 7852204083)) (node (lf 974937) (lf 1117015860944044096) (lf 974937) (lf 974937)) (node (lf 16577896691) (lf 9445525674049088651272) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282224791) (lf 100066497314860) (lf 8781442906086034505770) (lf 12282224791)) (node (lf 69823350956063) (lf 9150666011339979096094) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 1004417075240370184) (lf 778271) (lf 778271)) (node (lf 17114816755) (lf 1153011673150554124) (lf 17114816755) (lf 17114816755))) (node (node (lf 11342766215) (lf 1008916278633300040) (lf 9003056039848619868208) (lf 11342766215)) (node (lf 114912455614601) (lf 109955995140140) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 950357389318963242) (lf 16577798375) (lf 16577798375)) (node (lf 3326223) (lf 1099009158747635724) (lf 3326223) (lf 3326223)))) (node (node (node (lf 92918464454791) (lf 3490135) (lf 8707800032884510294036) (lf 92918464454791)) (node (lf 16040583345) (lf 8264961079325340647440) (lf 16040583345) (lf 16040583345)) (node (lf 62127843385361) (lf 918844280247222330) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718439) (lf 1062924286097981448) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473615) (lf 107212047908880) (lf 8707745998485074772004) (lf 3288473615)) (node (lf 34638307680295) (lf 1144001175226777630) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023647) (lf 8855392028460266979400) (lf 2023647) (lf 2023647)) (node (lf 1117027414004498644) (lf 8707745983091911983112) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3959676955) (lf 136350381572140) (lf 8707718980185845383210) (lf 3959676955)) (node (lf 8657575993) (lf 9150404808059149271080) (lf 8657575993) (lf 8657575993)) (node (lf 843877) (lf 122607894986764) (lf 843877) (lf 843877)) (node (lf 141304358887615) (lf 1044928579017981964) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 31339370061861) (lf 954876383787122766) (lf 9002866889763781591090) (lf 31339370061861)) (node (lf 5302231115) (lf 1008918473160097836) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 950373882396278832) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309863) (lf 8707628892800135020558) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 6567779561946705330196) (lf 1204359)) (node (lf 128104447402121) (lf 1144037463741677664) (lf 8707746009480191049784) (lf 128104447402121)) (node (lf 130306155323589) (lf 954863182198292534) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 1153044112099770418) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476885643) (lf 3309929) (lf 6567806592340562624548) (lf 11476885643)) (node (lf 26941055115281) (lf 7527172381168909221904) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085524113) (lf 1117015860944044090) (lf 123709085524113) (lf 123709085524113)) (node (lf 111225898279995991998988336) (lf 6567779555349635563528) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 114361021636750) (lf 878301993499017246) (lf 6789194543922755797030) (lf 114361021636750)) (node (lf 9076653868811560468630) (lf 954849988058808350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777865) (lf 9372026965513663807564) (lf 1777865) (lf 1777865)) (node (lf 113643749955258445950943320) (lf 1062927584632881164) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6510092305) (lf 109964249595962) (lf 8707664940288851722288) (lf 6510092305)) (node (lf 117111747289221) (lf 8265060171711282511912) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1004393987374891044) (lf 1876069) (lf 1876069)) (node (lf 141304358969585) (lf 1098976173398310924) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 8707628896098669903892) (lf 4630814725)) (node (lf 8560118009301034107016) (lf 8264852992934283558928) (lf 9445777905315035807806) (lf 8560118009301034107016)) (node (lf 114912858300559) (lf 8855337975369133785142) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023324234301610) (lf 1153044112905076798) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961593089371192508422) (lf 3252619) (lf 8707655926492527198244) (lf 9961593089371192508422)) (node (lf 132503030800529) (lf 8855391997673941401616) (lf 132503030800529) (lf 132503030800529)) (node (lf 1744981) (lf 1117004865827602496) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 6789167505832317108232) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1745045) (lf 1116999920575774750) (lf 8707800042780114944038) (lf 1745045)) (node (lf 136351858475176) (lf 9371864810638310735902) (lf 136351858475176) (lf 136351858475176)) (node (lf 2056403) (lf 9150666047623862812768) (lf 2056403) (lf 2056403)) (node (lf 9445854497302812360920) (lf 747687700647411724) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 92370051022980) (lf 123156241842240) (lf 9445588746434104508464) (lf 92370051022980)) (node (lf 1646665) (lf 927841584031383596) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1062972118612672548) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 1098986069003108364) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 8707664924895688933396) (lf 13356032135)) (node (lf 59926672416805) (lf 79169132527632) (lf 9445777915210640457808) (lf 59926672416805)) (node (lf 44535523123217) (lf 9371954895824997842998) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574799) (lf 1153051261945249900) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955783) (lf 3506559) (lf 8707691955289546227748) (lf 113810124955783)) (node (lf 3825508373) (lf 9150341752166807830558) (lf 3825508373) (lf 3825508373)) (node (lf 581655) (lf 1144050653250650176) (lf 581655) (lf 581655)) (node (lf 9224480056519836713138) (lf 9445534681248343408648) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416376969) (lf 13086752812) (lf 7231925411090868355114) (lf 12416376969)) (node (lf 69823216672799) (lf 92362869407784) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826975) (lf 116008409006092) (lf 1826975) (lf 1826975)) (node (lf 2056429) (lf 828753594659684364) (lf 2056429) (lf 2056429))) (node (node (lf 8486322021408760414342) (lf 1117002671837872200) (lf 9445795912016963928112) (lf 8486322021408760414342)) (node (lf 128107668906181) (lf 123151745286188) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 1062965521945559082) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 7674512145478718750734) (lf 3440927) (lf 3440927)))) (node (node (node (lf 92918464454789) (lf 3490139) (lf 9445777882225291624468) (lf 92918464454789)) (node (lf 16040419495) (lf 79169132642320) (lf 16040419495) (lf 16040419495)) (node (lf 123709085573325) (lf 1080973869248479290) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946281) (lf 6493893499862860808200) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175837705) (lf 927848735286345744) (lf 9002947946860493013028) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 8264961087021922041886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023575) (lf 9371954905720602493000) (lf 2023575) (lf 2023575)) (node (lf 8523800631) (lf 9002947931467330224136) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579283) (lf 100066497347638) (lf 8560172049193664806954) (lf 10671579283)) (node (lf 565315) (lf 1116985074618155048) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 116012436029452) (lf 1892581) (lf 1892581)) (node (lf 9445881518900173848766) (lf 1153014971685486604) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 57728185999397) (lf 1144027568137027662) (lf 8707800049377184710706) (lf 57728185999397)) (node (lf 15772278987) (lf 954876376337989676) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 1062965522348212272) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195179) (lf 8707655914397899292686) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335435) (lf 3522875) (lf 8560027921910960783380) (lf 1335435)) (node (lf 101716168319113) (lf 1144046259834699888) (lf 8781695115361749106744) (lf 101716168319113)) (node (lf 129756131049668) (lf 1144014369366425654) (lf 129756131049668) (lf 129756131049668)) (node (lf 1925227) (lf 1044957721445335096) (lf 1925227) (lf 1925227))) (node (node (lf 42334217707533) (lf 3244397) (lf 7674611236765148987428) (lf 42334217707533)) (node (lf 62125695672337) (lf 8855337954478412857360) (lf 62125695672337) (lf 62125695672337)) (node (lf 8265082710607389065360) (lf 1144050653250650170) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192107217) (lf 8560027915313891016712) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 82814444134824463330082835) (lf 107212987432990) (lf 9445525690541763067942) (lf 82814444134824463330082835)) (node (lf 8120639543) (lf 1144001175226941470) (lf 8120639543) (lf 8120639543)) (node (lf 761883) (lf 9371900865823608832078) (lf 761883) (lf 761883)) (node (lf 113643749955258445145505848) (lf 738671705165299724) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 352291) (lf 131952334995514) (lf 7010591507102250238000) (lf 352291)) (node (lf 8412670170696942895236) (lf 9150512894450206359592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 1004399484933111844) (lf 7047258149) (lf 7047258149)) (node (lf 17248952545) (lf 936849882931986444) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 6789194534027151147028) (lf 11074183301)) (node (lf 10994736881380184383522) (lf 756683905188560912) (lf 8707800059272789360708) (lf 10994736881380184383522)) (node (lf 8781650092566125297862) (lf 8265060179407863906358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429734148749317144620) (lf 1153037516237963332) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956875) (lf 3449251) (lf 6789203550022498926628) (lf 9731956875)) (node (lf 3959840787) (lf 9150593946049359642640) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400632852) (lf 1080977167783411776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818464107210014928) (lf 6567833598545164107784) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3691241495) (lf 107213658357800) (lf 9445831935316424818726) (lf 3691241495)) (node (lf 11585104751532957909018) (lf 9371873817837565493278) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056347) (lf 116007603634184) (lf 2056347) (lf 2056347)) (node (lf 9445854497302006923448) (lf 828752495148040204) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 125355399856260) (lf 136350381572160) (lf 9002893910262034235440) (lf 125355399856260)) (node (lf 57729796874249) (lf 1144014369366392876) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 1153037514090479652) (lf 15369543845) (lf 15369543845)) (node (lf 3195149) (lf 1098992666072973324) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 7674674278363839266836) (lf 40134926016521)) (node (lf 11879669927) (lf 954842291477250064) (lf 9445804936808404729936) (lf 11879669927)) (node (lf 53331750395977) (lf 109955995140154) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194347) (lf 666607512983797768) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 878288798419763216) (lf 7231979450987862016036) (lf 1187857)) (node (lf 1387139474911428628) (lf 86865713922078) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1827033) (lf 8855355999663247949896) (lf 1827033) (lf 1827033)) (node (lf 8121131109) (lf 8707691939896383438856) (lf 8121131109) (lf 8121131109))) (node (node (lf 14564139145) (lf 112161125400620) (lf 9445534699940041080874) (lf 14564139145)) (node (lf 140200551833759) (lf 927833887449907240) (lf 140200551833759) (lf 140200551833759)) (node (lf 8657838169) (lf 116009617113100) (lf 8657838169) (lf 8657838169)) (node (lf 140754267570412) (lf 1098969576328445964) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 22542605918217) (lf 954875284275494988) (lf 8560118010396182773810) (lf 22542605918217)) (node (lf 128107668906121) (lf 918844280247222316) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 1153044111562899498) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244321) (lf 6789140487533087719438) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11342585993) (lf 3408225) (lf 9445831925420820168724) (lf 11342585993)) (node (lf 12819161231) (lf 1008885487811117072) (lf 12819161231) (lf 12819161231)) (node (lf 132505178595529) (lf 954875276826345530) (lf 132505178595529) (lf 132505178595529)) (node (lf 70926084202601) (lf 8707502788712033533960) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 44533509398541) (lf 1008913528579162128) (lf 9445777891021384646692) (lf 44533509398541)) (node (lf 135802102669491) (lf 86865714036766) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901717) (lf 7822347340931912024140) (lf 8120901717) (lf 8120901717)) (node (lf 16712130743) (lf 9445795890026731372552) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302559) (lf 918841538581725238) (lf 9002947950159027896362) (lf 1302559)) (node (lf 1613893) (lf 927833887450071080) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 134154579509260) (lf 1876131) (lf 1876131)) (node (lf 70927023808609) (lf 882802288551657484) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 57727649128457) (lf 1080980471888609364) (lf 8781695112063214223410) (lf 57727649128457)) (node (lf 1679437) (lf 1008922871206674476) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 1153037514895786032) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178801) (lf 9445561706144642564110) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 8707800029585975410702) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 1080987063388209187) (lf 9445795913116475555890) (lf 101716168335525)) (node (lf 59928551661581) (lf 1117015860944044076) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 1004407182454145074) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1138699) (lf 3539297) (lf 7010510435711887654948) (lf 1138699)) (node (lf 1071961176731369638) (lf 918813493921579024) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 123709085556937) (lf 954876376337989690) (lf 123709085556937) (lf 123709085556937)) (node (lf 70926084186217) (lf 7674512142180183867400) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 97316511015049) (lf 1144003925214478352) (lf 9445804912619148918820) (lf 97316511015049)) (node (lf 105015642841255) (lf 1008893184392511518) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 8855392030659290234956) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 747675606019325964) (lf 16577781943) (lf 16577781943))) (node (node (lf 999903581552459926) (lf 1080963977066709046) (lf 9445795908718429044778) (lf 999903581552459926)) (node (lf 97926681115943859833552900) (lf 1144006672785080360) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 950349691261059092) (lf 1990891) (lf 1990891)) (node (lf 70926621089889) (lf 1098975073886666764) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1089541) (lf 3440961) (lf 8707610881700160389140) (lf 1089541)) (node (lf 128104984289417) (lf 6715326490739862650896) (lf 9445795916415010439224) (lf 128104984289417)) (node (lf 100949364644900102929465414) (lf 1008906378532094006) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846266603) (lf 1099000916973879352) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887797121270128132100) (lf 3342703) (lf 9445498667844487168036) (lf 9887797121270128132100)) (node (lf 11215908654132547092496) (lf 8855355968876922372112) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728595) (lf 1080973869248479296) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 6789149491433807593480) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 954852741804097566) (lf 8707691956389057855526) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 8855337962174994251806) (lf 8120705081) (lf 8120705081)) (node (lf 1007643) (lf 9372062995410194464846) (lf 1007643) (lf 1007643)) (node (lf 136905775456441) (lf 828743699054886924) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1466531) (lf 109964249595968) (lf 8781478938181588418608) (lf 1466531)) (node (lf 13893181639) (lf 9150593959243499175976) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 950363985986175012) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 1044939574134423564) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3440973) (lf 8707655917696434176020) (lf 2617319431)) (node (lf 26941055131685) (lf 7822176171160722800656) (lf 8781713136357328388164) (lf 26941055131685)) (node (lf 1712209) (lf 8265069186607118663734) (lf 1712209) (lf 1712209)) (node (lf 132507057823949) (lf 1099000918584492112) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671497359) (lf 3219847) (lf 8707664933691781955620) (lf 10671497359)) (node (lf 133052920774802) (lf 756691601769955358) (lf 133052920774802) (lf 133052920774802)) (node (lf 1098997070630109332) (lf 1117009263874179136) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445818463007429755056) (lf 8707655911099364409352) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10671546515) (lf 1008913530189774888) (lf 7674638261661448142890) (lf 10671546515)) (node (lf 69823350956091) (lf 8855446048566051340318) (lf 69823350956091) (lf 69823350956091)) (node (lf 794719) (lf 1004399483054063624) (lf 794719) (lf 794719)) (node (lf 2089211) (lf 1062939679260966924) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120682653817520134) (lf 918844288233209928) (lf 9002947953457562779696) (lf 88859811120682653817520134)) (node (lf 128106595147973) (lf 131948912001068) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 1153037514224697382) (lf 7047274535) (lf 7047274535)) (node (lf 3211535) (lf 1071986461069115404) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205152083120300038) (lf 3359063) (lf 9445588731040941719572) (lf 9740205152083120300038)) (node (lf 11879637135) (lf 819734300911386640) (lf 9445831971600308535400) (lf 11879637135)) (node (lf 62127843418129) (lf 131948912050234) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114734831) (lf 828737101985054728) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973577) (lf 89619861815312) (lf 9002866882067200196644) (lf 1140973577)) (node (lf 34638441930803) (lf 1008893184392396830) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023635) (lf 9150512912042392404040) (lf 2023635) (lf 2023635)) (node (lf 16712114405) (lf 8707718961494147710984) (lf 16712114405) (lf 16712114405))) (node (node (lf 118759605059720) (lf 123158389325868) (lf 9445561721537805353002) (lf 118759605059720)) (node (lf 70922862583857) (lf 1144006672784916520) (lf 70922862583857) (lf 70922862583857)) (node (lf 123709958062288) (lf 116010422517772) (lf 123709958062288) (lf 123709958062288)) (node (lf 115457138711704186097745982) (lf 855777391849848844) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 31338833174537) (lf 1117004870861127756) (lf 7231979458684443410482) (lf 31338833174537)) (node (lf 8560262142083443769480) (lf 1117002666804314156) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 950363986791481392) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 9445471634152094990350) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 6125057704176870785044) (lf 1335429)) (node (lf 97318121824393) (lf 1117015863829921888) (lf 8707718987882426777656) (lf 97318121824393)) (node (lf 114912724082885) (lf 1144050653250650156) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835670185) (lf 1098994319501459506) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10403045515) (lf 3342691) (lf 9002758795676143108132) (lf 10403045515)) (node (lf 1071961176328683662) (lf 1080943082922835984) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085556881) (lf 1080980466318344250) (lf 123709085556881) (lf 123709085556881)) (node (lf 70926084153425) (lf 6125057697579801018376) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 96766755192968) (lf 89620801224734) (lf 8707628905994274553894) (lf 96766755192968)) (node (lf 9076653869361651925142) (lf 900806791725056030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950553) (lf 9150593979034708475980) (lf 16711950553) (lf 16711950553)) (node (lf 70926621122617) (lf 855761998686830604) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 4362330129) (lf 10939269178) (lf 7231925414389403238448) (lf 4362330129)) (node (lf 125908377215173) (lf 9150485872852442087464) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 1004403881905946644) (lf 1990819) (lf 1990819)) (node (lf 17249067257) (lf 882803388063301644) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 6789167512429386874900) (lf 2483134469)) (node (lf 8560081976655523119240) (lf 7526983229984559317008) (lf 8560226103384309628990) (lf 8560081976655523119240)) (node (lf 100949364644899552838074382) (lf 7527172402059630149686) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943819) (lf 1062965523287736382) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789794827) (lf 3482023) (lf 7231916400593078714404) (lf 43432789794827)) (node (lf 11879653521) (lf 8855364976076177129488) (lf 11879653521) (lf 11879653521)) (node (lf 1728707) (lf 954875276826345536) (lf 1728707) (lf 1728707)) (node (lf 141303419347153) (lf 9445480638052814864392) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220755) (lf 1080953531370700830) (lf 8707718977986822127654) (lf 1220755)) (node (lf 136901614297257) (lf 8265060166213724373022) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056415) (lf 9150666041026793046100) (lf 2056415) (lf 2056415)) (node (lf 141303956185305) (lf 1062930883167813644) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6778363941) (lf 113262784528448) (lf 8560145030894435418160) (lf 6778363941)) (node (lf 13893165191) (lf 9372062974519473537064) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 1044951123033391140) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 1153025966801928204) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 6789203541226405904404) (lf 11208351879)) (node (lf 59926403964965) (lf 9371702673355143708688) (lf 9445831951809099235396) (lf 59926403964965)) (node (lf 44535523155985) (lf 9371900852629469298742) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 1099008065611399276) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 3408255) (lf 7010591500505180471332) (lf 113810124955787)) (node (lf 3422855189) (lf 7822176178857304195102) (lf 3422855189) (lf 3422855189)) (node (lf 729111) (lf 1144037459110920256) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 7674647250169005228040) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 107214597963820) (lf 9002803834970951778346) (lf 12282159239)) (node (lf 34638576148511) (lf 9372026940224896368670) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843423) (lf 1153037512211431432) (lf 1843423) (lf 1843423)) (node (lf 17114816747) (lf 765703198936973324) (lf 17114816747) (lf 17114816747))) (node (node (lf 100616656707719) (lf 1008916280780783688) (lf 9445777897618454413360) (lf 100616656707719)) (node (lf 128106595147913) (lf 112155286831148) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 950360687853895722) (lf 15638257863) (lf 15638257863)) (node (lf 3358995) (lf 1153052355081388044) (lf 3358995) (lf 3358995)))) (node (node (node (lf 11342520455) (lf 3359067) (lf 9002947938064399990804) (lf 11342520455)) (node (lf 16040468623) (lf 8855256889685120040976) (lf 16040468623) (lf 16040468623)) (node (lf 62128917192721) (lf 927851479636181050) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718415) (lf 1071931485486940168) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957263) (lf 900827137522073616) (lf 9445615761434799013924) (lf 5435957263)) (node (lf 93694038668630720082395158) (lf 819741997492781086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826967) (lf 9371900862525073948744) (lf 1826967) (lf 1826967)) (node (lf 2023543) (lf 8560226073697495678984) (lf 2023543) (lf 2023543))) (node (node (lf 1302683) (lf 136352529055788) (lf 8781505956480817807402) (lf 1302683)) (node (lf 8657575985) (lf 92363272175656) (lf 8657575985) (lf 8657575985)) (node (lf 827459) (lf 116011227922444) (lf 827459) (lf 827459)) (node (lf 9445881521099734106334) (lf 1062942977795899404) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 26940786647049) (lf 1008919579315667022) (lf 9445588747533616136242) (lf 26940786647049)) (node (lf 13893214411) (lf 1080976068271767596) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 1004417077924724784) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326247) (lf 9445498655749859262478) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 6789140490831622602772) (lf 1335431)) (node (lf 101716705222821) (lf 1117024659922944112) (lf 9445615772429915291704) (lf 101716705222821)) (node (lf 1062963875027697860) (lf 1008906378532044854) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9150634525732254580904) (lf 950363987328352312) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624500363) (lf 3342697) (lf 6789167521225479897124) (lf 13624500363)) (node (lf 62125695672361) (lf 7600959357463881646096) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178546321) (lf 1144037459110920250) (lf 132505178546321) (lf 132505178546321)) (node (lf 111225898279995991730552880) (lf 6789140484234552836104) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 936845489248256136) (lf 89620801339422) (lf 7674638259462424887334) (lf 936845489248256136)) (node (lf 1515577) (lf 1008893184392560670) (lf 1515577) (lf 1515577)) (node (lf 2040025) (lf 9372062994310682837068) (lf 2040025) (lf 2040025)) (node (lf 113643749955258445950943288) (lf 1071934784021839884) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 158336117374992) (lf 116559171977274) (lf 8781451916583824146480) (lf 158336117374992)) (node (lf 8412670172896167502018) (lf 8855355982071061905448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 950352990869733412) (lf 7315726437) (lf 7315726437)) (node (lf 141304358904033) (lf 1153019369732063244) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 9002776801278559600660) (lf 10000343173)) (node (lf 1400875) (lf 8855148803294062952464) (lf 9003074061943710777406) (lf 1400875)) (node (lf 131405666967695) (lf 9150485880549023481910) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 950373883738456132) (lf 1941613) (lf 1941613))) (node (node (lf 9961593097067841052682) (lf 3375481) (lf 8781442902787499622436) (lf 9961593097067841052682)) (node (lf 131953274978448) (lf 9150539902853831098384) (lf 131953274978448) (lf 131953274978448)) (node (lf 64327135043605) (lf 1144026463994478656) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314353) (lf 7674611221371986198536) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295408773) (lf 1144003926154002462) (lf 9445669805729839185958) (lf 14295408773)) (node (lf 34638576115755) (lf 8265069173412979130398) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728667) (lf 9372026976508780085344) (lf 1728667) (lf 1728667)) (node (lf 9445854497302812360888) (lf 765702099425329164) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 125355601207458) (lf 123158389325888) (lf 7674728336952530599984) (lf 125355601207458)) (node (lf 57729796874309) (lf 1008906378532012076) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 1071972720797663268) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 1153029265336860684) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 9002812830075578630164) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 900799095143497744) (lf 8781713142954398154832) (lf 59926672416781)) (node (lf 62128917192783) (lf 9150666024534118629430) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541573222) (lf 1153055659186454644) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13892706439) (lf 3539327) (lf 8781478931584518651940) (lf 13892706439)) (node (lf 7852204069) (lf 9371702681051725103134) (lf 7852204069) (lf 7852204069)) (node (lf 974871) (lf 7600977402648716738632) (lf 974871) (lf 974871)) (node (lf 2007157) (lf 7010591485112017682440) (lf 2007157) (lf 2007157))) (node (node (lf 12416360585) (lf 109962102112300) (lf 8560090984400371990570) (lf 12416360585)) (node (lf 11732696719620923932702) (lf 92363272060968) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1843297) (lf 122605478772748) (lf 1843297) (lf 1843297)) (node (lf 2105589) (lf 936839987327189004) (lf 2105589) (lf 2105589))) (node (node (lf 1384489) (lf 1144024269602144328) (lf 9445831940813982957616) (lf 1384489)) (node (lf 128106595131529) (lf 131948912050220) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 1062972119015325738) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 6272631653468280750094) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11342520453) (lf 3539291) (lf 8781713109969049321492) (lf 11342520453)) (node (lf 12819193999) (lf 900799095143612432) (lf 12819193999) (lf 12819193999)) (node (lf 132505178595533) (lf 1117002666804314170) (lf 132505178595533) (lf 132505178595533)) (node (lf 70926084202605) (lf 7010402333927667777544) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 44531361882121) (lf 954852740864573456) (lf 9445669804630327558180) (lf 44531361882121)) (node (lf 105015777091763) (lf 8855256897381701435422) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002143725928598) (lf 9150666034429723279432) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130803) (lf 9445669789237164769288) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671579275) (lf 100066497396790) (lf 8707746001783609655338) (lf 10671579275)) (node (lf 1614019) (lf 1144006672785031208) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 127557509644300) (lf 1925349) (lf 1925349)) (node (lf 9408965512754617893054) (lf 801737494051029004) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727112224777) (lf 1008922875703066708) (lf 9002947954557074407474) (lf 57727112224777)) (node (lf 13893197963) (lf 1008919572671741996) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 1062972119417978928) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244331) (lf 9445525677347623534606) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597579) (lf 3162431) (lf 8707601874500905631764) (lf 1597579)) (node (lf 128105521160357) (lf 1144050655733727352) (lf 9003056044246666379320) (lf 128105521160357)) (node (lf 129756332400836) (lf 900819985864589366) (lf 129756332400836) (lf 129756332400836)) (node (lf 7449976939) (lf 1062965522885083192) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217674757) (lf 3309933) (lf 8560054952304818077732) (lf 42334217674757)) (node (lf 35737416572945) (lf 9371846788543219826704) (lf 35737416572945) (lf 35737416572945)) (node (lf 8855378520966094717072) (lf 918844280247222336) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192107185) (lf 8707601867903835865096) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403094675) (lf 900827138461597726) (lf 8707664934791293583398) (lf 10403094675)) (node (lf 35737953558569) (lf 7527172388865490616350) (lf 35737953558569) (lf 35737953558569)) (node (lf 680011) (lf 8855446074954330406990) (lf 680011) (lf 680011)) (node (lf 113643749955257345633878072) (lf 747678904554258444) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 417827) (lf 136352529055802) (lf 7231952435987167510576) (lf 417827)) (node (lf 8412670172895966150788) (lf 8265096200508301541416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 950357388916310052) (lf 7852630117) (lf 7852630117)) (node (lf 1157564758855909600) (lf 1044936275599491084) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 7010555462912068419604) (lf 13221666949)) (node (lf 10994736873683535806474) (lf 6715371526736136437776) (lf 9002947964452679057476) (lf 10994736873683535806474)) (node (lf 8191291231262545068174) (lf 8855355989767643299894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016382146554406048989228) (lf 1153044113307729988) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113809185431691) (lf 3473785) (lf 7010564478907416199204) (lf 113809185431691)) (node (lf 7718002739) (lf 9371954874934276915216) (lf 7718002739) (lf 7718002739)) (node (lf 102762974708232082422267924) (lf 1117005965339246656) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445818464107210014896) (lf 6789194527430081380360) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1237139) (lf 92369916002344) (lf 6567833617236861780010) (lf 1237139)) (node (lf 11585104751532957843482) (lf 8265096195010743402526) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1126021966727823514) (lf 950349690455752712) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 9445854496202495295672) (lf 855774093314916364) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1368103) (lf 136352529055808) (lf 9445615768031868780592) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 4295442476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9003074085041038983332) (lf 1153044111160246308) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244301) (lf 1153035862406725644) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061023700435124228) (lf 3424597) (lf 8707691946493453205524) (lf 9740061023700435124228)) (node (lf 12819243179) (lf 1008885487811002384) (lf 9445831958406169002064) (lf 12819243179)) (node (lf 62127843418185) (lf 112155286831162) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 738665108095467528) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9346855575561) (lf 89619861700624) (lf 7674701308757696561188) (lf 9346855575561)) (node (lf 1387172460663029796) (lf 900806791724892190) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1777863) (lf 9371864833728054919240) (lf 1777863) (lf 1777863)) (node (lf 8121131093) (lf 9002839845076273135624) (lf 8121131093) (lf 8121131093))) (node (node (lf 101165137297544) (lf 113260637044780) (lf 7231952432688632627242) (lf 101165137297544)) (node (lf 17114325151) (lf 954855485616783400) (lf 17114325151) (lf 17114325151)) (node (lf 8657838161) (lf 116009885581324) (lf 8657838161) (lf 8657838161)) (node (lf 2089087) (lf 1153012772662198284) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241189) (lf 1008918477656555596) (lf 8707691962986127622194) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 927851479636181036) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 950357389721616432) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 7010501416418004992014) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13490069641) (lf 3440993) (lf 6272640672762163413028) (lf 13490069641)) (node (lf 16040583335) (lf 1080943082922786832) (lf 16040583335) (lf 16040583335)) (node (lf 114912858284177) (lf 1008918473160097850) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913489) (lf 6051198663690790535176) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473609) (lf 1080953530431176720) (lf 8781713118765142343716) (lf 3288473609)) (node (lf 105015777091751) (lf 900806791725006878) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 8265069198701746569292) (lf 6510288969) (lf 6510288969)) (node (lf 17114783987) (lf 9445804897225986129928) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080563215) (lf 927848737836482614) (lf 8707908131370195288106) (lf 2080563215)) (node (lf 46734412161093) (lf 954855485616947240) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 134155384815628) (lf 1925351) (lf 1925351)) (node (lf 70927023808577) (lf 936845484885409804) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 57728185999369) (lf 1117009268907638868) (lf 9003056040948131495986) (lf 57728185999369)) (node (lf 44535388921925) (lf 1080980466318344236) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803301) (lf 1153044111965552688) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211569) (lf 8707718964792682594318) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p37599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x75c0cf81b303420afc15d82d31d0e00f40de85b70b7a3bc477483750f463adc31081c30ae61fa4463888a8f4749c401e81a1048a4c0c3fc46e1a5921e9c0cf832f05ca087c7778ef50b32081c75585c703ae0e1c76181a11d6e070c3f387a30f76226437081bd0b6e3bc4125868b25191b8677a83871d86352c0138041007a39ac7748e870992092404580a7096e3004203870d1de21d6477b45d5918a1f9a0cfc19f1d9e067445941b3870e3b0c0d081b30dc217540db47ad84ae39aa370c1b303421b842db81b68dc306cc0dacef1070e3b0c0d081b9036e06d477485b11dde39ac20f868b080e2fbc963895b05021b02364c1a10b7606da0d9c6c91d9e06cc21d8ed883671b8410f8eef040e3aac2e386c91d9e075c0d087ad001a009c02081b3007a39ac7748e8705a63bd49688eb7259f4b3c20392fca5a31d6c447cee91cd63bc420f840725a91eb6370821f1dde081c75585c70d923b3c0d081bd0b2a16dc2de85bb1de23ba477a83750d961eb43fc8eb68f531ea43f547f9834206f42de8ee90b6e3bc41c38ec31cd6107c20392d1258d1eb696c86210ff215cc3d6888e8dc30e1c76193090dc23ada984c1a126064c240de857704894c263648ecf070e3b0c01e8e6b1d0e095c16993079de24c163ad8ef4a6070e1c76181a1001606f42eace6b0b6e095c778443b83420b2c1668e871dea00f42dd81bc80a30de4028843b0baa0eca364c1a10d924c06743803d024206f42bc82c6a5b3188411e46278c4e18a429f52d38fce23143fe52cb86f614fa364c6c911673adc3d3c1a10f4e15dc2bc82c7003609123d3c1a1037a002c00682c70b0e0912364c3871d861b24370c2491cd51b263d382e5259a3bd416c8ed9043e3bbc1c382071d56075c76186c90b6e16f49658ef11dd2101c73546c9a59a3bd42cc85c7070e3b0c0d081bd001a009c02082c51cd63ba436492d3096e4b3c3f984070f463bc445987590dc21c3477b52cd834216ec36781bd001a0b123d3c7a71db20b649668ef48f4f075c1c38ec3040e087c7558eef0b8e070c3f487a70fea39ac969c08b049208ea966c1d7070e3b0c0d085bb0d9e06f40068011004e01041628e6b1dd2022c124823b0fe61fd43d187a70fd24b340e58eaaa59b070c2e085c9259a164c77984070c4a3bc21c3c1a1070e3b6496992d91d0d4bfe3f488c70fe94bf63ad8ef0a5f706840de52f985622d5a964c1a125914bde1bb80410b7a0e6a97ac377008216f41ce52f38f461f9c0e152f1834216c40db52d3807a0e1c76c81a1037a15e42dd92d2a5df138c18952ed86ee0e7c01292eb87e6106a974c3ab0a2a0f9a3e0c8790f814b9e3df92e5916a20ca1c3c217034206e477492e5036e00f47438e6b004e00341ba81a10af216542d885b70b763bbc7788ef5080e12dc1c3882f10661e8c3d487e711121efc9738eb70116094405352e784c6098412e8ef31cf23aac30f85c30092066c2b981c90d960b941628ecea5cb085c971c1a1036906e60d080410b7a06e2970c8b50fc54b564ae82cb059e3b6474d92d5037a06dc761821f040e256c77752df8c66025c12252dd82424b6e36782c6a5ab4b5474392d91db2085c0db81b50aee002c12252d985960b647678ef525af16ec36782c7001a06f296ac03d036a06f410b85790b763b64969cef5059a3b3c09082c6a5a30a442ef895d037a16dc778827b0d161b045f7495b9d56177c14881e50b8e256c4ae800d004e39ac96392cf1d6e09ec779868117de1b043ac86c4a59f022c96687a30fce1fcc0e1823b05ca0aec1608ecea59b1eec05352cb8b2a16dc77886210d1608f431f87f3118a2262964c2c1058600342bc81bca58f39ac1488e790226038c52c52c58a0a159a961c19d00920712960c8cd0fa14aee2d78610a57316d43ae4a97952e4aec95c845f08922aba54bd2c125722a742268a96a5834b0466e844f19c94b06233845b19ad4afe0d392bd82e20b1a95dc46d08c2115468052b995422a9c2298a94a56f011c2e381c4a56b060451252b396ca179c5f352b1834e4a74012812102f54abe119822b0b621842956c4dd09b64aae0b980970a7d4aa626e84db011e024c29f4e9d917622f44134acd9d3a2b3459485e5164d4a9e38f83c5254b22fc951c8af107d4a862a7850d092a159a750c0c11ae13a7674e8ad50bc62b4a74ec5e70bd22d3230dc6b50c33186c2ba86189d1707940ec8e9c9cff39fc74582cf1d4139fe16982d11cfd35c60b7818487ab154494a43c787aa0f1c27b4d6f9ade35c427b43e98c5a19c21f1c3e909be0f8a260c377098216e41cf462f834216f40de462d8c5e18b429f529f8a2a059294ec17102e6009294dc51502cd4a6643e85f3919221722f8c5f30ada17c2205c3ed0815215e0d081a304611346293852509ae135426887650caa235421387af8f5e215a94bc551074e0fbc239843ea52b0e9c221529387de105a948cea51d7e07a476241698662145c0b3415f82d2138c0af528f812a0912946c6210c794a2e2e186230cb1190e321864b0b254a2618c8343250f0aec179528581060f92941c2bb05c14a0609a927f82c2058c03e8334a4ef49dc93ed27b1692063c55e527b832649e60ca8a38a4ef2c6c6668191152149d60b78186a4e73bcc778867b1d8549c62c5857724df00f40de526d82420b12935c1990361) (ReplayFast.packedGroup 6 0x3bc42e88e6b1a9635341818305078e3ba420f8407145e0aa455443c78b5e0f1c30b42a98eee14f40c641b19cf23b8c02a8ecf066e3adc0d28d4d0c564a3c122801303aa0c0c0c692b4814b08ec76180351dc6015476783371d6e09041398e791cd6038c0cf8e9b005e094c0898199014a06c42ce82c91dde3b641098a3c814b08ec76180351dc6015476783371d6e09041398e791cd6038c044819f1d3600bc12982751de61f843f188c7116a1ffc3df82a9014a19cc939868107fa18ac77782e78b561932120c0351dc6015476783371d6e08ec761819f1d36066475582ed03b2090473c827b1de617240e187e7118a1f7c735819f1d36076402a8ecf0332094c01781b105a2168c983424184763b0c0cf8e9b1d56076402a8ecf006a3b8c1768199009207043f387e9118a231c3ef87a526060af4735802f011206c42b7800684770154767819f1d3608ec3d641ad8ada06643f581ad038508ee11d857104823bcc96792fc8483187c97e423b806a3b8c02a8ecf0ff2090417282ed05ce3aac76c8269041a3bcc2e1823b1ddd09062e080351dc60154767819f1d36066496a8ef304c609a41378eb71d5639e419b85c70092023477782410b5a1a8c3fb88b50fd607040eb81db251a184a96ac5c1006a3b8c02a8ecf033e3a6c6a685c90b863aac777825d04ce08442d68eb71cf20b2476c872d066a4c5430983031de21adc1278ef7031606041b48adc8ff31d6c77892cf0ff23bca967c0351dc60154767819f1d360664131826904de3adc7558e7925aa0bb402487f70f5207223fcc75b1de200d477180551d9e067c74d8199259e231c3fa92d51d6e098412e8e791d56012417681c90fd622d445187f8a5ab066419b824f25b14b3e3ad8ef1006a3b8c45087f98eae3bdc3b086770cad18fe3b0867d0cad00d60cf8e9b006a3adc989863e806b00d40cf8e9b04be09c476181d91d5518fe01a819f1d36066431f88b50fee1fe476181d91d5609fc13e93108c7f00d40eb80551d9e067c74d81990fd618fc132826b04da3aac73c8ef303b6077c02485c91db23bbc0e482e505a208ec77a463f806a075c0cf8e9b1d8607b40ec81f11db23aac31f8eee91331cc419a463f80aa3b3c0cf8e9b0c7e1eb61688ef48c7f0bfc11dc72d066900d602a8ecf033e3a6c0cc80351d560994138827f04fa3b0c75b8ef31cf2091c98587f7116a1f8c1688ef5261a4b5a01ac0551d9e067c74d8199006a3adc31f8ef10b461884127823b05761cfc45a87f7047e000c00281b1259e070239fc1990fc61fac0d88001038108ee0cf8e9b049e168c0cc823b118a1f7c984463f80aa3b3c0cf8e9b05a24c1201ac0551d9e067c74d825f04f23b0c77985c90f5a1f9c46288990fbe4c0477980551d9e067c74d819905a23bd43ad8ef124e6168c30f863f03620ff401a873e8ff309b43fc819f1d36066413592d4a62f13d40b253158d5a16ac2e882110c254b5696a8e789d0f1d5c77a405580aa3b640cf8e9b05aa0b5c7438ef525bb069c96e53119de639e4985c62325a94bce09082c1834e0b0296ac08d047d20d643c8834a59f17543ef42fd841a075202ad311033e3a6c0cc92d505ca0be4755930b00aa3bbc2ce85c703be06c497987de80ab4b5417e82fb00aa069c6a58d4d044a4c5477a86cf25b61cb42d681210dda142c96784c4a62b015496a81a7033e3a6c16d8e8702420b1c2bc85810da61b5c11283310c261ab435b875ca623069c0cf8e9b26223adc989c24d1cd54c460cf8e9b1a96353496f8e6b04b23bc43158755251e14fa31ec6750c794c3e1d58024814f022c05345a786ea12dc1c240559d86067c74d85a703b23aac0eb82f9034e07c477785d103aa014c02a80151a96353416285790da213dc39985150c2d4b5e0cf8e9b03324c22968c08d25ad169e2d382f925a9169e761819f1d36066496888c50fbe4c0c2d39309a61206c22d3c19f1d36169c77a819f1d364c362d192fca617067c74d9309805e39aa968ceab1d864b4496a40a18112038c05052d18fe61f9c0cf8e9b03320b9496881c10ae2172400280491de639e4981823f04f63ada981c19f1d364c061298e6aa5ab069c96a82c084771fcc3f3823d047615c400281c4a5af0664123823aa5ab048474381a705861b3c77a819f05b63a6a968c19f1d36066417282f91d5607640e152cf878e13dc2e78616a58f141c27b528d8e5a3b62937c5ad0c29256e34d86148e7f1cfc77448b380aa075239fc19f1d360b3c1688e871dea130601f84c08e6f1cdc270873e913b0c1c964488f81f239aa445c8c70f79222646688b68ff3188c77947a18f42001a3ddc7a5000d1eb60cd81c3038a0bb40248ee304ee39e23d1c8b511391b860d0926e8827104c29f463d8c3e170c31e41bb834206ea31ec63d0ae622644628888837716c40dd443b8b6e0e7e0d081ba870f0ddc1cf42bf80aa13da0dec5cb0c2906de3de88c70ffd06d60d081b6833f067c1c38ec3034206dc2db8ef10f5a06d20cfc1a1033e3b6421d8ecf03663bd416c93008367068496b419f83ae067c1c38ec30342081c10f8eab1dde171c0d985bb037a003401380411cd63ba415f8eb704924b3a15fc1a10b7606f400692db1d9e00f47438e6b0082002c1c38ec3048a18ac7788257111d06ce77a81b30dc23b3a0d9c21f1dde16641038eab0b8e)) (q (ReplayFast.packedGroup 6 0x4d366f69117014a13da9a5c7430a960d4437a8764a6931bf4198873ca56b153c95a485f8d26109c31b885ea68f154c332876f09e2032c771534586461bcc38e53438bd201741bf83c481c715541ae80e2a52b155494a534187de106a94ac0d9252912ee25484baa67f153c2b4533d8bca17a45f2533b87460f0a99cc699117622ae45e88aa898f142426353378f1e4cd637c8738a6670dfc1df47ab88c611a422b8bcf179a4a5c5e84007800e21e43d54b53895a2d4a998c3f30a7d4cbe03f8497022d4cb60a28bb0a657057c994c161028a0cd2993c4f302c14c9638e865516c72d8c45f4863910a218a96ac54f25a9213e466884ea6470a8414f8a60a6431ce439b84e70df61bdc2d5853f0c52164a2b2c79d0ac94c3639a895b0ae12d962a98b64a523203441144c7895a131a11ec4ad04793b662f4850300ba0e8c22a83c296cb1e44333877296c71a5c456c8af11592d8627184f50e712d7e324875c96b71bec2fa8734898713dc39a860907650e3e1c784c296b3154c3c786f90ee1131e37484c696af1e643614ac7a23207fc9484a3d8d361cd249ed3130e310c361f7853e86170c2c27a830c927704d40a2850b02c5129e03f929a86af2d5c76c8b610a9e14442b487790ace129c0a2930d158e0d5c5b2893b127a063c51e92a10932123c5ac8b6316b6140c2f18b5f263f058498ec073263701ac98cd29d02f52d7e1ab8b65025204d45af83270dbe12a42a2871f097a4c4e2f988b8a62301cc0358024a61b1554253930b829a05bc1ac8186a6130c9c983c6df0e3102ee2aa816f030a1f9c05d81090f4a0582982c16d26070bcc980c33d101e20664648818a5b312a41bf84b8901b233440652cf8cd62d7295ec7191113222440647eb8fd6057a735c7d9116d219e466886709b12d7637f87030b252d562a7877925a92d4e28584c6907f1b5c38c45658a9e124c2868564905720b441544a7a59e2d4c1ab8b6516ae0c843798b55158e153409e818f032628f45b085110a9e159c95084470932120c5ac8b6316ba140c2f183a30e3a22dc45f88cd115e219c41f84d9077e12a4253837d16be04d42624b55a59e2d5c7358b6116aa4b625b3c8d310ab22bc42a4b558282155493a834116a60d5c5b28321257a1bcc3c9879d16ce2d8c5aa88cb119a4c025aac54b06821d943a18b54a60328f41528b5306ae2d9419092fd90460dc295ec16f0aaa0d5c5b28b530de64a845ac92bd0a22159a95ec35716ca140c2aa84470932120c2478b6316ba2d6c2f1854907460fb438e88b7119a213c21484270156195495e8188a5b339ac5b092d78aaa4b562888568a5a71924968c49108354b3e1ab8b6516ae1e2c3bf8b6116ce4b162a7851125194af61af8b66a50f1bcc18e9286a56b12642b5528d8f2615a2939c5031def178c38e4ef389fe11a42b04ef18ba21852774c54f0a1e15a2771c48508853b665ab8193032a2b1c73c8a3c9d6f17fc2c98eab8c821d2c3ae4ea181964a5a3edc82d0fb53a1e2478566902322f4408473f8df61bdc2c9435796ae0d5c39f8ac686af1554735835716c10aae15588ca9cf315540a080c71ae139ae5ab816f0aaa05040c280c7032a28f23f9c3ef0cca10f23e8c7f30fa135363a7874d0b25256e258874d0da922ce2d58614911f12b4263488388f20fbc20c485f87d6107242ec4ad0985207e4428882902b189434d82e690031e940bd45718bfe15c23ffc5cb0b56256a3fec66b0cda164a3fcc7950df2154c37186e70e8e1dbc3fbc65b0cbe164a3fac51702c51fce466887a8fd701ac039929c8adf145c2b747e782963a820bbc1770176061239fc1930e7d1f8e41688148fc3144c304873c8fbf21ec3ecc8cd11951ef62a586f506961d923d6c54b0dea0d543b247a5826604bc012473f96c21a162a783568bb70e9c1f345d9878a175e42e88c91075170645e885e86af143c1ab459d8282058a2c5c5cb0edd15c637c85530bea164c3a7865b0edd15be0a28162878f1b8c373859286cf22143ec43578f3615a2176c883110a2302155c8cd10450aa61fc853e854f153c96242418a0e131211ec389098908ee03181ad8fce23143d841998bb6176427b40e38e0a1dc2052c1a30bb622ca050c5870b164af201ac19f1d3608ec7619301006a08ec4478ec2806b08ec76180351dc60d94050823b1d8600d477180551d9e067c74d819901c63b640528e79035a3aac14082731de63adc311823d0fea231c3ff82a70556075c0f886730d0a49cc77782411ded06b617681d9054e200445a81ad0e7d029611d8ec3006a3b8c02a8ecf033e3a6c0cc80a51d560bb40ec8049054e4b4c0e040a581c63b6402a8ecf033e3a6c0528ef705a23a1a120c5d10e6206c62d5861281c70154767819f05923a6a052c0a104763b0c01a8ee300aa3b3c0cf8e9b05a23bd405287fd118a1fcc40f92d11d6e09d4779876103020d5a052c23b1d86067c74d82a70556075c0ec81f10ce61a147558eef1de6175c39685ad0c25028601a8ee300aa3b3c19b8eb7048209d4139823b02263b0c0cf8e9b1cd6094c73c80e3014a075c0f68ed903e23bbc2e881b124e600bc15482ab0ffe231c3de80a08553067c74d803504823b8c02a8ecf066e3adc139823b02263b0c73582531cf2038c05281d703da3b640f88eef0ba206c413a8367068a0d1c77b8731066a) (q (ReplayFast.packedGroup 6 0x21f496087d90be6505409484bd0dae503c9ead3d517b5505603f8169176214540b092db027613d45df8add069e4d2c0b6817b17b6060c29e94138f1e2d64055876f282309b4087540f8f1e1d1c37c875d0e6a1dbc2d5939b8c4a19323d5c95312aa4e6a1c6c95312aa115c3d5846317a22f3c06280bf0f4a0e329cdc48b273550361be86d710b9502e1ae8186a81321544698768a80f1d5c44745d986fe15142ec84baa80b1b7c25e5403927a12f2a00c42716ce1d8a9ffc03f02f54ff629c841ca7f721543eb53f9a6be14fa9fbc73b0bbe0f0a9fac4d70e314fce1be85df07c94fc63ec8838a7df0d649d353ed884e4fae2918762a7d30d7c3b853e789b24a8c1e145d78bae12e29b9d37309714f9626a83c0a7c71d0c378877d0ec910e6316843907f54f861d3843ea7bf0fcc20c53dd874610a29edc52308514f6601d8398a7af0d7c1ac8bdb17624f569a58bbe918f053c4635299a53212e29e9c7550a7d0e36441817b071a4a729e8c0810a26183c9c653cf86fe12ec20493cd909221829dcc5410dbe4ee29e5c2af021d4e4e32a9392a75f4ebc6b853c9897617cc43e8560a6df15149b7486f8e8621bc460536f86fe4dbc25d53c78f5e22c29e2c757267d4f0e08f8184828f051c01253c18b720e6a9dfd31309714ef61f7843ca7774ed456e53b98ac24a6425e53b7818e06129dac16f02f54ece0a38126a7630ad408c53af815610a29d6c7470ee53bde3c38ef6800f001c2b953ab8e861d929d2c79327494ea62d7839aa74f072c1895369a6d21c529a1c87526864d341be86d7099118be020862ea74b1c149bac7470ee14da626983bea69b178c3c3871ea6874d7443a85e30f0e0efc269871ca6471d1c3b752eda6fe1dba95bc3ed084d4a0642784269dc7072c1854eb7882214fa745c655084d1f962d7839681531f943e080a89bdf1bf439d48cd8f761eca464c03700761312463c1490049217e2a4885e918b145c9ba48bd807e4bb245dcdef269922d62fa8eb6915f142c94048a78a2a4da244dc4fb268515c63ca85708c7f170c31f489786324a0a446c293264522162a88ee285fb068c17e487983c63a2a416c1eb256d07060cd81c0838b066c0e241c9833607220e1c19b038508fe0ce823e87070dd41c1438586ea0e1225fc4a9097d10a62a48428897b12a425e44b9895212e22b0c5470ac11d962a58764830715340c147678a961d9a3b1c54b0ec51dae2a5876a885f1524217442d8a9210b2213c549084d10ae2a4842a903b20b440e480b905a202a437c88510dd1f3e44287ce9083221442047b5916a1ed23ddc8c70f7520c6463883090ef231c44d4849915e21223fdc8af0ff51fc645787f090d322f44344875917a22ea435c8c910d521164648844900b2324402486d919a21b208ec8cd0239205e46688169043208445348739042225a41bc821106d1f2e43c87ca8f6f21e43db47a1918a1e823e2c8c50f8915ce44685728a5321dc294487190e614a2437c8750a5121b6437852890d721c429444d990d61362434c86909b11f3e43684d8823b1f3c08e41c78336071a779c5471de54e8e00d82c6a74305bc9abc141030d1da62a587688b17154c2c54e878a9e3a1a9a4c51726914b6e28a9356a52b11f494a4b658e8e2d922b7c3310add09062568240a51b154c94647e78aaa1f9a6b8c5551ae14a3e0d392da872f0ddc1cb439d86ee0e7236ac4b10da93b3e0d2928e824f12cc09341d5834607522b5c54f0ad5159e2a78566899312b426444c5895a13121fdc37b07f50e661bb839887370ddc1cd443f8aa210fa1d9c379076509160d2824488831544220443d8aa210f2221c551088511162a884448eef154c3bb476f8aa61dba3b9c5530ee53a6e0cf8e9a80ab015476742c7834e0b1a162c1a705890b0e0d382c2a4db069c9364169828a05a20c5c555031506162aa8184830f15540c347718aa61dc23bac5530ee922ae28688aa96b31d1c5ac495b8dfe256a96fc1a525bd4e7e01287a5273b04fc0b050898a2e177c0ff81eb03ee07f41f183e7037213cc1d583a921a242c4844816905f94e6e03f8111017a030c3d2817b0a764a741c68418a68711849a145698a9e14342b453998a9e12643ce856aa72f1ce439b8b5b0dee3ada9cac12902f54e4e5ed93918e8e0d7c5ac530b8aaa4c2a9c7c16f029a0d640c6c555031949d62aa9274a71b0e9c23f83e68fe7111c22e8451179e1fcc5e8538b8aaa05bc0a680c703094e2628987990c121cd29c3c177004906262aa8188a70b39ac38c53818aa64e029b5c447091211f49b58bcea70716043095381829a0d7493a438f895a1bac1c7458b8e06162a9bfc6eb0dca1fda9bec74701c54dee3208b5ca6f3173430b537789ea058a9bac16302be13d402c873b0bbe0f120bbc55502ed4dce1be83e0a6db0f3c27b48ab8a9e4db2419c2a30d2d1e8e3d18832907b22ac41e484b910a212a9b8c2bb17614dbe2eb83bea6db121c2b3536b88162f429b4c49700fe058427983e6a6cf11d420b4e9d9d3a0dc29b1c6f10a961d0c1a39362a6cb20ac1b8536385421d949b0c2ab06e14d7e3a587490b254d7645e883ca6b319149ac535b8c9e0a1a9acc6410b254d5e0a0807f02c14a563349294a6ab1d1c1af8b64a6a7153c3ce8568a6a31c7445b88cb919a152c4658764a69f1d7439a85ab0379) (ReplayFast.packedGroup 6 0x13e43008bcf08ba0dfc2b0887d0be612e4a0f8bd307162f343008bcf06fe2f542a084f908ba158443e85f309721b5c43d87d910be145c3cc856f17622efc9a58bdb147b1d1c37c876f147a1d72300c85f07162f345ea86490c02111c228934117a1180642f864907162f345ea8bd30a8213e42b0887b10fa21fc3ec85f310ea4d74a1084b906fa4a4c5e883a327aa2f649eb815f00b20f0c2f4835700ee01bc30053d592a625542b7940f17621fe49ea542197aa2f4c27c85410ac221ec3ec885f0dae503ca0fc6df17b14d162f49344a81f19243cc856f0eba2ec43a393d4a52711dc94953d7862e1c7c38c85e90de60d5c1968bb0a63f1e5437c873c90bf0e2c5e68bd517a62f5c234885f17b21e1ca078bd517a60e2c5e68bd710be2f6498f85410f0e3bcc43f935d10ea178c23484f902be01641e184d30dbe1c5298fc5410f0e3bcc43f887509f20c5c36f934c90bf2f545eb885f0f022f6c3bc838b12a6255498f53cb86664d3e03e815ea63f1d1c37c876f0a2e505c99b8333269d217e5ea838b179a2f5c5e9931f10be29545eb85411de621ec3ec93d690bf04a442f47e7828205dc3f387a490bf2f4c27c85411de621f42f984bb06fe2f3c1be8881115a21ec427846911062f441d1941f10be10b42f380ab06ae01f49e5541f8c9e19545ed941d8f1e1d1ca09c6f90edd4c7e5eb8bd30a823bcc43d87d9263e29549ebc19115ba4f5c9d0531f8a2e254c4aa941315ba050498f541397ae2f4c2a08ef310f61f64960856f176204f428b895312aa05ec0b5853d02e605c45df931126960d3c0b08bdb030613d4a09540b862e057a9fcc4e70eed4dae21680e90d2d4bae26f84f302c947063798bb08753183424b82b507c608d401f838d8b7a0e1a1c5c38d17aa2f4c4a98955071601e403f807114aa0ea45ec86010f4a3fec5e78465281e1df40c88bdb26aa2b727fdc64909124baa1d4c95312aa01e4038929d01060d5c03f86090f3218040a881570f4a0ea439b87e10aaa35c437384e70df6024c9fc460192aa254c98c447d828235c21d4cadd14aa254c4aa86090f324d2439b87e117621b8c37387f909ce13b437d831b26be2f6c29f859306aa0fd41fc8bd101b602b41b08ffa87172f4c2a084f912a60ea4306936b02520e2c5e791c1088e11f424b8bd114aa0fb4a0e8bd90dbe503c25e877d10b62f6c406884f03222b740b78141274235c4a05834101562efc5d88601250d507628a83330f321f84a0dc4f502cd47064a983a90c1a2f4c9b5838b179e04cc09485150a8213e48e083e707c62f641d083a706fa0e1c5e884bb0c8a112c1f6885b281e213c3bc84270c9e1af21c5c64909120e2a9b5c51525d3058445391a1828237b452a48bd90aa22022fbc14102cd0ea628a8bd30a8213e41ab88bd234204cc97185f7088e125c52a83a917b2503c3be8bdb03222b740b7814128160cd40b343a9979e11f45e883ed092e295422381290a2a150427c895312aa05a43048bb106360ea41f2837d098212ec9c4885b10c21bbc37c8bbf101a213c4248bdb06a20aec9b582f301c2180626a8428875304cc27884e509d60eac1d493890f4a4a7437383c726be0aa22fbc129179e14545e9854109f2254c4aa91c117b20ca436f84bd10b617cc42788b925d2177c30085f70e361c7c1c3935f0dde134c378877907c22f6c1d3876f17a2193c9c9c44b256d4ba65e7851507ce0f8c1d384c117a2112c77a90f503ee494a8e0c60907ce0f8c27884c12711468628a816102822b748d091c0917b0d5c5e9895312aa1924244939302520e2c2ef86010bee18249af8bd90dbe0ca425e85f311721c6c38f86ef0de21de45ed86670edd0e2e09783e325d20e2c45e53938912470628a816109e60f9c304932aa343125ca0d48bb86fa0f921c6cbd70a2a2f545e9854109f20e3452a846f11762f643c38561281e21fc43a908902c2058c041831706ae179436f871ea11305046f6c19115b922ee5ea8bd7071a2954237895312aa422445d8079010601c494e8357056e0a8c9c98add0aaa05040c28ded0942033c4004ded92a6255494e8ded2382055c3d291a125c6024c858853f05ae1d4c8e35393871a506a45dcbd521122f5c1c68a5508de14544a9895503222b740b78141030a4a6c0b0833302664b8c45d84a12643033c06a87a4a1132f5c1c68a5508de14544a9895528362b742aa816f02820614844804b00f2020c1ab82b705464e4c1e9817b02ae1e941f9841d0eb21d6c3aa9320a7e71bdc161539392a625546f691c10f4a0fcc9e9841aa38315bc8218bb1177e4b8c15d90b123220b6c16186e3238d42261c6941b15ba05040b7818501564e845eb8a5508de145494d8161066604a4099835725c60a8c45d847317a24e4c844878106be2f6a844c54109f2158443d887d1102213c2f988ad085a12ec34b83a127e522ee5eb8a5525360ccc1ab82a3056e05a428a8953006a42c484481dd23821c9c45d541b83222952a0cc18515b94e7e0a1939e8f570e9c250438d97ae14542a084f900fe0e343d58bd90f0e158443d880d281e058496d813b028a2efc56e8bb1282b0d3c943540f89f204a49dc47ab97ae14544a989550f5650543bc878117b61d1c37c940f282e1dba05dc1410175505e336866b078d50563d5807f02d22ec45eb838d0a2a150427c856110f6)))) (q (q (ReplayFast.packedGroup 6 0xfb41d18655084e214c42a8bd511a614843b14bcd876613da5dfc38b17621444447851127892ec61c58511267e2f4c1c591c10f3a2f5c1c5868517b214449468bdb0de213f45e78545177e04a436f84bd0be622e438a87191092178c18b831d06ae2f345d8808325a12efe1c5868517b214449468bdb0de213f42b38bcf177e1b7c9dd87430a961514254838b02da0d4c3b288cf0be621ac25c83ed06fe2f4423d8bcca63702b49ee52e98a8a102c9e684b8a54f12e49898714a3832f4c254838b0a2222ac2b38bcd088e123423a84fb17ae2f442a483a30d0a4a345ec8bdb0bc61bc432a8bd51f3b214c46893ec97ab21d49ae88690e3a0f0c09d8317265925563e788c092a73e7416b8f4290bf16e41cb47f38e8e142c447937f0ede13d4844816102c608a411186be87170e2c3f9877910be142c5ea895312aa04d4263888f17b21df45ed874726fe1dbc27a870502c2058c4648335234305ec949929c94ab0fcc20e47f3871629542858bd5026a1fcc0af816300fa46823f9c38b0a1604d444786d7098a0df45df92a7179a2f544aa895310be29549bd8bd90a020c5c19691c1176222dc45f86f3057620343ec92a326962f6c2a987470f224dfc3b7877309ea13c41a081610fe60bcc02c93e4a54f2954041885f0c1a2f541c5850b026a4ba252ac38b0a162f544a9895506ae04d426384c5111e2f64995837d0dae14041948059119250645e6931b0bd2295423592a6a8330e2c2858135098e4cac464895312aa01c498c531b826a4c6a9bdc6e9285d4dc618e871890bf0e2c09a885ea65b01640b351c1862e0cb48e08718a5f30e9c21e52d1828a059a8f8c64326be1d7242fc38b17ae142c5ea895312aa131c262888f17b20df436b85010f0e217c5e684690bc647c43fc887f1de6150c5e79293098a0e5498c529380de48fe0a18160a3e3178c23487870a020d5c42488bf25460f1402c932a90bf2f545eb838b098e2f643c385010a16223c36b823d179e118c2a1856110fe21d442483570106217c38c86f317620cb40a2929e90bf0c5c18e932d253d21262f283290e3d1fe643a935d26d1180603f815e88ef19943b7438b909204a4300877910be0e2c5ea8bd30a8213e44a9895508ee12f42f988b90ff2075c56e8bd90efa2f6c3a386670ede1bbc3828bb1063a1c6c2ef908925f21afa844c64526f52b760998517285e0ccca1286e709ea139c27686fb02ce0f1c9af806f0f4a4a7415447f997a6150409484f90ef211dc25e85f311722f341ab87f917b21df42f4832917b61c6c3a386670dde1dba3fcc13306ae2f4c2a0812909f211dc25e91f110c24a8c42d812f179a12a42a3895312aa145c3fc85350a5e1d043a4874b177e0b1c9688bcf07320dfc91f8add14aa0174844929307820f1c1d086fb09ed2b764a989550fce121456e8bd102da4c861f6886ca47f1d4c91f52d18e9204bc1638bbf0a7219249688a5500ba1d4c949c51712a625549cb815706624dc476951f1a8462f323fccbd30a8204a427c8477097a2184951885b109e04cc5e684a90a8e254c4aa9293179e0e641bf87f914aa01740c883c115ba0e8c0a08d7126422f423fcc95312aa47c43fc8bdb0fce2b740bc8bbf0e8605b443683eb07da2f442a884851c6e14fa8f8c517272e2d6c19892f323e14a4e0998bcd12a62554324875d02f21b9c1ce9293083a107c5e883eb07e612441d184290f4a295405580ad0286506223bc13302522f345e9895312aa1b5c36f8bd90a2e50bc9cb8b5b06ae4b8c19892f323e214e43a4935f116a19142df837d0732106c25d849108ee218452a8bd1254601741d18447078147c6755875d0c8a164c37b86d49093180442f838b10922f526f6c4e1147b13d40b0489b8c92124436348498ef22f345e9854109f22efc6f68bcf08ba0dfc424943717b21df45ed87470dbe12e442d8861101a213c951942d0ede1dcc27084f50e0a0d040b08bb100b24f94943484997a62f346f68bcf06fe11743bc854109f20d5ca0f84b910c24a8c4248bd90efa17a444d8bdb077e29543a383a3268e2f42424cbd3179a37b45e7837f0a8213e4a0f84b910c2212442d8817101a0d5c22e8bbf0ef2254c4aa856f17620c6c15d8a3d0dc61b9c3fc82c3036a0e5c5ed91db21820d4437a872d05e2077c8f84a3d977e15bc5d882bb0a2e2f4c5e68bcf06fe28f4a198bdb0c6e1d0c1a884090a4a0cf2a0fcbd3283e1de436b851716b615bc755895312aa50cc322859326be1bdc36a82c1287305c40bd54378a2e0ccc9bb94249bdb1924a1b8a55276a37b2a1bc17b092250d629d841aa8671d74a18c53d02f550be28b8333272d50b6327866517a250ae1d192b6a84b145c30583330e79180642f838b179a2f545e9854109f21804094942517b24f245e7942b097a17cc43e8561088e11ac2288a550c8e2f42a15c6df17a54f262a084f908ba0dfc9e45429818a0092a12c129179a2f4c2a084f9284a1b5c37384bd0be621f42b0845108ba2f445e786492526509e01f839ca84b145c3cc895312aa04bc0999397177e0ccc0ab833106ae4b8c5d882c105763b54866805d03de2954159919aa847111c235845108ba29545e88bcf0c8f0fbc09988830836191c1ce542191060fbca07c39d0b6a106a9cbc799272d4f5e0c693d5819a034c012460187162f345ea8bd30a82) (ReplayFast.packedGroup 6 0xc42a8bc39d083120b60cd882caa2b154c2a787310f3d544e0d282450b120092718cda91adf13ac27684ef09ba38c46b74dd79bae35841278d7a9baf093412c8dd6aa23356c6cc82511b6937766ee824d1b0539566f282571c41350e12c8e54908f140c42342218b62088401c839e842b08546a14e3184b238c25eec40717b9543e35682b6aa1b17440ea5503868a2a0a6e1c5530aaa540c6e194ff29f353e458e4dc3aa06154c2aa8af1185a351e1a98c109a87174402681d49a8335046e18d4703ba36726a0cd4303b2078c6a04d439a8607bc6ca528b88464a2aa85c0370109542606f804500bd540e2aa95032a0f0d341a5834715dd540e2a985552a0630741a28afaaa07154c2aa834306922c325bbc5530aaa2ddc2a985552a062b2ca82c353170d540e2a98555068a54061a38ad6a9ff0d541a88afca9fb126c08854fb830202caa76c04729d953e61a78c6aa9ef099418854f5808e071a2e1c6810b8617b2a79c04929d953c6026802496ef2dbc564834d16ed53be2e585510aa6189434d8670a9db17240e254eb8bda387643987ee85e30bc470e8de503e236926f9c5170e790bc61788df303ea3672178c1ed03f636c2177c2f109ae0bba973c03107064b9c051526b805e49aaa74c8370f71539e2888e86a9cb0e8c2288428a9c727744ed8024a9c31bc43bd8762a9bf13d43b7827f0ee133966728cdd08a23402a6ec2d5059642a2a6dd4db05aa0b2c86354dba1aa0b3c8ef430982460c241624cd788c6335aa6cc44d08a6336a66bc45708d2335a672c44b08ba3392a6bc5090dd221721ebc3d70b5e00ec1ce54d589e60f3c0b054d38b5616cc39a54d189fe11442b0411f823e023c012463d8b2e18f2a67c4570caa533c3b184cd09a6158445e8426a99f234c46a8855103e109c2658560a99b195474586f52811532e2858073026e0582a56c13502f54cf627f846911950e6e01d85af07ae0e6a735c6f11cd53a9645688809d2742fc0c08fda908f11744234e8f9d2607c40f281fd1d1d3a4e74981f703be3a92749d4ad1d254ace1ab933d2566302aa60c50108c65302a64c69b0361531e50885e3139d52962db94a5073d5316a6194c513a6118c4e354c588d211744f254c3941a273c22989eea9831e1ca1754bf826a1312a5ec2491f1552ee8cd91ab059a0b2c16491d7209a515c85d52b98dd64ae442e54b990ca202c17154b7a14a440412590b8a96b3d2c8808257217152ce168907ca96342ec7a68257220518c696f8631295f3b3c29f4fafa2e646d41248faea85b50b438e54ad83d64202a51c21925c551d6a3a8af8a403325415d8c52a3ff05b4a0a834f2945478e8f191ff049e09347c951ffa18e094479d51e3a2b2425412c8f62a0af415c8f19195048e431a8f1c24b049e42a282bd159227e095484a504fa09e415c86582d92029415e16b82d520ad413e8f1904f05b642f28eed1dd23ca48243889200a3bb52b48ff870f23b952b6389870d23c552aea558f3b048e3ddaa55c24d049242a2a54cf63227e094c84a54a78b6e06d2a52c00f00222d72a51c80f10320ce2a50c505267d527e01f8024a7571bc49d5549d8a861582a4dc54308c61582a4cc54308ba1582a4bc1a3034208baa4ac5df28fd4dfe01e804109894bb69bf92ed0d85524e2918426878b0df41e2549190ea49caa47c8d310aa3a2aa46c2c30da61b443b84e6b8e3239ac3b1423d8a0e08f21fdc62907f5522e2bf8610a5db1d1c84492ec8eeb2d743ba5489817a030c012407582e605c403a806d0049521e2458118a90b3534967c771259e1dcaa41c62f045d4ba62bc82c2908f0dfc1d1854125d2102c423884526ba21f41df870d0ac152063a188caa8ff138c27983e4a8fb095484c547b8b0e1bb2a2dc08128b551263789448a8f304f43f1d34b0fc64fb2a3bc6f505e551d615d8b0aa8e7125c08c53b382ea4ecaa0cc34f027a50540b6881306ce060a941c4bd28324a0aa38c25304b2411aa37c5ed00c651b63db889482970fb421541478296051a745c45f07da0e8c7454189818e0622980c2bb069e4c04a0a495592aa1c72a35c64f0edd51a633386bea7cf15241d193e6a82b04f4a0a45c58b8a001aa33c5870c9951960b883fb0a7d518e0b882c0a6f74dec0c15461848a09ec3a78776a8bf12f4a0c82e0a8bb3e1c126914ea5c34b843df545b8c1a125c1f15459848e094c7b95457807a51562dd92faa8a700fc1c341178196045a1ecc54509790f2e1ec83cb09ed17362e785cd09ed51462a084bca89f117c2ec544da62612f2a25c2bb14d951263be9442a88f1b7ca2148cb91961582a22c6f10de629caa21c5412805510627e943f8dbe1514a01543d89fa151436f86f3280512ee1bf84baa8771bc43798c4ea85f1c64a16c2ed0ac1508e37886f318a9507e24281188ad712042b547e38fc6235aa0cc86310114fee246856aa7db0d4494353e581060cb40a2929a8723122c0894241872204e412053cf8cce1dd2465c8cb10f5105e3248416a79b144c30483dea78b13ec9e753bb812200929bdd3fb08594cb6165833ca3830df420c4bdb8cca10f25ecc4f503192f5e6a6876e97631bc438c48358c4a164a2b9c573106a0e0a1c5c38b16aa2ec25e9c60b0e6d2f46447885d0eba04dc2da839a977f1bcc18e871a97632ec409a8bbe979f178c28186f10a96)) (q (ReplayFast.packedGroup 6 0xd5aaf0c2c706294e961ad93a49097212c45855df927a4a9c18e85e318514a9e281854506fe1b7c953557d87da35361d1957c8bf317e43018d4cabbb1bcc3788c2cabb709142bb92faa92f0de425784f6a8cb006c25994648d2b18e434a539d8afa161430894968263142c098939ca77f13f49df55d99216064c4a255d79682064c69455d584d209943bb55d39a5a064c5a255d19a5a312c9b98c8cab9f52fc28593c12afd4e7e271939eab9b087c1e88042ab9734b4ab58c8cab5f030c0e895aeab933f441688f96ab8f097c12e8312ab8b27e40c98928ab87138427a870524fd1b1633395ab0f221b12ae0c4db09d20582a5bd4b72b8209541239184ab83474c127914ea97352e41ec55919f0e12dc7915145a28a095c1249176a28b46e41289144824f04fc093537789c24dda3eac14300ad1f4e27e87d30faa17cc43a9590ab7f15f42c294532b7d4ca628a807f26521802adfc61328fd507e159941eab7b529c0da85bb0eb956ee0b983f7013156e65c68ba90de224f2adbcf2f1e3a095479155b5834e068c18855b389ce12c41638310aab70514aad8166a64f137c99355b1a452418c25b9216ab5f0eac02b555980fe5564aa3556d868a55b29bcc3e707c216bc1c346c58d8a1b0c2d59378ab5b04d44fb89f90f4956ae3a386670f221dbaad4c51502c2058c0418334ab4f569c0c98195144d569e536818f15e94b1e1e492c6ab4b56940c78195167d5696519819315654c1e27e9306ab471454a5f813507a605821e4c515297e04d41e48160955b119c231844d15594dceab5874305764a064678819067921ae254854510d5132e32a93250d2e132c94088a8a64b1bc499245d78bae0efa034c4fd0dbe50fc38c8129117205842f984f326e5019e033800100d11c5e38b84cd0e3d176622f85e30bb1568645b87d92ad5567e378959d8caa1da40a5cb67029556662a284fd2b312d8e5b18848ab374c042908954ab33178c1bf93bfa77e1c7a95ec6f3257a5052acbd4bf2afe532c9e0559599f2316469886f31279564e0a2807d065a059aac8c4b90e3e52561be9494a74f0d6c3828145065a4e9a48ac913122a0092ac7c14300e20582ac6cb452b17063c55c493d8a0615141bf86df12795626ac4818f14f2195453f558996121954581558794ee063c57f55858eae55faac1cab5031e2d02ac0cb23031e2a62abfc135111d4fa63a393e8a8f715dca3d53e188fe4f82abec6f10e861954a00557b85360dc2abcc7050dfe0b12abbc50d08f6159aabac0cb0cde110aa7fc2b329fd55ce14c8370aae3120c2b384df09c610fc29d8184aadf151425d556d86860d1c57d54ff810251caa24c501289147fe15d91fea60305b4980546181225182a27c4fb289d3bde27f8ef68bb313ec2ec536f89f64dba9a6c4ff269953661a594fe99cb335c67254d588ae5362255c4df29a90476255811caad71dfcab5555d8aa6557219dc541067553262e594c8a94700e4a5145078a0a13121c7c507071d55ae3a183472acd55a632a94930ecd559e3788764aacb3bcc2348881115a1a62ab1c7030dfe35343fb8772a58f12b4963493d927a12e221cc53f012610e2ab0c14102ce05dc988555f87da5392aaec4af06f2145c37c84f6a99f1d0ca67418982de0622aadc4e1062155662c1857b0c2e3a3c30955579c1a36d41688e50aaab01f430a536786ee0dec9b355538a0a2172aa8c37b06f2120c065843e87bf0ddc1bc85830af6143424a83df07c20204309554f891654d2aa6c37706f61072aa5c0832a8d4ee628093b8a0c31bc4a405021a09e41841649020aa930bfc43c54c78b1216342c885830af628345088985142a266c18487e2a983150ca6053cda98e2832747c4972a6921e674793cd10f2422c0f78eacaa8f0ddc1bc851507c95516a3f929aaa87124420b5541aa7e458c12a9140aa7f091c12791a4a50b14541bb83790c1a4a1280ac705202940962239025082e54f6a9e844b08ba2722a9ec9d908a2271a20bc37706f6105aa5fc50b297d54ee3a385532a730dec257953782de14faa9ac37706f201fc28a83e0aa6712145ed5531aa621e2c3c28a20aa6326fc3be89c2aa5f0ddc1bd8649083954b67bc8fa104963d925edc37b06f22f6a9e6ce8f1d8a42cc0ee9118a04b0ddc1bc93cc861340943c0878d0b26549c3bc8308aa57145c25783790dfa40560a284f6861312bc1bc89bf1386154c37c874716b2504c28b84f70612537c2a984af0df20de428b84f7028224740a2897916b2004480a812913220aec136819111da4f2c4a0839f07160a5c0d590a8a02b154c25786f906f2145c27b8141123a04ec1bb94d71366150427c8b5906821d1c1bd901502a6054499b853f0dae05ac25e885b04da0a0c33792c1021e26bc0c180ad11d940562a984af0df20de428b84f7028224740a2897916b200440c888ed279626444a0839f057609b480a5529832223b2812c5932a4e28443bc89b70f062854812874728262d6437c8553136e12bc1bc899b0a2e13dc0a28985057609b413c801125f6259c14d94ab227d409601182c6a02b40ec80a81d92049549e3c48787136d54964449414aa4726ac1bf89b2aa4327ac4eb837f140920f6229933b107a1a62a8fc0bf07ee10faa8ec79528250cee27c856086730cec2938338aa371184652465d8cc619742c955198396) (q (ReplayFast.packedGroup 6 0x4d84a3c8129288234a419394412cca572c0b688d72ba220ac9f2837105422e7aa3cc70b0f3e01fc28a817d2b1e4ca4b07860102c251e41b0813b027e419ca6382c123de05ec167929d21d2087c020947ea6c30c9c38588a702525104a39829126c2572a453d3290c1a229a034d59907fa5ab43858d2d09fa151436f80690f3e34dcb5481292bf212f49f285f32cba2ea2b54c07f0a2a05f4b0781612cde325c62a8361027e0aec16091ee80d30ff4b568d2d0dbe151427e959900fe1454193870b092e01a4a11960f025212f4432882b28e60a44b378370ab330ff4b5683272b321bc4b548ceb260e22dc3ec956b18e55aa61fe96ad2b321bc4b168327127a5aa469485e30e2a3232b54d6a9189604f43f18c8cad53323438a85df0bd22e7c03e82b5065a5aa2adcc32d269d5666b1683271a5a33d42a286df06fe24f4acc95b909724efca118d3700fa21942ef832d056a202c0af8235025206a417156ad82fa1c2ca5f850b026a0ddcb3796a70482563cb0794792d574a74a5656a78a1655fc3728135297e5614af694ad25ee051495f96a087532a341d48ccea54f17a465243a9ad4e330c37883a90ff24a9c65296ab02525104b52c317063a5a9425356ab8e16583c6328c270e864c02953c5e3254d0ea666185450de20ff4b558ca50a2a01fc24b8069062e0ca430083a917015aae378893d254e0c5c18e83290bbe309c5c082b500fa5aa60e58232ad4f26dc4da850b026a52b40b8817318ca4c443a1930102c25a960a28c26ad470514af655b9876a15141bf95b90bd24efab50c3612d3f47bc83382cf21d15a7628595ecad3721d49835699916e4c1a38ac6f102da0d4c3a196512ace233c468881910ea1c54166833c8f7f1ea43df569785361a5296cc54525b14cce22f9332ad2b119cb49c0ad2b39210642083bea6d312e443085f3254622e49b456918bca1c5a9fac87527e95a3e2278428a63711841f6931aad1b0a44087568b8a0a223a987c379261d5a26286928cad0f22dc93956858ffa1dbab41c6f125424e6462e856718ce120c9398c61116e213c745540d90ea4d7438f940d077d5a06382835b0eed4f3e382835b279d109e3408426881b119c04e8639081959fe382876eacfb1bcc1908718acf70fb44355679905a011c11d566d868a59b2036c06d004959de375888eaceb1d1cad5879121121d72b10c47f07a907060e087b0839f0d6c5b240c5ac424c1a036c8c7039e01b406283af00ad59ce04083e6ace32154430566facde31941a68c96acdf0d141a98cceacdb0d2460b562189ae060aadfd6210bd20d146524613826656fc9cf95470af6160c309566b8b0616343849496acd315f42c28610accf15ec2c1861087ef0dec1fb87a4a8f3284c4cc947913055996a208c8cacc715f42c28612acc3046408780cb0935597e27e9402acbb22e442455f9a84634b4afc8c548e030c4c1858701058d51ce03f9472acb72a6453d85e32ca159663ec8768871b01041c656578bca5942b2ac69d0edd594e6478ced0bd25946378874306a64d4234cc6390d31593e1ed8618ac9b00f4b14564b8b5608d2b24c6392445591e907919d04ae3e62b22c121058d590e3a58244ac8302aca0c563f8c720a7404e8f82a8cf15e4a33563da5be14fab1dc62b048958e62f19254a75317945c543d187a24ea22dec5bd0dc107062ea81c0ac6f1384271830eac6b02b4214560d8de658320a4c30b062605241635223a34a486c3409222ac67536c82f901f2c630b2482a562f89ba14fab16c4fd0a0633aab15c44b293958a62db92faa853111c08c40bf817e50a2b13c1ab215958962dd839eac4719a40658440ac4331cc2f48b72ac3f17a42a2837f277d5876048828cac37035c01256198a02150c36f9298a5df138497756098dae4a6296dc35327554186232844b155520fe18b883e8ff31fe44dc8ccb1376418409481350fce3314b048a8ea0c314042a193a102de4b6c2b0887f10ea418461486f3063a4c1ca568cc4a5b711742328ca725b62a3ab0ac7e725b541868308c66ac27112c65e50618a020d041ae906119a558363788c58ac171f8c53f47f999962c64b05960d0ff21b5cb0a8ccb1632582cb0686df0ff314042a18ca708ba158443f814507fa4a6466287f9297d58366658b192c161c2cb069612ac2f0644547561399962c64b058cc50a2a0ff4385819127ca2a3c03f9329025204cc9dc844708964de41d38cbcac1f4f9499447ab87ca1eac1f1560b9852583c653960b0dae584cb0ad5f31989584e614960f2c23329c37995deac1714042a1960aac1f1454b0786d72afe1b7c662560f8de6140418e8719116e2034a0a8c668ff3142c09a95cf06fa23243fc81650bd20cb45c1560d826a06449f29329151d582e22e856110fe21d49b8560988ca4ee2b03d3a7174958162da9452ac070e9ca8f53718de64dc2affc6f12bfd4a6622e837f25321582b00c441088a0e9c25243d987b24cb69969306abff117446555fd82664de295ec31d257957ee6269479191d30d661a947918e957e618e9440953b117454e55f78e322d04afac6d72be7142cabf55f191124a1aaf7c35329014b6636f92d8abdb04d4ae795eb91920582af4c5e317a9579e6488c792adb1b7cacc550786920d1460e4b0daa0e55b4586546b8dde51aaaf2c88d05320d5aaf1c2a10536) (ReplayFast.packedGroup 6 0x2e0a461c3a312a90f2615085e5079122ee96280688e3f15141bf85e3252111de18e8c28871f2e0c65e961f08f6329a034c069031e0e3a1ecc4fd0a8a12e21e4d3390e3d0f16333866f1a3d0a8e2f282a316c50e3e1e28515136e26d41c78cc3048204d4ac79318871f0f1428a83c918ca13f41c792bd184d0e3e1c783c527ca1c141e28515079201a45c083d90eae110e3828747084f0d6c3b843d981ba0e2c0d582952d0a1fe415b863923ae1d648e9438f878a14541e48c65199e59bc1c743c98dae1b7cabf8cc2871f1d0cab388d110ea233c2f988190de205b41e28069071e330c27e83d8871f1d0cab388d110225054613814511aa0d9c43a86f102da14544db89b5026a55fc1c783a90dca2e0419487190e2e133c2f28183199602ac05683c92b4632ec32e8442878b22ec3a38069194a11842818c65078a330c2a2837f0dbe4a4425c85e310b6332c406884f0f22505498d8c2719761c1423b43c598ca329403483fd0a1655fcae786d70dca003446483c5058e2e042138c2728320aec07380e11cc922ee6678ca50a060ff4632966f0e861c54ab385e9119e23445c085f310225054613842725b2330a1e2c4610a060ca402e85e92c3e1c7c66188bf297e4a8c1e244278a1604d4ae788c90fa501a621388bb14da2a3419086f300d22acc98388b7101a505453e48bb828a109c45d93e514fa109c524806915661b7c54683270a8a13f445d8345118604a425e94b910ca17cc41588b906e207c438b48c38a2a23f447d958f02c201e498c4069917614542138a8d00d21c2cabf86e5064e230c8d08a6d066a29f4963c2bb05861d5c8f251a18aa6051438292c69187109c45d88fd11f604d41208515234122ee2138a8d07fa2a6c45d8a49065617a44618ab30dbe587a95cc5b5072d230e54d850302fa142cabf86d70e3e22dc4068a7d2d3a50540a295a6917701a42138a9b151a0ff445d8ab3118629b437983211279230e1968a8d064e230a948c50326d1230e54d8ab306fe0ff436f956d15761e4490b885f245122ee54d85030a1604d4abf95cf0dae232419387d314da1bcc1a4813d0e3222dc406928714f91f4e0a2832d02c9109e21380688c2704d4994442582da11342a6957b0536208c41492c110ce22b40c184250d29130628a81350482563cadf4427a57201fc28a95d10e8e154c1fe870b064e109c9948129026a04cc2608335094e13a427984f526f2125c30981730a7e59b4afc809309fa151436f810f097a0a449b2886489831c2c95c8427265204d409495d1064e01fc1fe87d309fa151436f943f097a135c2f988b90e2e177c26088a70a8a12f4432882b10b64b040b6834503060dc4055968c914f2dcc4248c9289831d1c26047d38e0a0ff495c807f0e16109c99481350a2a04cca6381292ba234646468b9f064e2ff414981ab2b3220944148805115a0b8c36b96851a5217942268698884f574419392b900fe14541fe93e525221f4c0948133298e229c27e85450dbe50fc25e86ef09a61bcc42d88650be6311c427882b11721c5c1f6966d2b563144226842706e1229e9f296a68fa7574495c93e525220c9c03f85150e1605846f688a72bf259b409d84fd0a8a1b7c3e988bb0de64c1c45b88c3101a20ac9438bc52af6324a45dc51500fe058409d93e52cda4c9cac78601130626145db8c1718a205b4abd817b0306209494e80ab0be6044425c95cd11754a4619385150e1604d412088af2b1e229c09d966d2b7e26644c1896514124a1c948957aab7f52fc1bb96aaa5734ae409a962d0252574419396652b7e5a9c36f943f0de630ccb0f8b6aab7f5994ae88327257204d4b1681292d32151436f84bd10ca17cc41588b90e2e1b7c19396a52c3e56fc5f1829306e15a66b3295d1257204d43829698accb574419392b9026a58b409493a72d4e50fc37786f32b565992b53cc4b17fa323409e8349064e4a1c15d91ff101e203440288232be30b741238370a57357441fe870b064e570c95c962d2be256e4b4c86df2d4a587c5f18c730526566441388751092073c67856a5864e2e34ab681cf17495a661938ceb17fa32345cf81ab0bd20a4cacc8827105221d445687170dae5a14694845f0d315a163a387910ede56f485d869f0eb957c6193966d2bf256acb3286f3027a24f498395f118e55996619956d18a157e6b36832717fa3234625813d250e2034411957b2b5634a295cd4bf2b9e0ddc00792b8aba35744afc81352d4a330c2a284fd02521b7c25e85f3117201fc3a383fd28821c5c37985df184e4f945c085e51996130624b879107c6514c26086450eb957e603f8515136e26d4ac795f902c2319409d814502f6309c94e86f3069e09049438cc32cbb2034b4c55d1aba20c741948c27274e2e02afcc317269e0ca45c055d1994a0ff4ae88129026a04cc66183992882151436f837f2ada1bcc9df8ccb184e17a43c88b81065a485aae8cca5136e26d438595c32572330c2a286df06fe24f49df86f30bd2309cadc8b80a5731d1c285957f2b0a4ae43729684ab330d141b854c7874e11fc9bc5361aad64a7e155957a87530514041832d253d01a60be83a900d22afc1a69361069a0c9c0be8a7d02da55ac9b988d72b4e20ac9f28a5f06e251e61498a48a6c32afc378832707fa2a6c49e96a7156501a619383fd2d5a566403486f1069a))))) (q (q (q (ReplayFast.packedGroup 6 0xf0290fd2a3267547063278c309a8f13c4270860d2ce534762f185e917051fae0bd815f0fd614ec039857d2a2d1fae3f5817a99f301f49d84cef903e218c2b084b9088e47025d1c329174533b63158ece99c318dca96825104ae450203ac98f1322317c5b7807518cd321eb168c4b268a33aa63ad40f083131be248841e989f15ec0124075892201d2622c491022930d61f784790835304e2349342800f001c609488d911a5794af18a4a80eb0ad40bd8075023130c6224942a98231ff4b404ba38bd21c5a5d0c389297d2e5ea56850b026a52fc0b98171072a0094988923e9723114c34b4b639d3a1c5a501c2290231280630c921e9193232466e85e9172d23262f285e31711230e23a8566917714442b3486f8a0250ba424c6672d011c7e25486f3027a230a36cc697278e10b2329c2250c31194624b86c68bb3133c9fa44958bc6140c43a940d09a649ca1e4c45f0e3d0a8e09495a8823b0cd4253406980d2144496a9585000e0a8c034851118c64b149a98cc9198a1bc41a9811d1946140c15ec5e30e290476950957715165a5465c405b86525a42003c2a300d214442b3844725aa4b640038327258a0af4ac2943b023a120c1e4849500b604f4a0a87e3101a5a1c677405b9922016c6384495989e30c45e78c44879357ec698411d80d2144496a82a3064e0af4ac292c525b205f408e42bd80d2144496a958500d255dc95085110ace0a8c00392c525b2111c0be943b057a0f2409e818f2b1a1f8c53d43c9989e3114535834d2d250af60be958282ff52fcae781350076057a003c32700d24b141fe8511028a0f24af692d9054605f40039593023b560cac08503031e596c55c400780d24b141fe8511028a0f24af692d90546159c22385d9092a2124241886f023a2e8c1508006823b140cb28805b979e321a003c503174634745008a0319220fb41d1816d068a0dc44118827109e21d49ae8429256e1c5c99d80b102fe02bc32886530dba1b6402c805b000e058415e8129023921be24a8ce1171633bc1f682a1099521260c78ab91532140cb2d45d9a58a34c45d08ced0a06594a24ac5e327510f260a292d9054601a42888567088e4a84abb93e52b460c9c1e4818f148e2aac5c88ab4879301a496282a32b150e3e1aa8d4685470f2445d838f2bba4b641518495063a577c60f449591760f241c792d9054612545b195dd186a1d0c1a9876509775a6c4684495abba577c65542a380d222ec96c83c9071e57749509577054611dc8d08481063a308c6a3969489030c7461642a380d255dc95088bb25b20f241c795dd09fa144424084bb05461b7ca209307010604a445c81610be621241ec837d28fe177cb288c11092a318225dca69027a1f8c53a42a380d24b641e484fd0a22159c2238849054621ba24ac3552d2912060349577254222ec1e4838f185a2a4c66080ad283231aa1c7c3c900d214442b38145071e0c5c0b181670252016424084952b261264637448180d20514288838f062e059c02c816302520f242a284fd25b2232424084bb0bb21b7c25e885b0fb24b6c62e44bb82520f242a284fd194e12ec42d87d925b6319a637c4930bb231ba240c3c91176120454948c9a5b201a4288838f079222ec2b384472aee4f944648c6f16fa0a8c1948a4096fb0ca45be4c6f86522e0a464c329170d124e1948b78871f0f2427e80690a22159c249838f092a120cac984992d0631bc424438f89261bc40a283c909fa01a4288856725aa0ff43ce88c9093e1084a20812902c60cb41c78c3518df594461cc5e50bc62de261ad56d18b90e3e36f838e919301a496a85110ace0f24249879d09fa111cabb93e5109221bc1518a412cae29d2151c6550de213f4b4a835316de1b7c151486f98c2595c5be48498de21514254854d197a319c98383ed02da21ba249c3c9117601a428885670dbe120454984952b261264655956d1191120636f88bb0792151427e80690a22159c223848119a61c7c655957727ca33045c383ed109222e4422840d071512062498481195633041bf931b2ce20f625c8c3ed054217942654a83831e29ba539c18f14e510960c78ac287930c9c36f8425069a1bc403488bb0a22159c5418499090612541e484fd088e30d438f8b90884b01a445d85110ace2a0c24c8483092a0f2425a95952ada13f425a84a919d230e43798349027a2fa421295e695071b7c1e488bb09fa01a42888567088e05f45419353186a1c7c63786f10e3222dc3ec956b2b0d31be0c78a9e986b13f425a95952c1a1c6445c85f3186a0dfc1ec4a8389fa01a40be85652aee2a0c378834d0e3222dc3ec87692ad65622541c8bb079213f40c78a73288a1c6445b880d282a2a0a1e4c6df00d222ec28885672672126424a9593090613f42238c750e3e0f24378834d17231c6445b87d90ed255ac32a8c6e87931c7c27e8b91079218e45f44c7589fa33e43788719116e22e43ec85f32ad60f641bf8c7499f333e4b0f8baca6731b7c0c7933900d222ec27e85110ace111c38f9365153e1bc438c88b70fb255ac53b5365831e4ce403488bb09fa14442b3844727ca55dc9b286f1069a1c6445b87d90ed255ac32a8a78a6cb13f452783c90c72299299cc8bb25b213f40c78ac30de21b7c38c88b70fb255ac53f52d980d24a463ce92d4a3430c745344b63ac2230a2464cca72c3e) (ReplayFast.packedGroup 6 0x1b5c9769347888e21ba987c70b261e0b9419a8c872b554c3e003870b039e047460f5293839e3092906c70b1f4f142c09a932a9d3b256c3fb4d47999e59bc9d58c64990f1384a0d4c858dae2ec2640d5630ee131ee0e5822a98f311a42318c9e9887206419f4c3faa8626ea42bc451197916d6b348856870f16d41c34b958ff232ca444c7910e8e4d1a34cc2970d311c7e0038ccb17020f8c248864925a6107c96f838b037206ac79e90d504a2425a1f1c069196104e697181b9027213221b2c50b252613141ca8024818b0dfc4f0406daa3e01b2003c32703260f8c1b280c50a060ed44448b950bc6001ca73966f0e3e1c547d38d2d0dbe2d8c14d8c088e3f539c63c400780d2140c61f851125aa564c2b395850906001c38a8c43171a342a003c5030a9a001c63e871f18f530fe688965118fd2e560c9806902fa2e54a738c931a6e2834504956b0de22e5c468969b2bad2e566428d0d1a2a3204288816d26e6564c61f488983260f8c1b280c5076a4b146438d470bc63a7463c93a71f4e22246258b95176d3e9e03e870b0a1604d4a5f95f3252605ec1bb83950dae4a745b18291273931e64cc899b178a2e5c14d8c789d3b4e9cb364d478326324c9d38fa6990f01a46868c7f274e30f4444c6f3282a22249394b9b8a22564a5cac6df05362d8a466c8cd00bd0f8e193819306ca4e6406283b517362e541f1939900d250fc5cf813b1a2231fc3f18c3c972b2e6c0c980c5076a56ac27084f5273250fca138b949737064c1b293992b26142c5cd83e380d22e7c1f18c7e973f124467c4b9b818a0d9415a807d2b72564c270850b09ba136c1da87470f221dbc3a3942702f210e40874b9580d257b46a38c7e96e320843f748c9828a0d821b2c365018a3a7419381930a060ed40348b71068a2e5464394e7119259445cd4b95a58a2e944a28947172a178c5cb95e3185e2e7a643c503174a178c6434b7196e6539c5b84e9d86ca031428183b502fa4e640c995d9128e01a45b98b95172e2e7ca138ba919bf0c9ca154c8796e659445d44365818a0ed43858c870c320d9419585e902fa337c1b08ceb066a483266fc193065603142f4850300d23a74378834d2ca21c7445b87d90ed2337ca7385111902159c32a848318f53a760c98069028a0cac06283b51d3a539c2888c851a2a57b49878d0a9d3b064c034832b02fa34dcb378d11142628545cb930f2ba532161a2834d00d23212643d35127320d9419580c50bd2140c67581932846321c74e871ca6a305149cc8365065603142f48503076a064cb37943f190e4d44b288c2f1a594d469cc8c78990f4e641958293181259445e24c6d8de24d421b2cc6d018a0ed40c992c5065601a41b2966d19be3e9c15093b106e21b5c36f88272be621d46434fa780d228345048d0d18a22e5c5c68d2886cb064c03480c5076a1c2c30c92c50e8e17a438283651f4e4e12a10c03d25c53e9e1508705028a01a496287470aa60cac2f4835b2d0219bc91a91af257a098c8b594211f4e50bc9d886df0eb22ff41289232a85f142ca4b8b96a8430ed424d8cff08a648ba9c2d2c5065628345048d0d172e34a436f8b630526301266fc32b0bd2266c4cc8c7f19262e5c1508c79985e32321b2c19306820d141b281810eee324c337864f19120e8c22986d898db1e443a3832b018a17a41da870b18da4884424833498db1e443a3858b0c2e19142d6875c985f1b7c5b14b8988f25082062c0c50a222e2495092c529ce155cac98c7900d231b466f8c2f02da4dca5c4c0c50a224a8496a9399258a539c2ab80692b0a31b466c8b891192337c27e832b2ca14af60d381a306292e36379965d282908f608781190156111c21440c5971a01fc0c98069064e08f4062966f257a31fc64b8c8d290e1bc41488e9d260d4af60c9966f00d205b41f1848b290e044414880ab06e2208c41392c10fb221d40c195cb09ae4c1a1f1cd111a0a0eae37884bb2ad503160c98069047a0c9c03f83e302da0d141d58d470916521c088829101560dc4a0c8823104e312c96088750189351e6828c3d13bf13f436f92bc847b130409a823d13bd047624b95ab09ea351c08e43ab8e8e1c2c193807f2c1e4f943828135026604bc1d593850916521c7fd8110a70b2e546868d05261f1b7c9d843ab8e8e145403f84970f221dbca8b89df26f213941d54ffb84de5a021f1c32700d201fc4cc8c7f0982521c646829109fa1b7c1f18c172cda229e74e967c87c71c2c4cc84c1191a1b7c27e848b00fe1454b0793e50252545c45388b90be612fc1be841f07c60f842e781b099d70d34a8343ab8756125c74787470aa601fc987929d1ff610e40884b8d8326273c4e68c73285e2e5cb168ceb064e1b7c5c6938519e92e364e689cf285e2e5c67586df1719509e3a3879125a619242488b5f0a76107c2dc942702f52e3619383452a2e33c49d88b8d00fa4e9c157810f2c8230caa8bc2b30f22199c361c64909221b0aa1fc50b026a565ca1dc17b0a764b4a752cea50d2d31e61a2834d18f150be0348cdaa8571b7c9c2c6f1270a55aaa07c60d0f3d503611283e6a7eb078ca7653c7abc60a4c5d253b1854217945b153a981020abca435369892e4ec29b2c5e505421a5a9a2c3a72ae9053e0a795aea68700f4b1253398f221d1c5af531b84d61dda96cc0cb0cd2221291fc3a30892)) (q (ReplayFast.packedGroup 6 0x347402783b50e161864a73838b25c606ac87e8fe10f3e06041ad90e092ab1c2c2be858f13621bb436f81ab21f5013e2ac8447000e04744578d1d076a1c2c30c810b009e04a4097849529120a069dc89b2809f047428180070e164cac0bd9431255205c497188790346013c012828113225a0438a89c28ab3001c08e88af00da34741da870b0c323e9c2ac8b8316fe11a436f92550eae494a2acc3b50e16186408c81111f4e2554a73813302f650c413380cb1ff614ec3cf84192b7a0df42ac4955876a31d41bd853b02f604bc0948495291122be0368491056604622acc5e9115e11442ac8cb916fa1b7c9df48af9dde43c40ee9132822f04742f186f3027a140c03694e7000e1534191895507420e8c65d847907de4ef421f826f022d1a661578601a912043a1aac35b2baa0c4a0a7cc43119d047603694e7000e04740a78355184e330c240c31d171a31921aac14f00da1204245954f00fe0d5408e80070e16521c0888601025204cc9d48698907f30a4a0c8c668d3301fc3858335092a129c05e939e8c03145403f860126564c9ca06414f890201b4a7380070d3226d40a74699890201fc28a814502c204a49f2806d06aa04740038495029f01fc28a814502c2122caa78111029e184e05e87a4892b26c449f94231371120608e80071946120460f831d25d912060038355194e0474651806d29ce3294240812902664ee45c4849388ae3282240c6df29ce32942a085012b7205ec5bc853b00b633bc460435580da0d5403f82b3290d0d560368b9f06a90f8e29d817a86ab001c03694e7194a047465185410a02509c65586f109261b7ca018129287504760368ba100da001c4d389a5172d01b6003854d00da0d5408e85030c2632c46578511258a4e642b384a9196e32cc22384830de232b41d186552bd23e721e4c6df079104760368007023a4a840348c9e86ab01b4003850b07c612043098cb118424b149cc82a7063a32dc659844709060d5424a8cad10a623441d195688c2701b403444818a160474ac292d487c7142c0a283e3076a57b21f1c50b2b26001c08e92c527324a841538cab194e327c5bc8493088e120c2f28ca107da132c14b838a80db001c1f1806d19f201b41f18557023a1404003845d0a8658642b08c2510f62034a8f406d87c6155c08e8007090226ac4d48caf0c2632dc34c8b7b2b2656e426f8129026604bc9dc844708a201b465646998a0217a438a8c5e8c271b7c34c8ba316f656e409493b908d2114430946998a82230440f8ef329a2184e65988891959120628085430aae047422e800707c658642408cc90de231e2240c557023a0f8c003961905ca4a4c24093a716fd1206b0c8cc50bc614042a1845d0ac22204456869887c7155c08e83b50a02001c1f1861318421bcc240952518bd184e1f18557023a0ed4280800708ba150c2b0887f10ea184caee84808c2714042a18557023a11742b0800707c621fc1da85010aae1c2c457817f026a13d418b95ab18262e52240c17f107e57ca1f1c50b0aae04741da96a2823b001c08e83e287ff1954a0492b6823b047400383ff0c262f442408cf9984232bc18e942e8903150c385861317a233e400395dd00fe14045ca84630ac221fc43a84812bde4d4418b831d02be04a4a8353518a02158443f887529291206aee8cc909024c1a67cc07f092e33e428a83352656059c27995fc97a3184c28a807f0a02001c0a284a702c20c5c0948bd1196e32bc378944697a3184c2a1807f0a2a05140b08129094e0c5c28080070266531c5e886f1288232e42258c79abde318a5e8ccc91982112c9dc4613800e4da40038bd10c26150c2808b9508c6158443f8875098257cc4bb86d726e1184ea7f870b0c252f4638593e50c250ffe0038cab07fe2f4460f813d0fc631721ffc6f1000e327c2a1854d00e601f424995cf19461b7c983886f117217cc1ec8c5d07fe05b43a1886a97a3001c64f854317a2328ca0d8c7926a1506e003941b062e124c0af81292772111c67c541b8dbe1bc42a1886f0896507c6504bd1828a532cae7411d800e0f8c003870b023a01cc03e807f193e124c2a18bd1066a51343c8941b26a151365bc838b25c650ae0d590da97a3001c08e807f193e150c03e89a500d601cc0e795bf26a104760038bd1193e0474a158c7918420c749b48caf285f2e3462f542b800e0474659851513521c2c5bd932b0252508c2608caea84714042a086df289a016a9b4c9a90981047638581cf02392f460038bd126d231e4a11942b0a8614040038b9508c6158443d880d285e04a4a8393b92a3f50546315507a7723092a17c5010a86118c2b0887f10ea21ec40680070e164d3cad48317285e1bcc0039415292b4c1c631542f90fe21d443e85f3184a1b7c1ec94950e2d50ae60f8ca719461bcc18e86df2981508e0038bd126d231e4a0d81350a16001c9a7888f062e1b5c5ca94c10de625dc260541b983e329c379831d2bea530263cd3e52b2656e4653850b025231e49dc8ca2a73b0cd49c2c13502bd4da65e88543000e48349a88007172a14042a184630ac22204456870b0a2a4cac09493b9000e2dfc2f286998d320e2a9a8c50116f2329c6518c790dbe1584176805aa61f118cb094bd18a86001c98782b5039e4da44d389a5183e0c743798bd119464bb65c68c5c97a31e443a3850b17a2) (q (ReplayFast.packedGroup 6 0x4d4c2b38baf0ef202ac5d58447054a19549a8882306e20c649858b6c81ab0354a92442b96ea2e64ab683ed085630c40568b8f25422932ab6c84f11525a5c1ab4b7591562e3c1d18b750e861d9c4698855085a02b4a738a4caad3252c4a4956382de1f9c0bd55398be650ea06ac47d12962524067c0d5019e05bc40040c1828603040c25525831e2b52a8fc25f23c5547628584c1172e565aa8cc1352769541e226959c88731d1c21c876ea9ff0bdc16054e9950e28bc0c98aa4a23b447416a82cf23c9447683182c920b107be0ee81ef2239533ea6787ab8f561292a25d44b14f9533e289850f0949532e1fa8444911f223ca6587830f1a34e2a65cd350f0a34eaa4ad48719a61df466554878efe1e243c58d36911f223c66643ff889a0ffaa34c44d2b3d514616092f302460582a26c65526a12b3e36f8acea85b1404a165447a832324aa21c59b0776019ca748382823f059c0b1804b006e047a627c1a1189e0e7a09bc50b026e57aaa1fc6cf058550ee9ca8fe0a86f05b409e834f030550be2cd882d0706509e41887e897b310e45ec5423ac3a091242bc15f02ce04cc27484ef0286215aa0dc5552a712e865d08e12a81b186495982b7235d4d4642787d926a12e3637d86f70b260f1c5c654058cca1d1ca8e54038a2e1ce29f5d2f9058e006caed53bda156434c0f29084a02f405c16990d8833306645e653a985020a4c523539d8cba1afa990c5490a864c829b8c6f50f0a232a9b5d07d24520b5488453698efe013a9a8c42d0856134c9f55345819255c299ec1410315026e1ba87e90fda20c43dd87b70706026c03152f9801a002c976c2450b0e0b1a965c0290b2e101c954c3bb07054a4e06e8481194a11b4665525383260e2a906ccc90f023312899c1450dfa0cc4ada4d318f1a34c236dc5a50db615ca675c7990fc12c366758b0ca1e313e4a28439389f20e4a7fdc5012c593f8627d956e9f4f1454ac74bd58a062f52261cb5b09852f3e2268bce9f3b116c9b547f38f221fca56ecadd286d191e23c8646916b1e6445a4d478f024cf268ec4fd288533e63c094ce8bf71bec2fd87348ed7134c3b54cb987e218d2651ca910f1a2b0263ccc790f0a1e345614c7995261e0454744c7826a131a01dc3d700760e742dc873a98871ad4354841e984b199ca8e4c218df61cf2609c5b10dc130462fd873c97a33c4c07a8ff2974312cc25882c4973f1da42699568911f33543c08cd08db34a5c13780748927124c36c8ca6892711a424945098a12223a5cacde90a7d2e362ff873696ff1b5cb3a43958a020e525bec70506b64af46084b7988fe4d122e9c5d30e11255623f960291630fcc04c48af895e4b2a42bd29d0a7d21065428459194112062408a8508de329a41fc41d083e0fbc25147d5a14e440c1288f4c8e3f11ac2288a888ab31abcb2a4495828a0cb4a8c448188d611a45474473819611e41f78440875b1b7c9b843958a8250121c9c54109710c8e152829917710c360e687d485030a6414f83568403154418640d181a2586a08ec29d0d2901d61f7847325f101b6159946880b70eb4442404f809e001c036811d00e601ac03e805b29ce01d40ab8b81065217a41da870b0e3e0e2c97186730356045e30c90d280eb539c4da89b72631016e02d804f00d601cc08e806d000e01d408b807d0252125468e83b50e1618640ab806b00e62e241c586d905020c8c3d283f318ea04349dc8b7f06520a5c8d14117876a124432492d3082e107c1f9839d0afa1e9203ac05b009e01f40358073023a01b4003943b1a3a0ed43858619171205ec1c592e30db201d494e89b305da250203ac955127d016e09a800700da013c02d807d0e160cd42858163027e0e4a02dc04f00fa01ac039811d000e05141da870b287e52fcaf995bf0c3234740dc838b127e1d5c0d590fc809f01b4a738007009e01d4661805b0902309a02dc05b000e01b402795b929ce26d44db8133025e1a6202dc00700da539c027807519861b7c254811d115e332c2f18b810652045c02d8c27116e22e445f81450fb220143f88d4707161c140d5829705be080415c81bf06b60c5203ac06d000e539c02789b5136e2e5a027c07502520e542ac804f115e04740038133025e20fc14093b913621a6203ac04f269e0c5c1ca855903ae22bc08e806d000e05ec29d883f00ea178c42084790232106c112875924a921062f185030a9a21046128cb918c604f437983a32b35210628185410dbe33bc460934c80eb01b41fe8007185233145c68074907f111c2348111015620fa1cac55900da001c0988393a97e57cc1bb8393072a4a3c1c58b9725f61d6c0d28977131e16d615d91e28ab3013cadc81290e1622bc08e83b5065a16d4ac9850b00da001c099812f17121b64140869886474ee4662404f915e04741da806d000e1c2c30c8d1d009e0cd40af81290ab204cc1c592e317121b64a838b79064606ac86946d988d2215a2acc70b2739013e9068007023a22bc2ac844716f201b423c8d1d0a060e2c027813302be37b40bd9431062e14ec36c810f05220bb46628cb907464c94664835b2d021dc432787590d2e1074458837d10811b6628180ab05da331465c8c63052e0e8c36c87150c9e5a0466442ed8dbe0cec1768ba296f32e0c5bf86df06764ee443f812910ea057c18b934c809f001c036811d115e) (ReplayFast.packedGroup 6 0x57b60c98aeaabd757ac607878b181157ae3bf8785180d57a602492c32bcf02cc3e587ecabcb5a04a098334abbf189434f864cabbb175441646798cf2172421180b50cb220843e65569808a00b42d083b9070603acab447a1833a023402287a0abb34ddc6f954eb83d6171c1dd802d0b4250bc416863929d5575e35d82b68b4f00cc2d34ef1808e171c0f581c68423084477847a38f4618eaae9c8370f720192ae8c54f0aa61e7aae6c26d26450b9e35682e6838b171c0e25585ac8a539695f817aa8d713c439a4d15842e1cda59ac6d3058d27ae03e8c4c93d327a459a8193031e34445549399280e34524f4c14113d234446b88195018e2aa24f4c70b13d627a443480baa813573c1cc54078f12013a9eec78900d149be37e8517269249bc39c530d9bda56aa626c517189908f61d183ed04794aa61d1845508593166a04842c948f291c19d4c57a76a3146097813302824f546b84c4d8666059a614c6f92619148e3be850108a2148ca72884f10aa21ec46985610a36559a291c5010de2148c28c88ca98334b54288958490d305046b8930b019a034c3d295a8819f1554985966a817722ec28880bb26a605046b880cf093d151e2a3939328d621a257bc45527b92a0e01c815e94df173430a4989a82e50724c3cc1915ee261c4c49563150631445378c2898332a0c9548c50950730a44c389890a224b5496286850ef2316462b832715062bdc0a08d71183255ac06980cd11a21e9443a940725023132541cc290d0a315c96a8779000e2a0a537c19514dd16be2d78734a73f4e7c0b355cb972e1304ae752a9832630a2926c51307cd047e0a0811e9c3b166c95444eb89d6137c27984e50b9a089c1e78614838b071470e85ea9dff3bfc93283bb249956be19386f10efe1b7cb2f529b81064a6aad3d55d138523161bf84fb0a8a15849e4887f02524d7446254afa5be18aca5748338bca20ca992c45b2649568e499818f1205567e1a48345183556761649204ab37178c5b1559982c2088c0b155979fc2216c432884f105610a40c08370ab2b089c0af558f809a542a952d2a51db14c0e1f987a4935305040c249a5801e26944de89a91372573c1e489b08bb31bcc19e93030bb2206aac6c18f1699562e58482bb15ed5626099817aab0f01a46685583911a0e2cac0d58117060a745205581852a0a5c547557f945601a454345a3864e0c6453840a984b202a42d15571831e24d2ab7c0052ad320dc3dc8060aac3039c0708e62a7f70eec97350158aa640529e1c16f123a246c94e51a1a3422a42047c08f02de036a9d7c25121254ea60aa810ea53f39d40798f0aa52b0fcc24f52818de24c1a55cc79d27f52ade1939324956b05040b39561020e4f0a555c21b25e12a8e035807f02aa2f3254cc2170369168e2d1825924d520060b780cd01a62002187c145061d2a2e1878a6ba5ba15ba47bc8f7151528ce15d9281269523e6844869f264523de47c95a5274223dc1af8ab891ef23e4ad293a106824c2c47b48f996aa147647c8a330aae1a1455b851d00d22a8a52ec0ab28d123e647c8a6b153123e63428ab725222ad43c488ab0a1a55dc55185671556111c9468ab911f2195446988ad2d2e2972535c51d0d0a2adc9858a6b25222ad43c483210de649cc45b87d911f22ae4830c16f0a9e4a343c984db09c2138c21c8d7095670e8c1f693ae823f144499e811f030d29ee1ad8b58948f4d4443d48f7956623dc55a851d1546291c830845d1532064c94a8a32948f29ac37a87850a3a2a8c2a18a7b0e864d2c46588d1099e291a56ec79915b923de5358ab30dea1e1447b84cf14f64d2c4688a4790224a2247bc51d1546118c2a193710e8629ea28ed569157223dc55b8a5d0a3a2ad4545829b0f06291cad293a106820c9c1b888230fb223e2523c6f10f0622ac2888a990ace140c2f1844708ea2aac32a93250d2e0d8cb2c88a891f355ac53d48f7aad22ae428e8ab5151629743428a7b0d8229ac98595a48d830d1c3c18319253e4d2a038c14300e24a6a28ec6492ad22ae453d8a8b0e860d1c47b87790f321e7455b8ab30a020c9cab58c6d2b4a235446b85df02824e8440f882b1ae20dc41488359050629ac3609373088e14742b048f7aae255a455c8a7b15160d1c3248a5d11f223dc9fd8ab32ade1e1455b8add148e4ea4ade832503560dc486d882306621f649a58a6aaae31d443a99569157229743248a7b15164fecab78ab711ee1d2447c88b50e6e0c5c5598785068e2b749a493a914d60dc4155c2ab269555be5598785068e1d0c28083272ad631b4ad288d70bbe05049d08d7110560dc414882830d7d55a65459569146655b61af93a0aad3064c9628ab2aa4b2d7499154958b561cda2b9c3750ae5521e1fc86350a7a02621c1c40107720e0a238c679084611c2447c88f290e52543c3877b199d546e2e88053814a075402984f683631ab40d84bafaa362a325cec013001602125ccc55f151919963328b5d17ad2e3e2d786168857031c6b840d581aa10acab48ad4885710ac5d3819317092dd637a813d129705b43a182bb260525263ec884f0caa4d440c08b9e8857144406a92c526a64cfc5d7856717561de45c28447090625245ce8ad50caa0d3421549498a22252c4a480d50176159a06aca4d170a03540ca818f173a2e9c56a93a10a224b1496b847d0682)))) (q (q (ReplayFast.packedGroup 6 0x4b1428894e7177a2f3c5d943ff8cde507215fc2bf0d0a0e8407183ff15b2013c5dd43ff857e4e64342814b0742038c1ff895d18164b1428894e70716303c2b38bf112a2120ca668bfa92bb038c02743ff87161a1457586f327322ba40a580e3064249cc45b87d9109e4e64574868515d6052c962851115da159c30d848315c50afe0a583b50d0a0e8407192c50a220e2c9a9856707fe063c5758ad915da0afc2818321069631b43a18ada87ff111c2ab80e314c628945288a65288a2984190927307fe22dc23a894914b525461a4834d17790e861d093a5261625441c593a501c62bb4003818f14c925463428c0e8c370e8c2298655292653821d0c0e30a220e2c342930b02964d4c1d08aeb15d20c9c3789273116e1f64ab58ada8743052c1da851126a61a141c5814501c60d344a8861b0742257c0b08017001e25b402780848c37052c1da92b311764b5430d835707160514288816302ce2574099806b009a4b8c15b888d223242cc4b7c1db2345257e0a583b50d0a14449a992b307160d340a280e3062e0e840b0895f009e140cb28818f14a5257e1c5896f263a063c53143a182960ed495988bb25aa186c22381450a22153c0718129026a04cc0ab92e312be013ca738ee90741257e1ab838b056e2234aa4940c874330045f8837f26de38e491583a1060213da4aec14b076a4acc0a2851101c624ec0b1816702520164a85804f29ce302c600944f17e125462888145065a059c0b1812f03962e6cad9817900de052c1da851126a622ec223868525aa153c2ab80e30ea222bc29f83eb12ba11d41f987a512da25a44af8d4d12a12576071849f07ee25b4034895c97831bf4305832f0e7923162a084ff08ba58244624b9f8dbe1bcc18e8d1c94bb00fc1e84a5997aa23424abc7d9109e195422d8b9e90d30d2c9b943ff81c629640348a628297255c5e392c525420e2c455855701c61a14abb8be5031e052c5e08bf117e63064ab58bdf17d5052eabb868501c6052c5e58bc915b62f0c0a093a11ae20d0452e414b8aae22ac1c586852aee2f942888567088e55dc342838b01c60ffc6078aeb17f60d1c3a181410caa35c43b380ab02950ffe342838b07fe25cc4b8886915d90ffe2888567088e55dc07186f12ad60d1c46888d310ea20444568be715c619541ff883309aa0d5c9f293ed15b12f9e37880e3028230646b880ab2a0e0c9c9408bf497cb038c52c8a5314ca298c52d93dd068e51a451280ab08f92f1e4ab8be5258a2f1a5f2c5650d0a302a5e3c38b12ae30642b280e3178e2ffc6068be1aad62f7e4688875064e4a0252bc141276d255e1c5851112ae4d4c5f249579176111c9628be90d0a2f9c4ab895901c6295c56f8141183202ec6b88be108ea02ac5ef8327250219549a888b694af1a145f380e3000e063c52b537f91a24a1e43a92809f7b0d7c0c4423da47e016411e4c51829a1bf49f74953831e0e2a316d37f28a90afe5748aeb0bc62b7a071cb5501c5066615f81988baf13ec1bf84490746175a0e8c9531f79038e628851703a218b40718779250e2dfca43838b0f0a25cc4b893970dce0f1c9af95eb10ae01cc035929d02f61f9cb0855eb8a760fe4ac4817b0f4a01ac9cf549f87e24b4aa43c1d10c5a0e2c3c2819514c94a1e0e8862d07161e143c68c0c98a318b4af5838a83a30e2c0e88bb70c5a57ac604831901c625944b38c512742580a628c51706c231442ce41d18c5a30244b3896501c61de41c595eb0f06145c37e9349280630145bf85ff0dc60f1c32e8641151615bc0a292dd0622074413e8271290e1e92545c6fd2806051454551e1a5ba0c4262bc14302cd2dfe37d85f50e7925ae406928880e301fc253807102be04fca4f462d87162dfc2a980e30ef21e2c3c68c572c26302c37c8b59283a4784574835d28061e345e38bb912d61e2c60580e30ef250fc15d83191c0205bc31683c70b9637ca8f0c19316fd315e3338b7f283a1e2c9aa95ec96ff2dfc3bc8c57180e1be49f44c5796fe0e2c3c4935518092dfe62b8c0715ce2f144b3896501c61de4a0b8bb7069e04f4943880f100a4784327932326ee04a41c58789112e2dfc60251e198ae301c8f08c050f120e2a8f0cc57180e505c5db831d178a0aec07195ab0cce1bfc9bb964523c1505e3a38779084f1c142134c5792ce2594a0e941718ad38760168e1c98af1be40718779280507c689281f12229038e071838b0ef2315cb0692c52c26145c198941d0e8e1be4336866b2c3a1cd43ae85ab2c361ff44ad943985824bcca1c561b8b1a586ab0ec6e70dc60f1cb0dc30912d5584e4b4878d12c9583637c95aa9dd300fc1cc4c578ef2315c77480e298af0e2cb06878512e625c462b961183262bb2b06c38b01c60c5c4b2896718120cc45db8c572c072b9c4a58bc4abdf4c2c57340e381c657bc19a55fd82b6054c27b55fb8b02185a071c0e307161e243c5877925aa57ac9e78c0481c71de41c592d52bd6301c3a380e32bd904e63648138abdf2d54af7494b8dea04f41a4894aa60b0aec98255efabde0e2cafd8b592bfa301c3c48b65180957f6afd95ef16b20e2c3c593a12bd957ee1c583332bd557e60ab817aabdf0ccc3bc8b552bde0e2caf587890f160d6c1af8c0512ce25945db8ae7178a0ac433395ab283242248ff80ab0d7e08dc1098288abdf0e2c60395eb06be) (ReplayFast.packedGroup 6 0xddc2c4858d0b22160c2bd89b711da1164365891d0aaa0504ad394970e861bd41a894bf1ae24e844d9826b09f2150414188cb0ef20c244dd941b11ca145c00880190e4e182c304808502cd1b2e0c889b68a8f0e4c28b868506e626dc4768979179214a60c8891c87271a141b983930975134685e918d048e454a1c9c3770b1216342c885830af626dca6b89b3095213e42a08393134e54d403f954f1d1e111caa389ab1376183c1f68309128233e419d95a7138621ec43f813b028a2d643a3878f101a213c2a389790682134c52d4393936e11441bb94d7136615042c4858d0b22160c2bd84d10ef20c2461f89ab2a460fb4294884310b610241c9943b0c6e1b5c31ec53d0eb914a61bb94d7136612a44278c312abe193c055941d08fa270c48e874302da4c82268c45106ee535c4d9854109f200442c4858d0046007c2bd94d110f621f442284d11356548c1f693c92532231420483330c6e0b1c1cf838b048a0b4c8f144d1802216242c68023003e30fcaa682c72c520e2c12284d106462472268c9492b4e270c0a28b59283a1e3c4bc826d05760efea55915c87431f6c46b87d710aa19541a9876b08590dce34284d10fbe1d0425d83a106e60efc50a440ba97e27e21dfc379095e145c80a89850046163416285890b22160c2bd960d16b21e3ca0e8a0d04da0c2418c82bb23ca466c19982a1128d0dce1f688d902da0d142a4837706e616242c685910b0615ec3a1818f11fa52fc4fc84a90a8a21ac436852910762144467884310b620744c68309141a0cf419f8e8f139e0e8c1bf844909f630c425c840908160efc36582510c7926361bb89ef269628344c287991d1e54ac4e7837f1c7d0e863a084d10fbe27841d08a0d2a86143e0c788fc87431d0426887df0b12163401185910b0615ec184850f058a26141d0955d06320aec0c78b590f1e507447e91e5050609b49d443a1930a16342c8857b0b12160c184816d068a0e8450a450f8ce6145c25d85890b1a12bc01183790b064054a9583310dfa28543388655058e388c24a8325128d13463a084bb0a1e13443428a0d131a54bc4f0498d8d0a05046b893a1018e23f41358283141a113ca0d879906ee52fc4fc83ed028235c4055816f135e10a44289539131926bea0d8799074626364e7860911cb1d5435f450f868e0d0c4e4850e89a31d0425d86850b1a16442bd85890b060c242aa952b130a272450a934b11a2204428b8141292e1bbc6b880c707424a2447e845b09a11f7e3a0868512591d0625d83770e82064ca6b898d125227c449888e5135e1f7c19d49f186ee535c494898d0a2e0044257802306f2007c00c8457067621ec44387d9105627bc49c901516b224541a083192af624424f7c347124926be0088023003e00643cc960d12721d0c1a3876526961bbc48a94252a560cc448683251c5526363c2878d1272583449848e58976111c2288459204a274ca9a89008e8354ec1bb94d7135e155425d85172a560504a4b86ef274235c4a0d83410e82031c472898d13db065447b498d897613e42a0819512124dc422b9025120123964c6898111ca13e42a08459119526bea9d89ae93930504aae49af8f0a05046b880c7032a24224bfc32f18a124963a186550ecd23d61bb88f48a1f28544c6814d0a1d23d6a6b89f88a1f1bf42874417891a105a25dc9af12fe249425d89ef25aa1de40c788f5000e1a144f9497f939212ec4f785110a9e0504a4b89ed12fe1bf406749ed939212ec4f785110282153c17286852cd5272625d92c513dd12ee4d784bb17ca27d225dc9af17be27244f986f113e20ddca5f89ed135e4e84a0d83410e821d9419384ba93930ddca5f89ed0a8213e44d789c917ce27d45f489250aaa4e84a0d952b06821d049b8897e97d3064c4d74be7935e2f96a9d8bdf832624924f8c9af0f0a1e2c3c689f513e658344f844c58a1613124ecd04f20420b2c16790d88a1f153c2879496939340944f8846308d211bc4ec89c92a9e23d25e4c6fd17912f2e1bb94be979315540a69496978f111ca9a953c978714d429784f6977b2ef4129824d22852ef67bd82471ecd2eee0e582b697733cf47b2824f1f412ed61a28c9a976706ac8554ab78dfa1c143cf46798c3e19e22d3c5990776169a530c21d2c49296e15d831b05e5291e7ce933a90cf3de479e82471ec920e6774817a89b3152411ec3a309520dfc43384d91072215411e496d8dbe4a0a4b4d2e9073d257e0d590bc92a3536c82f43a18e8628ca191d41b0eaa553215fc4570caa291a0a5c2bf1cf20e8415f832312be1a143c9838b0f3a153c071814b0a2205042b3966b14b625446078c0d2742306419082a50bc60d046178c0292a30e2c1a585110ace111c0a0814b076a1e4c4a8879d01c635c40558969181625b405d847517f60e8c32a8c5892d30e2c18c81411ae202ac60c834b0a22159c223814b076a1e740718a6112d22ffc05d928108ea22dc5fc884f0fb20e8c9ed87bc94c3052c28180e3054a178c9928c6d0e8603645e14a5b888e05041da895101c6237c5318a6514c202ec6b8832124e611d405588b7289a296a4afd2d7057d254637a86f3181d0c8e15f83a1071625344a780e302961a141da8bbb0a06254452892c50a2222ec05d8bbd26a6111c23a8bb906462ed42f18ab692a34e649a28bb9176a1a145dd814b01c6)) (q (ReplayFast.packedGroup 6 0xe8c229878313de19544698855085a3a2c05689e729ce241220bc58900ba160c962867106e6599c19184bb0f12105c48f893908a6178cab586552afa2344469925112464d7442a88ad091e210c46e441786464b1420b94070976178c22983a30f1215241bb8511297e063c484851d2ad61bc42548a58882f155c9ee89c729ce063c477440ba2063f2c126918680bb4a4402e406d8282033a02ec32306e612ec036805d13aa273c280823d123e54ec4eb956b11aa207cb1589c72a860654477423d8322001c477405d80ba08f425d806d09fe58ac43d884f2abe02ac19183730816105c23e8454882f13fcb15887b109e557c055961906ee52fc23e80071251102e02e823d097601b4191837309fe58ac43d884f2abe1f64205956b032a0f04a9d8908881702ac48286c52a7628849a5938f131508f625d805d00da0c8c1b9823d2a5e065447843c18326065446e423d88a20ddcaa189e7047a21ec19d94bf13b908f63ec956b13d254ec0c9892280bb01b402e89e12a8608f2063c35f018e0a2a11ec9e106e6284428184bb064623f411e8823104e1f6443a935d2ad63b6450a8947274e2614b3e86d7267108f647e837306ce284411e834726162614190957312cd01761b98a1109760e8c036832306ee0ff4224841711fa127402e842907820eec20580e9056246da205c8fd09760fb41b98a1106ee007c00c968f2002215424680da878312ec1b98a1111fa11241f683a3078258d4365892c8783140c1bb885326ba102c1e046cb82821124559442986ee52fc4fc85450dbe175a205c37f0815017647e8a110022160c2bd80190c2e251c04285e900ba3bba20bc44907da28441d18007125a105c6b880ab08522154246c8d32ad608f220bca11027605344c2953b0fc62852036c32306e601b420b878b0efe08f6a9d8a1480db0c8c1b9848d09760dcc19186cb00da1e2c3bf88fd139e24b450a8503039e56ac4c286ef027a550c4f082b50a92007c00c823d2b5a01f498646cb8d8a1e2c1b3c18f125901b619183730976004400f85830af6006430b836700da037404280db0d8a1e2c4e78947125a17a402e80ad1cf51b165088191126901b61b3832306e601b4246ca1108ab064c49a406d86e615ec2c186170ef20c8c2c4801f00321e2c3bf88fd128e2854333806d0566073cad594a50d8a0754122887902120a221b3c37306ce0c8a20bc7df14210d9e1b38a1126aa54c21b3c78b0efe4d5450a432386e612ec1bb80110b0615ec00c89bf0f2e250419188ed0d96105c3bc87db134e021430b84550bd201747778eeb06ce12344db87dfaa7654c2246c48d2942548a1b3c32311da1b2ca9d83668fb71b2ca9d8417064623b41b983672a6215944db44178d960c8c4768373137e12ec20b89b708b21f7c4e187db10f61f649d5834127411f7eab686ca882f4b1419188ed0f2e25041b989bf06ee160c2bd83670aca4d4c4d38617082e1e7428285e92a464912365c32311da0dcc4df891d0d9606444db92c510760d9a365c91d064623b45aa86ca86470c8c4db92c506e626fc19189b713861f7c2a781410a224e2cb3547df923a013c3bc877b256a26ea191c373137e12ec3ef9531108e21f41918844908f115c225886a8647150c19189aa908b26fc4e186f10e8654c428088cb06a223623efc3730f2e12eca9d89bf0fbe26ec2ab952710f91f7e4df85830af655644d38617128217a41bb80110b12007c2bd9543135652fc1c58245073e26cca9190eb108e09348ba479786e626fc25d83770f2e23b403e886d136e2114a2d89a7118a54c4aa189ab11ca216c1bb930d02523f843ef48e5aa8626ac3a388c50ef20ddca2d89a70746203442793930c9e59fc4bc9355282a2472462c37728b6269c228804f123a1f6c43d88c50fb2270c9a588d9a71625e23edc3770fb5231602793551239211646284bb06e61e5c47688d910da16244df89bb2a4e26dc280807d06ee160c4e18671108a1954b338eff134d23161b9879711da21b44dd89bf2a4e231246cc86d137626fca93879f118b54ec43ec04f123921b64df854f0a222e6c96a8779009e24740a092c52cd521ae61f89aa8a0f141ca2b9552908b12ec1b9867307be26dc22b8589137e549c2c189c30ce21e7c3a1865529c2497446a848b103e52744d547978f2e0d9c962879706e60d9c25d83770fbe26ec4df9527136e116c19d887b25824e9cab68979123a02b4a1b4367897626ec22d8373137e0ddc4e187430ef61954a7088d5103e0d9c4db87db86761f7a1b3c9bb09760dcc4df89c30ef619543a194e111a24d744698855115a210c4d388d506ce116c42284d50fb605b41a980ad03051f6e25d8373137e270c3bd86550e865384468935d11a621544568843134e004400c891d27864c2c45589790fb626aa422d2b7115626aa421c45b0a06178c1d18a468fb70d443bd9469015626a23cbc373137e12ec3cb87db10862d5441d4843923a1e7496b483b8aae01a455c89aa8fb726fc4e186f1136e1404a9889c3250a162400f824508b20ddc4d387db0a821f7ea5f89b28fb71d0c46594d106820d4443d89790fb20ac40e5935b0ec51e5e3ed89b70f2e4b523edd53b0a511f5e27c92988ed7276482782cd05a2405a3a0cbbd215a42641248f3e8a8f0dec257839382f214fa1b9c5470726145c34283730976) (q (ReplayFast.packedGroup 6 0x20c2ed49019202119c2318a9a92032a542378cda91fb27a468b48f98b5a1bb2477c83f094908fe31194ed25fe08fa42cc02901ee018a33cc0490cf111c61c183b925ca21642384679811219e2472d5911ef9219e43388e52156092484b48e584a609348a045af872e217c2d7438587760e1246cc1ab174923563c888f8919700b4a1748c5805a510a45ec34f16e90cae3c4832a90fb00a4a8444bb820212ea2ebc5450bad21ee18c894a861b01bc18643838b420e0a3ebc5430fad207e259881e90db4be4aed486baaa20172429c03914c1211e5ed805c908b54cc02e4843a6ce0172261c05d098520ee27c8cee89971dec26548338ef62f3a195c32b2761191e09a8646823b119c08e43558e0a0d5240fc4e92b651f8e2a293c4875b13f41d647df8a7652b21c7c34d071d1d8e3b18b6725511f6e37d85d11be51e5e12c824d22951db6815824d1e450496092928e8e3b436c869870d21b11c260d58e9721a607ac84241fb859e0b4c88441f5a162095c7a141f1a1aa095c79e41e183c207c456381fb03f23ab20f8c1e11d4e44540fe912483c307840f881e303ca3b6a0f8c1e11d7e07ac8d141e183c207a40f38ec483db07b438493bd03c207a485941ed8e3a07c40f681f522311c76842908103f6422a384c1d903be25ba365c5550a7e13a40c346c5a046404c78e901f04ae038a349c44b155d15a60da92e30acb15dc00582448ac33c9c79882cd1e491476274853e8a1b47247df825724b501e628a807902c112ee07f80f31efd12367df925b04b243da216c57927050d9e3a387910ee5033e03489e080db54a44db405d86ce1de4067806d009e01744c880cf031e23a21b3c05d06ce4b544cd40cf885a033c02e899b258a160c036870b0282155428894970b1a4c2c384445590a6234430d40cf80ba10b403684bb02824e846b883410156033c4ca85232a76268a067c42d0a2a01b438580ce885b017448c44298caa1e0c3b4406d80da0d9c02e899a87bf02747dc406d8d0a01b21b3c3671cf20f7a20bc87b06750f7e02e8919032626421b9c51307c90d9e02e88e9032a2642191c193137d01b64cf805d86e60c8c02e806d06ce10a42b083df125a4c2c28a845487bf0c8c1ef837300ba01b41b384290ac212ec28685690ace1de4223842d091a24c449c82a5068e19544ab88a910661a5c20b890c891b0dcc02e850d019d10b6b44805c87bf0dcc191805d00da0d9c2148561097610b428683df0aca115446e442d891a1e2449688fd0a3a1134a9d8a152ad6195446988ad2d2e10b22b0c18f0ac115961ef930b11b9158624693dd0a3a0f7c45588f08a3b23f4aa789e0891b24041ef8a0c885b0f7c4b3442980ba0c8c1b98429085a145422a83c0885b10a4036832300ba553c280878b06ee52fc03f8bc72a8e177c193842d10fe21d438b871d0dbe1bcc4c0442da93a0cec4ee4429864601741b9842909190d9e02e832306ce10b4747848da6160f02216c36700ba0c8c2b28e8f11fa063c985892c86cf01741918373085a14542b28e8f11fa0d9c22ac55502824e841af966a885b017419183730a2a3a3c1e080cf82824e841af80ce88531454ac99558882f177caa5423d8a2a4052036c373064601b425d805d179627fc508823d14323a3c0ca8904847b28442c4858d0b22160c2bd830908ae10a2036c3730646017495092c5120a01b4ab840c78f0627ba02ecbcb00b903162c4858d0b22160c2bd8309018e286202ec41700ba0c8c21680c50f12031e3c58a0c818b105c02e80c7064610b406289d3141a27f4b0c89e4818b105c02e80c7298a126c191842d1ff60dccb3384550e8e123432780c5139e08f4a9d891e818b0ddc2f1923b018a1584a4d837f10fe21d4b40851d130115860088023003e0064a71833b2d0221fc4be88750a3b1bcc1908ef6891b0dcc24694c509363fecb3384bb06ee0044011801f003214742f1923b24a21db49178343018a1584a71897d0676220445693a726ca250a2b0d49b117a30c2062c0c513f11476a6289cf1396271c19d8881115a1472246d4c50936599c92a93cd0bc6272c4e3833b110222b4246851dad2e2562246d2550b1215ec33a864d24b51156a62849b09760ddc2c485830ce21e7c92e92410caa5482063c32300ba105c21683732cce12ec2c4858d0b22160c2bd80c7139627f418485e3091a19c43cf8455140912361918417018e54ecae240c78646017420b842d0976031c4e789d30f16115c246823d123d12363c5833b10f61f64ab5953b13ad031e20b832300ba10b47fd8373097612343c5854108a2158443d88810fb222b4ab5851d0d8a031ca9d8a1c818f1f64ab584bb08a21e2c2f1954d0b12007c31b95650d260914148829b0c9e031c4b946c5acce128ca9d879f2c72287228ec32300ba105c216848d0f16064c49885e32a9a18dcab2829b1221123620b837300ba599c19185890b1a16442c1857b279a283424683092a76154c3a3892d115e001ca6184bb003223f404784a3015a4012246c58d0b2215ec2c48583141a0c2425d8a150ce21e7c22ac65524c910b61b984bb143228443c6845713fe10a619d887b0fb227bc510953b08a9105e962841706e601b6288806c882f4b142ab805d06460dcc20b8931143228743bf806913ca539c0c78900882f4b1419183730976105c4ea8a21126a) (ReplayFast.packedGroup 6 0x12c425684b31ba618ec6e88d5f0b7a37643dd8157043a362c21d84b71baa10742038b9303ca0b4c6e08dcd05f20b123ddc4411b2e071c2de8dd91b9e03d41668dcc8b7b12c425684e709b616ec42986ed0eae1cf20e3c1c70b7919e620388c4838f11046cb81c71b9e187e10f92f08b7b374c2208d971a8a139426d862f1ba20f941dd861f0eb659346ec85bd1b15187e6e88d5f00ca37242998dd5083a095c5ee45bd9a8a11046cb81c71b9e18bc6e883bb00ca37240fe84ad096e169c5c5882f040e17544168dc0838f0c5c27484db02cd01962208d970b7a1b2430f8d450882365c2de94571b1600ac0eb8205042e086c6e08dcf1ba6011c2e3863b1ba20eec03287b10baa071c17282e9259a373231dc4410c5e365a2dec61f0882365c6ec863b0cf2075c1028217043637046e78dd30b321c442de8dd30b8e35140238dd1005a0eec2f78797912a1edc0324679888250846cb463bab82187e22094a31b2d11c609481ac8737172c1cd4441888211c230ec76f0b4309b43b8456d8776232a238c4710eb63762238cdd508e209646af44719bb2038c3ab8dda888312c425982d1058e37321cdc4b1095e16ac41a41ad8a6e05ea0cdc04501d2018a07ac4b109660b1a05ac533095a31d41cc400389b658ba000c6b50d521a8435b81ad000600047c191d123863fd404480e5084603d48dc80b5033642d43cb81d5a5be106a0cdc22103723b1c0eb820b008a1eec88d40b581120e6c7638045016a1f243d4819b216a06e430692f683371e5c138911b03ba53ca07ac6b70d421aa435a81ad000600047fa91c323a2108c7c180e506fa100c62180f5044242d43cb92df0882045455040f59f06470c2018ff523a2108c07281131d8e2a841dc83d51529000600186b70d421aa435a81ad000247147f98f7f04a209648a390b104e208840cf91170052011c06f856903ae2164a79400180061adc35086a90d6a06b40008f0b04a209647f48fd925be08840898e7501ee066c7f88c430ba2075c2b4400180061adc35086a90d6a19cc0008f8504a209648a690b725be088476480f52376066e0dc860d132903d60728089080a16841dc92e6800303d40008f5104e23d841278f390b62088410581b9073e398c7be802701d611c2000c423080a066c0728089080a108c05a800103aa07d445041d58c3e19642b681d483eb222c05141d5880a18ec44f87c10145066e30f87c70f9a21dc41086590ada18ea07ac4230c3e01242e4861d0cb2228c3d492e503920b9407a80e50cf103d60eb80f50b6208840dc839f1cc63df4013838281eb075c79c81db11323de2001c6b70d421aa435a81ad0ce6075413880f5000609540cd81f51e0a3d2479a80f10c3e108c96f861d088223320cdc6b50d4216c4110819b1e26067c7dd8f5703c6011c9fa80e90dc21fb479587b70056017a0cdc2210b621ad435486a103363c1c72d8f170dc2078c02393f502063c0c96f87e90fda00ac41887b70706018c78883b51329066e35b86b50442044c35486a101e2066c7ad8e6f03c64b7c4c8860d2ad23ecc4cac41b25ed264635081b918863ecc2008a42833703c430f819b132111c620084709323108c35b86b50442044c35086730c3a4b7c2208a89148a182c10f8ab1064e3d5230ec5c929e62dc432c40039f723f1c7ac8f1501e2108c024861d044239b40f193f50fda1edc3e580b50006017a30ec5c900923d1c0ec94f30fda1fbc3e58821016a1964043861d048903d60ea82710d6e1a8435486b5035a094c12b80f5211a3f8c87990ff00920224072842325be02d422087c90f5253cc466c293022a2a2207ac5b10dc216c407a92fa8f772334a7940f58d6e1ad4110811304e21aa43508041188603d401a8ef91dda39f4078840308462a8496f844081eb03d40cdc1d725e103d6020802701ea401c836923d24ae44d4044804929e64be41ba819b0fd247d408d87ba81eb03d42e892472262400c9fa80470112108c466c7ed0f9602d22e8c3b90806290c3068a9483ab1adc35086a90d6a06b414489810ba216c4110820b022606e41cf8c430012009c01e81d505fe0c1c4c688cd04ae09248a2917b1d723fb420180f103f2290a466c9a303f22644466824b1e123dacab48f68919b3ee47b78fb11e2a3e4c078819d011a0dd4022811b119926464c089af1e5d06b613b827d035a26042d882211322267c4d18995135e1b8479749af84961b8479049a39cc2092c736499583c626524cfcf4f04963d624cac02b130226541258f6b1ee24fd43f48831070618bc7b44995808e00ac4c08fb91f8e040c9fa87ed0f6e018c1dc862f1f6126460d689810442095c124917b1d72443c8c180fd0052011c9fa81e310b31fb43db805e835b26447c191d12386446c3cb90b504423b1c023862f25e245140eb83b929da06b442c4991932a1e5c128914d2126442c8a385b104421b84758902b005618bc9788991228926567c28f611efe3d441278f390b6208843708e631e4600ac31792f11efa26460eb8383284e53b24c6cce12a5a09248b1498b99c246924c0c98104a6095c12490a0930325f47a382471edd25f612582551e6d25e612982571b6525be16b959c91fb23f465b49598d7612924a5c4071c6d251e40f853e9283101471d446b88d611bc66e490d895a14fa484d13d24ce07ac78045db8a2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48a2621d4ab295130fe433823f05920b345b84c319f920b4c7c94bdf979e2f7a617c0470b8e51ba3e0c5990e1a1f02607c37906f610f402e4c0d89be51aa601c2bb23c930060d2865d8cd2017432e45498a9259ea563cac720252ffe2c087072bc12d9e9718039021d1b563ad87550daa4d624e7cb67139d2e3628b8b7f078e2e34a014bfba31a42f412a91de939f273c8554bf983560a5c8554bf58a1618b252dc1451dc6072c380831302424dda4f0c9e1235d278e4f18a5a93031cfc39c48a1930222825f9c41d09352fc601c822128aa1cda316c62f0c592fae124903b20960b3481e4209807208249714be984ae44fa5f3cbe7205e4594169915297cf2f9c81b82cb22b52f9e16c82cd20592f961668bda97bf40d45eed02b04ae3c825edd14f1ee6095c8c24bd984963f225e7cbcf049209448234bcf9e46092c7974bc98dc215e4b22498dac52262e4c6898a8c5b18b442e4bc7a3d6483c1669236886f10dc3384bc397a61d6c4f34bbd848e094c7ba4b8ba17645441268f88914322845bacb7504b24eba5bacf39049e3d8252dca5b21592d9eaa08b6696e33d2c12490a496cf425c12590d4958f2724125901e95672acc5638d5a92a358c44a84859a23a21648114b1f84aa3e4c1648fa0958f2b1c12a8e0d05923882563cde505923782559ce5515662ae66da82571b392ace16482591c192abe3a493a32c85296652c8da294c32984557903d059e4632557c2d5059240ea530d0ab29ba404a4d7c9af1ef5296e8d8824f228529666dc80f5148f0b346cf4a459e9a42ec12490a69443095c6f149cd81ea273250cc5f5078d07c60f890aa940b095c86a49ff9ada36941298de493f3092480849f785b640f4123902e93eb4dac4f9c9f305ae0b6481149f3a0c60b6c86d49f18aee15e44f7d3a30489279e37186e70c164e724f1c9e321c6091c8b649e3849651f24f0d233049645aa3e6c9e10f9a41424f0c2c9059640624ecc2491f49082e10592f093af00e497149d585860b042c3801b048914be297875c93a3093c82349cfaa7e45024e6c1250a7d272681a902b04aa40424e2c291020603a45e849af9f52095479f49a3852252c412a82531f95267e3c389de932b1be43b8499180e6057a3f5c7eb02662e2240ec81d10c9252e28a938c92831bc4280886f0a3639aa466c1412a39232e0a081609143260485a914b049a3e0a44fcf97219a09348ae47c3ab3e2be41a18b0a897f0b24166910888833b3cb1e44198dbe4c1c98984be87cf0f9c20c909904a23cfa20cc259049e3d9a1f3cfa921c609348b643bd9772094412c90968707139c5ec423f847e0e0c8cc82c921710e0e16b82cd21510d667bb82cd1f0d08fe8d490ab05a246320d6c14d06b24f5a05aca9f19d202b459540a989ee12b4a4b810b020e0acc05481ad016a0e0c6ac40b5820e34f40858d750ace12cc0b08167007e02d41f38267044a35740ee83bd1b02157c4a29488835b02a415984f70216041c2569497047e0ff41308065070606b401f80b5076a0f9c0b38267020e037425983bd083234fc6a7824d01c510660458029083207d60fa87b2883300a403380610882011c071824d1b250ef611287312cc652221c1d2f50372086c1f3423f815213dc08581070a6e4ffc25693790169071e0f588a08153041c08584f7077a352c71b949705662504299841907c2159c0e388cb077639040548cb313c634340c987c3166102a6083810b1a96099c6e28e37006214cc20c83e101ba2334722823f1c8619dc1c1889f03ae086c0548daa913f18643988166847f099c6e2826100ca08fc6d5889f0afe0b9a11fc08b03ba093411f48cd81ba172c44f8dab03ba02a472185ab2bbd071e083810b09ee0ef46a58e37292e0acc4a083e10ace12b45e181c7119a252c4c8826f0a6610f47228ce30caa4c6c67a49918a6612b41dd837f1c8227dc1cd843d1c8a346432a931b1a59252e13080650216252c29b817b2c9a0e2c1268daa92971e343ac8e48919b23344a5837f13a2329c0c987c3164d252e66289fb03261f0c5a048cd99e20dfc69443bda92e13dc1598941021614cc20c810707c2159c29b84b3119a26446a483bd1c72252c0e3845d0892117c68f8a09073610f24a5c10b0a6610644a589949323042c2998419080626444caccb31a1a064c67280c91661264608585330832252e23494d5019633fa4a0c10b0a66106408383e10ace14dc2598d751a7a35cc1dc88cd9196233467889cd29aa338cac480be919b339423180c9194e064c59348cb993e336c4e28193163e1f0e3f381608707071c71e8d4f1c92394c0188383077220dc3e187b900c2001405148a38dc61b52450c0292cf1227e2d8821b0c29226628983e08eeb45ec7dc824d21e519c602e94850ce100ae023882d077a00ac11d474f84e6043a3a6c74d0e9e1ff43ba47f78e9a1d3c3fb877490ef44cc4c14859a1b60b2c866485190a230c2060c14101824e1a41ac2bb184d1eee27187bb16c11f3616a90be8f8f003404247c1809207123ddc5ad0e7918ee5b582bb16e516f698881608acb59142b741bb807a06ea1ccc07d055e08d208fc359023d0e5e1cc8565072d071e0e3894b1c8511066e38dbd03ba353a1e9c3d327b110ee7258e4f0e22387a0e3c403128101962208d97038e08842208d97038e00e40328dc90a66) (ReplayFast.packedGroup 6 0x2d742fc45c38b861772735cc79157539265478ac10f162aea722d089264516ce2d994949c7b2eb471d8e399c7a38e43c4878d174d38e65d2878b17552eb671c8bad0f1a1e0c5d44bad974a1e145d6438987124aea2fcc5f90edd32e63b78cb916b9071638981c497330db45cc4e43807258925ebc04717ad168637c85a12825390665b8cb10efa32d271fca9115261df45464b9982022e6271ecb8317021e1c5c24e3ba83a09b45ac4e3997062e043c08b869c6f07ac0cf490190f634da236c46d1201388e1b481810abe2c5a706c0e701de00d26f2c2790e99378e04480df152917ae2e385ea9bc32e040c88aca918f231c1884ddbaa6228544db877f14210106020841c9bb3139c29a876e988304f46204bd78052018a54ec4df09c21efe2ee8bd68b87137c39a419b8776066a053c02901be170a017c02f25c249aa017c02f014d170ea7987bf0145012e0258a9c833700b42cd819b28da170a182c30509ed1836306846b88ca11aa349c693154d0f2e39383ca99c703dc20192e6953b0424042460d8c1a118c54e43b7876e100c2cd92e6952b165c20393fa8c1b2a9c2348a9485030a04a3c8a5e81030204a2d860d2905136627d84d888bf5354671845f19fd375622f8aa4893b020c24e4dd39a2201a469c4835906a31926e8c0691549373eac38cb295532b140348aa89b9b028429f4dc9864e0dc2630c347145131761a69502976b318462e8bb519a5318658c8b4f068e2c2262ec34d06a6319a563c8fd158e2c041a38b10958f0d341a98c5e93a331a40278afc93932b1c4e4824713a1186e6348c6718ba318414e861a91971d0c2a488cf1195371e0f19090940b094c5024dc593ae4b8c01e815e8fb71f6c9374dc183560ca41714dab85923dda6cfcf4705a23e4a63eca9115122a1428f8a8e97ab2c6c5898b0f0a3e2c622a5c41b02220fcc988445598fa331a02ace9b1dea0b4402a43c3a54a2e8a074c5e30a0611b4378876308aa0e8c30d935d01d20f0a28fc6f10caa152c1d1851e8a971bc42a585e308aa0e8c5ea4d9784b247526c9c5e919e1351608381849067002c419469795fe1a5c58044cb87da132a63ac4530c37178c30d48a985320a6c56148a78642229a419c3f318e91a5e4198b028997179415084ca8c37195434b88a9109e1f6430d4a338e8628ca5bac6fd1a8925f65ba825712f90e162cd838498b719fc94548a384ee51823ddc6f71145197e27a87ba8cb7507432d865f280a01741e34a8b86622a2a04dc02901351b6e1ba86da98930c649634c41869e4c1221cc553087120ee2a0883a87431d0c1d0407186ee01c2519c351146530de37c95c298370234af445078c5e141a605c35f0e9923564c38c41189230dc62d88d5183525aeaf1896b0526302a46ad48f018d16f69d98177828205dc2de484791aa1acc4234d8b96760e8c594444586f20dec2224d87899e4c8a6bac14124fd1d363a692ce9ae7072c1184d71a5ba12526afd211219e0b448ec4d0b8c12342a300d3110c0135764ad84ce9a9f10fc02e4d4d86960d1c60d4d4b80ba52226a4c347069a2c2a698c609271213c4685c07f092e4932684c319064a2daa2f8c5f128da019a2ffc05d16b61cd42ff86ab0eba14d49af801709850cbe1978bd29a0f0a4c5d4430f8dfa0c3a533c34b068e299a614c14300d6059a5e6d3f1267508462d58210854b0a6c1528a6292d7578c5d5480388ea4d023cacb490f1a2d322b8c7470eed12c6198805d0a2e1e5437c85530c121cb42b88c2909620b043fec015027e2f320ccc3cb0331133e337805d0ff9133615d889728be200c26784cd12d53416086841e9097144c39a440d83960cb403e82af0465047608e884b081933f628a807f298d33662429622995f032c96f828a9903580425047f78fee32023b1c6550ec530ee19886fd28052e4e899952f1725286603f955493b728644ed877d198d2e4e1988799293e2e324eec5b10b761cea1f8c49107e1255e4ee8956888b111402e4b2d8f3222d439b4a198f0a276a44dc2b3113527763c2920c87e319243cc92d30d8e2d7c1f88a1893b733243c58d3292af34c4664411f995e2e4c596811f1a0a27744ed81952ac623da28fc5210a3d047e6a48d0b13ba276c6578b93023e2cb461d92d70ef21e6c3ce8d0919b2255cabb80ba92af341c47b82a506420d2c67e895725f933666a48d0b195e047c61d8b93165a4b5c3cd8d0906421e7468387790dea4d149508cfd19b2524422a4d49995e2e4c8308b2c9a8b051419895c6929701fc4a54b939726064c6824c7d809e23da08fc11f165a2e4e288933f0ef235140c788f6823f31f4657811f062e0cc41968d091726144494692d726a6342c3bc93631a0d047e4ed89dd023d3516342804f1a11147e28f94009a33487c45f48cb86a62492330c5111195016e330805a9a2f035468b8d189a7f094476e4d3d878e4e5a68ed05b219e0b3c8ec4bb9a07a46a4169918c877b0ef48b18bb9049a4352457c05d0aa222ba68ccb8517021df45c34d178f161dfc5d44cf998d631943be8c6899df3a74a924aa382ba2a8a4b7cce918da09544b74ce985920b34a5a44bf897e479486682d72411337616d919893f33c744fc901299b7361c6cf82d31b71326e6d08d8905a636ea636cf3b2152095c8634c598af257ea628c1351bd912fe25f90db05a2)) (q (ReplayFast.packedGroup 6 0x4a7a22ac0ff01da03e472d43ad84e209cc99e409f813e09ee3ac8751029605bc1d6817a813f02d43ce87790f36027c0cb82138eae57ca0cbc9d101cf155ca7380e7028f32dc66a40e7a9ce1b2c45d8483088e144495080dd17aa013c22a816d119632fa04fc7790f3a02d40a387570eb21d443cd814b013e153c2888145065a0584ac182b702f25084761409f8aae0cd41b082a70a2222ecaf980e701ba4a8474386cb0c72065c3ee87b51dce03740eb8fa9013e017c43e80471ffe44bc0858213040e0f9c139822e8427087c10983e704f6508c2bb948a81cf0a9c19a8763054e0d842b1821707ce0984073484d9bea25e46bc456386c20a9c282c50501f203fc7344507959654145b740e781ce39a40708e7681cf03cc0738f0e8a0b3dec0798ec0828f02d43bc81470ac614143ac87510f3605bc1a085071cf21d8e5498a75152223dc9bf93aa8a0f052c2a7890d0a0e3a9a282c1470eb214140a54563828e0d8445d856325a11b2e65a804f16211986abf8a90829f1d0c0a74505853a213412f826b1a7e03cc0738f0c83ab135c3b1414783aa4cf493a816f0eb21d440a5941b0d964b7c049816f02f60ef40d0803d028d0f4612e8230854f0e3ca7c8c2c83ab153c3ab87590ea2052c0ea968b0a0e05e41de92df121907560a5879b0eb21d5c15380b50f3a1de41e88505241e484431c866103aa32d436f811e8cc3484476b854701e63e622a3ca910dbe23da1f2c54f0a220f9445d43d199aa31ac58e8cc913be013c1e88c2c8a0b151c28292a113a20d4c58d8b0f0dbe178c1578a008a0b0e3c1e8ca5b056d0a9e05a87790cc21c2c3ab87590296591c15389e919922c7436f804f109e2a4a153c14b0ea21d643ab854f095a141415385070ace2174b4589cf158e00fc1e886312c9127a6378870b0a8e4c1c36f88b7109e46a491287d911aa19ec4e8874329c10e860b683a1030523567478a2a8cc302d43ac879b0296335458d8c6906a619849078a910c72075465a46618cc246722a3cb1506a6318a1c7c38f0a8d213e76f80ff2351213675f80f31ef11a5e07988f68cc303fc76b4547a9b22bc2247c34d18c11096553829917dd02d63ce87790eae1d643a8879b029602d433083ada74211f4a0d8133025e09dc9ea826b0342228205ad5f3258a123c212829b016a539c95088fd0c720eb4204ce9d16a10eb696294e711fa22ec24192a1088e013c6998c9d19f6349c2a2834506fe0fb420487e3109a04a4415815f062e0dc205ad2c52be6123c212829b0a2202d45a88b4509fa1b7c1d6814502c2059c1968ad728420adc0d594b4875b2c344538afa816b4b14af9848f084a0a6c288854f016a05140b0816702f20cb4a1082b711424b7c0c7853f158a23dc36f8df8816b4b14212829b117614442a78b0d06c20f9418b83711046209c43a80b5031e2b1205ad2c10aae01a44f488ab10060eb453986f3286e49cc05a43ad983a0eb464844259a762d3c0278424891f57cc45d8447258a14442a78c990536151ca7392a10906123c0a28b9b02c2059c0948317109e2b3434b8b431b162ccc9b78b28909f4a84027834d06e2208c412884f0fb217cc46a80c719ce346c7f08d0291ab322c6418e8b18ed123e14d8b0d091e001c19386979d361a5a247c8d5091e235c415831906e1151e14d8547028a05840b38179065a5084762454785362c341b083e5062e0dc45388823104e1f6443a854726962c2c1d68b048a8f2bbcab58af887cb057c0b3813302f2151c27484f3028614fc96f83e7034218bc609939f07ee0f9494a4a7185360dc441188270fb221d4538934b031e2a041d688f694e330540c78a70982b3a6c378930718293266af988bb088e4b14288854f1a9a539c2418c99028a2e6c0b0816702520c5c67b8b4d16822cc42a295ae99ef4a840278d2f1a2633dc692896b07da0e8cacb4c99a58a2ed4af9851128a20d844c38eb5009e21ec64c4d4dabe635340a2816102ce05e419694212b063b1615b8ec391424b7c29f8d9b1bea09646b14d4d976a51441b089871a9a3ad65a68b412b161b7c8f64d4d827a063cb058ac0891f23546a686f5269610a464541d58eb2123c08c8111083e07541358ead8c5e0f9a753d2df07793a765a283c916550f7e233863907bd3a6e1a3936094cf4a0447b43ab91ee0eac53b8a7f0dbe178c14d8b632616299a6e4d56b11ae20ac6e44e97864e1b7cacd45678ea21d5c2a7850510ba5a2c2b3840f02f22432747c35314e912ee25d8ec301f6398a07ec0f101fa396a733c0f71e1532de58e8069196d34fe7338d3f1d6939b672f8e6d049e3982650cca1049e09347e34e7da3063dc412c90a2994343fc1288f48860b118c543430386060c123dfc6931575112e65887bf08ba112c65047618ec2335273dccab0efa32a21c2c02d0709392626f84f129a5379622784651975339633784a099af19bc02e81a51bc911266728cf11a1a112468f4ca382e214fa55ece49157a1e1c6514abd951a1e2455e484b8df2212a091c123058126061e3898088bf335c22f4e6f82de0d826a7c37906f6353a2eec5ab0bb939ae12f93ac98f339ac63c8a8d0f062afa720ce4111fa1dfc3c28d0e9c7f003416046099c7e18243bf878b157d182656287851579021630586090109031618480c513751efe6528449197517e65ae87be8bbb) (q (ReplayFast.packedGroup 6 0x1e763cc8bc28ba30a444b740f781ee17423c9c2e518911d8e25987fc8e2b07ac61746cb865a296a348c7991719106627e8418870715541c1466185ae27da322c6910f8100ae0f5802a8c371df44a04619a8b22dc22b3c0d900ba4f522a7c7910eb619143208cee8a331174542451199821df465f450393721e1c4de431f85260c7a265c4691de6351c43f86ef09a64d749fb40a5a83e336496c80cb0cd201f496f80a50511127e0c78a7c8933149457b4487abe62c12241c195147511de12b86188813268ca588d971f110f4e5c58bbd14890f0e7ba8259214d0eae3348caf19b10e860c78aba871b448c84381f31d510af60c888ea854f0df452a42a584461cf213dc119044222820eac85f0fca1cda0ccd2b9071a0e5c1f34197a61628e204fc09f25a9051e0a281990621047637e814506620c42084d15123aa03a61288f8881cf2c3415340bb88224f4a04fc79b01764a84074809f054a01ccae788bb090612642238109258a14443bc8557032e013c6e780e718d102ee3c982130f36027c45d80e907a60a943bc85570eb21d443ce838b023a269405d8661028e075404e827b1b9e01a431c8ca9198e0dfc7d8427b87562c620eacc9f196a047c5888cb318be13ec15e40bba83602ea08ec2a507161e743ac80e9013e1de42ab80832aee0adc13d8661028e075408e963f1b9d04765898b151632151408e41d5996a047c5888cb318be2dec27e85e50e2903a6a7387930f361e74152809f0ef2153c3ab87590ea2159c42184090a2222ec4618447090e11dc0748a9119aa32a46348cbf0e860d4c05681d5074103a623b8447071603a424f803702ae05e409784cb13822a4c6558cc919821b7c1e18b8700de072c012881f2661132e2658157071631f430d816d25b60d4c4678819067e08dc1f388a1056e083c136806f103e158c29f865507e626b43d240e988ee03a46358cc913be30b2074cc7d0c361d0c9808c2301d2307a24fc47707161094ac082b72c9e30e44eb904521660b6c8e6447782fa33445478cd3194e319c6628cbd176a4eac28189df0dbe02b41e188cf11a6261c5c185f310aa109457b81290a3212f2204c2a50f3a1de428888bb1186111c243827b032d0eae3bc86cb161e0f2458a411d87da195408e42a58f36027c152879d075611dc9508779093e4b1445d807d29ce084c08688fd0eb2052c4eb95e3081218e485a80070356035224fc09f02120eaa23bc77908ee013c9628109169d11eeada94f1118d11de3cd87931a750eae3c9879d054a027c02c87790aae144445d844704f60eac3ab87590f36052caf988a908ee23f424f847b0812063c554449f91fa18e4454849f01061d8c0c7880288ef22ac4618477031e317456288f71d2e2a7a23bcb2b167a2d445a283270a06178c36f8476875709ec3ce82a507551d8e53282b713ae1d8c527480395da0adc4eb8ad70ec706ac85a43ab9586063c5a742a5813e153c3af83ab054a200c3ce886b117601f4039806b021a1d643a8879b029635244b589d711421d8c0d28361263a4a740ab87dc90070a9404f81099176042423e42a58756027c3bc854f0eb21d443ce879b0296144445d827b054a0adca518223041e089c03b806f056e35243af880306c209b412f8425103e158c0bc884f0a7e195442e95a307ed2176558818f1675200e1f381a525be09841318445253a14fc7178e2d1c6619d442742a59a920a943af876306c205141528d490ec6200c0b58179084a058c4eb831711420dc411b8823102e0cfc585818f15010cfe3a1833e909f56345604803915e05ec0ab87dd114206844eb82090996020c037881f093e0fdc29f47dda5be09c44a34763a3623dec3b1825904a205cc85691430072576a3b1cde71ef646c429f825125be450a152c2a505322b0220dc41b083e4b7c756461984b242b2265c0370342275c265806f2605147e6b1824d1b35132e3179629083910960a2832d02c50eae04f87790a9e1c2c1d588bb04261094950804f00fa01cc0358499021a1864566886b0eb21d440a589d71142069496f929d0a7e21346bb82571be110961d5809f0ef2155c3ce814b0a3e132c3b18069069a047c3ee829b08491d8e19386f10ec62bfc580893d1609132e45d84470aae020cabb888d099601a41a6811f0fbb0c9c1b89287104d132e19384cb0ec70d1c42744cb96062c0458484cb1591147e0a5879d0eb222ec223851107561de440184870ec60c9c28f956b11a2063c43a8a668a3f063c53b8a790a3e29fa3b1c7630fba0c9c427d56b11ae20ac74d9573146d1f765148aff16062c2414c8c748ec71d7c1a38bb515fe147c58143ab813e1de445d93a108fa0d04084879d0eb230640a582770756020c15b89d711410eae19386f107560a641b88823104e1f6443a956b250231c49398c8e8e2f2634433429f853e0c7e18f83708d971e6c58d44779a321c5a1f2c3330fe9065e5ea8b1c816b05b4465409f8f36065c04f8317016a1e74668876308ed065e1f2809f062e02d43ce87790f361e4c9c283170d96065a1f2c09f062e02d43ce87590ea21e4c36583170ec60e2c18b82a706c20f923dac04f15951d8e28892d08d9714442fb409f8f2609ec04f80b50f3a2c6405a879d013e334c3bc85570f363344633806925b632cc468856710ea4a046624563994239f222ac4552ac2) (ReplayFast.packedGroup 6 0x7660a5925301c6052c51281950715038e73c81d9026604bc0a5838b03260f94071890f15da08f45758a7b0f1e2b6418c827f15b64bcc0ab8c0284ff38ec24c423d847a0764094813511b6052c1ca85f311721b7c1c5819301c601fc03e8adf17460d5a11ec38b03b204a409a88db0296038c9dc84470326243c099812f0c1a04420ecc14b0716064c1f280e30f7a10bc0399589276a057cae0932702d614ec5768adb062e0764575827f12de56e411e88db06ae2b7c17687d708d22b849698ae884ff052c280819301c62b6426a82bb0de6229c2ec82910a3614920ecc3e502960e2c0c987bd085e4ed4576943100e6038c9e58b59283a1e3c1ab95bd04fe07623dec14b0716064c1f280e30dae57cc46d86df276a2bb45758c370e8e145c9e58b59283a1e3c3ae87352b560d5cade866d04fe534c50c81d99c760762217c14b0716064c21783e50f7a131caf9850b2b961d5c4b8890f26fa35d23dec14b0716064c46d87bd276a243a3dec14b0716064c21793b50f7a2b7c7d393188f7b4ed40a5838b032610bc07187d715c205ec98c853b00d6050c969883b02be058457488c1062e145c9a68aea8a4b4d1c08c44d586860d1456c44998c1a043a217c3e512e654ec48843e587160f9446d814b032a064c217849909a910be1f288db297e05141bb842f121e547451244d595b225344a788cd14a112661f288db098e10bc56d8aeb295a05ac434442f87ca546446d43e5885e0f9424c84d51cf2298a26ac38b032a052a24cc4990716052c27c80e319bd0f961c58499085e0f940a584f901c6337c57544998716052c24c819514a512661f28e7915b510be1f2838b029606542178adb1cf2294a217c38b068e052c0ca83e509f212d40718517093224444878a25085e2b640a2856f066205a4ac98129026604bc61484a700b20d5c0128adf27922b845c987eb10662ba4571844711a910be1c583470e860f943af80e305ca1ef437a8319057628cc1b088cf11a2234c46b85251032204442a882b06724a241778371046e13540df8291050a0a1c05580cb0c9e10bc571449982960e2c0ca816f08fa295c47088df10010f961c5819302950a863789308853f1bc43a1816d06a64b6c46788d1103217cc43a932d072907564c88c292631052e0a5829f14be25944b3956303aa0a845db83e5180e2b9c14f8a5f01c62f140b68a3318121d1c5ac878f283a0a0c2d0810e83ab2b9c1508bb7027a0f946038517053e297c4b2896700b201fc039806b00fa2f8cae5929d06ae236c18d84a909f607545c4931917ee055c3d283f31066111c2488c050bce4f9c37786f5007630245e292f3083a154c15d8e0127a5075614f8a5f00fe2f8c4b2896700e6572c46d8bed06fe0a845db807d06ae0c6c1f28c0715ce038c5e2816d14660aec604878f283a154c37c8ba103aa19b43378aa285430f946038ae7053e297c4b28967028a05a42b7951d00b201fc039806b025204bc46d8be30f4a13ec1508bed06fe3f8442d8861102e4a8c91f8bf7017e56ec11b8bc502da0e2c1a28a7b067e3022150c96512ce0a7c52f81452a3a236c1f28c0702d201fc5f184fb0ade01ac3d285172b260d5c19886fd0076016407187eb07e64f7c5fb841d092218dc60285e7107a0a841c543e595ce0a7c4ae8a5e853f0f94ab6829e87cb25841c5429f871625846048bc501c6254c5db934b11ae20ac1c5834712ca259c23e81410156033406980d90f4a2fdc14f849906ae0f94603449998122f140718953176e4d2c469885507161c2cad4886909322f8a4a9c9532bdd07560ea921692c3063c573414f86a6053c9d548db91b6052c5fe48db871627b49298ae512c62584ab147eb88f21faa2f5c1e90bd51c1e0ca819311b5112e38385812c8a0c421d8c145095a142c383844b09ee0ec42c2896f2b7d112e29894ac82ef05dc225496f828a04da4b5cdd72a2125a66ee8dbe928f36fc6a18d8292833c8425b8f68927b098c1308444924b442493482591fa11f6e37e81450fb623f68f08c3a91ab179c5e689248c1b032c6a5446d86ee220c02e446b88d6183454d8dd515750e368678ed703ba0e32235c46b08da33c42308d0c83e744a475781f3212117f62fe8c2083db01bc62b41e18e6e078472181ec91971bec2898c1083b7076c75148c38a2e1e1c39b87390442321a457c85d14dd13ce26f84f302cd22ae6e98b4a8a87150c2a0811e911b374451a4241826a090444648a9992a2c1c0348c7e911b3e9c94e487f9c7e25a238dc6f10e3507be89b81eb24a907660ec887f03de371a0ecc87f1d460764757487f9d9a07bc85d47c7a5ba4a3c0b2830d802a1f1a06bc0d70619210694b8cfc903b20748784787a686390c0af43af96121e1c585430d875e0c3232dc1412b5112c628b865b0df2501499a84b10e691c7e19886fd19d505de38f884082eb05d40bb430588de0c1242fc45919792176391936c909f3bcc23485e71d4905d60a0855502ea4ecc0c282c301921604368876290870c5c642480388d2178ca1647fd985a1df461543ab85660eaa3bdc77b1d35123e24788d48f771e447224081856a02021dcc3b919c5117e27d9332857f1e0415f444988be1122236c0dd08d919162598ca2833707f40cd41e583ca1912187c331061d17fe3a487ba8beb1e642ff44b18bea12c23e0c79913cd)))) (q (q (ReplayFast.packedGroup 6 0x65447142ab83aa058c11782ab1cf2065447f42abaa3211f40ca8e79015623dc15f80d911e508be73c8195120d07560b185530e8e07541178193071624ba117c37703aa0e440b181a3034e52fcaf986d7032608bc382814506224af419683410656242a117c16306ba0ddc15586d703260c9c0ea850106f6163c0d08021001e00740d18585002e245437983430f2653044538707066a2484148807d071208ba1c8c7470aa60e2e0b787df12190aae0b1837706ba0aac48b81951f7a239a155c04f0547065447341d586ee0dec151899d0ebe0d740b18997064e15040c9891703aa0aac3798b9f100604a432d89928547163c2be837b0dda058c1bb81a7054627ec36f8193125e07544c3834305760d7c8f642a382c60d740ca838b03aa0e441518fbd11ed0e461a083430312238a151c6df03aa0c9c0b1850106ba0e441b888a716c620942f185f3028225ec15183948717064c28087470042003c00e8017124e1b7c1c589150686229c1c8c29b01c50e2e008858f0afa05145be437786f6058c1bb81951f7a240a1bdc78f0e8e16841ae81a503420de61e980e286bb058c3c587850f1a0d7450f8a1726aa0dde0c9893286bb1e143c68193032a0d7449b960d125d0d760b7956d14ae241a1abc1630326245a191c1eb1d210aae4d081d512e907ee90382d12205058e15581fb02c6260c1ad87050346069c18fc1450629075638281a3034e0d740a6831482c7038c15581fb13320aec1728163063e07540d081a706ae0c8c4a2833512bd0d5e15589990576069c0d281a118850c8e5078999068607541588a090f1255ec411880d282a55b44954163855607ec4cc831f03aa21dc15d80e3064625141998e3b02c50c8e0d081a7052606ac71d90a8863f26d4155d2c503f7027c0fd423d8efe37220fdc9b514260aac11e81fb136a284c4cc887b12560c260b7822da6ae09ac23e41fb936a08f41488a13045a0c240ea837110461f640fd43098e8626620fdd56703f5075618c81d513050aae1a38998847b027c50981a5034208f413fc8a101c508f64da81a50342069c4cc875901c60f4c621877f057607ea116c77f03f721dc50741d983f652cc81141d5864e44cc5074163813e06940d081a701c6266415d84d0824f06940d081a7077d033e305822c80ef0044157833300fa145c9e581ed0c26043a012c025026604bc38b8011034a4eea012c01102be01dc38b81a501224a74012813f024e058c4ea827304ee4bba064c01126390316008851703a901b6155831e8047145c53d802300bb0044a0e86f90f1e1d1c97989890bfe1d74a6984ce80470044a0e8b590df21e3c3a38517279612c42d08989050619b43ae873529a628643ff83911029007e61b95aa803308cc609822a80232f2c00c806d0aae008c00f805d002226fc03480c51355004600c806d0022008c0c78557003e0174482806911e2031623a88ba803308f400c8023003e24d448e892912322f8449c406d802208f41c5801100da004411e8356802311b411e8019004601740088cfd01924b5406280cf0a8608f400c8023003e24d448e89191272248c48f8ffb0e860d1caff40c9803e1494435879e8033027c011801f00ba0044a9d80c90f22006423680c5019e24d44988929124633f41e4891e819f007c027832280331d1c02e8551095e0dec29f953b013e004400c80ce81931d1c02e8551095e0dec29f953b013e0ddc00880190192220c067c35700da4f0a064c747003e16242c6857b01922114376864d0eb90326011809f2a7603141e081d8818b007c50880cf1259008e011877900ba15ac062953b0046031402e888906ae0762062c01f1bb5008e3bc85890b1a16442c1857b00464b54184402380462d545064023803e155c062401f80ba16242c685910b0615ec29485d90fd6007c1848a0d0f0a0ffc50e401f86ee535c011801f01920f942368529023e27f44e584ff0d29032634283e500ba0ddc1bd837908fe4f8408388988047007c2ec88f4803f03242ec899b0fd611141f2868508da14a400885890046007c2bd801904fe2854157893d04da0d1c62780e30c9a0f9a13fc3ff00b9032625a8801088a193c1f28685052211b429485410192271c4f2884f055e250a064c4f9096a20043f583e50d0a0a4429480110046164434a89d30a1e4f243eb8887105603246a7810d05b20dc423e827f176903263f5852907ca017406487bc90031a141f2846d00ba00441bd88008d2b111432786850522526c2318881115a1a5407144458d0a0f94607810b0889200628993e1020e531a3f5c5830b2216342ec857b0b1214a44dd830907ca11b44d589b700ba1a142a883770022008ca9594bf058a33f44d989a72a464f243eb82db05a60b648608a9923b51ef60c989308d0b0f94236852900221624011801f0af60064071864d25f6544c45045d990d60f92294c3e50a4b0de496c805c8a1f13fca4c438b91ba0e2c48e43e5847a01742a8952b0d0a0ffc1f289c3078228521f2c0110046007c00c81d907ca26140c9891487cb07641f281d910f623a40c8899a89ab145c98b8df2885f42a485c82d320250d5e1ab83e591ba0e2e0ca892c86af0f04287423d8022008c2c8856708f907664768529136d03162c4858d0b22160c2bd80c48297060460d40e382960f9407181d9071606549d0835f14c9) (ReplayFast.packedGroup 6 0x442a5486b8022302a300c0110c0121a60088d3c90b70044596469180221a421f8c01107e11b5600886d48f8300443e0473f80221cfa0d6c01103591e76008879c8fef00443fb474d80221d3242bc01126b1215600891f0909f00449cf40bf802202fa424c0112ac5211600895ca907b004455a483b8022585240ec01110ad1996008866490070044a8e436580220d9234cc0110d3120060088b968fe70044b3a47e780221f9a3f5c01113111f7e00887f28faf004456e47d5802242223dfc011272d1ef6008935e8f4b004445a479380224c4238bc0110f490f1e00883c68e1700445ae470780224ac2321c0112539164e0088642881700442c943c388161f5412783c28d2b1a542f385e519e51a566c98d348d274ff4ade468583aa52d209fc13f013e13d427187550eb21ce4091876b097e054444793230ee210e61419410827f027c27a84e308721d6439c888f027e0b0425f443988721d6427a9322887304fc21c815105821daa21cc01109ea138c3ac8739013e13a4007866d02461dac25f895b02f22af4267864308721d542d5845529be08c415b466186360ca461544938926329465d8453199517d62fa8e2a890312049498a8c8cb718646d18e2505a2380230cc619148e36e230cc2c905ae383a309ce2b1b7e0b2470a45f59b7e0b5c72c45858b0a356a2ecc5170e75058e5f381630af916462c88fa305a23e2a2c8c2c905ae3e522c7cdbf1b06094c6ff458da21209347e845899f8a43f412691808b0b09246ce45839886298443382c9059614920b1c2d905a6058a2becbeb0ac115ee555820b050d15ae07a8dcc8a871374276873883e707cc8b282c922b507ce16b82d122a5076e0f9854303ce076a2a1cee103ba436a298cd611b32094c6e545299142219c3ad801f0cc20b644fc4525a022092478e450f93161344125825106b1140e2818bdb010a12dc5ee45038496094447244ff9a1e18e469a44d197d23d8a261c4c31315111622284d123be0b4c91244d1888a0b641659204898712d416691d31f9209248c244b5a32a3e4c1249158895f41ec1659206891b03e423ac3bb038d11b65e79034888b41e482a82cd20bd052e2e3814a87cb438c4d7825323610f26636919504a63e4a1e0c4a508d612321dfc2db296d0e56a3895b6872339546b641d583aa09648e9825303a90e2e298817a87130e4c1bdcab91ab50dde81b824d1e610d5e1ab901086bb0cac8524357a03e094478e432ba20209447a542bf857e0b3c16a94db049e454a15fc951049e40bc164902c857b0af415f82591b563de215fd1950592469215ec253163d0aae6cd89791ab10a8e129825923a60b448ca422f83aa367c16881e184aa3dda0eacfc904aa3e1a0d3c23f0ba22fec5028fa305a23cf20d2d0c321ea0b3486841a3ac9a2a0cb144163a97a4632093cc3f1885036609380d902c6113c22c8d0c82c71efc093caad024e115c22d8aa4824f2ab4550846f19fd036668f869308ca3402067c09f1c7902168a28f688043459c91382511f49007e30c945d2171007686f9231049e45a200bc24d21b5003e00e801f137a058c0d0800f0346069c00b812712ee263c15d8021123615549e181a5136213e42a0851702824e8423e8341015655b44e08e790dea23ac06c826b135a116415f948113721de4067893f010a0754afc887883ab1c9c39685f51c12130a042c01d0346068400f89bd0042246c0b193a108fa049c4bb898f2ada09ac0d289b10156270406c89ad057e26e4067893f068213e437a85411cf223ac22c94810ef2145c00780170bee02140f040cf8666033a0d2c01d003e131c4de4021803a049c00f89bd02c6008426389b08043263c010816d02fa25dc15d81a1034e07540d289c106c21d0c45e90bf067a0b5c40e41d58252263c010817d12ee0aec0d081a7034a27041b087cd117906960d281a1034e38ec62180e2824f007400f9133137900861a0835316b2270200fc70b003a058c2c7857d003e008409395190dd9049eaf989b127420d044c7956d13821bc49d588cf11a217cc43a8395260e04a418b8376804300740b1801f0e161df428193551381007e00e816300421df44e0870b0a06246c2c7857d024e1bb415e8135003d049e00e816300421c2c281877d1382263c48d87790a0257cc99c89b10a861b7c0c888eb279e25dcad5831d186e04a49414021803a246c0b1804f057900760ea835d0042003c00e81a7002e0aac1178799024e44cc48b891506860aec8f7960d06c1049e0b181271cf20a8a093c1d5045e1e641ae816301c611f49d091331cf209ac09382bb065508be155822f1266058c0ca8e79120508be15581d5045e0d5c9aa891686af08bcab681d5045e1d1c3c882ab06ba163c2be81a706ae0dec376920905762124489437b83aa058c09a801f0e0d0d5e36b86df06f508be19381630a020aac1ae8389045e24dc378956b11a221d49838357176108be0b182ab071208bc19381630a020d74378956b032a234443a930717621b5c73c95f311ed0e261938917134205bca8c89970dbe4e54a24437babe6249a1abd5f5124d0aae0c9816283ab0d5c15581d506ba058c1bd8193126e24bc1c588d710560e4418c832707110e46abd80e287174f8c9a58389926644cc489437b868a0d1c49b43778342069c3b5875710b10d5e15583568657)) (q (ReplayFast.packedGroup 6 0x4f41a482e502fa0a6c3c1837110464b0440687d905ea0bcc3d684290ed206fc293864f030602ac1cb82af06c20a321cbc09f06c23254644863b051e131c239962103560e5c2b48c8d18fe31cc1bf90dc8acb31bc159862f06f90296317841c80d70acca0f8cd900d60fdc2b780a4882f1e0422b8949082d0fc600783f08aaf1b24555873687e34b4c29c82b307e11486afa88f68a3704d43ef44cd96c21fd2260c14504ea0c5225ec5970b8e07ac2f644b981e63d0a23cc9c517a2037c7bf4477a84205ea210c3e308390fbe5ed91d304a23e1a1f2c6ad0d621cda1e2c59b07761c521d2cf971e660b4c7e84381a09a466c16991d686ab42747a1824921610d2e8bc8fb7049a43ba069c35501a6319a109c04f19a1034e069834b06aa084c5478381009e33441f2802487030d544dc88491631084e069834b00660d5466981911632084c2aa816f26ae11f4a8c802506823314668823909f2150436f86f1290209ac22c8105197a475c6fe83ef11690d561aa80d38aae034a1aac38106aa23721d0c5170bb237bc9f94381a5aa00940198381062e0e841938a17169a0c945d5819515821f9c9a7401980fa4d3c0e5801887034b541a58033004a003c1d083a52a320e040b793570682003c1e2819508422b043f3817a88434a0445b87d927c6212453f43c5832a295c47b43a596122d3c5a6956b0de214044688875054257da1d0d2d506ab064c019423999661fe46684025869600cc190800f047200940c98b0910920e82012c239001e00941aa4381832a212456140258472261c1a182bb0632003c43d8a33032a05ac071838100da05049ab847d1092292c1358333189a01bc0124239898e334c11c8cc48743065453f4381976a0d848f792f311a90d2e019834b19a6286c1aac19300d22d3a190c32101c50d3697992dd18750d2e1a580330f0a223c2638cc4869700cc44787850ef2038c11c832198761d6c37e8331028a30ec2b780b125ba515c1878311177609c4450423998ce26e44c3823900d22c6445e831706362d845c189eb2c2d08e64dc86d7047201a458c423998ce261c1a882bb0e8626e40b688bd067a0c5c40d81910b822a3c8788129018905fe1f28c3a82ab52bc14740d3813e00ca066d423050d02c628b8145066215bcac980b0806700cc07140b1894e1f6a019c03308ee332c0588d37069a05fc0698033028a03349e388d906e2208c40b81551a6a1bf41988c930e8605b419e82b91b8a236a0aacccb016234dc1a6823d1925033666580d3019a00cc0a28155199505fe0198ccb064e0c9469a8ba5261605145a3815593d60e82058c033199602c41929606816302c43a38033199605149d38331278e23646e28355215502c60698ccb1a6a02c42b38b4681a700cc3bc844319960dbc019888f19961de461d83310eb6034c5d288d90d920c94855812d96ea0ef2069c0330ef2223c61d86e30dfa159424a40cd8ace34d2058d30b006502be1a59476806700cc5a38a0900d311f406680d3119900ce0198d1f130e04f46658a09015e34340588abb101634d403486f30ef2223c5bc83c5192633c4991928909ea30dc4078803025217cc7f08d288163063c66540af999628241d0807381963a844008479171201cc088403399960e844c380af1996343418c8a09100234a4254813d0a9a281c3cd8d350de613f436f8c9325120aec8ff8c41101e204c11c851b0e8a20142f987cf0972133416f83a5074600cc2d48572815f10844c3813d0a9a332c5048a0714160ff44058d3506421bcc6499447251247fc62080ab015e02c44078813101a08e428d85210e8a17cc45b81551a5213f436f84bd09721f3c5df812b025a0e042e24155900613040bf815529f9202e4c3879b9996282401189011925159e0c78007157511de9858b4687cb1e6c1098ccb2c2e1e3c66982130ef20f943bc82130f1e334c23b812f0252131c662879b1996003c28b814506621bf40b484a70f26329c01d87592792295465944778ade0f96633898702da28ca1bec9af08ee0f92109c1d5276a0754007847d026604bc2b341d596322374ab68b0911ba1e3c4708a37169a084c5a086df064e1de496282ed02522d1c2808541097a219440582e31056517c15c84cd130e1d643ab80e303aa37041488ad306e2564c19683412c6d0bb65a68327168e14042a086df05da56e403e898706861bcc453886f052250a2176cb4d0dbe15045699329164e2b34176961f277e1144598837d11062ce2470c8dd258a06545a348dfa38e410c16d90b091bb23744698b4e91bb1d7c04f879f11a624bc5a388dd00ee065451b48dd8ef21d7c04f879f11a62d1c46a8ad3064a04cc09480e325c60a4c0d588dd05ba20144128bb506e1237615c958b028a2adc19888db861e53dc85548d58ebe15bc5da8b09130e065451b93cb01c601b456948d388fa0334069800f119b1c5c9da48c79f923f043868fca9183404c25b90ae91770a5485646938372529c34948b58ea614fa0f9c1f3212a42941669096913309342c842a39f16093485e422f82da053a0f0c2cf079209640f040d1854608ba008c01101a1090600882408b7b00442de40c1802203020bac01102e9153e008854e88f7004423d45dd802217722fcc0110bf1222600889808f7700443dd4887802232e2440c011153921de00888c68a97) (q (ReplayFast.packedGroup 6 0x63c53693a708860d6c15b8a490eb2278c2f292f1235d073e04f84d88033001c03983270452027c00c8183039e0a641408a6d0c122afc96d88d1065a21d449d8a66839f060c0038073068a027c11e84d8830708a404f81cf07c1006611b8073064e08a4007809f009e4da43bc81830566031c17980cb18aa0514a39880319ea34b413d80191a2d09ee36f837f07b221843f8809f035617a410185d700b2507c691418380e60dbc02740cb8ef2027c72084431879031e44d8649092209ea039c51b093e13ec04f822918a6001c0b683450a9a038c0398779088634e444787430566027c0078145100634ac25480c70a7214f466c92d31a4251cc68783ed19e6151443885c12875031e04f800f028a200c69580c701961b0ca398d0f19e60dfc0c1862f2b7a0cb48cf4183813e003c0a288031a5633cc687837f030604bc0998ee9051218046f48deb2555060e04f95b903062e9c17b8bb28513003c097813310ce183417f82888307027c0078145100634ac6798d0f06fe56e40648a61174e0bfc0d588790fca42ba065c64f0cd234841418c45265e343c679854910a1031e04f86cb174e56f4b134073813e001c1a2822918a6127c28d80e309f60dc441192c1102e1f6403981830aa61c141ad93a70e8e073c6f391b50ae21d6431889e323620af427f40738a36001c1a284fb06e220a44568825100a027c1148c53093e038c0a282b3055e00cc5d381ab00e634e4382835b0e8e15c4aea864f0cde0c5469082b905ba04a4b078cf30d2a2e42039c09f093e0abc5d382b30066146c003834509f60dc4413935d10461f64007822918a605144018d2b0e861d943b380c709a6193c6908073019658846878cf30d2a117a0c1c16d013e34e43a1833f0eca1d9c19e82370dde135c32782b9092a060c5d380ab03560a2c1448b6705fe42aa28dc09f0452314c24f80e30522027c1498ba700330cb400c449f813e127a27dc09f0452314c1928ba7001e127c03e95b9025e04cc34c449f82fa49f223fc3252855112635886ad269110a601c89dd25f50f860c78a6c877f515c1e140078326001a096c7991781001e04f8229182e001c3bc8443013e003c1148c17028a063c53e8803191a001c3bc80e3192e1dfc3c18c95006615bc61d89eb07e21c7c09486d716e631fc6398325035613eca5c4007813e04b464a8007093d04b604f8229182e05a419886fd0a2e038c1f0803306421d5c3ac85d9044204b41df8b72825b0cc4192812d17f10f862b781790662145c071800f0f322f043488a8b11860d34320874b0c261f741e143bfab26127a1d3c0f50662145c0a281690ade4b74b2285d90af222ba114c22901c501c603f851708fe0e9c4a5895507c21cc40384397a27a424416891208453064c114434980fe044217ac00f00450bce1598667001e149a16fc7eb266d08a61cb822905e60d24172817d013e0b7c69c8361031e2afca0380330c92159216fc39704520c64172809f05be545c019829b280e48041df817b05c214ec0b887570eb20b0420e82f50c5e0abc06890a8877f027c900800f025e04cc97982f5075701f434c42f5813e0cd45d382bd12bd0b863a3800f186e05ec991877102e205cc13682830f26043a16fc18f072e08a418c834905ca05f4007809f24ee29f4a0a91ff101e203411b880510460b7cabd837105ea00cc28d828085bf027ca258747001e1de455e93390c92199cad586d7287e221c27084f505be0b842dd8448872f08a4172800f072e1d1c3f5878f283a1d7432594391ab90e5e04f82f304520d24172817d001e0d8464b82bb031e2afc03b8ba903560af4a1c90be857b5084a53862f084108a6179800f013e0e5c14d8033045258343eb8d068453027c1cb829b00660a4418c82e5001e0eac3a386672b561e443dd86bf09c21bfc3ae85ad05861bb431682bd066a08a462842bd857a07c21cbc39707560c64172817d001e027c1df84290576063c93b888d282a47fc55e880f046e199cad587f3100a1eec27084f50dae50fc16f8897035211260d5812920ae56645244429877e027c24f43bf872e0eac0be800f013e0efc64a8c7f11524f743bc80330cce56ac3f982b308910efe1cb83ab0e8e154c00782bb08520efc3338527ab561e443f984498f761afc27a86ff0b5a200c37643bf86320b9404f8033280e13fc224919525e62754964943f13920efc85a4449813e343c06e875b28ce57cc1618d2b1bbe4634a57833500fa3af462182070c5e087c889918f1eee464c1bf81c688530c64172809f05660abc0198335280e13fc5d38dc5035642f422490d487570bcc09e82e502fa027c68888ab1a72223c3798361192e4a240c7941923fe204c55f80ab046e1ebc15983ab265e0a2c69191c119e90e5e17982e5013e0e5c21484d9831e2afa214c2f306920b940be800f013e0e5c1b08d11192e0aec03b8ba9035610a4a5390ad217e0acc224d467058510a604f83ff10fe18bc7c691eb080e479a1ffd0e3215a18e41598032872f003c04f87472c1a1fac3c7941d1c760ffc3ae866b0c9a519c40a85b70586212c24d8449232242c416891c685eb05f404f89df2b490bce0c78319117a027c53e809f05e600cc15993690dea0c6445e813d05ea32541f88c7f098e51cc64684d918e50bd6007809f192a01ac64442f3a6d21bd418c88bd0ebe) (ReplayFast.packedGroup 6 0xb6c8c543d987b22e821f6c00714810f8607a8e1307b336f41688e56817f126c05f810e87af03d432d43c19c2a36fc1688e58875f0a0c21b40438086190a1d3c5552a6d0e7e1cf901b21ea0b64868439f873e41bc16b905c873f0b5416d9218871b039cb5043058e0a0c520ecc1d9219a0c14904438381ce0d8491c90e905a247ba1a2c34521ce0b4c85f434585b60b3c8f6433fa0a240641689064867b48e487482db20cd0c1e03e966085eb0bd487a90c305a6406a17ac2f523ee0b3c837430585b6416217ac2d105b6414a179cbaf08ca1462176c191162101d616e807509010b7616e8a8d08ce00ca16ec46508c62a3a03ac2dd05c201d41828cb285c30ae442f8a8e85bb00cc658807505710af604f8ad1000e2e0215cc2b91976116c54642b988de115c5444299813e0a6415c8281089a0a2215cd30f08ae32b214cc033261e32ca145c09f0926001c1458033164e114459c428b813e0a2c144845316490a2e234845716410a2604f8b37000e32ea140c09f165e001c658427d813e28d40038a8c84f7569447b8b150322330a114c26104be4cf20e9d08f201e0b4c84141cf9cfe3a520c9cb110c722c620c7c117213e09647b64117849e09447a240e9a2c2486c1288f9e8197110c039875b01c61d1c2a98007013e50fcab680cb022e01340c7947b039e074c0c980e9053600cc4c38b0916822e7c09482ec83a738a4220802081d347546fe844101d1073e5a69475053647948cd8193855e0cd2026c04d0f29063e03986e50dd6045c0078135186e361a08bc0072ada01cca1f875b01c6003c04f818f022e053c026813517ea21640bd833502e205cc12083650781063e003809f160e065451440e981d245420c1c319064e168c0ca8c5282fb515c0bd40b58da25732039c0e3088601ccaf9956d016a053e003809f022e01340be8501032a28dc51388f70536053a0bec09f000e01345a38b3f15ea0a6c27e814f8dbe0d0c453404d8f16013208bc007013e49e45a440cb86320c9c57c40b5888655b43a3875d01c6001c007809f05c24bcc099812f2c9a0eac19a84bf027e38e4253832503562b3408b40738886001c04f95f32ada2bbc5838b0b160a0ebc5cf819502520b8451440718e8e0d7c9f4886b275a192c1c1404d8f122d1a00cc3310a2e1bf44ee8221073e35c46f74007832608a404f804d07c208a4026809f00e657cc6258019000e0d140be80cb0066038c17a829b18aa0d843c18071186602d43ac814f187a18e41bf81992459053e1148007068a00640268073013e032c01980e3053605f417a836118aa1e0c0388c33016a1d640078c350836311c2238949104601dc6848370816b027c91c91b5016a2aac87482d70356484c1998b6a816b1cdc91a83330bce2daa038c0e32be6145c007807f28a217fc038848b08361d642fd859280e3145c03f9451013e312c0078c3d016a311c4a593d100e233f497881332d3d032e00c83f100e6006428b800f0f7e08a4026809f00e657cc6258c3d0032001c1a2817d06662dac06584f10df21bdc37d87251a160d84619837f2be6003c071885703561d7429e958910724b8c86e40cb8452013404f8b6b187a01ccaf98c4b0032145c003834502fa038c17a93890f3206ac1b08c330b5e1cd41bf92f121b901ce065814f0452013404f801900e60ccc5b58007068a05f407182f50dce1d6c1f88293035606d41b083ff1879053e02680190452027c019814f0f060bd462a414f8452013404f801900e60ccc5b5872b000e0d140be80e305ea1b9c0d581b506c243a2039c0190a2e003c16f804d0452027c1f0817d009a0d840a7801900e6145c0078c2902be04cc03b8007068a08a404f8d0916d65894a86838c829f01cc0268019000e0d14114817d013e0884065807d1a122dac07182f503560d8486740cb813e013411483e080e70134114809f07c2053c04f80cb00660134114807f00fa30cc6848b6b1c86179c03990d2829f053c00c40cb8032145c98f80cb029f321c3ab8df2819705f4026800706c20d14114809f031e29b403e87871a122dac86780738356038a026c019009a29ac026801902d20cc437e94030bb208843ac80cb01c601cc5ba822712d60e9a039c09f019600cc00c83310dfa500c03980e305361d442ec87592be605a41eb8221009a0c1c07a814511424b7c4f8841d031e15bc2258393143235946f58df7080e2a92065c01906621bf43cc9402809b01cc00c81690662051437e831104e2099402685d90442049c071404d80320cc40b48073028a1bf41888271009a09f40e9800f019605e438b809907f20f1a065c56f0031031e2c180e280e700640398799151501ce0038019028a0cc437e8313068a072c071830f06621bf41908dc5074e1d64718401981c6031c00c800700e60c9c1a28229013e032c019878905361decabd81cf10461d1c40b818f067229b415c870506b64e9cb4082b70982450a065c0c70032001c0398183031e05b404f8609029e2afa063c01900e60c9c114800f013e013ca0393690ef20dbc01982f305663154140814525be200c06391411a5a032ca39832d19ea09ec68b4281813e003c62a8145100634b436f82b319b24b4c69180cb28e633d42eb85df0bd2103468b401980e6027c00c8033280e01cc003809f003200cc193877b039e0a6c11b83450452))))) (q (q (q (ReplayFast.packedGroup 6 0x58c2b082cb1f29033e06785911e7910be6de8dbf0a7d10a66d28da30a7d101638e840522121c4c87d44058e221c3c87e4073a17a368403943d5a1ea237c123917c87a31ccc27b82fb02450f168b78fab049a43920f6c7170a2e07b21d1c3bb1c3a00b4ae940d9888e03641ea846a86ff137c271805686df137440e436b8cba1afa183c0a3085100be126802e85bb1bec2e1429f8efa0a7a062c00f018901b61a1806c85431dfc15042ad801e216a11ec00f0f7d08e601683c484570d1c11e41f981462fc20efc791096105d641d87e70b3a050493a85bd05ee05d20dbc2b10f8103ae0ef8ea881cb03ac0cf81b701ca39d207ec0eb006a039407e8e7481d703ac21741e7a25e438c0ee8ee6836f03f44e2819e834b40e4165915c82ff30b40038afa80835154020803928ae502a0becf9705963cca0b5c82d0fde21cc3f687b70b8e011c2cd83bb0ada17b4b1f806282b320c41c2413f9bd62e5209ecf7504963f2a092cd6b1442387a07ec9c501f901060be875b008102064ed8cc2808301040928bf50eae1b24a3d8ecf1316087c35f9455007216ec37686cd065a04fc10380810d8e1214087816f050656ac05580dd0c9e111c0b581d70c5e1b5c0ac80e713c204f41b781031d8246b433c91b0827b039c04f8cf9027a2c7458b861b163504f604f813d184e5064666413d9cf61ff4288813d07464dea09fc16f013e56ac73780e702b214143044041824a515429d80410a7a00e431786c9013e515c2dd8bf528f61bb476787570d9a262c10f832d027e05fc4478abd0ede1dc4141845482ff027c0b7853d02b21dbc06582390cde0ae4250850c82b339bc0738fae827f027c183947f00f10496a2a80390d92515c09f8333024a515401c86c928ae06844c5823304ea117c1388b590f3a034a09fc72d02bd040e3178f7d1f06515401c8e63004e1b240eb87571f12040c10f82071f023d441dd8687008e1e5c25e4103a8ae3c8c7bc82cb03663dda05dc6d706b20b645e48f22814708744eb408980e60b3426983170ed6186404492df093e0e4c674825f04ba1d1c11490e70616039a044c073059a134c18b81f3024e0dfc195407380e60c5c3b580e30c3205e40d3812725be4f4a039c08901c6134c05180bb020e0c5c3b5800f02b201f441e8073217e0c3c74980f706c62b2a07bc32506362bc2039c2b3062e01cca8f40bb862e134c04480a3021a0694865809f0ed6003c05d815900fe20f407b832506523334654846908a211740bf8cbf0c8e32d207bc0d5086e1c3c3da40bb855e028e05183170ed6134c04480e3001e056403493370f7e01cc8f18b7504be039c85f40a389a6432c04480a3013e029e469927681471c3c38890cd218a1adc11382b68113134c86583171d2a02ec0d280a302020224af98547000e0c9c0cb85a28113134c18b80bb034a02240518e95013e2e6486680e30c3213cc643851702d2176427b86b7027e029c8f182611fb5028e04480bb01c6134c18b811104c2478c3ac849b00e5022605d8119062e134c05d81a51d2a08fc08181f901c61dac0448673034e033c093836b005203dc1fe963b010e028c0db82ac81ef3a5418b80f7218204d4b0240f7880603dc11a8a4281130c5c26980bb034a3a5411f810303f2038c067812706d602247ed827304ee420c115830b217e0bac51f40898052027c044887d0f66222c16e80a28177134c74a80e3062e1dac30c84d91fb6033c06f817903ce31b408780bb09f5079e07184d909a63a541e882b3062e1dac7ed80cf01be022401490cb00e6431c8f181e710fa1ecc44580a307fa101431c8407218a4304388813328120ed42f841e783ce097484143d19d2a0c5c7ed80cf01be13fc1e880a7862e033c0448073056e431c8f1825d04c6075c2029083014e43221e8c31709ae0f4415b44ff862e1ae435d873723ba12fc1b68a9089f7135c74a8317047e31b40fc862b09f61934b25958289f71abc35582350e6e477452644d9862e136411f80e309ae0244b1d85d089b3038c13084d789ae0c5c8f186b300e5135e18b8126880b1dac1fe8407080a430452e81a489a712a4071417f864a0c6c194898702fe3342254c2c905ae186418b80cf113209648ad9205093f18ac3aa844087330e6416b82c91c210e666dd82cd1b410dfe03983e5013e1d6425f800f0a9e192472080e3019e02741598608819f16441bf40738eb212fc3aa809f0cb61dac00780730b5605e4067888f0aa6256c2c586270815033e2d5800f0a86189c39f940280e71d6425f807323ba1c4c38782c921f501ce3ac84bf013e1cdc447844300e655b4615831b019e0e6493b449b8d5a12fc8ee836d013e0f943598ccd0abe0692248ce2705a23692240c7eb06c111e66d48e0705923862237c7cd1a39119e7028e170592369a231d3431c86059222fc45f08c646948ca82cb208d118e23184670596412433a904488cf468c33a91a688c7465c33a919288bf117c33d868b20e647f4165921c88bf488c22f82cb20e21a0483b445fa3f61a04901445b86660e82229c3330bb111360a681228897145c39a4437800e0c9c56a437f9e760b347a540f191ee2a141bf8a8681cb03c40728e6281d703ac23c442f97a2040c73343ed87da288a20dc69b0d5217721a2c42f068a40ec168904a868b0b3c66e433f868a0cfa1ffd0a72072) (ReplayFast.packedGroup 6 0x102c09c831f09e2532c14f817724ed0a7eb4f850703563d340708fe682ef345c0d5817719762c5c05681b9acde3f7a0bbc77d034104e637294e4811f25bc19a4079856204e419582b128424b8c4eb829f066a0514993807905620acc14f94a70372027c93b827b0dbe0d9c35d841f05624b8c00486c92842275c159829305d2006404f86bb1c1a05ec29d843d011e05dc804429f8f320a7a1b3d4a70d920d8ea10943286a30e941289269068f481c169907a8683457481c82d323150ce66188f2e80330064549431f863e0cd2195c2b11b890ba615881972b56138427a82e913ae50840b242e98526038c3a38c250cce5a04142866103560ba415881971e790ba607182b105260acc17481ab03862902174c2e901c61d1c333800f05621eec3c8836704be09acade8fe304a23f5a174c66701c61d1cb408c250562065c149800f05661eec3c8836704be56f41de80e123410a9600c8a3a85270a4c15982a505d10c8e6d3831501cd0c861b083e6861b003c39f844a860f1e145a842a5854a0a14192800f01c60ac433381970f760d9c12f83bc85d718dc17542ef82560bae081818f04a20c8c83f42a585620a940cb829305660ba618482e9032a0062174c00709050a9607182b115560a1419294a70ad203a2149c2a50612027c00382931696038c1588197050a0ba409c879108fd0ba6152809f000e0c241498b4b0e8e30945a486672d022bd41488b3f0dbe13f4453834116c90a9604f800706120a4c5a580e30e8e199cb408af50562065c142832503561de43b78b070dfe0aec16195bd21790a8607182b106622dd4224855707790a4e04f82b306121d7c00380e3050a06ac1588291160e0d1c11592770f320a4c0a28331151615bc37e826511f90a4e3cc809f160e0d8457a82bb052642fc14fcaab13ae50843648ded08950a4e28b945105820b0ca1f830d0dee4e22142c28504d64e84149428585264cf4149835f05090a4e15982b103860fb2142c2b10566070c11ec019149d07168839189049a3f3a0e1c09f037e065418482bc837f0c246f041a19526333c0c893a11639065e33387472d02309419a412ba11a43e40f58e9e82073d1479a81eb1cd903de84e82511e850236081897d049e03a40cb8f3504d2158c095808d04ce099479f8f05013e0d8c0c0933d159628ac07b832901de49dc7a195d7269102364be824f01ba04340838f431e0a108c62d808d114a1f2c05b818104ca3cfa0cbc12b12fa093c2cb81a1032e19cc34482b7021a3d0a0cbc32b0e22171c0f485eb032e22420d0c24f12fa171c0f4862103423c14137826b0ac63cfc17581c30fde208431f8757078506860f4824f0b2e01243ab8f4d0d0e0712095c24f02561c4c38883c30eae0caa095c12b049e25f41078f350b8e075c2cb85eb112217540cb81c305ca0ba4a1f91e2832f0cac06782d91e3a17540e182e525e504ae127897d041e3cd42e381d7013e35644b585970ce61a2434386751e860f0c2b1810d04de3c1496187ef10e61d443ab832b0e220b642f78f1d076a0e4c21984a28207092c07494a3020602ec1f740e9877a03a44c5812b294634fa095c09b0256262c1de81970342094488682671bc63faa0d0cf55040a1b24a1081b525c63e8c7938579001a0b4c1638f8a832f026ca75812b877a04ac128862f22bd04ae1de862f1f35026e4c583bd22c63e840ce94a30c5e34fc90a83bb0b36065c91286c928ae075c102905f224e011c41687e9013620c40958384832f18bc90a859b0dae065ca1081b525c611142bc800d058d065e1dd81d7040a449c2e3816d0bde1b7c1c295dd105d05b61dd8893112a20c43db8e1d013a2f5a09dc59b0b32165c924412d825a1f0c58d834f185504b63e18c68815f06842dd874c80db089c15240598442214c39e401988c6006402c806d02da001c5198a6880db006403688d3144d01b607188d300b20aec1a884632696233c40c8339046e235c41588d11022201400c8477001e1d7c1b08a2b063201b436080af06e204b417783ed01a604ec1488129037e1f5c14295a9050e49ec0558a2d0cd2148c518412d863257c202cca75000e234c5144019803229d4003930b145100663a1847708c6065c37e8019000e0d1c98580e3098e051428b833102d223dc02c83070a8213e40968a3706421d5c2658a2d2536288c15b832517f104b63cc812d08fe288a00cc19726161bf43a1848f1456131c47b856f02d20cc4099812f003208f43ab928f064250943f0958f023908f60b480590662145c0a2847709f215042318c3b047a37bc547841709962a24542855107ae21720cbc29311ee11dc0cb8a91053e4c2c515419788ee0a4c47b84f9032e56841504197800e065a149d30b091e11ec5158a390456038c149850b026a10941f6447b88ee118c0038a910a024eac46888752be6210c49d447791a609f2231cb5508c61e1447d806904f9118e3af8b5518f218243bc851708ee051461d86fd06621c7c096846302d2038c3e38b9d061a11ec08e830f026609c4132852888ef23ac0348a6914561d7c5aa860911d631e43eb8a41063622f453a446988d213a426d94a302cd11a610b853708ed117e6aa8d7d05a6359a21bc0f308e9058e0b18be70afa10dc1249199059646a221bc163086e3e8a22ec5310b0a09341238d6488a3529c0208bd2886f)) (q (ReplayFast.packedGroup 6 0x202443182b3111e0a84374872d04da158c12d803321e2255a159c5a1084e0cd2150c0e328ae1d6c11b83e7013e030c0078757078601a4447833101cd096e33b867d21f108de00780c3036e0a4403480e328ae4b740bc87570eb61d4c04f83170dae04a411b92df04c6097c12e95e5054206ac171842f100e223c3fd87210e5a096c15883931b6238c43438bb4856313a419142a182f2027c71e842f052a0e4c72982591b010a565bb8d6e836f038ca2b87570eb61d4c04f840904fe4b7c0cb81ab1c721fac5d6419785560e22061c0e328ae4b743ab875b0ea6003c03c8409036e065c03480c304fe4b7c14a82a6818701e40618157021d030e00780c3017a1c5a14ac09f02ae0a8408e8d170c1206ac6a082951b360e4a153c0e706c20df20dbc0e328ae1d6c03c827f0eae102404f800f036e04d4a3d82450016006c048815707560cb4034845524ee00743c5827c854b01e41b542a1875a09cc14fc10f053b115400cc019000e0a9214dd41305062652149ce9501e63cea142c0650a3e091c1248d5884df01e415b415d8a2e05720e6c8cb0a261cdc39c86050dee21520aec3330bf9053e5178a27287a28e20a1ce2d1c6619d471740eb853a0a6c00c40d781d60572026c725190d00460bc800f061204bc02680d700221c5c1fb8098809b0abc0718135001e04a403c804d0e2e050c0378c4d029e073400e80ef25e616d410141cd80de073419692d10d9609ac1bf420398ca064457e41ef8b1a462a0a7d27704f6001c1018327032a0ef4196814f160d013615780e3026a09ec094807903de001c10181950066013457a93e5094620cc1ef8b2e809b001c18c83bd066649dc02686f32882106415382808407001c5188a35146e0a9422b878d274e4ee45138a3906320ccc1de41ef855e07bc00c93a7003907be071896b02f20abc03c8285032207bc10188b104de158a142c2af01c601e40198cbb050a22c425083df19610a1658b80790066038c135826f07ce158c32a8ccf274e03bc1a78c648407193c0bc82af01c601e45898b190caa2c743a381ef11620fcc13593f9072507be58c8b1109420f7a00ec285145629a40f78a910406468400c874711d629d415d82930f22038cad591ff0dfe1f5411b82c30eba0074020905685272a44a0a880d116e2a3428086f3151e2af44cf85210e310a160f78a9114d2080c54685012342546447b854714ea15040b793952505080e962801883df23ac00c81ef272207de28b941d16b21be43c787470aa6120402e82df0cda1d7439a83330736534c45984ab07a235720f7c0190f1e23ac2584177835605da0dfce41037e18220eec5172842275c0b041c392123c0492783a324cd06fe22784651bca34843bf8d2283731824232846105e633cc3bf8cf481d703ac89681dd1dc903ae0fb80ea833f097c12e815da1c2421c0f58e98815b02b4192832706322db2056c661170a0c745b44079861201e4159829305d2006404f828506360574077856f025e1e64056856f006e1bf403c8317001e0acc1588c3b0fc22e74ac7928f10ed0576194809f022f0c2493b41018032027c6668649020232d2056c2b305260ba400c82b103860c2403c831b05660a4c1748019013e02b4077caf10322309a056c2b300f20ca404f816924ed01e6184801d85660a4c174801901c60ac403c869f04c609a413786a50d4e1a8c08b81ab003a02b407790f703de275c0cf40ada01a3fbc1288f1a803b038c158829305d20acc00c80790cd2045c0d586a504da09bc04f801d162e32ec056809f06ce06e200ec2b105260ba4159801900f219a408b86a30d4e1a94136826904c61a7c0718191163a2c4c3be84591636007409cca8b01cd007600e922f2256275c71b4117813e3782080c09d08ca3d0a03cc2a1027201e4159829305d2006404f80e3056206fc93b827b06e206ac36f832b0202111c35986b90d76080c58b966f02ba0f0c4b5811708e20f8a0aec25f053d045e0a283bd07ce099418082ef02ba13dc1e68ca50bd2427c08b90f887c71b7c223820309fa06ac6e094b9100a390445c8489254e1c6a101c6f10a821df44374101813e0a4c15982e9003204e413d82a124ee1b7c07182b1037e06ac03c81010eae0e3a080c09f05260acc1748019027209ec150927706e21b7c27e80e3056206fc0d5807905220e3c3ad86bd0bbe1c6c45f87f10406040425c438fa1ea03ec7a5432b866a0d8407390ce854301e4159829305d2006404f80e305620cac0df837103561e64150838f06c2437c07d8f3e876343cc07d8f4686571aec359807905660a4c1748019013e038c15881bf05420caa1b8cccf03222c72195c1ab01ce0d841f3829f84c23f7c0708f3e82ef43f484881eb1d4504e626382b305260ba400c80e3056204e40d581c282730ac407182b305260ba403c813902ee006404f867321ae425c311829f219e09941358361210a3f7417285c9009207243f788210cae196421180ad21a22c5c58d86bb0efa436a14fc3bd0d62543c3ad90db080a1d820bbc4ad013e08dc12f825d25be05dc0d58da5219e039c1858aaf045f15ac22041779a2e2e145c38acb045e2dba09cd5f305620cd40078139297e04d42dc83b10eb61d4c372840b07c618d209cc13504ba098412f82b101c6142c19a82b305260ba400c800f013e59dc1d887570dca) (q (ReplayFast.packedGroup 6 0x46e7e0862f24864984264907105b212dc169921b11ee47ec10b821d2396043c180809110d900260da85950af215d497180270012275ca10862f0eb21d5c00085692b0a0ce415b8313088a0c0410f8319011609bc16f83b901ba0eec0e387590eae111400082df04de1d4404f811b20da409c35d82fd04d20cc4105411b877603741ba834724b24814085811b201601143d087b100c10d1e1dd82d30b4e447c41b82670f720f347fc4313a49241a416991f280573a7c879908d0056407a182d5e703910b7e8bf926105be43e41268fc085bf508454c817b20e215e495f82d323f50ade77d8e8905a63b42146c507000e540456441eb820a074c0f590fb203a0b4c862422fa5be08ba105c79f2d020cd20e7c5530aaa370c1b0847882cb039c1b0846e8003000407140cd8266264200ec5a30039000600080cd0c3e2aac0208c1306460cac12b8759088903363ac8757039e0334000876b02ca034434283670689073e000809f23c609fc35b875704420b341de8731068e1e7c0a2835b0e0a1d44aea8304819b00040668165039e1ca432d839903e305e41d941cf82ca1adc0bc95d10eae1d441eb963c82cb1adc000809f0e620d1c3cf835b0e0a13042b840cd80021d5c0688751018b4b7c0cb401381ea1a1400996450da60e4c0cb82d70721004e06d81f105b20d3c809400180021d1c2a980f5019a082c000879100260adc0e780c48027038c3ab820b15561d6411080010f22004c0b283bd05ae0b641ab92f32c8a15e42c0842d27ca18420b2c22502ca0d1c21696452c1d08861ae82df049a09648c2420b80021e44009828d0b62088430f92fb0416304c97892c9001a0b1c2c083a9255d0a363ac827e839f1adc11282b682472f6c1f7830117b103364ea86312d010316113815f274e4bca009c78f0003027c00086b70f3e1c8c398875101ea004c4ea92df2b8e13bc11740138002027c35b879f0e621cbc009822702d24bcc0914013802600ee2bc95848027027c00086b701c609bc555879f0eb203d4398872f018a4bcc4b58169028a22ba000c01300021d6413f822102d24b22000c759013e1e7c07186a104fe00042bd401380260284767401381c6004c0668759039e1e9c96f87510eae03d404f853f00760f24342828d032e0b5c0d5839107120a5200ac01505ae0b6c6c740159b120b646d240138026005497640cd8afe16044f7403b8ea203d407192df0a7e1544276800313e227543ab87a7039e1d6404f80cd06261e7ca8a828b0c2a31ec01d819707220b5c342403b813e14241cf803b17e50c4e27684ef01c61ad43cc86170396280c189428d8d0a0dec06dc2db072903362a880e313e227543ab87a7039e0f8c35087990c2e072c1f98389019a0a3412180da87e713b4277831380020c4a1f1c551013e545414584a31c3636b416b8e46839f15540b781cf07e603d41d9c7512c79073e0e787310e461cbc394816f0aaa1adc3a880f5089a173427b842b01ea2aac2aa82b712fe183c97982c107c600541d943f38eb209fc60993b4839f05bc2aa8759013e1e7c3a886b701ea14fc96f827f182605ea082c1cf1cfe3b4c16d8e8480ab041407f805487c7027c29f8201086211ac1cf43df8b021734b22865a8283050446443cd808a01821e4c60f281d017e014805e875b1114191825706570cac5dc437f86fe2982191c3230ac10e661cc84911c050e8e1b080e71abd0d1e39882250669059635b87310ca5048e0b287d3024504f614889a3068e04f47e580410c5e3f441d683a31f6e4bec2bc85b127d63f147cb82cd1f4a028c1038e7329d63d7a1a3c29104ae09248c3804124d20f2401e92f9068d0f2612b862f24960a4402092690492461c97d92e30af216c49f59263240e0b3491380a3040e3bf421b913a874700f41d143ada5c650841d1d2f907490e2617b836086ff0dfcb1981f118da095c16595b686ff094c12a8fa105920f221b5c2d7059a01ca1b3cc6d05a60d3eadb8257203d0cae19582d905964662195d04b059a40ea194c98b09860d641258be509a10c8e1918f9505963e8a191c2d905a63e2a13acf8f1ea653ac732419b8c5e3e1c7e48f951e623ed41658fa3014639c430f8fc329d63d7413a82731f9a066c78c431ba31e444c75e94eb23250c668e9904705a64652184c2e51de10c061248257043d0bce16d876c848f094c12382db1e410ba600f834518860b44169852485430d441a040f78eea0a8412c80f685c7093c126918505b640d20b6c3bb0b8e05b42f7421fa30a0b8c81a86e10af25084609917f043e026c166964522b1087e31791770146087c75c42e38c5e45dc16c82d322c645640518eb9043e4bc443f917f05ca0be42d3910f105e171c0f585d529e9087e01881d7043e081c10b917f02d6443a127c2df05b63cbc1278f2085bf3dcc1278fc88567001c196801c85433d0c7dc824f1ed5096e048827e846f010407141138aa60a6c75b81128287335c3b740c3801e1d4c3ad875728ae030c11b81430fd6109c065813502ae04bc099947b0756007412d827f08aa0244122425b813e00441318e6a828708dc06180e328ae1d5c3ad8753013e096c447840907860894114826304be1b2c09a80d301ce51ec0a18e310881096e19982378186038ca2b87570eb61d4c04f800f062e1b5c09481b7046e0f0c71e81ab05c6) (ReplayFast.packedGroup 6 0x508431780db0176092c0428f6d005a2f24194402d83ae028c1038e611e9e03fc01640bb801200043ab87510eb2013404d942103ae18bc06d8f811efa02ec05182071cc605647a840bb9f0e02ec67040db80021d5c3a887590012013404d825704a2036c31794210dc2165409f83ef229202140b58ce1059a2f2489f416b83ae028c1038eb1221603cc09d413fa4e23b3c01e862f04ae027c96f95db083a04fc048840708fa0a04a74819505d9036e00087570ea21d64004804d01360aac4be8d9d03e1026e04d825701b60aac4be8d9d045e0d1206dc2570c5e132406d87a70656028c0c3816b239a3b2c8de80f30ad2066e0eb8678830f095c04f90411d06101c079817b084205bca74416b85a6463c75e84b70d2d036e317825104ae140c1f7902b11ee0b6407980e901463ac204dc09f00c218bc264807b0a064ed413d407b8f4e0c8c051862f0ad205ec0eb8207033605ccaed802700f60b4c7968f1f1e5205ac72e407b84ea3e42030cf4b1ab60aac4be8f1d05a608bc79d404d80121d643ab81a904b2095403d804d00c2358c3428d6503e2036a030c7570eb2002412c807b0ea201340d4826f00c2098c0bd816f1d9e028412f8591067e088c3658ded0eee039a030c7570eb2002403d8751009a096403087570056061a030c25f00c1013612c81a9008a25f4110824f04de0b5c026407b8eb21d5c03d809b008b06a4022409b8eae002403d82590056026c0c3c1f11afe0b446b4409b8eae002412c807b03521d6404d859104c606ac3a8809f276a097c03c82af067e082c3c7828c813706a4068407b8012095412c87590ea203d403d809b2b0a35942c38440823b363416d8dfa813703d40d595850b0e110412f809a80f7002412c81ab03521d643ab807b0442093c16b8179023901ee0d4897c80a70ad4095879e8057359c1688d7c8013014c01581ab00121d643ab807b04fe088417182d105ae05e48f1811d877a4bcc17d82f7030e0f9c15780f98eae1de4146878f01aa57cc0278ace80f7014c01581ab00121d643a8875700f656144ea80f50b0e11047288d7b05ae094c7108df705ee026e157829480a700ac00487590ea21d5c02992df00f6275403082f704be004a03dc7590eae555c03181f11c9e0b447054061835656144ea80f50b0e1104365829480a709fc11082e304de0b4416b91e3009b0ef419692f2808b478c1688220806309743a7402b8eb200246d98db50ea21d5c01581f125be11042b58062805700ac026875900123d1c04f827f04de00c41d880f30d763a7c04188ee80631d64004800121f21d5c8808599009a00ac13f826f006242340eb8f472142022c876809f076e04ec07b8e9f0d76088c477809b00f60b64008901e8063075c7a390a1011609fc876800121f2027c106820f1d3e03cc1dc88c501ee55141fe895880571d640048f47009a43b4018800121f236cc3ab8db501ba00ac0f8827f2142022c1db80f7021a042c74f8fe30776011403087b10f8a11d4846827f04ca53ec1f3402ba1da3d1c8808063203e05ec21084c905b212dc050946321aa047c76782f705f2100c13f90a107ce03dc086802a809b091411d811d0eb200246da8db301f207c413f87510726000487c8757001e027c03c879f01ba00fc7a38db31b6a57cc09785170c1a09cca298ee90aea0ed403f8e9f02d201340e380532119091611d811d0eb200246da8db301f207c413f803f0ea20e4c7a38757001e57cc097860d048a3ba4139c40f0a9509163c8878f01ba1d6400090f90ea2027c1da807f1d3e071c84682692baa082c643423b8eb200246da8db301f207c413f803f013e0042104c9d1000e2c2c36f8486825701f40268452823b1d640048db51b6603e40f8827f007e027c008826e81f31d6400487572202018c80f817b05b205cc0b880a128c64354a7f8ecf05f20f9c13f90a101f20cb413740f98eb2003c00087930057037484690f9025600ac0a5810b1fc501be111826e80c7018c0379205059e41e2037c2db05a24152031d101203e0b4c863402d808e0eec01680632bba1ec2004c0090eb21d5c00080f900de047411d82091f923e8416c82cd1e5e2f247c9423b80de0abc004420980fa08cc08782730136130c1808bc907de0b642364159805a05aa09dc3bb02da2f5c36f81590f6504763ab87590c5e03e403780dd00120874103811d02761de4103821d042e075c3178bf506660cb49648e79021e02ac08c84470412087c11d94751f2647cc768816d223d08ee04f80071856274466694370fa20cea10fcb43000e331a104c04f0dbe2bcc5828b1505760d0c25a827723d504767e492491df611d489c406f81f2002431787590eae027c4698bf504f601bc10b821d040e0ccc93b86df1f9249248e98efb091a44e2037c0090eb21d5c08e817b02be11140b9803900de1c1a08ec8d3013e2fd413d80090c5e1d643a88757001e00049388bc9043e130c12292df14aa4ab440e8209010608ec93b87990f1e0474477846b01ce0d84918423b88761b7c7288440843f027ca518205190e556c2ec92770dbe48947e48efb01e6007208dc04704763bc207cc7570eb2000493080091f82087c838811b05b203e490d82172395087e3ab8759000249843708579043e486c166964523f5087e3ac80011f82392c72680090eae085c8e581f10601)))) (q (q (ReplayFast.packedGroup 6 0xcd42bc95d506b6561418f4009855e3712000c0030eae1d640138221005a0074000809f0012014c6e2400980061d5c3ac8027044200b40048751013e085c01f804d028209b40ee8079041501368b882511f5900fe04f80e7066201e43cf4003805a00fc00e804d0ea21d5c007800104c6098423e800302f60e2c0b981711d9e08bc3c98577055e097412f815f1bda2a640f5833f0eee0a32001c02d25be00fc3a88393000601e4ae84003807e1d4496f839309da154c0bc8003005a098423e801d0eb21d5c000812b0e760cc4a108dc306c238c2018c04f0dbe2c5403d8b04804f1d5caf9802d052200fc00e80090eb21d440078001004e18bc4b5818f00c21b7c03387e7072602ec0188689081e03da033c0610dbe00743bc804f00020024013862f031e1d5caf9802d05221d649da817b017600c42f1943509162c8a030c0270c5e002400e804d0eb2003c000806102f60d5c0b9817105b20b4c3c980e923c6518c17c83312b7201ca030c0270c5e1d5c016801d009a00243ac800f0002027c3f3813300c2055c033808500220234175801d0eb20cd407c878f06410216004804d00020cc4196808d00e70bac06a4067825e1d5c0008759003a009c0308157001e1f9c3178009009a53fc97983e705f20cb417580f880c304cc31795f301d20dacac292f30af20514253839c804f00b400e804d0012009c033806100e60abca1040739e82094484d4067803a003c01387e700121d5caf9802d05221d640008779009e1b7c58a80bb00620c9c20f848b01d22c8c01d85e3031d018600e800f004e1f9c0048757005a0374026875900020184128807302ae00ec72f818f010a019c0eb8103011b1d640168751013e09a403c826504160f9c3c7830f01cd0216016803b025e055c00e800f0fce01343ac800129fe4bcc1f382f9065a040c07c407384a204cc06e809f01d20b34042818f00e602341d08e5f03fe004406a40859792528ca108e651f22075c033c3bb118a18e42f8406180c23cdc5e4803b1ec60b34074406181ba018407482cd00ce2f24a51942122ae066c759406781d2101c06e818f03e60e8403380d50cf201f47484067864a07fc65a8d051d2101860ab803b1d22063c33c8de305de099c7eb403b842e5082013c009005a007406e804d0eb2003c00093b502f610840b981710f26057c018803b06ae085c971802700c2019c4a090331d022a5496583bb2add019e00e800f02f605cc0b887931bda00242cf802d01ba1d44000819d0c4209447968e5d0776019c46286db1c3a17843d140678c72100411c8f2b1e3e1aecaea80d280c340c41288f2880770b4c25b806104a2426c01d915480c33d047c7803b80762a62018c7572be600b4148801d0012047c31c80ba805b00fc00e80dd009a00243ac87510eae000404d838b00c218bc018802d018a092c12b8bdb010a3c847b68e610b4e0eec0fe88370f72019a062c00901361d643ab8751009a00fc1c580610c5e108426480310a06047c31c801d276a0fbc05dc0bb0f321e3c06940bb8eae1de410f8209009e075458a879100f708ac5a240318eae1d443ac8009009a00fc04d838b00c218bc0bd8173003a4ed400087a72bb615a403d80390062095c087831b04ee10346f688a301ce40fc16991b280c325f4030822f04ae0d1204dc04d00121d643a8809b018a25f204dc01d01365082054c50f01d20ca4166825707dd026e01e800f025e0eaa01fc01d009a1d6400784b30a6e05ec01f82ab284200f40168698807f14dc0bd852b09ca139c27484db003a0134004875700021de423480a91ab236bc52c818504a2055c032811104c61aec6db867501a607543c78007042500b603e89d6803b00b4137803f2946085c0af8bc9005a00fca51826f042e1d440af8469001e00740f892df06dd00763ab8001005a09bc01f82172946321c22982052ab61d6404f80e903061d64000802d04de00fc10b80e90eae528c6438453040a556c04f801d184e0c74666401d8eae0004016826f007e085ca518c8708a60814aad875901d2007431795450012057c0bc809f032201e441f822d032500fe016826f009a1d643ab803f013608841ab82d305b2478c1de817b065a518a04dc26f04c605ec0b78ecf0142097c3b5833f0d96088c0738ded0ae100fe016826f009a1d443ab8001013e00fc96f8179017608a404d95f308b609ec36f92768137027c04d95f304f502ee02687571b7236ec0f8409b813e1b7c93b833306d610a201fc00901360944016826f03ae01343ac87570002027c84f82210b2e02ec106822320fe3a44079813b007e426a05dc7570eb2002404d8251000200b4137809f03e64bcc00880371ae5026e0268d5b1ab207c400480011e8a00b41378759013e02ec04d803f807e004205dc04d1e6e00047a2802d04de00243ac8757019e02346b992f281373d04137820d04463cd4a758e5e805b013400487590ea21d5c000809b01b600b46ad82ab03e225f2016c0db00021d5c3a887590012013404d8779005a49c476787a7007a5084317812925be576c20e8003012218b423e80f101761154076821d06b23de205dc09f04f602ec1598317065a0ccc0a740bb801e207404180bb1f363e3c1668fb481e335446a984408177027c13d94e904fa03c49e48007145900b600087570ea21d64004804d0136) (ReplayFast.packedGroup 6 0x3034a67837301ca10fc54b8c790a190216000875d0e8e027c20480838046223a009c013034d01fe28e818c80f74b7c0524077a442485c9138ffd1f4a378c770406d8d9e0524a1f406b8036097438040678436345202ac02301c601540078001013e09ac136825f00ce38f44479417019606ac3a3835f264602b43ae95bd09e21bfc38190d12aea164c14c4067801e0004033806913ea05e4090964502220f0ca3388b10f2501a600092e32b7a003459a40678002016425f405580460cd41ad8023066a0bdc000809f111e038c135825f00b207640ab8110804b0604182402380aa008c36795848047015401180250d91012e7a680f31d45008e071800f00d20094011804b04de0cc402a80670356003c2408b590032039c45d4067813e0fb415e81951bc1012e02a80230e5a003c000875b0dce1b8c15280550dce00940da851700aa008c198804b00ce034c3ad872d004a000404f81890186039c1c680e3175a06ac871868721c1019e0078361018616f2025c055001e1faa011c067001e008c02540678096145c6148055004a0334b12800f02ea019c0b281cf01ce0d8438b846701c61d6c3a983e7012e0e4a033c04b019a003c28b8c290c86000437e80b126920c3c2b78145062201ac38b8079017a09c404c81150a6614b40a3404b804a09bc0008025118601b428b804b0b3a059437e830f028a0c4413880c6809701b428b8055001e04cc02585f7109e006422a875b04b5012e071805500961d6c13f404b826601b428b800100ce2dfc02a8025001e027c3ad87530dce1b8c434840915663004319839316ae1afc0cb812507b6012c0d5836d08fa378411e406dac1a019e0368055004a145c0008c8702d237cc03b806701c609bc2fb875b054d019e02a80250376019a03bc06d0a2e003c0b485f703ed01b602a80251c8609bcac18a6100aa009400781b680c7000412c95c880c300040fd4055804a01cc02a40598002529ca1082a080ab015471d80011876234c073836100b201b419f405980c600940008c3b013e01dc03080d311a6039c5d680e303560d846d38da900aa016428b815302ae01ec03f80d7033e4384134867d078901fe6d38da90e4e546c45981e707ce19dc13190e480c700940008c3b013e01dc03080d311a6039c5d680e303560d846d38da900aa09bcaf980590a2e003c03f9451067e054c0bc812f026601ec306834910820fa4872867d0796438202ac0e300ee018402c8025000230ec28b800f2be6015403187550106154c37c941d0e6a534c9cd81bd0736172c0a188550bfe518c1e88eb708260f3c00f829b0226014c07e9583118223da041c02500ee01840008c3b013e034c4698bad01ce0d840d582972159018e000875d0e921d1c16180d300c61a341a24055800230ec02a875d0e8e234c153405580020d342ff8133025e05e402c815702a657cc0308c3b0a2e003c04f8083050a310c22e801f05a201ec313859308160e1ca6985ab1c921be41b980d300aa03ac3d5846b2161020e099812f02ae003cb1d8069093202440fb829c80ef000461d83d901c601dc041834d0782102424f83d2810700040ec89d507a501de0128517001e09bc0ba8e3b00ed01ee28b80010aea15fc2e6830c80c3018400781df004a000461d80e311a6039c1b08077294e15a443f942106a245ca03bc00118760d840738383069a0cf2039c00125c6529c31e958880c3003c034800101c6003c0ef802518760184324869307e209bc15340618002003c0ef8c3b06c2039caf980e300c234c40cc80011d56145c5ad8c3b004a003c03685ff10ae1e9420583630b7d01b60009463069a05ea030c00f03be00941b0826f00c1017608281d303c60d1202cc0e30002500c37b8c3b004a1cdc9bb926d0376003c02c826f047e1e94ac1405980022d8428b81670e6e009461d94030dee4ddc0dd926d097e1bec2a19335001e01fc03482ad01ce0d841d180d311662f1c1f3837d06d6134c33b8263220900960008333004a1334012833302be0ccc012805909de1fd202cc001004a016400080e303f20094007808302ba0ccc1e3875b0ea61b8c1bf851705860b1c4e686fd07ea1d8a02cc3332b2a5762012c3330a2e003c000806d004a05a462685f716c2038c02e8141008201ca012c06d001e0ccc0f6812f02f200040ae8517004a1ce402c800f078e1d6c121827e804b01f4000815d0666003c04f86f70dfa1be416280e30fae00940fc80eb00ee08fa036c00f066607b40bc800102ba145c03d822700da1cdc03bc6e700ed01ee007833303da00040ae8517189a197c5b087bd078e0fe440e407789da139c007873f0f7a0aa2039c3330002003c11a86070e9a01dc07385050031019e00082371556528c26a406180c24e845ac8779027101865ac93a100321de428280e30a2e003c0fc874106fa58ec315875b19da006c61d817b058205440ab85b3039e1cdc1ef8888800b02dc00280b8803b01041d687a70082262c00e8bde80ab003c04f80bf0231014e12382f2805f166c0b6402b835e00bc015404d80aa12ea022cfd31fb60b4c7f2403f9faa037c795402d813e20d2013c2e1057200ca000c00101c5007616c8122801302a42614003844201148f182d306ad000600e800f109200b400187570eb2009c11094a3003a1d44000878f001200ec10b8a991bda)) (q (ReplayFast.packedGroup 6 0x2c027801500b1013e01892c9065a01a2018c02301c6000400583c30eaa0f4c4b486d707c20014007809f2be600c403d8179025e04cc0ad862700ee0d2c2d2804f113e0b447a690a71d46012c04583b921ee1acc75b82e70b121eac0608209066e11d48748265072d013e000800b07a60f0c00292f3009e591203dc00100160f4c1e1800503b205eca319585009f0be41968581036205dc06a40318dae57cc000800b07a60a441e18755013e1b7c02781d902f605bc0b8827b002600c2027c6d72be6000400583d305220f0c3aa896907c205e4097813300ee0d2c02782d1113e4bcc17b8013065a4e84018826e809f1b7436f86d72be60a44002800b001e00047a690a71d46012c04588f70772013c06090f7162a00c435980ca80ef104c1c3406181e6018200ac217002900ee01d801a802f002c00080211f4a459cb268016802b002c000801480c318bc005800101c609448bc8aab23024b2c41b87b90776075c1028bd722210126002800b00023aec1288efc800b0184002804900023e947a682d705aa0b247e88f3325ba3e5a024c04900ee214c0394077800a055c0008f3300163d3416d8fd101c601b63ad83c280d7002c00083788093002c0008223043a0de2002c00501c500de005800103dd0016000806100160f0c1e98049000a003c04f826f04461d6c03689f50e6e12fc12680370242101493b816f035a4bca024c00500c2002c00080e307a6089c137400581c6001403580610016003c000896907a609341e18107021a089c6de85ab0d5a1d6c02a8049051e189440a85cb0ffe1b6433840498d5a16ac27593150422085437e83dd06061ce2002c06b01160374030800b000201dc07183d3049a0f0c2c48107021a3f9c87b875b0092071433f8c5b084622943e58005000e013c0118cd0809300040838fe7021a037413490910b8e012403d81d703d2015486d90e9030202cc3e487a903920b9403fc023066901ee00080dd029609b4874407781c60184005800100f20f4a036c00b000201b4853406b80160004035918700c2429c3ad806da3160ffc16b815722cd01ae030800b0c6e0004033c3c301c5018e000926705b241d2030d4a30072038c01fd629003500d6000924f05b241aa012c0011e660b647d2401b8016000409e8108802b0d041d282490701002e00580e280270004abc94ff0ee1002e009801504c2097c000809f0eb61d5412e963b04c6002c3b980792c52006c0aa808307c1006e00a963b001658a400980790eaa097c00082630ee64ab43ad809f09de13b4012801b044a1cd444783c10d96275200dc0152c76002cb14801300f21d5412f800104c61dcc96f8261003633b404f8023111e10bc71a81ab0519009600a963b001658a43aa801304be01ac0424015802609841318001013e00543ae852f0e8e590c557807904ba097c0438035007e008c44781d9124a0e5c0ab80610452018c1c18ea321d2441c7f3804b05ca011c2e48024807f004c12f825d061608a404483a2806b000400a875d002601e4557874704c2098c96f809f0c5e15a403d82191556019c157821719020364447925f00ee0b348fc40158026098413192df001e000404f8753002a06cc364807b28ae086410285bb055e085c03c825f190203643a6801b061600d400c80e7007e482c16591e8802b00543a9801304c2098c96f800104ba097c9d6801b00fe0214185822f09da01b2042c01304ba097c0008263275a4b7c130801b00fe27540e7839302c901fe07a881f01ce119a00dc55502de01fa00ac7530026098413192df0002030c12e825f275a00541d3801304be000413193ad00f2027c011888f128e004c061800104c6097c9d692df04c2097400a801b01ce008c3a9800f088251ec196808f108a09ba00dc0790ea6000404f8e31139a020cb4f401589d2139c07a83150316039c1588d91059e3812009c0130082005496e92df0eb61d4c00d839301862aca00dc84d0556096412a8d62802b004c020800f000202142a98747002a1d6c1bf801b05564b7c322853f088218c404a87eb28f64c8caf284c506ca13d4120813727810216009875b00260104000838b002a006c1558409001e027c96f87530a7e1104318816f0afe0a9c011947b111e1afca5f850b084a09045c7401b83c20e5200ac013251e1d4c96f86448027000496f80130c5633b4b1d875500160244b1480850036023429f858f012e275404c809b1b0a36ec6ce801505ee0be4a118d9529de07946d8409b84a6047204ccd571afe0b6c6ad4097868a326c1298d57059e35a2046c0f519b6117c1298344810b1d540008553093e139c6ec82790ee1006e96f801319da58ec048800b2c5257cc011847d00361d54000809f011a0f5c29f858f073227fc44782c706da2d7c0408e41010a182493b809d0dbe35fa042c023001e027c1d5947318b20bc468b401380024b7c3ae87472c862abc048808500261a140688c6d05a61b14046c15708fa0a7a042c0010eba590c042856900164bec30186bf04f24e8403d809f00021d74b21809100164bec04285690c061d1c35f86690d8e006c007829f07561272042c0010eba590c048801b00162abc3a392df001e027c042807b25f616c404b888f03f2126404640978c5e000409e8f8923aa52ec7fb91cf237e028c6f18ecc811b18bc000809f03f2) (q (ReplayFast.packedGroup 6 0x44111807f029a05bc6a2826e803f005c1c480108007002c001801b803e038a001c0030022088c086826e8007000c07180110016007c111807f04de0bdc0838017000a027c00d81ab21ea439c7118fe48037001404f80231a2d000e002800b001e027c012802705ea006c2af827d01c6000c00f8021020e44140228683084600cc144805b110a13c436a4027802e0014005809f01c6000c00f86b30105009600b80050016027c0718003003e1a7c0414021801600c4167837680370bd41c780fb1f2a0b3c798401781c6002c010827f0022006c00b870509ea13840124017802e00043a3861c802f008400b4025ab3201fa010c747001e008401287d50ab10096000844300021d1c00880230036008401280270ede4dd40eb875b0aa6002c014802d07fa192c2088645005e004c9e980650056336a017c00f28c63572016c0010e8e1dbc04f8ce4805301f421c4027801e027c37f87030b26009c61b84a4804f1c1427a95a880431d6c00d8023001e000401084f10dfe1c1438187d50b26032c16182f5013e55b414c866f2aea01d2010c0010e8e1dbc0089375002a19bc01040158eb61d1c007800116be153c17b80148043000401180cb0e8e1dbc9ba875b0036002c136828300420f5402983548043027c2498349004d006e09480230aa6004418b8005001e000404f81790e8e04d4099812f02ae056c00980210eb6153c0658025065a00a44698225055e2af400d8293005a001404f811704f603bc101855b0aba25b200dc00b013e00bc0188035049a006c08b4035800a027c7c8870d022d00c68ad824d1f2900be0088317000a027c01682d104f603bc101855b0aba4a0a014c011065a0014005800f013e0a14621801f0c4e01dc01682d10abe0d5475b864d0b560eac3d5402580220004221807e804300443a3800101861d7200dc00500161c3484f82d122ad005e005827e802b154c007800105860b042bc85810b0e1b4c33294648023038c005801104fe1d6c005801108ba0a14433897d04fe001404f801f05b21c3c16b87550a520e4c1f5836d002a005c011888f199a19242af8cb506aa125c65487e32be6020200bc00b0022049c29492f304fe1d540008426802b002c0088529024e4bcc4338005003e1c3c04f80152702008c93b40158016004413f81270a525914433801f05ae0a1422e8755072605e4002836d002a519c38780170d56008c08040178002027c39b80a6802b002c13f8755050a027c32482010822009c1aa401180f2008c0028001013e223c3a384270046001404f888f0e8e000400a875d00160ef4056943f002e04cc0084017802a002c15f8357077a0b2c8f14015801e005c42386490eb60f9435986ad002a001404f82b50c12390404e81d1037e176c0dc40178eb600140078001013e005c011888f0aa6006c9d693750c4a1bfc382870b058616ac9d084a906d6101409690e68037001404f8023111e154c00b875b002a0abca0b801b04d62af4254836b1e9603847f24017800a027c0418755000216843ad80050016003c000809f0196005c55e941700361dac0f982a302f201c410182bb01dd006e000948d016a0b0a00bc2af002b001404f8079002a008c44794170159005604f800500f238f40d5826f0002368c6d2875b002a16cc3aa80170036193431483930ad61daa00dc0010b661d546d2875b16c21cdc6d1800f08e6073410886150b9e006c086810b1d6e105402b81790085006e868805503120a2a00bc0010e6e003c3ff81cd1029005603c809f000a38f40d5875b04de000444780cb002a09a4a6490d3080a1c24668810d0d1e434200ac079013e00143aa888f1c7a1d6c1378001275a1dbc13280550e0604340d88708800b002c0008015000a005c00d8fd1077e038a00dc0010016005c033801700360124071401b81c6008400b800500360184a104021802e001400a800124d2515c00080170016019a00bc005002a038cb26875b006d00160718015000a005c005800100da00540028037002f002c00b8a99042e16ec01840178016000402091d7231609247e84005802a002c000801701c60094010918b1fa2001412491d68043002c000875b036605f4010825103490016555862f000a000483e8f011fa2499c92782cb005207fc1dd9209259201a41728205227a011c08d809d03850096071800b000201b44fa4021800212ba00bc0e30016000400a92290eb6008200ac001002a038c01d8017005e009416c89d923550096000803b209a0924012402f800227cc01d802f006a0b6483d8251004900d6555800b01d100be00089f3155618bc36b8005294e00940eb8205005e3b848949063242e56c491082d3070a479441792c90baa0c22017c6d7000a000416c803500c63a348148711005d005e07180150dae0014005800102f2005c16b82cd007a0f841e185f5097e01ac7518f4d00961d54ac292f305ca00fc137804f0222099c0ed9091008e070402f404f8d663adca33403f802a038c01d8001002e0b5c166803d1e9a022c00286d7097e4bcc2fa817907c2002c1e18627009601ac0e581d71d4600a48488231008e0b9c02f83fd03e900f60028001007a5934a108bc9007e3b5490380611f2d00ee005800122ce0b6416b82cd2072429c5e4915c806301a402c401580620054b26803b01c5005607180310dae) (ReplayFast.packedGroup 5 0x3809f0002020c002400181c61d1c0088003008200043ae875b0e8e000cb14800d0012004c4ad94a7040e187cb2680390b6e003c00084cf2646220451e40098006038cb26875b0022002c000816308864b22003c0110006003c00080092c5216dca5380390c82001c2a787f70836227400a8232800f0024320800301c6004402094a70b6e003c000800708a2182c197873f040e4b2436a866305b9001e04f8005000e006c66a801719f22c6c00480030346006418b88bd1855006e00d8007013e000c004964d00220014b148039294e1df400b8cf9163a0a7c1b880ab0c125064adc817e8037001c004809f199a333c002801719f22c5c3a19301184e006600194a7065a068a003c005002e00843c58006802f0024001964d2769001e003809f000a000c004964d0efe4ed45a5400981c6004400180410002002430f86bf014618bc01194bf002e0064328810f00a214bc3ae943300e614d43a387492bfa0cb42e940198022000c020800b0002027c13d92770dbe2f6c1f782490496231a00bc0010022000c004861f0d7e05bc9d082831351002600880030082002c00b8c131792002200bc011003a000a008c005013e01e404180110006085ca51800f0002005c2db874d04da321c991401780061d1c00085a10022085c1028aab2946003c5fa801728ae16eca3d80af25d609b42fc40178e8e0092008c0790006038c55580050016000404f94a70d9238f4008873701d2223c19294170cc1004603c80050002027c03f84430105000e014800b000600ac13f80e30eb60ba2001c017000a027c00d8019257e15e40b8801129fe518c17c82fb17fe028400f80030016003c000827f0232043c143869d075d007e011809f000a005c00f888f0c92009a00fc029276a027c0028017111e00b407180290006004401783610282007c17f832d02c201e468b8515035621e402e8c5911f100be04f8005002e223c016807924ee09ec36f802f06d233e40d0877d06a62c5a017c0e30016278c071809f000a005c3048e41013a1d6c7d6402d81c600a40018017001637b4a8c95f30262142c3ad928f02c24cac24a814101ce0f9a014c1790033005c002809f010600ac01487550eb6234c0718003002e002c324829f050a117429f809307f610d408c804d003100ae03c8017000a027c0414029802e0014005809f04fe006e011801a804f002c03c827e804b00043ae401b80f2223a001c00302ae0042001c0110006006c0374003801609fc3ad80230036000c9da809f24ee1b7c5a9827a8043001c002809f060e2d2200dc00f0191000e005801b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37599 : (runProg 6 (evenMask 217) (s37599,get4 s37599 0) p37599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h70 h76 h78 h87 h90 h94 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s37599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,Z7152,(R u1 Z3 1)⟩,⟨Z1011,Z4689,Z7726,Z1011⟩,⟨Z1955,(R Z5496 u86 86),Z1955,Z1955⟩,⟨Z2666,Z6494,Z2666,Z2666⟩⟩,⟨⟨Z186,Z3761,Z7399,Z186⟩,⟨(R u87 Z1193 87),(R Z4856 u93 93),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2083,(R Z5728 u93 93),Z2083,Z2083⟩,⟨Z2847,Z6751,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z371 16),Z4036,Z7484,(R u16 Z371 16)⟩,⟨Z1393,(R Z5260 u93 93),Z1393,Z1393⟩,⟨(R u43 Z2248 43),Z5819,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3041 107),Z6883,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z732 16),Z4492,Z7626,(R u16 Z732 16)⟩,⟨Z1748,(R Z5377 u96 96),Z1748,Z1748⟩,⟨(R u113 Z2512 113),(R Z6098 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3272,(R Z6977 u70 70),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z7200,(R u65 Z31 65)⟩,⟨Z1031,Z4728,Z7762,Z1031⟩,⟨Z1996,(R Z5664 u96 96),Z1996,Z1996⟩,⟨(R u49 Z2688 49),Z6556,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3820,Z7419,(R Z268 u14 14)⟩,⟨Z1219,Z4876,Z1219,Z1219⟩,⟨Z2099,(R Z5754 u96 96),Z2099,Z2099⟩,⟨Z2871,Z6791,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),Z4222,Z7521,(R u65 Z440 65)⟩,⟨Z1420,Z5278,Z1420,Z1420⟩,⟨(R u45 Z2307 45),Z5844,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3082,(R Z6904 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4550 u93 93),Z7646,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,Z5404,Z1784,Z1784⟩,⟨(R u49 Z2528 49),Z6308,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3317,(R Z6997 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3658,Z7231,(R u65 Z71 65)⟩,⟨(R Z1068 u23 23),(R Z4789 u96 96),Z7822,(R Z1068 u23 23)⟩,⟨Z2046,Z5684,Z2046,Z2046⟩,⟨(R u126 Z2762 126),Z6654,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z331,Z3863,Z7437,Z331⟩,⟨(R (R Z1301 u90 90) u93 93),Z4898,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2201,(R Z5773 u96 96),Z2201,Z2201⟩,⟨Z2889,Z6821,Z2889,Z2889⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4276 u96 96),Z7568,(R u107 (R u76 Z545 76) 107)⟩,⟨Z1572,Z5299,Z1572,Z1572⟩,⟨(R u45 Z2330 45),Z5972,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3105,(R Z6939 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R Z957 u23 23),(R Z4586 u96 96),Z7673,(R Z957 u23 23)⟩,⟨Z1859,(R (R Z5456 u86 86) u93 93),Z1859,Z1859⟩,⟨Z2575,Z6350,Z2575,Z2575⟩,⟨Z3378,(R Z7027 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3712,Z7255,(R Z163 u12 12)⟩,⟨(R u87 Z1177 87),(R Z4809 u86 86),Z7844,(R u87 Z1177 87)⟩,⟨Z2062,(R (R Z5710 u93 93) u96 96),Z2062,Z2062⟩,⟨Z2819,(R Z6718 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u16 Z355 16),(R Z3992 u86 86),Z7463,(R u16 Z355 16)⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5214 u86 86),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u107 Z2229 107),Z5796,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2967 u62 62),Z6847,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4346 u86 86),Z7592,(R (R u76 Z613 76) u80 80)⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z5322 u86 86),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨Z2456,(R Z6052 u70 70),Z2456,Z2456⟩,⟨Z3220,(R Z6959 u70 70),Z3220,Z3220⟩⟩,⟨⟨Z994,Z4632,Z7694,Z994⟩,⟨Z1885,(R Z5475 u86 86),Z1885,Z1885⟩,⟨Z2635,Z6452,Z2635,Z2635⟩,⟨Z3489,Z7077,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,Z7161,(R u65 Z19 65)⟩,⟨Z1018,Z4694,Z7732,Z1018⟩,⟨Z1964,(R Z5502 u86 86),Z1964,Z1964⟩,⟨Z2671,Z6510,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z195 1),Z3765,Z7405,(R u1 Z195 1)⟩,⟨(R u87 Z1197 87),(R Z4861 u96 96),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2087,(R Z5733 u93 93),Z2087,Z2087⟩,⟨Z2852,Z6760,Z2852,Z2852⟩⟩,⟨⟨Z386,Z4048,Z7488,Z386⟩,⟨Z1398,(R Z5264 u93 93),Z1398,Z1398⟩,⟨(R u107 Z2271 107),Z5825,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3047,(R Z6888 u70 70),Z3047,Z3047⟩⟩,⟨⟨(R Z774 u80 80),Z4500,Z7631,(R Z774 u80 80)⟩,⟨Z1768,Z5382,Z1768,Z1768⟩,⟨(R u113 Z2516 113),Z6176,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3282,(R Z6981 u70 70),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,Z7214,(R u1 Z36 1)⟩,⟨Z1035,(R Z4773 u93 93),Z7768,Z1035⟩,⟨Z2018,(R Z5668 u96 96),Z2018,Z2018⟩,⟨(R u113 Z2713 113),Z6566,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3826,Z7423,(R Z273 u14 14)⟩,⟨(R Z1224 u23 23),Z4882,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5758 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2877,Z6798,Z2877,Z2877⟩⟩,⟨⟨Z459,Z4232,Z7530,Z459⟩,⟨(R u26 Z1428 26),Z5282,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2312 45),Z5853,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3089,(R Z6910 u70 70),Z3089,Z3089⟩⟩,⟨⟨Z883,(R Z4558 u96 96),Z7650,Z883⟩,⟨(R u107 Z1818 107),Z5411,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z6320,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3322,(R Z7012 u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,Z7235,(R u1 Z100 1)⟩,⟨Z1098,Z4794,Z7828,Z1098⟩,⟨Z2050,Z5690,Z2050,Z2050⟩,⟨(R u126 Z2774 126),Z6670,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z335,Z3875,Z7441,Z335⟩,⟨(R u26 Z1309 26),(R Z5197 u93 93),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2206 u110 110),(R Z5778 u96 96),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2893,Z6826,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z554 107),Z4302,Z7573,(R u107 Z554 107)⟩,⟨Z1578,Z5304,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6002,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z6943 u70 70),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z962 u23 23),Z4596,Z7677,(R Z962 u23 23)⟩,⟨Z1867,(R (R Z5461 u86 86) u93 93),Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z6402,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3385,(R Z7032 u70 70),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3719,Z7274,(R Z167 u12 12)⟩,⟨(R u87 Z1181 87),(R Z4839 u96 96),Z7851,(R u87 Z1181 87)⟩,⟨Z2066,(R (R Z5714 u93 93) u96 96),Z2066,Z2066⟩,⟨(R u87 Z2823 87),(R Z6723 u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z359,(R Z4008 u93 93),Z7467,Z359⟩,⟨Z1362,(R Z5218 u86 86),Z1362,Z1362⟩,⟨(R u107 Z2234 107),Z5801,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z2984 126),Z6863,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4354 u86 86),Z7606,(R (R u76 Z617 76) u80 80)⟩,⟨(R u16 Z1635 16),(R Z5353 u96 96),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6060 u70 70),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3236,(R Z6964 u70 70),Z3236,Z3236⟩⟩,⟨⟨Z998,Z4646,Z7706,Z998⟩,⟨Z1889,(R Z5480 u86 86),Z1889,Z1889⟩,⟨Z2648,Z6466,Z2648,Z2648⟩,⟨Z3500,Z7095,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7189,(R u65 Z23 65)⟩,⟨Z1022,Z4700,Z7746,Z1022⟩,⟨Z1972,(R (R Z5653 u93 93) u96 96),Z1972,Z1972⟩,⟨Z2675,Z6528,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z232 65),Z3793,Z7410,(R u65 Z232 65)⟩,⟨Z1201,(R Z4865 u96 96),Z1201,Z1201⟩,⟨Z2091,(R Z5742 u93 93),Z2091,Z2091⟩,⟨Z2858,Z6780,Z2858,Z2858⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4196 u86 86),Z7500,(R (R Z401 u70 70) u80 80)⟩,⟨Z1410,(R Z5269 u96 96),Z1410,Z1410⟩,⟨(R u107 (R u76 Z2275 76) 107),Z5831,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3067,(R Z6894 u70 70),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4516 u93 93) u96 96),Z7637,(R u16 Z786 16)⟩,⟨Z1772,Z5389,Z1772,Z1772⟩,⟨(R u113 Z2520 113),Z6202,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u126 Z3292 126),(R Z6987 u70 70),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z7220,(R u1 Z42 1)⟩,⟨Z1039,Z4777,Z7804,Z1039⟩,⟨Z2023,Z5674,Z2023,Z2023⟩,⟨(R u113 Z2720 113),Z6616,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z318,Z3831,Z7428,Z318⟩,⟨(R u87 Z1234 87),Z4886,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5763 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2881,Z6806,Z2881,Z2881⟩⟩,⟨⟨(R u76 Z489 76),Z4240,Z7548,(R u76 Z489 76)⟩,⟨(R u76 Z1449 76),Z5288,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2321 109),Z5859,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3096,(R Z6915 u70 70),Z3096,Z3096⟩⟩,⟨⟨Z906,(R Z4566 u96 96),Z7663,Z906⟩,⟨(R u107 Z1830 107),(R (R Z5444 u86 86) u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),Z6332,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3351,(R Z7018 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,Z7240,(R u65 Z127 65)⟩,⟨Z1105,(R Z4801 u86 86),Z7834,Z1105⟩,⟨Z2054,Z5698,Z2054,Z2054⟩,⟨Z2790,Z6696,Z2790,Z2790⟩⟩,⟨⟨(R u87 Z342 87),Z3883,Z7447,(R u87 Z342 87)⟩,⟨(R u26 Z1316 26),Z5203,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2221 43),(R Z5783 u96 96),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2934 113),Z6835,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4326 u86 86) u93 93),Z7577,(R u76 Z593 76)⟩,⟨Z1585,Z5311,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6030 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 (R u94 Z3188 94) 126),(R Z6947 u70 70),(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩⟩,⟨⟨(R u87 Z979 87),Z4606,Z7682,(R u87 Z979 87)⟩,⟨Z1875,(R (R Z5466 u86 86) u96 96),Z1875,Z1875⟩,⟨(R u113 Z2605 113),Z6422,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3460,(R Z7036 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3735,Z7283,(R u76 Z176 76)⟩,⟨(R u87 Z1185 87),Z4846,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2072,(R Z5719 u93 93),Z2072,Z2072⟩,⟨Z2834,(R Z6729 u70 70),Z2834,Z2834⟩⟩,⟨⟨Z363,Z4020,Z7474,Z363⟩,⟨Z1382,(R Z5248 u96 96),Z1382,Z1382⟩,⟨(R u107 Z2238 107),Z5807,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3005 43),Z6870,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4366 u86 86),Z7610,(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1647 u30 30),(R Z5365 u93 93),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u49 Z2495 49),(R Z6072 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3260,(R Z6968 u70 70),Z3260,Z3260⟩⟩,⟨⟨Z1002,Z4660,Z7713,Z1002⟩,⟨(R u109 Z1924 109),(R Z5485 u86 86),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2653,Z6474,Z2653,Z2653⟩,⟨Z3512,Z7111,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,Z7194,(R u65 Z27 65)⟩,⟨Z1027,Z4712,Z7757,Z1027⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z5659 u93 93),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2679,Z6540,Z2679,Z2679⟩⟩,⟨⟨(R Z244 u70 70),Z3810,Z7415,(R Z244 u70 70)⟩,⟨Z1215,Z4870,Z1215,Z1215⟩,⟨Z2095,(R Z5747 u93 93),Z2095,Z2095⟩,⟨Z2866,Z6785,Z2866,Z2866⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4212 u93 93),Z7507,(R (R Z405 u70 70) u80 80)⟩,⟨(R u26 Z1414 26),(R Z5273 u96 96),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u45 Z2299 45),Z5838,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3075,(R Z6899 u70 70),Z3075,Z3075⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4534 u93 93),Z7641,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1779,Z5394,Z1779,Z1779⟩,⟨(R u49 Z2524 49),Z6300,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u126 Z3301 126),(R Z6993 u70 70),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3652,Z7226,(R u65 Z64 65)⟩,⟨Z1051,Z4781,Z7817,Z1051⟩,⟨Z2038,Z5679,Z2038,Z2038⟩,⟨Z2750,Z6634,Z2750,Z2750⟩⟩,⟨⟨(R Z325 u23 23),Z3859,Z7432,(R Z325 u23 23)⟩,⟨Z1254,Z4893,Z1254,Z1254⟩,⟨Z2176,(R Z5768 u96 96),Z2176,Z2176⟩,⟨Z2885,Z6814,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z503 78),Z4252,Z7562,(R u78 Z503 78)⟩,⟨(R Z1487 u30 30),Z5294,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2325 109),Z5867,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3101,(R Z6934 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R Z932 u86 86),(R Z4574 u96 96),Z7669,(R Z932 u86 86)⟩,⟨Z1850,(R Z5450 u86 86),Z1850,Z1850⟩,⟨(R u113 Z2556 113),Z6342,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3359,(R Z7023 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3691,Z7247,Z141⟩,⟨Z1114,(R Z4805 u86 86),Z7838,Z1114⟩,⟨Z2058,Z5704,Z2058,Z2058⟩,⟨(R Z2810 u23 23),Z6712,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z346 87),Z3954,Z7451,(R u87 Z346 87)⟩,⟨(R u26 Z1323 26),(R Z5210 u86 86),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2225 43),Z5790,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u26 Z2950 26),Z6842,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4336 u86 86),Z7584,(R u76 Z606 76)⟩,⟨(R u87 Z1615 87),(R Z5318 u86 86),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u16 Z2450 16),(R Z6042 u70 70),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R u126 (R u94 Z3199 94) 126),(R Z6955 u70 70),(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩,⟨⟨Z990,Z4624,Z7689,Z990⟩,⟨Z1880,(R (R Z5470 u86 86) u96 96),Z1880,Z1880⟩,⟨(R u113 Z2616 113),Z6442,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3465,Z7070,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3756,Z7288,(R u76 Z182 76)⟩,⟨(R u87 Z1189 87),(R Z4852 u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2079,(R Z5724 u93 93),Z2079,Z2079⟩,⟨Z2843,Z6742,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z367 16),Z4028,Z7479,(R u16 Z367 16)⟩,⟨Z1388,Z5255,Z1388,Z1388⟩,⟨(R u43 Z2243 43),Z5813,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3031 107),Z6878,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R Z4476 u96 96),Z7617,(R u94 (R u78 Z703 78) 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5373 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6086 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3264,(R Z6972 u70 70),Z3264,Z3264⟩⟩,⟨⟨Z1006,Z4676,Z7722,Z1006⟩,⟨(R u109 Z1936 109),(R Z5490 u86 86),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2661,Z6486,Z2661,Z2661⟩,⟨Z3525,Z7124,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,Z7154,(R u1 Z4 1)⟩,⟨Z1015,Z4691,Z7727,Z1015⟩,⟨Z1956,(R Z5498 u86 86),Z1956,Z1956⟩,⟨Z2667,Z6496,Z2667,Z2667⟩⟩,⟨⟨(R u76 Z187 76),Z3762,Z7400,(R u76 Z187 76)⟩,⟨(R u87 Z1194 87),(R Z4858 u93 93),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2084,(R Z5729 u93 93),Z2084,Z2084⟩,⟨Z2848,Z6752,Z2848,Z2848⟩⟩,⟨⟨Z372,Z4038,Z7485,Z372⟩,⟨Z1394,(R Z5261 u93 93),Z1394,Z1394⟩,⟨(R u43 Z2250 43),Z5820,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3042 107),(R Z6884 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z750,Z4494,Z7627,Z750⟩,⟨Z1754,(R Z5378 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R Z6100 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3273,(R Z6978 u70 70),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,Z7201,(R u65 Z32 65)⟩,⟨Z1032,Z4768,Z7763,Z1032⟩,⟨Z2006,(R Z5665 u96 96),Z2006,Z2006⟩,⟨(R u49 Z2694 49),Z6560,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3821,Z7420,(R Z269 u14 14)⟩,⟨Z1220,Z4877,Z1220,Z1220⟩,⟨Z2100,(R Z5755 u96 96),Z2100,Z2100⟩,⟨Z2873,Z6792,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z446 65),Z4224,Z7523,(R u65 Z446 65)⟩,⟨Z1422,Z5279,Z1422,Z1422⟩,⟨(R u45 Z2309 45),Z5846,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3083,(R Z6905 u70 70),Z3083,Z3083⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4552 u93 93),Z7647,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),Z5407,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),Z6310,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3318,(R Z6999 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3671,Z7232,(R Z87 u70 70)⟩,⟨(R u87 Z1084 87),Z4791,Z7823,(R u87 Z1084 87)⟩,⟨Z2047,Z5686,Z2047,Z2047⟩,⟨(R u126 Z2768 126),Z6658,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u87 Z332 87),Z3864,Z7438,(R u87 Z332 87)⟩,⟨(R (R Z1302 u90 90) u93 93),Z4900,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R Z2202 u110 110),(R Z5774 u96 96),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2890,Z6823,Z2890,Z2890⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4284,Z7570,(R u107 (R u76 Z547 76) 107)⟩,⟨Z1573,Z5300,Z1573,Z1573⟩,⟨(R u45 Z2331 45),Z5976,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3121 45),(R Z6940 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4588 u96 96),Z7674,(R Z958 u23 23)⟩,⟨Z1862,(R (R Z5457 u86 86) u93 93),Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z6356,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3380,(R Z7029 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z164,Z3713,Z7256,Z164⟩,⟨(R u87 Z1178 87),(R Z4810 u86 86),Z7845,(R u87 Z1178 87)⟩,⟨Z2063,(R (R Z5711 u93 93) u96 96),Z2063,Z2063⟩,⟨(R u87 Z2820 87),(R Z6719 u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z356,Z4002,Z7464,Z356⟩,⟨(R (R u26 Z1333 26) u30 30),(R Z5215 u86 86),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u107 Z2230 107),Z5797,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z2973 126),Z6857,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4348 u86 86),Z7593,(R (R u76 Z614 76) u80 80)⟩,⟨(R u16 Z1631 16),(R Z5323 u86 86),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2478,(R Z6054 u70 70),Z2478,Z2478⟩,⟨Z3232,(R Z6960 u70 70),Z3232,Z3232⟩⟩,⟨⟨Z995,Z4634,Z7695,Z995⟩,⟨Z1886,(R Z5476 u86 86),Z1886,Z1886⟩,⟨Z2645,Z6454,Z2645,Z2645⟩,⟨Z3491,Z7078,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,Z7168,(R u65 Z20 65)⟩,⟨Z1019,Z4695,Z7742,Z1019⟩,⟨Z1965,(R Z5503 u86 86),Z1965,Z1965⟩,⟨Z2672,Z6518,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z200 1),Z3767,Z7406,(R u1 Z200 1)⟩,⟨(R u87 Z1198 87),(R Z4862 u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2088,(R Z5735 u93 93),Z2088,Z2088⟩,⟨Z2853,Z6762,Z2853,Z2853⟩⟩,⟨⟨Z389,Z4190,Z7489,Z389⟩,⟨Z1407,(R Z5265 u93 93),Z1407,Z1407⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5827,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3052,(R Z6889 u70 70),Z3052,Z3052⟩⟩,⟨⟨(R Z775 u80 80),Z4504,Z7632,(R Z775 u80 80)⟩,⟨Z1769,Z5384,Z1769,Z1769⟩,⟨(R u113 Z2517 113),Z6182,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3283,(R Z6982 u70 70),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,Z7215,(R u1 Z37 1)⟩,⟨Z1036,(R Z4774 u96 96),Z7798,Z1036⟩,⟨Z2020,(R Z5669 u96 96),Z2020,Z2020⟩,⟨(R u113 Z2714 113),Z6568,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z3828,Z7424,Z300⟩,⟨(R Z1225 u23 23),Z4883,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5760 u96 96),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2878,Z6800,Z2878,Z2878⟩⟩,⟨⟨(R u26 Z469 26),Z4234,Z7540,(R u26 Z469 26)⟩,⟨Z1431,Z5284,Z1431,Z1431⟩,⟨(R u109 Z2318 109),Z5854,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3091,(R Z6911 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R u26 Z894 26),(R Z4560 u96 96),Z7651,(R u26 Z894 26)⟩,⟨(R u107 Z1819 107),Z5412,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),Z6326,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3325,(R Z7013 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,Z7236,(R u65 Z115 65)⟩,⟨Z1099,Z4795,Z7829,Z1099⟩,⟨Z2051,Z5693,Z2051,Z2051⟩,⟨(R u126 Z2777 126),Z6674,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u87 Z336 87),Z3880,Z7442,(R u87 Z336 87)⟩,⟨(R u26 Z1310 26),(R Z5198 u96 96),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2212 43),(R Z5779 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),Z6827,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z556 107),Z4304,Z7574,(R u107 Z556 107)⟩,⟨Z1579,Z5306,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6006,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z6944 u70 70),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u87 Z967 87),Z4600,Z7678,(R u87 Z967 87)⟩,⟨Z1869,(R (R Z5463 u86 86) u93 93),Z1869,Z1869⟩,⟨(R u113 Z2602 113),Z6404,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3388,(R Z7033 u70 70),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3721,Z7277,(R u76 Z172 76)⟩,⟨(R u87 Z1182 87),Z4843,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2067,(R (R Z5716 u93 93) u96 96),Z2067,Z2067⟩,⟨(R u87 Z2828 87),(R Z6725 u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z360,(R Z4010 u96 96),Z7469,Z360⟩,⟨Z1365,(R Z5219 u86 86),Z1365,Z1365⟩,⟨(R u107 Z2235 107),Z5802,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z2989 126),Z6864,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z618,(R Z4356 u86 86),Z7607,Z618⟩,⟨(R u16 Z1642 16),Z5358,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6062 u70 70),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3237,(R Z6965 u70 70),Z3237,Z3237⟩⟩,⟨⟨Z999,Z4648,Z7708,Z999⟩,⟨Z1890,(R Z5482 u86 86),Z1890,Z1890⟩,⟨Z2650,Z6468,Z2650,Z2650⟩,⟨Z3501,Z7097,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,Z7190,(R u65 Z24 65)⟩,⟨Z1024,Z4706,Z7747,Z1024⟩,⟨Z1975,(R Z5655 u93 93),Z1975,Z1975⟩,⟨Z2676,Z6530,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z233 65),Z3794,Z7411,(R u65 Z233 65)⟩,⟨Z1212,(R Z4867 u96 96),Z1212,Z1212⟩,⟨Z2092,(R Z5743 u93 93),Z2092,Z2092⟩,⟨Z2861,Z6781,Z2861,Z2861⟩⟩,⟨⟨(R Z402 u70 70),Z4206,Z7501,(R Z402 u70 70)⟩,⟨Z1411,(R Z5270 u96 96),Z1411,Z1411⟩,⟨(R u107 Z2276 107),Z5832,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3070,(R Z6895 u70 70),Z3070,Z3070⟩⟩,⟨⟨(R u16 Z787 16),(R Z4518 u93 93),Z7638,(R u16 Z787 16)⟩,⟨Z1774,Z5391,Z1774,Z1774⟩,⟨(R u113 Z2521 113),Z6294,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u126 Z3293 126),(R Z6988 u70 70),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,Z7222,(R u1 Z44 1)⟩,⟨Z1040,Z4778,Z7808,Z1040⟩,⟨Z2025,Z5675,Z2025,Z2025⟩,⟨(R u113 Z2726 113),Z6618,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3842,Z7429,(R Z321 u23 23)⟩,⟨(R u87 Z1237 87),Z4889,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5764 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2882,Z6807,Z2882,Z2882⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4242,Z7552,(R u78 (R u76 Z496 76) 78)⟩,⟨(R u76 Z1459 76),Z5289,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2322 109),Z5861,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3098,(R Z6916 u70 70),Z3098,Z3098⟩⟩,⟨⟨Z925,(R Z4568 u96 96),Z7665,Z925⟩,⟨Z1833,(R Z5446 u86 86),Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6334,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3352,(R Z7019 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,Z7242,(R u65 Z128 65)⟩,⟨Z1107,(R (R Z4802 u86 86) u93 93),Z7835,Z1107⟩,⟨Z2055,Z5699,Z2055,Z2055⟩,⟨Z2793,Z6698,Z2793,Z2793⟩⟩,⟨⟨(R u87 Z343 87),Z3884,Z7448,(R u87 Z343 87)⟩,⟨(R u26 Z1317 26),Z5204,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2222 43),(R Z5785 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2937 113),Z6837,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4330 u86 86) u96 96),Z7578,(R u76 Z594 76)⟩,⟨Z1588,(R Z5315 u86 86),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6032 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 (R u94 Z3191 94) 126),(R Z6948 u70 70),(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩,⟨⟨(R u87 Z980 87),Z4608,Z7683,(R u87 Z980 87)⟩,⟨Z1876,(R (R Z5467 u86 86) u96 96),Z1876,Z1876⟩,⟨(R u113 Z2612 113),Z6430,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3462,Z7038,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3737,Z7284,(R u76 Z178 76)⟩,⟨(R u87 Z1186 87),Z4848,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2076,(R Z5720 u93 93),Z2076,Z2076⟩,⟨Z2840,(R Z6730 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z364 16),Z4022,Z7475,(R u16 Z364 16)⟩,⟨Z1383,Z5252,Z1383,Z1383⟩,⟨(R u107 Z2239 107),Z5808,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3009 43),Z6871,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4368 u86 86),Z7611,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1678,(R Z5368 u93 93),Z1678,Z1678⟩,⟨(R u49 Z2505 49),(R Z6074 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3261,(R Z6969 u70 70),Z3261,Z3261⟩⟩,⟨⟨Z1003,Z4664,Z7714,Z1003⟩,⟨(R u109 Z1925 109),(R Z5487 u86 86),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2654,Z6476,Z2654,Z2654⟩,⟨Z3517,Z7112,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3593,Z7196,(R u65 Z28 65)⟩,⟨Z1028,Z4718,Z7759,Z1028⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z5660 u93 93),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2680,Z6548,Z2680,Z2680⟩⟩,⟨⟨Z251,Z3811,Z7416,Z251⟩,⟨Z1216,Z4871,Z1216,Z1216⟩,⟨Z2096,(R Z5749 u93 93),Z2096,Z2096⟩,⟨Z2867,Z6787,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z414 1),(R Z4214 u96 96),Z7508,(R u1 Z414 1)⟩,⟨(R u26 Z1415 26),(R Z5274 u96 96),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2300 45),Z5840,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3076,(R Z6900 u70 70),Z3076,Z3076⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4536 u93 93),Z7642,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1780,Z5396,Z1780,Z1780⟩,⟨(R u49 Z2525 49),Z6302,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u126 Z3302 126),(R Z6994 u70 70),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3653,Z7227,(R u65 Z65 65)⟩,⟨(R Z1063 u23 23),Z4783,Z7818,(R Z1063 u23 23)⟩,⟨Z2041,Z5681,Z2041,Z2041⟩,⟨(R Z2755 u62 62),Z6638,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z328,Z3860,Z7433,Z328⟩,⟨(R u26 Z1255 26),Z4894,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2177,(R Z5769 u96 96),Z2177,Z2177⟩,⟨Z2886,Z6817,Z2886,Z2886⟩⟩,⟨⟨Z512,(R Z4254 u86 86),Z7563,Z512⟩,⟨(R Z1488 u30 30),Z5295,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2326 109),Z5870,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3102,(R Z6935 u70 70),Z3102,Z3102⟩⟩,⟨⟨(R Z933 u90 90),(R Z4576 u96 96),Z7670,(R Z933 u90 90)⟩,⟨Z1853,(R Z5451 u86 86),Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z6344,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3372,(R Z7024 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z157,Z3707,Z7249,Z157⟩,⟨(R Z1117 u30 30),(R Z4806 u86 86),Z7839,(R Z1117 u30 30)⟩,⟨Z2059,Z5706,Z2059,Z2059⟩,⟨Z2815,(R Z6713 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z348,Z3982,Z7452,Z348⟩,⟨(R u26 Z1327 26),(R (R Z5211 u86 86) u93 93),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2226 107),Z5791,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u26 Z2956 26),Z6843,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4337 u86 86),Z7586,(R u76 Z607 76)⟩,⟨(R u87 Z1616 87),(R Z5319 u86 86),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u16 Z2451 16),(R Z6044 u70 70),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨(R u126 (R u94 Z3202 94) 126),(R Z6956 u70 70),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨Z991,Z4626,Z7690,Z991⟩,⟨Z1882,(R (R Z5472 u86 86) u96 96),Z1882,Z1882⟩,⟨(R u113 Z2617 113),Z6446,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3467,Z7071,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z183,Z3758,Z7289,Z183⟩,⟨(R u87 Z1190 87),(R Z4853 u93 93),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2080,(R Z5725 u93 93),Z2080,Z2080⟩,⟨Z2844,Z6743,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z368 16),Z4030,Z7481,(R u16 Z368 16)⟩,⟨Z1389,Z5257,Z1389,Z1389⟩,⟨(R u43 Z2244 43),Z5815,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3033 107),Z6879,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),Z4478,Z7619,(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5374 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6088 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3269,(R Z6974 u70 70),Z3269,Z3269⟩⟩,⟨⟨Z1007,Z4678,Z7723,Z1007⟩,⟨Z1939,(R Z5491 u86 86),Z1939,Z1939⟩,⟨Z2662,Z6488,Z2662,Z2662⟩,⟨Z3531,Z7129,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3564,Z7158,(R u1 Z8 1)⟩,⟨Z1016,Z4692,Z7728,Z1016⟩,⟨Z1959,(R Z5499 u86 86),Z1959,Z1959⟩,⟨Z2668,Z6502,Z2668,Z2668⟩⟩,⟨⟨Z190,Z3763,Z7401,Z190⟩,⟨(R u87 Z1195 87),(R Z4859 u96 96),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2085,(R Z5731 u93 93),Z2085,Z2085⟩,⟨Z2849,Z6753,Z2849,Z2849⟩⟩,⟨⟨(R u16 Z373 16),Z4040,Z7486,(R u16 Z373 16)⟩,⟨Z1395,(R Z5262 u93 93),Z1395,Z1395⟩,⟨(R u107 Z2269 107),Z5823,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3044 107),(R Z6886 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z772 u80 80),Z4496,Z7628,(R Z772 u80 80)⟩,⟨Z1755,(R Z5379 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z6112,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3274,(R Z6979 u70 70),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,Z7204,(R u65 Z34 65)⟩,⟨Z1033,(R Z4769 u86 86),Z7764,Z1033⟩,⟨Z2015,(R Z5666 u96 96),Z2015,Z2015⟩,⟨(R u113 Z2708 113),Z6562,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z270,Z3824,Z7421,Z270⟩,⟨Z1221,Z4878,Z1221,Z1221⟩,⟨Z2101,(R Z5756 u96 96),Z2101,Z2101⟩,⟨Z2875,Z6794,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z449 65),Z4228,Z7526,(R u65 Z449 65)⟩,⟨(R u26 Z1424 26),Z5280,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2310 45),Z5847,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3085,(R Z6906 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4554 u96 96),Z7648,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1801 43),Z5408,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2530 49),Z6312,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3319,(R Z7000 u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,Z7233,(R u1 Z89 1)⟩,⟨(R (R Z1093 u86 86) u93 93),Z4792,Z7826,(R (R Z1093 u86 86) u93 93)⟩,⟨Z2048,Z5687,Z2048,Z2048⟩,⟨(R u126 Z2771 126),Z6662,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z333,Z3866,Z7439,Z333⟩,⟨(R Z1304 u90 90),Z4902,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2203 u110 110),(R Z5775 u96 96),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2891,Z6824,Z2891,Z2891⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4294,Z7571,(R u107 (R u76 Z548 76) 107)⟩,⟨Z1575,Z5302,Z1575,Z1575⟩,⟨(R u45 Z2334 45),Z5978,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3124 45),(R Z6941 u70 70),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z959 u23 23),Z4590,Z7675,(R Z959 u23 23)⟩,⟨Z1863,(R (R Z5459 u86 86) u93 93),Z1863,Z1863⟩,⟨(R u49 Z2578 49),Z6378,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3382,(R Z7030 u70 70),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3715,Z7270,(R Z165 u12 12)⟩,⟨(R u87 Z1179 87),(R Z4812 u86 86),Z7847,(R u87 Z1179 87)⟩,⟨Z2064,(R (R Z5712 u93 93) u96 96),Z2064,Z2064⟩,⟨Z2821,(R Z6720 u70 70),Z2821,Z2821⟩⟩,⟨⟨Z357,Z4004,Z7465,Z357⟩,⟨Z1360,(R Z5216 u86 86),Z1360,Z1360⟩,⟨(R u107 Z2232 107),Z5798,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z2978 126),Z6858,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4350 u86 86),Z7595,(R u76 Z615 76)⟩,⟨(R u16 Z1633 16),(R Z5324 u86 86),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2482 u110 110),(R Z6056 u70 70),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3234,(R Z6961 u70 70),Z3234,Z3234⟩⟩,⟨⟨Z996,Z4636,Z7696,Z996⟩,⟨Z1887,(R Z5477 u86 86),Z1887,Z1887⟩,⟨Z2646,Z6456,Z2646,Z2646⟩,⟨Z3495,Z7080,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7169,(R u65 Z21 65)⟩,⟨Z1020,Z4696,Z7743,Z1020⟩,⟨Z1967,(R Z5505 u86 86),Z1967,Z1967⟩,⟨Z2673,Z6520,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z206 1),Z3773,Z7407,(R u1 Z206 1)⟩,⟨(R u87 Z1199 87),(R Z4863 u96 96),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2089,(R Z5738 u93 93),Z2089,Z2089⟩,⟨Z2855,Z6763,Z2855,Z2855⟩⟩,⟨⟨Z398,Z4192,Z7491,Z398⟩,⟨Z1408,(R Z5267 u93 93),Z1408,Z1408⟩,⟨(R u107 Z2273 107),Z5828,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3063,(R Z6891 u70 70),Z3063,Z3063⟩⟩,⟨⟨Z776,Z4512,Z7633,Z776⟩,⟨Z1770,Z5385,Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z6188,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3284,(R Z6984 u70 70),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z7216,(R u1 Z39 1)⟩,⟨Z1037,Z4775,Z7799,Z1037⟩,⟨Z2021,(R Z5671 u96 96),Z2021,Z2021⟩,⟨(R u113 Z2718 113),Z6610,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z309,Z3829,Z7426,Z309⟩,⟨(R Z1226 u23 23),Z4884,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5761 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2879,Z6801,Z2879,Z2879⟩⟩,⟨⟨(R u26 Z479 26),Z4236,Z7541,(R u26 Z479 26)⟩,⟨(R u76 Z1447 76),Z5286,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2319 109),Z5856,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3093,(R Z6912 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u26 Z898 26),(R Z4562 u96 96),Z7660,(R u26 Z898 26)⟩,⟨(R u107 Z1827 107),Z5414,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),Z6328,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3328,(R Z7014 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,Z7237,(R u65 Z117 65)⟩,⟨Z1101,Z4796,Z7831,Z1101⟩,⟨Z2052,Z5694,Z2052,Z2052⟩,⟨(R Z2783 u86 86),Z6676,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u87 Z340 87),Z3881,Z7443,(R u87 Z340 87)⟩,⟨(R u26 Z1311 26),Z5199,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2213 43),(R Z5780 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2921 113),Z6828,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4322 u86 86),Z7575,(R u107 Z557 107)⟩,⟨Z1582,Z5307,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6008,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3143 109),(R Z6945 u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u87 Z968 87),Z4602,Z7680,(R u87 Z968 87)⟩,⟨Z1870,(R (R Z5464 u86 86) u96 96),Z1870,Z1870⟩,⟨(R u113 Z2603 113),Z6406,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3390,(R Z7034 u70 70),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z173,Z3722,Z7279,Z173⟩,⟨(R u87 Z1183 87),Z4844,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2068,(R Z5717 u93 93),Z2068,Z2068⟩,⟨(R u87 Z2831 87),(R Z6727 u70 70),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4012 u96 96),Z7470,(R u16 Z361 16)⟩,⟨Z1371,(R Z5221 u86 86),Z1371,Z1371⟩,⟨(R u107 Z2236 107),Z5803,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2996 u90 90),Z6865,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4358 u86 86),Z7608,(R u45 Z634 45)⟩,⟨(R u16 Z1644 16),Z5360,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2490 49),(R Z6064 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3246,(R Z6966 u70 70),Z3246,Z3246⟩⟩,⟨⟨Z1000,Z4652,Z7710,Z1000⟩,⟨(R u45 Z1892 45),(R Z5483 u86 86),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2651,Z6470,Z2651,Z2651⟩,⟨Z3505,Z7103,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,Z7191,(R u65 Z25 65)⟩,⟨Z1025,Z4708,Z7750,Z1025⟩,⟨Z1981,(R Z5657 u93 93),Z1981,Z1981⟩,⟨Z2677,Z6532,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z237 65),Z3799,Z7412,(R u65 Z237 65)⟩,⟨Z1213,Z4868,Z1213,Z1213⟩,⟨Z2093,(R Z5744 u93 93),Z2093,Z2093⟩,⟨Z2864,Z6782,Z2864,Z2864⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4208,Z7502,(R (R Z403 u70 70) u80 80)⟩,⟨Z1412,(R Z5271 u96 96),Z1412,Z1412⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5834,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3073,(R Z6897 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u16 Z797 16),(R Z4520 u93 93),Z7639,(R u16 Z797 16)⟩,⟨Z1775,Z5392,Z1775,Z1775⟩,⟨Z2522,Z6296,Z2522,Z2522⟩,⟨Z3295,(R Z6990 u70 70),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,Z7223,(R u1 Z45 1)⟩,⟨Z1041,Z4779,Z7811,Z1041⟩,⟨Z2026,Z5676,Z2026,Z2026⟩,⟨Z2731,Z6628,Z2731,Z2731⟩⟩,⟨⟨(R Z323 u23 23),Z3854,Z7430,(R Z323 u23 23)⟩,⟨Z1246,Z4890,Z1246,Z1246⟩,⟨Z2155,(R Z5765 u96 96),Z2155,Z2155⟩,⟨Z2883,Z6808,Z2883,Z2883⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4244,Z7553,(R u78 (R u76 Z498 76) 78)⟩,⟨(R (R Z1461 u90 90) u96 96),Z5291,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u109 Z2323 109),Z5863,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3099,(R Z6932 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z4570 u96 96),Z7666,(R (R Z930 u86 86) u90 90)⟩,⟨Z1837,(R Z5447 u86 86),Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6336,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3353,(R Z7020 u70 70),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,Z7244,(R u65 Z130 65)⟩,⟨Z1108,(R (R Z4803 u86 86) u96 96),Z7836,Z1108⟩,⟨Z2056,Z5701,Z2056,Z2056⟩,⟨Z2795,Z6700,Z2795,Z2795⟩⟩,⟨⟨Z344,Z3885,Z7449,Z344⟩,⟨(R u26 Z1321 26),Z5205,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2223 43),(R Z5787 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2942,Z6838,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4332 u86 86) u96 96),Z7581,(R u76 Z599 76)⟩,⟨Z1591,(R (R Z5316 u86 86) u93 93),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6034 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u126 (R u94 Z3193 94) 126),(R Z6949 u70 70),(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩,⟨⟨Z986,Z4612,Z7684,Z986⟩,⟨Z1877,(R (R Z5468 u86 86) u96 96),Z1877,Z1877⟩,⟨(R u113 Z2613 113),Z6434,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3463,Z7047,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z179,Z3739,Z7286,Z179⟩,⟨(R u87 Z1187 87),(R (R Z4849 u93 93) u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2077,(R Z5721 u93 93),Z2077,Z2077⟩,⟨Z2841,Z6736,Z2841,Z2841⟩⟩,⟨⟨Z365,Z4024,Z7477,Z365⟩,⟨Z1385,Z5253,Z1385,Z1385⟩,⟨(R u107 Z2240 107),Z5810,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3018 43),Z6872,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4470 u93 93),Z7613,(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5370 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6078 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3262,(R Z6970 u70 70),Z3262,Z3262⟩⟩,⟨⟨Z1004,Z4672,Z7719,Z1004⟩,⟨(R u109 Z1930 109),(R Z5488 u86 86),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2659,Z6478,Z2659,Z2659⟩,⟨Z3519,Z7114,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3596,Z7197,(R u65 Z29 65)⟩,⟨Z1029,Z4720,Z7760,Z1029⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z5662 u93 93),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2681,Z6552,Z2681,Z2681⟩⟩,⟨⟨Z263,Z3813,Z7417,Z263⟩,⟨Z1217,Z4872,Z1217,Z1217⟩,⟨Z2097,(R Z5751 u93 93),Z2097,Z2097⟩,⟨Z2869,Z6788,Z2869,Z2869⟩⟩,⟨⟨Z429,(R Z4216 u96 96),Z7511,Z429⟩,⟨(R u26 Z1417 26),(R Z5276 u96 96),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 Z2301 45),Z5842,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3077,(R Z6902 u70 70),Z3077,Z3077⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4538 u93 93),Z7644,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1781,Z5400,Z1781,Z1781⟩,⟨(R u49 Z2526 49),Z6304,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u126 Z3304 126),(R Z6995 u70 70),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,Z7228,(R u65 Z69 65)⟩,⟨(R Z1064 u23 23),(R Z4784 u86 86),Z7819,(R Z1064 u23 23)⟩,⟨Z2043,Z5682,Z2043,Z2043⟩,⟨(R Z2756 u62 62),Z6650,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u87 Z329 87),Z3861,Z7434,(R u87 Z329 87)⟩,⟨(R u26 Z1260 26),Z4895,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2178,(R Z5770 u96 96),Z2178,Z2178⟩,⟨Z2887,Z6818,Z2887,Z2887⟩⟩,⟨⟨(R u43 Z531 43),(R Z4256 u86 86),Z7566,(R u43 Z531 43)⟩,⟨(R Z1489 u30 30),Z5297,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2327 109),(R Z5954 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3103,(R Z6936 u70 70),Z3103,Z3103⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z4578 u96 96),Z7671,(R (R Z934 u86 86) u90 90)⟩,⟨Z1856,(R Z5453 u86 86),Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z6346,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3373,(R Z7025 u70 70),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z160,Z3708,Z7251,Z160⟩,⟨(R u87 Z1175 87),(R Z4807 u86 86),Z7841,(R u87 Z1175 87)⟩,⟨Z2060,(R (R Z5708 u93 93) u96 96),Z2060,Z2060⟩,⟨(R u87 Z2817 87),(R Z6714 u70 70),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z353,Z3984,Z7461,Z353⟩,⟨(R (R u26 Z1328 26) u30 30),(R (R Z5212 u86 86) u96 96),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u107 Z2227 107),Z5792,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u26 Z2961 26),Z6844,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4338 u86 86),Z7587,(R u76 Z611 76)⟩,⟨Z1617,(R Z5320 u86 86),Z1617,Z1617⟩,⟨(R u16 Z2454 16),(R Z6046 u70 70),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z6957 u70 70),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z992,Z4628,Z7692,Z992⟩,⟨Z1883,(R Z5473 u86 86),Z1883,Z1883⟩,⟨Z2626,Z6448,Z2626,Z2626⟩,⟨Z3471,Z7072,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3759,Z7292,(R u76 Z184 76)⟩,⟨(R u87 Z1191 87),(R Z4854 u93 93),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2081,(R Z5726 u93 93),Z2081,Z2081⟩,⟨Z2845,Z6744,Z2845,Z2845⟩⟩,⟨⟨Z369,Z4032,Z7482,Z369⟩,⟨Z1390,(R (R Z5258 u93 93) u96 96),Z1390,Z1390⟩,⟨(R u43 Z2245 43),Z5817,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3035 107),Z6880,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z724,Z4484,Z7621,Z724⟩,⟨Z1731,(R Z5375 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2510 113),(R Z6094 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3270,(R Z6975 u70 70),Z3270,Z3270⟩⟩,⟨⟨Z1008,Z4680,Z7724,Z1008⟩,⟨Z1943,(R Z5494 u86 86),Z1943,Z1943⟩,⟨Z2663,Z6490,Z2663,Z2663⟩,⟨Z3545,Z7136,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3568,Z7159,(R u1 Z18 1)⟩,⟨Z1017,Z4693,Z7729,Z1017⟩,⟨Z1962,(R Z5500 u86 86),Z1962,Z1962⟩,⟨Z2669,Z6504,Z2669,Z2669⟩⟩,⟨⟨Z194,Z3764,Z7403,Z194⟩,⟨(R u87 Z1196 87),(R Z4860 u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2086,(R Z5732 u93 93),Z2086,Z2086⟩,⟨Z2851,Z6758,Z2851,Z2851⟩⟩,⟨⟨Z385,Z4046,Z7487,Z385⟩,⟨Z1397,(R Z5263 u93 93),Z1397,Z1397⟩,⟨(R u107 Z2270 107),Z5824,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3045 107),(R Z6887 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z773 u80 80),Z4498,Z7629,(R Z773 u80 80)⟩,⟨Z1756,(R Z5381 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z6174,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3281,(R Z6980 u70 70),Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z7211,Z35⟩,⟨Z1034,Z4772,Z7765,Z1034⟩,⟨Z2017,(R Z5667 u96 96),Z2017,Z2017⟩,⟨(R u113 Z2712 113),Z6564,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3825,Z7422,(R Z272 u14 14)⟩,⟨(R Z1222 u23 23),Z4879,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2102,(R Z5757 u96 96),Z2102,Z2102⟩,⟨Z2876,Z6796,Z2876,Z2876⟩⟩,⟨⟨Z455,Z4230,Z7527,Z455⟩,⟨(R u26 Z1426 26),Z5281,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2311 45),Z5851,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3087,(R Z6907 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4556 u96 96),Z7649,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),Z5409,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z6318,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3320,(R Z7011 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3674,Z7234,(R u1 Z91 1)⟩,⟨Z1096,Z4793,Z7827,Z1096⟩,⟨Z2049,Z5688,Z2049,Z2049⟩,⟨Z2772,Z6668,Z2772,Z2772⟩⟩,⟨⟨(R u87 Z334 87),Z3868,Z7440,(R u87 Z334 87)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5193 u86 86),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R Z2204 u110 110),(R Z5776 u96 96),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2892,Z6825,Z2892,Z2892⟩⟩,⟨⟨(R u107 Z551 107),Z4296,Z7572,(R u107 Z551 107)⟩,⟨Z1576,Z5303,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5984,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z6942 u70 70),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z960,Z4592,Z7676,Z960⟩,⟨Z1866,(R (R Z5460 u86 86) u93 93),Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z6398,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3384,(R Z7031 u70 70),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3716,Z7271,(R Z166 u12 12)⟩,⟨(R u87 Z1180 87),(R Z4838 u93 93),Z7848,(R u87 Z1180 87)⟩,⟨Z2065,(R (R Z5713 u93 93) u96 96),Z2065,Z2065⟩,⟨(R u87 Z2822 87),(R Z6721 u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4006 u93 93),Z7466,(R u16 Z358 16)⟩,⟨Z1361,(R Z5217 u86 86),Z1361,Z1361⟩,⟨(R u107 Z2233 107),Z5799,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z2983 126),Z6859,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4352 u86 86),Z7596,(R (R u76 Z616 76) u80 80)⟩,⟨Z1634,(R Z5326 u86 86),Z1634,Z1634⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6058 u70 70),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3235,(R Z6963 u70 70),Z3235,Z3235⟩⟩,⟨⟨Z997,Z4640,Z7705,Z997⟩,⟨Z1888,(R Z5478 u86 86),Z1888,Z1888⟩,⟨Z2647,Z6462,Z2647,Z2647⟩,⟨Z3498,Z7081,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z7188,(R u65 Z22 65)⟩,⟨Z1021,Z4698,Z7744,Z1021⟩,⟨Z1970,(R Z5507 u86 86),Z1970,Z1970⟩,⟨Z2674,Z6526,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z231 65),Z3774,Z7409,(R u65 Z231 65)⟩,⟨(R u87 Z1200 87),(R Z4864 u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2090,(R Z5739 u93 93),Z2090,Z2090⟩,⟨Z2857,Z6779,Z2857,Z2857⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z4194 u86 86),Z7497,(R (R Z400 u70 70) u80 80)⟩,⟨Z1409,(R Z5268 u96 96),Z1409,Z1409⟩,⟨(R u107 Z2274 107),Z5829,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3065,(R Z6893 u70 70),Z3065,Z3065⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4514 u93 93) u96 96),Z7636,(R u16 Z785 16)⟩,⟨Z1771,Z5387,Z1771,Z1771⟩,⟨(R u113 Z2519 113),Z6196,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u126 Z3291 126),(R Z6985 u70 70),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z7217,(R u1 Z41 1)⟩,⟨Z1038,Z4776,Z7803,Z1038⟩,⟨Z2022,Z5672,Z2022,Z2022⟩,⟨(R u113 Z2719 113),Z6614,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z315,Z3830,Z7427,Z315⟩,⟨(R u87 Z1233 87),Z4885,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5762 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2880,Z6805,Z2880,Z2880⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4238,Z7542,(R u78 (R u76 Z486 76) 78)⟩,⟨Z1448,Z5287,Z1448,Z1448⟩,⟨(R u109 Z2320 109),Z5857,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3095,(R Z6913 u70 70),Z3095,Z3095⟩⟩,⟨⟨(R u26 Z901 26),(R Z4564 u96 96),Z7662,(R u26 Z901 26)⟩,⟨(R u107 Z1828 107),Z5416,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z6330,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3337,(R Z7015 u70 70),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,Z7238,(R u65 Z126 65)⟩,⟨Z1102,Z4798,Z7832,Z1102⟩,⟨Z2053,Z5697,Z2053,Z2053⟩,⟨Z2787,Z6694,Z2787,Z2787⟩⟩,⟨⟨Z341,Z3882,Z7445,Z341⟩,⟨(R u26 Z1315 26),Z5202,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2214 43),(R Z5782 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),Z6833,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4324 u86 86),Z7576,(R u107 Z558 107)⟩,⟨Z1584,Z5309,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6026,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3145 109),(R Z6946 u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z970,Z4604,Z7681,Z970⟩,⟨Z1873,(R (R Z5465 u86 86) u96 96),Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z6410,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3401,(R Z7035 u70 70),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3733,Z7281,(R u76 Z175 76)⟩,⟨(R u87 Z1184 87),Z4845,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2069,(R Z5718 u93 93),Z2069,Z2069⟩,⟨(R u87 Z2833 87),(R Z6728 u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u16 Z362 16),Z4016,Z7473,(R u16 Z362 16)⟩,⟨Z1381,(R Z5247 u93 93),Z1381,Z1381⟩,⟨(R u107 Z2237 107),Z5806,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2999,Z6869,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4360 u86 86),Z7609,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u16 Z1645 16),(R (R Z5363 u93 93) u96 96),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2493 49),(R Z6070 u70 70),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3258,(R Z6967 u70 70),Z3258,Z3258⟩⟩,⟨⟨Z1001,Z4656,Z7711,Z1001⟩,⟨(R u109 Z1918 109),(R Z5484 u86 86),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2652,Z6472,Z2652,Z2652⟩,⟨Z3506,Z7106,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,Z7192,(R u65 Z26 65)⟩,⟨Z1026,Z4710,Z7753,Z1026⟩,⟨(R Z1990 u110 110),(R Z5658 u93 93),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2678,Z6538,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z3800,Z7413,(R u65 Z239 65)⟩,⟨Z1214,Z4869,Z1214,Z1214⟩,⟨Z2094,(R Z5746 u93 93),Z2094,Z2094⟩,⟨Z2865,Z6783,Z2865,Z2865⟩⟩,⟨⟨(R Z404 u80 80),(R Z4210 u93 93),Z7506,(R Z404 u80 80)⟩,⟨Z1413,(R Z5272 u96 96),Z1413,Z1413⟩,⟨(R u107 (R u76 Z2278 76) 107),Z5836,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3074,(R Z6898 u70 70),Z3074,Z3074⟩⟩,⟨⟨(R u16 (R (R Z803 u12 12) u14 14) 16),(R Z4530 u93 93),Z7640,(R u16 (R (R Z803 u12 12) u14 14) 16)⟩,⟨Z1778,Z5393,Z1778,Z1778⟩,⟨(R u49 Z2523 49),Z6298,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3298,(R Z6991 u70 70),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,Z7225,(R u65 Z63 65)⟩,⟨Z1042,Z4780,Z7813,Z1042⟩,⟨Z2032,Z5677,Z2032,Z2032⟩,⟨Z2734,Z6630,Z2734,Z2734⟩⟩,⟨⟨(R Z324 u23 23),Z3858,Z7431,(R Z324 u23 23)⟩,⟨(R (R Z1253 u86 86) u96 96),Z4891,(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨Z2175,(R Z5767 u96 96),Z2175,Z2175⟩,⟨Z2884,Z6812,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z500 76),Z4250,Z7556,(R u76 Z500 76)⟩,⟨Z1477,Z5293,Z1477,Z1477⟩,⟨(R u109 Z2324 109),Z5865,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3100,(R Z6933 u70 70),Z3100,Z3100⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4572 u96 96),Z7667,(R (R Z931 u86 86) u90 90)⟩,⟨Z1849,(R Z5449 u86 86),Z1849,Z1849⟩,⟨(R u113 Z2555 113),Z6338,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,(R Z7021 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3686,Z7246,Z139⟩,⟨Z1111,(R Z4804 u86 86),Z7837,Z1111⟩,⟨Z2057,Z5702,Z2057,Z2057⟩,⟨(R Z2809 u23 23),Z6710,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 Z345 87),Z3886,Z7450,(R u87 Z345 87)⟩,⟨(R u26 Z1322 26),Z5207,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2224 43),Z5789,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2946,Z6840,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z605 76),(R Z4334 u86 86),Z7583,(R u76 Z605 76)⟩,⟨(R Z1596 u23 23),(R (R Z5317 u86 86) u96 96),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨Z2435,(R Z6036 u70 70),Z2435,Z2435⟩,⟨(R u126 (R u94 Z3197 94) 126),(R Z6953 u70 70),(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩,⟨⟨Z989,Z4620,Z7687,Z989⟩,⟨Z1879,(R (R Z5469 u86 86) u96 96),Z1879,Z1879⟩,⟨(R u113 Z2614 113),Z6436,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3464,Z7069,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3741,Z7287,(R u76 Z181 76)⟩,⟨(R u87 Z1188 87),(R Z4850 u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2078,(R Z5722 u93 93),Z2078,Z2078⟩,⟨Z2842,Z6740,Z2842,Z2842⟩⟩,⟨⟨Z366,Z4026,Z7478,Z366⟩,⟨Z1387,Z5254,Z1387,Z1387⟩,⟨(R u107 Z2241 107),Z5811,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3028 107),Z6873,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4474 u96 96),Z7614,(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5372 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6082 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3263,(R Z6971 u70 70),Z3263,Z3263⟩⟩,⟨⟨Z1005,Z4674,Z7721,Z1005⟩,⟨(R u109 Z1931 109),(R Z5489 u86 86),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2660,Z6480,Z2660,Z2660⟩,⟨Z3521,Z7117,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3606,Z7198,(R u65 Z30 65)⟩,⟨Z1030,Z4726,Z7761,Z1030⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z5663 u96 96),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u49 Z2682 49),Z6554,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z266,Z3816,Z7418,Z266⟩,⟨Z1218,Z4875,Z1218,Z1218⟩,⟨Z2098,(R Z5753 u96 96),Z2098,Z2098⟩,⟨Z2870,Z6789,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z437 65),Z4220,Z7518,(R u65 Z437 65)⟩,⟨Z1418,Z5277,Z1418,Z1418⟩,⟨(R u45 Z2306 45),Z5843,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3078,(R Z6903 u70 70),Z3078,Z3078⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4544 u93 93),Z7645,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1782,Z5403,Z1782,Z1782⟩,⟨(R u49 Z2527 49),Z6306,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3315 u96 96),(R Z6996 u70 70),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,Z7230,(R u65 Z70 65)⟩,⟨(R Z1065 u23 23),Z4787,Z7821,(R Z1065 u23 23)⟩,⟨Z2044,Z5683,Z2044,Z2044⟩,⟨Z2757,Z6652,Z2757,Z2757⟩⟩,⟨⟨Z330,Z3862,Z7436,Z330⟩,⟨(R u26 Z1261 26),Z4897,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2179,(R Z5771 u96 96),Z2179,Z2179⟩,⟨Z2888,Z6819,Z2888,Z2888⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4274 u96 96),Z7567,(R u107 (R u76 Z542 76) 107)⟩,⟨(R Z1490 u30 30),Z5298,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R (R u109 Z2328 109) u110 110),Z5970,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3104,(R Z6938 u70 70),Z3104,Z3104⟩⟩,⟨⟨Z936,(R Z4580 u96 96),Z7672,Z936⟩,⟨Z1858,(R (R (R Z5454 u86 86) u93 93) u96 96),Z1858,Z1858⟩,⟨Z2574,Z6348,Z2574,Z2574⟩,⟨Z3375,(R Z7026 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3710,Z7253,(R Z162 u12 12)⟩,⟨(R u87 Z1176 87),(R Z4808 u86 86),Z7842,(R u87 Z1176 87)⟩,⟨Z2061,(R (R Z5709 u93 93) u96 96),Z2061,Z2061⟩,⟨Z2818,(R Z6716 u70 70),Z2818,Z2818⟩⟩,⟨⟨Z354,(R Z3990 u86 86),Z7462,Z354⟩,⟨(R (R u26 Z1329 26) u30 30),(R Z5213 u86 86),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R u107 Z2228 107),Z5795,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u26 Z2962 26),Z6846,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4342 u86 86),Z7590,(R (R u76 Z612 76) u80 80)⟩,⟨(R u87 Z1618 87),(R Z5321 u86 86),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u16 Z2455 16),(R Z6050 u70 70),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3211,(R Z6958 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z993,Z4630,Z7693,Z993⟩,⟨Z1884,(R Z5474 u86 86),Z1884,Z1884⟩,⟨Z2628,Z6450,Z2628,Z2628⟩,⟨Z3488,Z7074,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3760,Z7398,(R u76 Z185 76)⟩,⟨(R u87 Z1192 87),(R Z4855 u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2082,(R Z5727 u93 93),Z2082,Z2082⟩,⟨Z2846,Z6749,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z370 16),Z4034,Z7483,(R u16 Z370 16)⟩,⟨Z1391,(R Z5259 u93 93),Z1391,Z1391⟩,⟨(R u43 Z2247 43),Z5818,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3037 107),Z6882,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z729 16),Z4488,Z7623,(R u16 Z729 16)⟩,⟨Z1742,(R Z5376 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2511 113),(R Z6096 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3271,(R Z6976 u70 70),Z3271,Z3271⟩⟩,⟨⟨Z1009,Z4684,Z7725,Z1009⟩,⟨Z1944,(R Z5495 u86 86),Z1944,Z1944⟩,⟨Z2665,Z6492,Z2665,Z2665⟩,⟨Z3546,Z7148,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37599 ok37599)
