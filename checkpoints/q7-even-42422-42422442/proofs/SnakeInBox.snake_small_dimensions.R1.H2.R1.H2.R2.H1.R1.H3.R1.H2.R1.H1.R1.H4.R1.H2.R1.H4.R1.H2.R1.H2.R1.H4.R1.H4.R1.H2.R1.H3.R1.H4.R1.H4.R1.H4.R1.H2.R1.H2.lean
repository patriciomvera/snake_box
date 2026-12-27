import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
private def s25014 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878288798956634136) (lf 57349) (lf 57349)) (node (lf 1450159) (lf 900815587817930796) (lf 1450159) (lf 1450159)) (node (lf 1108004269683425430) (lf 6493992582353198022670) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 139104664461525)) (node (node (lf 1712305) (lf 878304194132918326) (lf 1712305) (lf 1712305)) (node (lf 16711622839) (lf 8855446057362144362542) (lf 16711622839) (lf 16711622839)) (node (lf 140752589652176) (lf 8707691955289546227748) (lf 140752589652176) (lf 140752589652176)) (lf 141304224653533)) (node (node (lf 104464276209814) (lf 711652309108768792) (lf 104464276209814) (lf 104464276209814)) (node (lf 1056829) (lf 9298086864632337252424) (lf 1056829) (lf 1056829)) (node (lf 16175145191) (lf 8707908131370195288106) (lf 16175145191) (lf 16175145191)) (lf 3359007)) (node (node (lf 90068884532267570048622626) (lf 9298113859841822457880) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 100948774286038799349235726) (lf 950373883201585212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946281) (lf 8781587031169715273788) (lf 62129856946281) (lf 62129856946281)) (lf 3244369))) (node (node (node (lf 4630683653) (lf 1008895936929988632) (lf 4630683653) (lf 4630683653)) (node (lf 12685090995) (lf 1008908577555300396) (lf 12685090995) (lf 12685090995)) (node (lf 15101272265) (lf 8781532962685419290638) (lf 15101272265) (lf 15101272265)) (lf 2023607)) (node (node (lf 14295408787) (lf 1135009371618508858) (lf 14295408787) (lf 14295408787)) (node (lf 105016045559987) (lf 9150485880549023481910) (lf 105016045559987) (lf 105016045559987)) (node (lf 1990891) (lf 9445777891021384646692) (lf 1990891) (lf 1990891)) (lf 140754267586750)) (node (node (lf 1466531) (lf 1116976278525018136) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 1080987063388209228) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449960491) (lf 8781496952580097933360) (lf 7449960491) (lf 7449960491)) (lf 3244331)) (node (node (lf 33538393350181) (lf 1116979577059901470) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434569) (lf 8707529810309797806088) (lf 62127843434569) (lf 62127843434569)) (node (lf 70926084153425) (lf 8707908145663846449220) (lf 70926084153425) (lf 70926084153425)) (lf 3440993))) (node (node (node (lf 1188989884648439812) (lf 954852741804097566) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16443220117) (lf 1008919572671741996) (lf 16443220117) (lf 16443220117)) (node (lf 1810587) (lf 7674638249566820237332) (lf 1810587) (lf 1810587)) (lf 9445854497302812360920)) (node (node (lf 12282159239) (lf 123156241842252) (lf 12282159239) (lf 12282159239)) (node (lf 8389107771) (lf 7600959380553625829434) (lf 8389107771) (lf 8389107771)) (node (lf 6778560549) (lf 6789194546121779052586) (lf 6778560549) (lf 6778560549)) (lf 17249050865)) (node (node (lf 15503646887) (lf 8855256894083166552088) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 9298240000213807661152) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930637) (lf 8781713125362212110384) (lf 68727060930637) (lf 68727060930637)) (lf 3359035)) (node (node (lf 61026049810447) (lf 8264979101420431556638) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174948553) (lf 8560054936911655288840) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347177) (lf 9445831973799331790956) (lf 141303419347177) (lf 141303419347177)) (lf 3244399))) (node (node (node (lf 9961593105863866925062) (lf 131948912074796) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105015777091751) (lf 819750794793762862) (lf 105015777091751) (lf 105015777091751)) (node (lf 16980386013) (lf 7231889378995314442276) (lf 16980386013) (lf 16980386013)) (lf 16846315707)) (node (node (lf 1302683) (lf 1080987066810892384) (lf 1302683) (lf 1302683)) (node (lf 105015911309471) (lf 8855446063959214129210) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638257863) (lf 7674692304856976687146) (lf 15638257863) (lf 15638257863)) (lf 3350935)) (node (node (lf 12416491657) (lf 9150485864056349065240) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 950356289807319082) (lf 1663051) (lf 1663051)) (node (lf 61030076637231) (lf 8707746009480191049784) (lf 61030076637231) (lf 61030076637231)) (lf 3408201)) (node (node (lf 131404458746027) (lf 8265069173412979130398) (lf 131404458746027) (lf 131404458746027)) (node (lf 9003002018649834406036) (lf 8707709954294892953608) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9224480056519836713138) (lf 3424633)))) (node (node (node (node (lf 155655) (lf 878297595049787416) (lf 155655) (lf 155655)) (node (lf 63225878470707) (lf 1008901980485435436) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120901717) (lf 6936723447322287325198) (lf 8120901717) (lf 8120901717)) (lf 9298276040563618513108)) (node (node (lf 10134659219) (lf 927848737836482614) (lf 10134659219) (lf 10134659219)) (node (lf 1515673) (lf 9298239972726016966702) (lf 1515673) (lf 1515673)) (node (lf 876647) (lf 8707709969688055742500) (lf 876647) (lf 876647)) (lf 9445872513900345000124)) (node (node (lf 253977) (lf 8855148807692109463576) (lf 253977) (lf 253977)) (node (lf 1056817) (lf 9150593976835685220424) (lf 1056817) (lf 1056817)) (node (lf 16175145189) (lf 6936777509209513541680) (lf 16175145189) (lf 16175145189)) (lf 3178789)) (node (node (lf 129205167055019) (lf 9150666008041444212760) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405666967695) (lf 1153037515701092412) (lf 131405666967695) (lf 131405666967695)) (node (lf 70926084202601) (lf 8781695117560772362300) (lf 70926084202601) (lf 70926084202601)) (lf 3473749))) (node (node (node (lf 2617319431) (lf 1116999920173121560) (lf 2617319431) (lf 2617319431)) (node (lf 12685041813) (lf 927851479636181036) (lf 12685041813) (lf 12685041813)) (node (lf 14564270233) (lf 9445669792535699652622) (lf 14564270233) (lf 14564270233)) (lf 66528306077753)) (node (node (lf 1745045) (lf 927851487487967304) (lf 1745045) (lf 1745045)) (node (lf 105015911211163) (lf 1116992771199696950) (lf 105015911211163) (lf 105015911211163)) (node (lf 1990819) (lf 7231889380094826070054) (lf 1990819) (lf 1990819)) (lf 2105473)) (node (node (lf 1315106069256880132) (lf 7379481339386699038744) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 125358554259650) (lf 1135039055815114828) (lf 125358554259650) (lf 125358554259650)) (node (lf 16846266603) (lf 7674728336952530599984) (lf 16846266603) (lf 16846266603)) (lf 3178801)) (node (node (lf 11068532865974057410602) (lf 7379481342685233922078) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 62128917192781) (lf 7231862342004387381256) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225898279995991998988336) (lf 8707908152260916215888) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3162467))) (node (node (node (lf 10268778631) (lf 1080971123556745246) (lf 10268778631) (lf 10268778631)) (node (lf 1098981675520901268) (lf 1008922871206674476) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 2056395) (lf 8707691946493453205524) (lf 2056395) (lf 2056395)) (lf 9445854497302006923448)) (node (node (lf 1677893641) (lf 138549404860492) (lf 1677893641) (lf 1677893641)) (node (lf 16980091067) (lf 9150485882748046737466) (lf 16980091067) (lf 16980091067)) (node (lf 15638241445) (lf 7674638261661448142890) (lf 15638241445) (lf 15638241445)) (lf 17248952545)) (node (node (lf 12416508069) (lf 837753098675372056) (lf 12416508069) (lf 12416508069)) (node (lf 99135754527527676485877828) (lf 950362884595482632) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 110016824881924623630630956) (lf 9445669812326908952626) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3408193)) (node (node (lf 91277957943850287122169894) (lf 900806791993557022) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1745107) (lf 6936768480020026228744) (lf 1745107) (lf 1745107)) (lf 141303419347121) (lf 3408241))) (node (node (node (lf 13892706439) (lf 138549404860460) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 7822257252446690033710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2072797) (lf 8781415881189735350308) (lf 2072797) (lf 2072797)) (lf 70926889558077)) (node (node (lf 12550660251) (lf 1135030259721961507) (lf 12550660251) (lf 12550660251)) (node (lf 12819325087) (lf 9298239979323086733370) (lf 12819325087) (lf 12819325087)) (node (lf 15503777959) (lf 9002857878166480322602) (lf 15503777959) (lf 15503777959)) (lf 3178761)) (node (node (lf 15637881009) (lf 1008889885857775640) (lf 15637881009) (lf 15637881009)) (node (lf 59928820162629) (lf 950363986388828202) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503516619794991923246) (lf 8781713129760258621496) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3375437)) (node (node (lf 131403384938639) (lf 8265096195010743402526) (lf 131403384938639) (lf 131403384938639)) (node (lf 974919) (lf 7674701293364533772296) (lf 974919) (lf 974919)) (lf 13724918087124272316500) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 900809545872900120) (lf 1204359) (lf 1204359)) (node (lf 11289920815357025861650) (lf 837769590141796396) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510288921) (lf 6936768483318561112078) (lf 6510288921) (lf 6510288921)) (lf 8121147447)) (node (node (lf 1220629) (lf 1080971125167358006) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 8264979114614571089974) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 7674728330355460833316) (lf 1892581) (lf 1892581)) (lf 17249034479)) (node (node (lf 158336117096472) (lf 819738698689380376) (lf 158336117096472) (lf 158336117096472)) (node (lf 1630403) (lf 9298276015816687157320) (lf 1630403) (lf 1630403)) (node (lf 136905372803273) (lf 8707691961886615994416) (lf 136905372803273) (lf 136905372803273)) (lf 3326245)) (node (node (lf 128655344099490) (lf 819741997224263710) (lf 128655344099490) (lf 128655344099490)) (node (lf 1071971074416656526) (lf 1153051255569743955) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 70926084202545) (lf 9445795918614033694780) (lf 70926084202545) (lf 70926084202545)) (lf 3424599))) (node (node (node (lf 10134610055) (lf 819744752982736926) (lf 10134610055) (lf 10134610055)) (node (lf 12685090981) (lf 1117002666804314156) (lf 12685090981) (lf 12685090981)) (node (lf 1007709) (lf 6936714443421567451156) (lf 1007709) (lf 1007709)) (lf 113643749955258445950812216)) (node (node (lf 10268893331) (lf 1008916280780783688) (lf 10268893331) (lf 10268893331)) (node (lf 7010609527555859234970) (lf 8855392018564662329398) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 7231916401692590342182) (lf 7852597349) (lf 7852597349)) (lf 70926889525345)) (node (node (lf 10846928735012479320070) (lf 8855220865286147522584) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503794375) (lf 9298167932724164952142) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 8560226095687728234544) (lf 16040943819) (lf 16040943819)) (lf 3195187)) (node (node (lf 61026184060971) (lf 7379517371482252951582) (lf 61026184060971) (lf 61026184060971)) (node (lf 123709085573321) (lf 6494001586253917896712) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363565) (lf 9445795929609149972560) (lf 141303419363565) (lf 141303419363565)) (lf 3228009))) (node (node (node (lf 13490004103) (lf 109962102112300) (lf 13490004103) (lf 13490004103)) (node (lf 31339772796967) (lf 1080987063388209196) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 8707745989688981749780) (lf 1810525) (lf 1810525)) (lf 8255266875)) (node (node (lf 5973155865) (lf 1008919579315667022) (lf 5973155865) (lf 5973155865)) (node (lf 4228341815) (lf 1080966172667117626) (lf 4228341815) (lf 4228341815)) (node (lf 16443547845) (lf 9445525692740786323498) (lf 16443547845) (lf 16443547845)) (lf 141303956250849)) (node (node (lf 11879637129) (lf 8855274908481676066840) (lf 11879637129) (lf 11879637129)) (node (lf 114912455598217) (lf 950352989393338382) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135039063399416036) (lf 7674692312553558081592) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3522881)) (node (node (lf 131403519221931) (lf 8855337962174994251806) (lf 131403519221931) (lf 131403519221931)) (node (lf 1744981) (lf 8781442887394336833544) (lf 1744981) (lf 1744981)) (lf 141303419117745) (lf 3506545))) (node (node (node (lf 113811198697607) (lf 107214061273134) (lf 113811198697607) (lf 113811198697607)) (node (lf 1515577) (lf 8265042160611307880494) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 6936768495413189017636) (lf 1843297) (lf 1843297)) (lf 114852675792889672658288700)) (node (node (lf 1548437) (lf 1117024662070427760) (lf 1548437) (lf 1548437)) (node (lf 860289795624386718) (lf 1008916274136842312) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108807751488355205487820872) (lf 8560172049193664806954) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293449)) (node (node (lf 1044936280432230564) (lf 7822347312344609701912) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12249124497688531386436) (lf 1062965521945559082) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175194287) (lf 9445588753031174275132) (lf 16175194287) (lf 16175194287)) (lf 3490125)) (node (node (lf 8781442908838841073806) (lf 8855446048566051340318) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 2023641) (lf 8781532959386884407304) (lf 2023641) (lf 2023641)) (lf 136905641320661) (lf 3391869)))) (node (node (node (node (lf 1409359877) (lf 83567984533528) (lf 1409359877) (lf 1409359877)) (node (lf 12550824083) (lf 1135007169977434156) (lf 12550824083) (lf 12550824083)) (node (lf 15101272277) (lf 8560136005003482988558) (lf 15101272277) (lf 15101272277)) (lf 16712130743)) (node (node (lf 1243039678253408260) (lf 1008908582051905594) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 94902964506261946789871642) (lf 7600959378354602573878) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876131) (lf 8707800041680603316260) (lf 1876131) (lf 1876131)) (lf 17248936127)) (node (node (lf 417827) (lf 927825091356885016) (lf 417827) (lf 417827)) (node (lf 55531042054213) (lf 1008922871206674508) (lf 55531042054213) (lf 55531042054213)) (node (lf 9150666052579048063176) (lf 7231970450385677025328) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3309863)) (node (node (lf 59926672416811) (lf 927828389891768350) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523156041) (lf 6272559592575707807752) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695729) (lf 8560226103384309628990) (lf 62129722695729) (lf 62129722695729)) (lf 3490139))) (node (node (node (lf 7305658333200028598407) (lf 900827138461597726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443187365) (lf 131948912148524) (lf 16443187365) (lf 16443187365)) (node (lf 104576584825608356753915930) (lf 7674611227969055965204) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141303956283625)) (node (node (lf 10671546515) (lf 1135017070347386952) (lf 10671546515) (lf 10671546515)) (node (lf 9224218816401005428890) (lf 9298167919530025418806) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7315693637) (lf 8707709970787567370278) (lf 7315693637) (lf 7315693637)) (lf 8658034801)) (node (node (lf 12282355879) (lf 7379517368183718068248) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 9298167936022699835476) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 9445669811227397324848) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506487)) (node (node (lf 61026184060943) (lf 9297978755151535980574) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206735) (lf 6789167505832317108232) (lf 15101206735) (lf 15101206735)) (node (lf 132507192074449) (lf 9003074085033454960744) (lf 132507192074449) (lf 132507192074449)) (lf 3391851))) (node (node (node (lf 13490135177) (lf 116561319460908) (lf 13490135177) (lf 13490135177)) (node (lf 65424767508519) (lf 1135039055815114796) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820749) (lf 6494019616045590200356) (lf 6241820749) (lf 6241820749)) (lf 16980598971)) (node (node (lf 7969822186296669536392) (lf 1008922877850550356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228309023) (lf 9150512904345811009594) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 9002839863767970807850) (lf 7047274535) (lf 7047274535)) (lf 3219847)) (node (node (lf 15637733513) (lf 7600959361861928157208) (lf 15637733513) (lf 15637733513)) (node (lf 8560226109437932765320) (lf 950362886474530852) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 138554371817700) (lf 9002857885863061717048) (lf 138554371817700) (lf 138554371817700)) (lf 3227973)) (node (node (lf 105015105904807) (lf 1008893184392658974) (lf 105015105904807) (lf 105015105904807)) (node (lf 102762974726248130400632852) (lf 8707691939896383438856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445818464106941382832) (lf 3309941))) (node (node (node (lf 1712271) (lf 1080971124630487086) (lf 1712271) (lf 1712271)) (node (lf 8120639513) (lf 8265069182209072152622) (lf 8120639513) (lf 8120639513)) (node (lf 141302345441489) (lf 8560081973902582349860) (lf 141302345441489) (lf 141302345441489)) (lf 141304224768245)) (node (node (lf 1302559) (lf 711652306961285144) (lf 1302559) (lf 1302559)) (node (lf 516145) (lf 7822347338732888768584) (lf 516145) (lf 516145)) (node (lf 13282196226605860044872) (lf 8707800044979138199594) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3178773)) (node (node (lf 1044936280432214152) (lf 9298086838244058185752) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535523139599) (lf 950373882396278832) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911023) (lf 8781532987974186729532) (lf 16040911023) (lf 16040911023)) (lf 3457359)) (node (node (lf 3288719405) (lf 9298239963929923944478) (lf 3288719405) (lf 3288719405)) (node (lf 1728663) (lf 9002947931467330224136) (lf 1728663) (lf 1728663)) (lf 139104933028069) (lf 3506557))))) (node (node (node (node (node (lf 155653) (lf 89620398571544) (lf 155653) (lf 155653)) (node (lf 16174686383) (lf 95662612267052) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 6936714440123032567822) (lf 1777753) (lf 1777753)) (lf 16980549861)) (node (node (lf 14027202697) (lf 900819991971561526) (lf 14027202697) (lf 14027202697)) (node (lf 12416639129) (lf 9150593962542034059310) (lf 12416639129) (lf 12416639129)) (node (lf 140752589619408) (lf 7231970443788607258660) (lf 140752589619408) (lf 140752589619408)) (lf 141304224653501)) (node (node (lf 104464276209806) (lf 7600770210677578252312) (lf 104464276209806) (lf 104464276209806)) (node (lf 466993) (lf 8265096218100487585864) (lf 466993) (lf 466993)) (node (lf 136904835915977) (lf 8781713122063677227050) (lf 136904835915977) (lf 136904835915977)) (lf 3473695)) (node (node (lf 90068884478223274941366282) (lf 8855446045267516456984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465358) (lf 1044951124644003900) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084202605) (lf 9002947960054632546364) (lf 70926084202605) (lf 70926084202605)) (lf 3375445))) (node (node (node (lf 4630814725) (lf 1008913529116033048) (lf 4630814725) (lf 4630814725)) (node (lf 12416606373) (lf 1080966172666970156) (lf 12416606373) (lf 12416606373)) (node (lf 16711950553) (lf 8560226076996030562318) (lf 16711950553) (lf 16711950553)) (lf 2039929)) (node (node (lf 1253525) (lf 1135014320964337722) (lf 1253525) (lf 1253525)) (node (lf 105016045559979) (lf 9298059833138968330294) (lf 105016045559979) (lf 105016045559979)) (node (lf 1925315) (lf 8781713118765142343716) (lf 1925315) (lf 1925315)) (lf 140754267521214)) (node (node (lf 1351717) (lf 1134990677302935576) (lf 1351717) (lf 1351717)) (node (lf 116561655931074) (lf 1117015860944044108) (lf 116561655931074) (lf 116561655931074)) (node (lf 7181262891) (lf 9002857881465015205936) (lf 7181262891) (lf 7181262891)) (lf 3391789)) (node (node (lf 59926672416805) (lf 1134993975837818910) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192783) (lf 6272631650169745866760) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084153393) (lf 9445777908613570691140) (lf 70926084153393) (lf 70926084153393)) (lf 3473761))) (node (node (node (lf 9740205143286557491204) (lf 954870333990141982) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16443023509) (lf 1080977167783411756) (lf 16443023509) (lf 16443023509)) (node (lf 1728715) (lf 8560081965106489327636) (lf 1728715) (lf 1728715)) (lf 9445854497302812360888)) (node (node (lf 6715326495144419672198) (lf 123158389325900) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 68723570860077) (lf 7822320309438543102010) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906709733) (lf 6936768498711723900970) (lf 15906709733) (lf 15906709733)) (lf 17249050849)) (node (node (lf 15503515783) (lf 9150404799263056248856) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745221) (lf 9298276029010826690656) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930605) (lf 9003074054247129382960) (lf 68727060930605) (lf 68727060930605)) (lf 3522875)) (node (node (lf 34637770711055) (lf 8855274911780210950174) (lf 34637770711055) (lf 34637770711055)) (node (lf 16175079633) (lf 8707628889501600137224) (lf 16175079633) (lf 16175079633)) (node (lf 132507057856721) (lf 9445831974898843418734) (lf 132507057856721) (lf 132507057856721)) (lf 3285391))) (node (node (node (lf 9961593105864873598982) (lf 131954482479148) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 105015642742935) (lf 8264961095818015064110) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843421) (lf 7674611236765148987428) (lf 1843421) (lf 1843421)) (lf 16846250171)) (node (node (lf 1269907) (lf 1080987068958376032) (lf 1269907) (lf 1269907)) (node (lf 12819325111) (lf 9150593969139103825978) (lf 12819325111) (lf 12819325111)) (node (lf 15638257831) (lf 8560136020396645777450) (lf 15638257831) (lf 15638257831)) (lf 3449251)) (node (node (lf 15637880997) (lf 9298059816646293913624) (lf 15637880997) (lf 15637880997)) (node (lf 5302231115) (lf 950357389318963242) (lf 5302231115) (lf 5302231115)) (node (lf 13503521126143666995278) (lf 8707800052675719594040) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3424585)) (node (node (lf 131403384971407) (lf 8855364983772758523934) (lf 131403384971407) (lf 131403384971407)) (node (lf 9002984002601856041108) (lf 8781496930589865377800) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2007157) (lf 3449251)))) (node (node (node (node (lf 548871) (lf 819744752580083736) (lf 548871) (lf 548871)) (node (lf 11289668611578869858322) (lf 1080959575597105196) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5973385241) (lf 6936741461720796839950) (lf 5973385241) (lf 5973385241)) (lf 2023543)) (node (node (lf 12013707411) (lf 954870335600754742) (lf 12013707411) (lf 12013707411)) (node (lf 2039993) (lf 9298276001523035996206) (lf 2039993) (lf 2039993)) (node (lf 942183) (lf 8781496945983028166692) (lf 942183) (lf 942183)) (lf 9445872513899808129212)) (node (node (lf 6509813785) (lf 9150296712871999160344) (lf 6509813785) (lf 6509813785)) (node (lf 11806492702015303909424) (lf 9298167929425630068808) (lf 11806492702015303909424) (lf 11806492702015303909424)) (node (lf 136904835899593) (lf 8560090987698906873904) (lf 136904835899593) (lf 136904835899593)) (lf 3195173)) (node (node (lf 102266259726498) (lf 9298239960631389061144) (lf 102266259726498) (lf 102266259726498)) (node (lf 131405532717199) (lf 1062965524495695952) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856913489) (lf 9445777904215524180028) (lf 62129856913489) (lf 62129856913489)) (lf 3490133))) (node (node (node (lf 2617368583) (lf 1135014318682636312) (lf 2617368583) (lf 2617368583)) (node (lf 16443220147) (lf 954873077803057196) (lf 16443220147) (lf 16443220147)) (node (lf 16711884953) (lf 8781695092272004923406) (lf 16711884953) (lf 16711884953)) (lf 70926621024313)) (node (node (lf 1237015) (lf 954873083104755784) (lf 1237015) (lf 1237015)) (node (lf 138001528610987) (lf 1135007169977614390) (lf 138001528610987) (lf 138001528610987)) (node (lf 1597603) (lf 9445498668943998795814) (lf 1597603) (lf 1597603)) (lf 70926889590897)) (node (node (lf 1876133) (lf 783709903146827800) (lf 1876133) (lf 1876133)) (node (lf 1630279) (lf 1135043453861691468) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 8560172052492199690288) (lf 15906726091) (lf 15906726091)) (lf 3211569)) (node (node (lf 1433647) (lf 8264925058224903012382) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 7674584199774221926408) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225898279995991730552880) (lf 8781695128555888640080) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3260771))) (node (node (node (lf 1122439) (lf 1116999920575774750) (lf 1122439) (lf 1122439)) (node (lf 1098981675118133396) (lf 1080980466318344236) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1663131) (lf 7674692292762348781588) (lf 1663131) (lf 1663131)) (lf 9445854496202495295672)) (node (node (lf 3825410069) (lf 138551552344140) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 9298059835337991585850) (lf 16980091067) (lf 16980091067)) (node (lf 16443613413) (lf 8560081977201117233194) (lf 16443613413) (lf 16443613413)) (lf 141304224751857)) (node (node (lf 11208532105) (lf 7600896311467144855576) (lf 11208532105) (lf 11208532105)) (node (lf 99135164195684672269221896) (lf 936823494854443016) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 110016824881924623227781164) (lf 9445777898717966041138) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3440961)) (node (node (lf 97318524510375) (lf 7600959365160463040542) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728707) (lf 7674638242969750470664) (lf 1728707) (lf 1728707)) (lf 132507057660081) (lf 3441009))) (node (node (node (lf 11745353871) (lf 138551552344108) (lf 11745353871) (lf 11745353871)) (node (lf 9076653869361651925142) (lf 8264979110216524578862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 9445498667844487168036) (lf 794719) (lf 794719)) (lf 68727329366077)) (node (node (lf 12550627475) (lf 1135030262339436640) (lf 12550627475) (lf 12550627475)) (node (lf 12819292335) (lf 9298276008120105762874) (lf 12819292335) (lf 12819292335)) (node (lf 9076870068535266164902) (lf 9445579735936314867754) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211529)) (node (node (lf 15637815433) (lf 1080947480969445400) (lf 15637815433) (lf 15637815433)) (node (lf 59929625468997) (lf 950367284923760682) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 9445795916415010439224) (lf 16175194347) (lf 16175194347)) (lf 3391821)) (node (node (lf 131404458745999) (lf 8855392005370522796062) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511432038938879508502) (lf 8560145008904202862600) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13724936101522781798484) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 900827138058944536) (lf 1597575) (lf 1597575)) (node (lf 12550856883) (lf 100060658843692) (lf 12550856883) (lf 12550856883)) (node (lf 8120901705) (lf 8781442890692871716878) (lf 8120901705) (lf 8120901705)) (lf 16712130803)) (node (node (lf 1243006692703223812) (lf 900827140340645946) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638710399027) (lf 8855274924974350483510) (lf 34638710399027) (lf 34638710399027)) (node (lf 1925349) (lf 8560172045895129923620) (lf 1925349) (lf 1925349)) (lf 17249034431)) (node (node (lf 303139) (lf 837753097467297816) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 954876376337989708) (lf 1663171) (lf 1663171)) (node (lf 16712081641) (lf 8781478938181588418608) (lf 16712081641) (lf 16712081641)) (lf 3162407)) (node (node (lf 1053944579064422562) (lf 837756396002181150) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071971074416623758) (lf 6936615357632695353352) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129856716849) (lf 9445804925813288452156) (lf 62129856716849) (lf 62129856716849)) (lf 3490135))) (node (node (node (lf 11208351879) (lf 878301993499017246) (lf 11208351879) (lf 11208351879)) (node (lf 12685090965) (lf 1135017065582231596) (lf 12685090965) (lf 12685090965)) (node (lf 761883) (lf 6494019607249497178132) (lf 761883) (lf 761883)) (lf 113643749955258445145505848)) (node (node (lf 10671562903) (lf 1080973872671359048) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029098) (lf 9150539923744552026166) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 7231970444888118886438) (lf 7047258181) (lf 7047258181)) (lf 8658067569)) (node (node (lf 10847144912193109418018) (lf 9150368770466037219352) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13490512007) (lf 9298239990318203011150) (lf 13490512007) (lf 13490512007)) (node (lf 16040943787) (lf 8707800048277673082928) (lf 16040943787) (lf 16040943787)) (lf 3227955)) (node (node (lf 34637904994343) (lf 7822239229252087496734) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595529) (lf 6936723444023752441864) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 9445804936808404729936) (lf 132507192107217) (lf 132507192107217)) (lf 3260777))) (node (node (node (lf 1253513) (lf 109964249595948) (lf 1253513) (lf 1253513)) (node (lf 65424767508531) (lf 1117015860944044076) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510321749) (lf 9445777882225291624468) (lf 6510321749) (lf 6510321749)) (lf 2072827)) (node (node (lf 828746454143238280) (lf 1117005970372755534) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228341807) (lf 1116994970222952506) (lf 4228341807) (lf 4228341807)) (node (lf 16443547813) (lf 6936804527508742930474) (lf 16443547813) (lf 16443547813)) (lf 1157563659344281824)) (node (node (lf 15637815463) (lf 9150422813661565763608) (lf 15637815463) (lf 15637815463)) (node (lf 128106595131529) (lf 950352989795991572) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135039063399416036) (lf 8560136028093227171896) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3547567)) (node (node (lf 105015240155303) (lf 9150485867354883948574) (lf 105015240155303) (lf 105015240155303)) (node (lf 64327135043605) (lf 7674647250169005228040) (lf 64327135043605) (lf 64327135043605)) (lf 9445818464107210014896) (lf 3178869))) (node (node (node (lf 927837191354310790) (lf 954870335063883822) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825655833) (lf 9298059828740921819182) (lf 3825655833) (lf 3825655833)) (node (lf 8657838161) (lf 7010555471708161441828) (lf 8657838161) (lf 8657838161)) (lf 114852675792889672121417788)) (node (node (lf 1810581) (lf 1135039058432458864) (lf 1810581) (lf 1810581)) (node (lf 516157) (lf 1080973869248512072) (lf 516157) (lf 516157)) (node (lf 13282196226605860044900) (lf 8707746001783609655338) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3326217)) (node (node (lf 1044931881714614408) (lf 8265069170114444247064) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12249124504285802504266) (lf 1098994318964588586) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507191861423) (lf 7674728343549600366652) (lf 132507191861423) (lf 132507191861423)) (lf 3359055)) (node (node (lf 8781505959783715651726) (lf 9150593953745941037086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777815) (lf 8560226073697495678984) (lf 1777815) (lf 1777815)) (lf 16712114419) (lf 3416479)))) (node (node (node (node (lf 2483101701) (lf 107212584878104) (lf 2483101701) (lf 2483101701)) (node (lf 16308986035) (lf 900822184887795756) (lf 16308986035) (lf 16308986035)) (node (lf 14564368585) (lf 8707709957593427836942) (lf 14564368585) (lf 14564368585)) (lf 2023667)) (node (node (lf 10268876947) (lf 1008913531397734458) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550665770) (lf 7822320307239519846454) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925351) (lf 9445669804630327558180) (lf 1925351) (lf 1925351)) (lf 16846282943)) (node (node (lf 1351843) (lf 954846689523761176) (lf 1351843) (lf 1351843)) (node (lf 46734143692805) (lf 1080980466318344268) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925227) (lf 7674692308155511570480) (lf 1925227) (lf 1925227)) (lf 3326247)) (node (node (lf 33538124898341) (lf 954849988058644510) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412365) (lf 6493920521460625080328) (lf 53331750412365) (lf 53331750412365)) (node (lf 70926084186193) (lf 8707800055974254477374) (lf 70926084186193) (lf 70926084186193)) (lf 3318163))) (node (node (node (lf 1122313) (lf 89620801486878) (lf 1122313) (lf 1122313)) (node (lf 16443187349) (lf 136347495530540) (lf 16443187349) (lf 16443187349)) (node (lf 1810643) (lf 9445498659048394145812) (lf 1810643) (lf 1810643)) (lf 136905641238745)) (node (node (lf 12282159251) (lf 113262784528460) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 9150666024534118629430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 8781496947082539794470) (lf 7315693605) (lf 7315693605)) (lf 8658034785)) (node (node (lf 11745419399) (lf 819738700165857304) (lf 11745419399) (lf 11745419399)) (node (lf 57729259987013) (lf 9298239993616737894484) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 8707908134668730171440) (lf 1941613) (lf 1941613)) (lf 3178809)) (node (node (lf 34637770743847) (lf 7379535385880762466334) (lf 34637770743847) (lf 34637770743847)) (node (lf 16174948559) (lf 6936741458422261956616) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074417) (lf 9003083092232709718120) (lf 132507192074417) (lf 132507192074417)) (lf 3178861))) (node (node (node (lf 2885804043) (lf 123156241842220) (lf 2885804043) (lf 2885804043)) (node (lf 34638307680295) (lf 1135043453861691436) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389369941) (lf 6789167521225479897124) (lf 8389369941) (lf 8389369941)) (lf 2056435)) (node (node (lf 972878684850667656) (lf 1080980471888609364) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228243487) (lf 8265096210403906191418) (lf 4228243487) (lf 4228243487)) (node (lf 7449927719) (lf 9445561721537805353002) (lf 7449927719) (lf 7449927719)) (lf 3252619)) (node (node (lf 12416589989) (lf 7822320290746845429784) (lf 12416589989) (lf 12416589989)) (node (lf 8560262138234951729288) (lf 950373881590972452) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 138554573168868) (lf 9445579743632896262200) (lf 138554573168868) (lf 138554573168868)) (lf 3260741)) (node (node (lf 96218744414351) (lf 1080950779504328734) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 7231970428395444469768) (lf 134704470204565) (lf 134704470204565)) (lf 9445818463007429755056) (lf 3252619))) (node (node (node (lf 11879440521) (lf 1116988376039227438) (lf 11879440521) (lf 11879440521)) (node (lf 1405189058262908952) (lf 8265096203806836424750) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1153045214430691536) (lf 8707655926492527198244) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 141304224768237)) (node (node (lf 86441664369572064459407374) (lf 6420178589958019465240) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094107697) (lf 8265069196502723313736) (lf 4094107697) (lf 4094107697)) (node (lf 13282196226605860028488) (lf 8781587021274110623786) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3195157)) (node (node (lf 1400875) (lf 8265096191712208519192) (lf 1400875) (lf 1400875)) (node (lf 61028331806735) (lf 1062965522348212272) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040714415) (lf 9445615774628938547260) (lf 16040714415) (lf 16040714415)) (lf 3490127)) (node (node (lf 7583703087) (lf 9298275992726942973982) (lf 7583703087) (lf 7583703087)) (node (lf 2023623) (lf 9445669789237164769288) (lf 2023623) (lf 2023623)) (lf 16980582645) (lf 3539325))))) (node (node (node (node (node (lf 286725) (lf 107212584615960) (lf 286725) (lf 286725)) (node (lf 1974449) (lf 927837185984806956) (lf 1974449) (lf 1974449)) (node (lf 6510288981) (lf 8560027918612425900046) (lf 6510288981) (lf 6510288981)) (lf 16980549845)) (node (node (lf 114361021612168) (lf 900827140072210486) (lf 114361021612168) (lf 114361021612168)) (node (lf 16711622839) (lf 9298167915131978907694) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 7674692301558441803812) (lf 843877) (lf 843877)) (lf 9445872513900345131228)) (node (node (lf 104464276177038) (lf 7822131139562495524888) (lf 104464276177038) (lf 104464276177038)) (node (lf 8657510449) (lf 8855392028460266979400) (lf 8657510449) (lf 8657510449)) (node (lf 16712016103) (lf 9003074050948594499626) (lf 16712016103) (lf 16712016103)) (lf 3522847)) (node (node (lf 90068884532266470469812234) (lf 9150593950447406153752) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929432590) (lf 1062965523153518652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946257) (lf 9445669817824467091516) (lf 62129856946257) (lf 62129856946257)) (lf 3391829))) (node (node (node (lf 1105927) (lf 1080953530968047640) (lf 1105927) (lf 1105927)) (node (lf 16443187379) (lf 1116994970222805036) (lf 16443187379) (lf 16443187379)) (node (lf 15101272217) (lf 8707800029585975410702) (lf 15101272217) (lf 15101272217)) (lf 66528440393833)) (node (node (lf 14295441557) (lf 109964249628744) (lf 14295441557) (lf 14295441557)) (node (lf 103916399648939) (lf 1008906378532192310) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925283) (lf 9445795905419894161444) (lf 1925283) (lf 1925283)) (lf 140753999085758)) (node (node (lf 1315106069726666786) (lf 6715398552731947221016) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 125357748953282) (lf 1135030259721961548) (lf 125357748953282) (lf 125357748953282)) (node (lf 109412288176133265261412394) (lf 9445579739234849751088) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3457325)) (node (node (lf 59927477755949) (lf 6715398556030482104350) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750395977) (lf 6493992579054663139336) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 9445795923012080205892) (lf 62129454063665) (lf 62129454063665)) (lf 3490145))) (node (node (node (lf 1188989885655097350) (lf 1008895937332641822) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 846777896962130068) (lf 1117005965339246636) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 2056403) (lf 8707655917696434176020) (lf 2056403) (lf 2056403)) (lf 9445854497302812229816)) (node (node (lf 1253401) (lf 131954482479180) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 8265042167208377647162) (lf 8389107757) (lf 8389107757)) (node (lf 16443580645) (lf 7010555475006696325162) (lf 16443580645) (lf 16443580645)) (lf 17249018097)) (node (node (lf 8486322024707295297670) (lf 9297978751853001097240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 9298276037806919712880) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 9445795912016963928112) (lf 62129722466349) (lf 62129722466349)) (lf 3350935)) (node (node (lf 61027123585063) (lf 9150422816960100646942) (lf 61027123585063) (lf 61027123585063)) (node (lf 1080987069898670280) (lf 9445498652451324379144) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507057856689) (lf 3342703))) (node (node (node (lf 10671480967) (lf 136350381572140) (lf 10671480967) (lf 10671480967)) (node (lf 135802505322663) (lf 9150404811357684154414) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353237) (lf 8560054952304818077732) (lf 16980353237) (lf 16980353237)) (lf 2072701)) (node (node (lf 1532059) (lf 1117015863829921888) (lf 1532059) (lf 1532059)) (node (lf 105015911243935) (lf 9298167921729048674362) (lf 105015911243935) (lf 105015911243935)) (node (lf 16040911015) (lf 8707709972986590625834) (lf 16040911015) (lf 16040911015)) (lf 3514795)) (node (node (lf 15637717129) (lf 927825091357147160) (lf 15637717129) (lf 15637717129)) (node (lf 15772278987) (lf 950360687853895722) (lf 15772278987) (lf 15772278987)) (node (lf 13503521126143666995246) (lf 9445669815625443835960) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3457353)) (node (node (lf 105015105872015) (lf 9150512888952648220702) (lf 105015105872015) (lf 105015105872015)) (node (lf 9003002017000365523092) (lf 9445579717244617195528) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727597867093) (lf 3473785)))) (node (node (node (node (lf 155659) (lf 878301993096364056) (lf 155659) (lf 155659)) (node (lf 11289920815357227327522) (lf 1116988373152940076) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510288969) (lf 8707628892800135020558) (lf 6510288969) (lf 6510288969)) (lf 8121147507)) (node (node (lf 12013723795) (lf 1008913531129298998) (lf 12013723795) (lf 12013723795)) (node (lf 16711622809) (lf 7379535399074901999670) (lf 16711622809) (lf 16711622809)) (node (lf 942187) (lf 9002857874867945439268) (lf 942187) (lf 942187)) (lf 9335178535360133824700)) (node (node (lf 794655) (lf 9297870665461944008728) (lf 794655) (lf 794655)) (node (lf 565315) (lf 9150666034429723279432) (lf 565315) (lf 565315)) (node (lf 16712016101) (lf 6936804530807277813808) (lf 16712016101) (lf 16712016101)) (lf 3260709)) (node (node (lf 1053944579064422562) (lf 9298275989428408090648) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071971074416656582) (lf 1153037517043269712) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856913457) (lf 8781713131959281877052) (lf 62129856913457) (lf 62129856913457)) (lf 3359063))) (node (node (node (lf 9597689991) (lf 107212987269150) (lf 9597689991) (lf 9597689991)) (node (lf 12013838485) (lf 1008916274136809516) (lf 12013838485) (lf 12013838485)) (node (lf 9150593986187708924056) (lf 6272631656766815633428) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 113643749955258445950943320)) (node (node (lf 3691192343) (lf 954873085252239432) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 9298086854736732602422) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 6789194543922755797030) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 70926889590881)) (node (node (lf 1368103) (lf 7822203197156533583896) (lf 1368103) (lf 1368103)) (node (lf 5302198343) (lf 8855446074954330406990) (lf 5302198343) (lf 5302198343)) (node (lf 15906726059) (lf 8707746005082144538672) (lf 15906726059) (lf 15906726059)) (lf 3244337)) (node (node (lf 26941189349415) (lf 9297942726354516951070) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396716465226540220488) (lf 8560027915313891016712) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 111225898279994892218925104) (lf 9445777915210640457808) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3178857))) (node (node (node (lf 13490004103) (lf 1134996726899245086) (lf 13490004103) (lf 13490004103)) (node (lf 1098981675520786580) (lf 1117009263874179116) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 2056347) (lf 8707709960891962720276) (lf 2056347) (lf 2056347)) (lf 2056315)) (node (node (lf 31337759285257) (lf 954876383787122766) (lf 31337759285257) (lf 31337759285257)) (node (lf 2072765) (lf 954865381221695546) (lf 2072765) (lf 2072765)) (node (lf 15906676933) (lf 8707655929791062081578) (lf 15906676933) (lf 15906676933)) (lf 141304224751841)) (node (node (lf 15637733541) (lf 7822257240352062128152) (lf 15637733541) (lf 15637733541)) (node (lf 99135754527527676485861384) (lf 950373879711924232) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139104396091627) (lf 7010609525898806263864) (lf 139104396091627) (lf 139104396091627)) (lf 3473729)) (node (node (lf 105015240155307) (lf 7822320294045380313118) (lf 105015240155307) (lf 105015240155307)) (node (lf 1990867) (lf 8560081958509419560968) (lf 1990867) (lf 1990867)) (lf 141303419314385) (lf 3457393))) (node (node (node (lf 13892837519) (lf 900815593925050414) (lf 13892837519) (lf 13892837519)) (node (lf 9076626847213796245654) (lf 9150422825756193669166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778319) (lf 6567833613938326896676) (lf 778319) (lf 778319)) (lf 114852675792889672658419804)) (node (node (lf 1269909) (lf 1135030259721961539) (lf 1269909) (lf 1269909)) (node (lf 12819292319) (lf 927851479636213832) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 8707718980185845383210) (lf 1908841) (lf 1908841)) (lf 3227913)) (node (node (lf 15637880969) (lf 1116976278525280280) (lf 15637880969) (lf 15637880969)) (node (lf 100344827939109294114947140) (lf 950373881993625642) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194343) (lf 7231979464182001549372) (lf 16175194343) (lf 16175194343)) (lf 3440973)) (node (node (lf 7010555477762724118670) (lf 9150539910550412492830) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777875) (lf 7674728314962298044424) (lf 1777875) (lf 1777875)) (lf 13724936103172250566740) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 83567984271384) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 1008906378532012076) (lf 12282388627) (lf 12282388627)) (node (lf 5973286937) (lf 7231970431693979353102) (lf 5973286937) (lf 5973286937)) (lf 2040055)) (node (node (lf 10182981044251920580612) (lf 927848738104918074) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638710399019) (lf 9150422830154240180278) (lf 34638710399019) (lf 34638710399019)) (node (lf 1990885) (lf 8707745998485074772004) (lf 1990885) (lf 1990885)) (lf 17249001711)) (node (node (lf 319523) (lf 900803493190008856) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 1008919572671742028) (lf 1613893) (lf 1613893)) (node (lf 16175145161) (lf 9445561724836340236336) (lf 16175145161) (lf 16175145161)) (lf 3211559)) (node (node (lf 26941055131685) (lf 900806791724892190) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071970524325265550) (lf 7674485120582419595272) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 70926084186217) (lf 9445831947411052724284) (lf 70926084186217) (lf 70926084186217)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 878304192522305566) (lf 13355835527) (lf 13355835527)) (node (lf 16443220153) (lf 113254932774956) (lf 16443220153) (lf 16443220153)) (node (lf 1007691) (lf 6789167512429386874900) (lf 1007691) (lf 1007691)) (lf 113643749955257345633878072)) (node (node (lf 10268893319) (lf 1080973874818842696) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 8855446061760190873654) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258149) (lf 7674692302657953431590) (lf 7047258149) (lf 7047258149)) (lf 8658067553)) (node (node (lf 10847144907794593103878) (lf 9297942723055982067736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893165191) (lf 9298276019115222040654) (lf 13893165191) (lf 13893165191)) (node (lf 16846250155) (lf 8781587024572645507120) (lf 16846250155) (lf 16846250155)) (lf 3277107)) (node (node (lf 26941189316623) (lf 8264961087021922041886) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448521) (lf 7674593206973476683784) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107185) (lf 9445831958406169002064) (lf 132507192107185) (lf 132507192107185)) (lf 3309929))) (node (node (node (lf 13490135177) (lf 13086851116) (lf 13490135177) (lf 13490135177)) (node (lf 34638441930791) (lf 1135030259721961516) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510321741) (lf 6494001601647080685604) (lf 6510321741) (lf 6510321741)) (lf 16980599027)) (node (node (lf 972861642219094152) (lf 1135020368882270286) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228341791) (lf 1135009369000869946) (lf 4228341791) (lf 4228341791)) (node (lf 15369543845) (lf 8560118005998136262698) (lf 15369543845) (lf 15369543845)) (lf 3162371)) (node (node (lf 12416508041) (lf 9297996766251510611992) (lf 12416508041) (lf 12416508041)) (node (lf 8560262142083443769540) (lf 950352990869733412) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131957302051044) (lf 8707709980683172020280) (lf 131957302051044) (lf 131957302051044)) (lf 3178821)) (node (node (lf 131403519221927) (lf 9298059819944828796958) (lf 131403519221927) (lf 131403519221927)) (node (lf 102762974726248130400632900) (lf 6936804508817045258248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8892402629997261095088) (lf 3195253))) (node (node (node (lf 1171593) (lf 1008901984982138926) (lf 1171593) (lf 1171593)) (node (lf 8120639543) (lf 954858784151928878) (lf 8120639543) (lf 8120639543)) (node (lf 106390194929471084095537232) (lf 7231916400593078714404) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 114852565098911132447113276)) (node (node (lf 1810621) (lf 1135039060579942512) (lf 1810621) (lf 1810621)) (node (lf 4228325425) (lf 1117002666804346952) (lf 4228325425) (lf 4228325425)) (node (lf 13282160193960349040712) (lf 9445615764733333897258) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244303)) (node (node (lf 1044936279761125512) (lf 8855364980474223640600) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12249124504285802504260) (lf 1153037514493132842) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040943823) (lf 8560172059089269456956) (lf 16040943823) (lf 16040943823)) (lf 3408207)) (node (node (lf 8781505959783715618958) (lf 9298167906335885885470) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728711) (lf 8707800026287440527368) (lf 1728711) (lf 1728711)) (lf 139104664576213) (lf 3441021)))) (node (node (node (node (lf 4630585349) (lf 927848735823216664) (lf 4630585349) (lf 4630585349)) (node (lf 16308920467) (lf 102259682132012) (lf 16308920467) (lf 16308920467)) (node (lf 16711885013) (lf 8781496933888400261134) (lf 16711885013) (lf 16711885013)) (lf 16577880247)) (node (node (lf 10268876947) (lf 1080971125435793466) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550665754) (lf 8265042165009354391606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 8707908128071660404772) (lf 1990887) (lf 1990887)) (lf 16577847487)) (node (node (lf 1368227) (lf 1008889885857513496) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 1117009263874179148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976939) (lf 8560136023695180660784) (lf 7449976939) (lf 7449976939)) (lf 3162411)) (node (node (lf 59926403964965) (lf 1008893184392396830) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434573) (lf 6936642379230459625480) (lf 62127843434573) (lf 62127843434573)) (node (lf 70926084186161) (lf 8560226106682844512324) (lf 70926084186161) (lf 70926084186161)) (lf 3375457))) (node (node (node (lf 1188963496369373188) (lf 107212987531294) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12684927125) (lf 138546787221548) (lf 12684927125) (lf 12684927125)) (node (lf 1810635) (lf 6789194534027151147028) (lf 1810635) (lf 1810635)) (lf 136905641238713)) (node (node (lf 10671546503) (lf 116559171977292) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 9298239977124063477814) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 9445579733737291612198) (lf 7852564549) (lf 7852564549)) (lf 8657969249)) (node (node (lf 15503581351) (lf 7822239225953552613400) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874311) (lf 9298276022413756923988) (lf 57729796874311) (lf 57729796874311)) (node (lf 59930564993069) (lf 8781695110963702595632) (lf 59930564993069) (lf 59930564993069)) (lf 3211577)) (node (node (lf 25841409253391) (lf 837756397210255390) (lf 25841409253391) (lf 25841409253391)) (node (lf 132506252353737) (lf 7231889363602151653384) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363537) (lf 9445831971600308535400) (lf 141303419363537) (lf 141303419363537)) (lf 3342701))) (node (node (node (lf 1171471) (lf 123158389325868) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 6863008546213539004462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369933) (lf 6936741473815424745508) (lf 8389369933) (lf 8389369933)) (lf 2056427)) (node (node (lf 972878684850651272) (lf 1117009268907638868) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 34638576148511) (lf 8855392020763685584954) (lf 34638576148511) (lf 34638576148511)) (node (lf 16040927463) (lf 7010609518202224869418) (lf 16040927463) (lf 16040927463)) (lf 3285391)) (node (node (lf 11879620745) (lf 8265042148516679974936) (lf 11879620745) (lf 11879620745)) (node (lf 8560262142083443769480) (lf 1062965521542905892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1957999) (lf 8707718987882426777656) (lf 1957999) (lf 1957999)) (lf 3342661)) (node (node (lf 131403384971431) (lf 1116979577060163614) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834406084) (lf 7674692286165279014920) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7852679219) (lf 3375481))) (node (node (node (lf 1450121) (lf 1116999921649516590) (lf 1450121) (lf 1450121)) (node (lf 1515703) (lf 8855392014166615818286) (lf 1515703) (lf 1515703)) (node (lf 123709823844560) (lf 9445525689442251440164) (lf 123709823844560) (lf 123709823844560)) (lf 141304224719085)) (node (node (lf 105014031999119) (lf 6862900447727854010392) (lf 105014031999119) (lf 105014031999119)) (node (lf 499769) (lf 8855365006862502707272) (lf 499769) (lf 499769)) (node (lf 136905372803303) (lf 9002947950159027896362) (lf 136905372803303) (lf 136905372803303)) (lf 3277077)) (node (node (lf 32438747504683) (lf 8855392002071987912728) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556239) (lf 1098994319367241776) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855513644349823500462) (lf 8560226102284798001212) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539279)) (node (node (lf 7583703085) (lf 819750793317302316) (lf 7583703085) (lf 7583703085)) (node (lf 1630359) (lf 8707908112678497615880) (lf 1630359) (lf 1630359)) (lf 16712114405) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 783715955561054232) (lf 90119) (lf 90119)) (node (lf 1466419) (lf 954858784151683116) (lf 1466419) (lf 1466419)) (node (lf 5973385289) (lf 8707601871202370748430) (lf 5973385289) (lf 5973385289)) (lf 16443547861)) (node (node (lf 3422724115) (lf 107214598144054) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297241) (lf 9150666020136072118318) (lf 136901614297241) (lf 136901614297241)) (node (lf 827459) (lf 8560136017098110894116) (lf 827459) (lf 827459)) (lf 9445872513900345131196)) (node (node (lf 855771350710796430) (lf 8264852997332330070040) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1056825) (lf 8855446071655795523656) (lf 1056825) (lf 1056825)) (node (lf 136905372803301) (lf 9445795908718429044778) (lf 136905372803301) (lf 136905372803301)) (lf 3244321)) (node (node (lf 90068884532267569981440010) (lf 9298167903037351002136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131405666967755) (lf 1098994320172548156) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946225) (lf 8707908141265799938108) (lf 62129856946225) (lf 62129856946225)) (lf 3424597))) (node (node (node (lf 1006706695) (lf 1080971123154092056) (lf 1006706695) (lf 1006706695)) (node (lf 12685041829) (lf 109956263641132) (lf 12685041829) (lf 12685041829)) (node (lf 16711885001) (lf 8781587005880947834894) (lf 16711885001) (lf 16711885001)) (lf 70926621122665)) (node (node (lf 14295441557) (lf 927851485340483656) (lf 14295441557) (lf 14295441557)) (node (lf 105015911276715) (lf 1080963973643862070) (lf 105015911276715) (lf 105015911276715)) (node (lf 1990851) (lf 6936741474914936373286) (lf 1990851) (lf 1990851)) (lf 137455464202430)) (node (node (lf 10773348923200854310916) (lf 6862972505321892069400) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276696404162) (lf 1117024657037197388) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040960235) (lf 8707718983484380266544) (lf 16040960235) (lf 16040960235)) (lf 3359023)) (node (node (lf 59927477723173) (lf 6862972508620426952734) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843418185) (lf 6936714436824497684488) (lf 62127843418185) (lf 62127843418185)) (node (lf 111225898279995991999184976) (lf 9445831951809099235396) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3514795))) (node (node (node (lf 1188989885655097348) (lf 1008913529518686238) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1098981675520901284) (lf 1135020364117164076) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1728667) (lf 6936804515414115024916) (lf 1728667) (lf 1728667)) (lf 9187586568371679461560)) (node (node (lf 13745439023113) (lf 136352529055820) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548475) (lf 8855337977568157040698) (lf 1548475) (lf 1548475)) (node (lf 15638241477) (lf 7231916403891613597738) (lf 15638241477) (lf 15638241477)) (lf 17249018081)) (node (node (lf 11879637157) (lf 7379535382582227583000) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874249) (lf 950352988990685192) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 8707709977384637136946) (lf 68726792233005) (lf 68726792233005)) (lf 3375425)) (node (node (lf 61026049777679) (lf 9297996769550045495326) (lf 61026049777679) (lf 61026049777679)) (node (lf 696403) (lf 6789194527430081380360) (lf 696403) (lf 696403)) (lf 141303419347153) (lf 3375473))) (node (node (node (lf 11745222791) (lf 136352529055788) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 9297978763947629002798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810645) (lf 8707628904894762926116) (lf 1810645) (lf 1810645)) (lf 70926889558125)) (node (node (lf 10671579283) (lf 1117015865977405536) (lf 10671579283) (lf 10671579283)) (node (lf 12819325103) (lf 9150666026733141884986) (lf 12819325103) (lf 12819325103)) (node (lf 16577781927) (lf 8781496949281563050026) (lf 16577781927) (lf 16577781927)) (lf 3383707)) (node (node (lf 12416589961) (lf 954846689524023320) (lf 12416589961) (lf 12416589961)) (node (lf 128656686538946) (lf 950362886877184042) (lf 128656686538946) (lf 128656686538946)) (node (lf 110620845065368920025317422) (lf 9445777902016500924472) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3490121)) (node (node (lf 131404458746023) (lf 9298086841542593069086) (lf 131404458746023) (lf 131404458746023)) (node (lf 974937) (lf 7231979435594699227144) (lf 974937) (lf 974937)) (lf 13724936103172250681444) (lf 3506553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878304192119652376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11289920813158002606098) (lf 1135002771930857516) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8120967257) (lf 6789194530728616263694) (lf 8120967257) (lf 8120967257)) (lf 8121147495)) (node (node (lf 7748434236364146507923) (lf 1080963977066709046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 837769591349788726) (lf 16711622809) (lf 16711622809)) (node (lf 106994141370981130044981282) (lf 9445579732637779984420) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445872510601273245884)) (node (node (lf 794649) (lf 783709901133545496) (lf 794649) (lf 794649)) (node (lf 1614019) (lf 9298239987019668127816) (lf 1614019) (lf 1614019)) (node (lf 15638241481) (lf 7010591507102250238000) (lf 15638241481) (lf 15638241481)) (lf 3309861)) (node (node (lf 128654538793122) (lf 783713199668428830) (lf 128654538793122) (lf 128654538793122)) (node (lf 936862535504150670) (lf 1099008065611399276) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 70926084202577) (lf 9003074060844199149628) (lf 70926084202577) (lf 70926084202577)) (lf 3408215))) (node (node (node (lf 11208302727) (lf 878297595452440606) (lf 11208302727) (lf 11208302727)) (node (lf 16443138213) (lf 1080973869248479276) (lf 16443138213) (lf 16443138213)) (node (lf 761931) (lf 6493992585651732906004) (lf 761931) (lf 761931)) (lf 113643749955258445950943288)) (node (node (lf 3691241495) (lf 1008916278633300040) (lf 3691241495) (lf 3691241495)) (node (lf 138001260109995) (lf 8265096208204882935862) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315726437) (lf 6936768496512700645414) (lf 7315726437) (lf 7315726437)) (lf 8658067577)) (node (node (lf 56628540203047) (lf 8264925054926368129048) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893181639) (lf 9150593980134220103758) (lf 13893181639) (lf 13893181639)) (node (lf 16846282987) (lf 8781532981377116962864) (lf 16846282987) (lf 16846282987)) (lf 3162419)) (node (node (lf 26941189349391) (lf 6863008537417445982238) (lf 26941189349391) (lf 26941189349391)) (node (lf 12396716473473078755400) (lf 8707601867903835865096) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107241) (lf 8781713142954398154832) (lf 132507192107241) (lf 132507192107241)) (lf 3211625))) (node (node (node (lf 110511187370119) (lf 1135014319085289502) (lf 110511187370119) (lf 110511187370119)) (node (lf 1499191) (lf 1135023662652096556) (lf 1499191) (lf 1499191)) (node (lf 1126020867216195738) (lf 9445579723841686962196) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 8389615675)) (node (node (lf 3825410057) (lf 1008919577168183374) (lf 3825410057) (lf 3825410057)) (node (lf 1564735) (lf 1008908577555447866) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 9002803834970951778346) (lf 15906676901) (lf 15906676901)) (lf 141304224686305)) (node (node (lf 12416589991) (lf 8264979098121896673304) (lf 12416589991) (lf 12416589991)) (node (lf 128107132035269) (lf 936823495659749384) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104396091621) (lf 7231970454783723536440) (lf 139104396091621) (lf 139104396091621)) (lf 3506497)) (node (node (lf 97318524510351) (lf 8265042151815214858270) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728659) (lf 8707655911099364409352) (lf 1728659) (lf 1728659)) (lf 141303419314353) (lf 3482023))) (node (node (node (lf 13892968591) (lf 900827139535339566) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 9297996778346138517550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778271) (lf 6789194542823244169252) (lf 778271) (lf 778271)) (lf 114852675792889672658419772)) (node (node (lf 1548443) (lf 1135030264486920288) (lf 1548443) (lf 1548443)) (node (lf 12819226783) (lf 954873077803089992) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642313) (lf 7674728333653995716650) (lf 66528037642313) (lf 66528037642313)) (lf 3260681)) (node (node (lf 828759099600830600) (lf 1134990677303197720) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12249052440094493458500) (lf 1044951123436044330) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175194319) (lf 8707718990081450033212) (lf 16175194319) (lf 16175194319)) (lf 3457357)) (node (node (lf 8781505959783715651750) (lf 9298113863140357341214) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777863) (lf 8707745983091911983112) (lf 1777863) (lf 1777863)) (lf 139104933028083) (lf 3375485)))) (node (node (node (node (lf 106663500726406) (lf 89620398833688) (lf 106663500726406) (lf 106663500726406)) (node (lf 16308953267) (lf 1116992771199516716) (lf 16308953267) (lf 16308953267)) (node (lf 8120901657) (lf 7674692289463813898254) (lf 8120901657) (lf 8120901657)) (lf 16712130791)) (node (node (lf 1243039678052057092) (lf 954870335869190202) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 33539064487979) (lf 900819986133090358) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 8560226089090658467876) (lf 1876163) (lf 1876163)) (lf 17249001663)) (node (node (lf 352291) (lf 83567984345112) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 1080977167783411788) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712016073) (lf 7010609521500759752752) (lf 16712016073) (lf 16712016073)) (lf 3227943)) (node (node (lf 33538393350187) (lf 86866519228446) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 8781289765007005958152) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 8560172060188781084734) (lf 62129722695761) (lf 62129722695761)) (lf 3391835))) (node (node (node (lf 13356032135) (lf 900809546275553310) (lf 13356032135) (lf 13356032135)) (node (lf 12416491669) (lf 123151745384492) (lf 12416491669) (lf 12416491669)) (node (lf 1007643) (lf 6936741465019331723284) (lf 1007643) (lf 1007643)) (lf 136905775456441)) (node (node (lf 12282175639) (lf 1117002671837872200) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150619963546) (lf 9150593966940080570422) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 8560136018197622521894) (lf 7852630117) (lf 7852630117)) (lf 70926621089889)) (node (node (lf 10847144912192639614982) (lf 6863008534118911098904) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486430125394151096454) (lf 9150593983432754987092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772246187) (lf 9002947953457562779696) (lf 15772246187) (lf 15772246187)) (lf 3359031)) (node (node (lf 61026184060967) (lf 8855256897381701435422) (lf 61026184060967) (lf 61026184060967)) (node (lf 132506252353743) (lf 6494019600652427411464) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363561) (lf 8781713156148537688168) (lf 141303419363561) (lf 141303419363561)) (lf 3342697))) (node (node (node (lf 1646729) (lf 116559171977260) (lf 1646729) (lf 1646729)) (node (lf 31339772698647) (lf 1117024657037197356) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402717) (lf 6936723459416915230756) (lf 8389402717) (lf 8389402717)) (lf 16980599019)) (node (node (lf 972878684850667668) (lf 1008922875703066708) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228309039) (lf 7822347331036307374138) (lf 4228309039) (lf 4228309039)) (node (lf 7449944167) (lf 8707691958588081111082) (lf 7449944167) (lf 7449944167)) (lf 3187075)) (node (node (lf 15637880999) (lf 900803493458673688) (lf 15637880999) (lf 15637880999)) (node (lf 7969930299079227113608) (lf 950356289404665892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 138554573168874) (lf 8781496956978144444472) (lf 138554573168874) (lf 138554573168874)) (lf 3195205)) (node (node (lf 105015240155279) (lf 954849988058906654) (lf 105015240155279) (lf 105015240155279)) (node (lf 102762089264516544363790356) (lf 7674674271766769500168) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445818464107209818288) (lf 3277173))) (node (node (node (lf 1450127) (lf 1008913530592428078) (lf 1450127) (lf 1450127)) (node (lf 66524279136281) (lf 1008901980485681198) (lf 66524279136281) (lf 66524279136281)) (node (lf 141302345474257) (lf 7674638258362913259556) (lf 141302345474257) (lf 141302345474257)) (lf 114852675792886373586534460)) (node (node (lf 120958896783508) (lf 1135043458626453624) (lf 120958896783508) (lf 120958896783508)) (node (lf 516153) (lf 1135017065582264392) (lf 516153) (lf 516153)) (node (lf 13282196222757368004680) (lf 8560226092389193351210) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3293455)) (node (node (lf 1044936280432230536) (lf 9150512885654113337368) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1695823) (lf 950362887279837232) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 8707746011679214305340) (lf 16040943791) (lf 16040943791)) (lf 3440975)) (node (node (lf 1450033) (lf 9150666011339979096094) (lf 1450033) (lf 1450033)) (node (lf 2023635) (lf 8781587002582412951560) (lf 2023635) (lf 2023635)) (lf 16980549875) (lf 3473789)))) (node (node (node (node (lf 2483200005) (lf 954870333587488792) (lf 2483200005) (lf 2483200005)) (node (lf 8929061901273685835922) (lf 954865381221548076) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564368537) (lf 9445579720543152078862) (lf 14564368537) (lf 14564368537)) (lf 2023655)) (node (node (lf 1220755) (lf 1116999922454822970) (lf 1220755) (lf 1220755)) (node (lf 94905178124558541550600218) (lf 8855337975369133785142) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 8781695104366632828964) (lf 1892547) (lf 1892547)) (lf 140754267586798)) (node (node (lf 1400995) (lf 1080947480969183256) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 1135023662652096588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 8707709976285125509168) (lf 7315742763) (lf 7315742763)) (lf 3195179)) (node (node (lf 59927477723179) (lf 1080950779504066590) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412361) (lf 7674512142180183867400) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722499121) (lf 8707800059272789360708) (lf 62129722499121) (lf 62129722499121)) (lf 3408225))) (node (node (node (lf 9740205143286557491204) (lf 927848736225869854) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16443220133) (lf 954876376337989676) (lf 16443220133) (lf 16443220133)) (node (lf 2056413) (lf 6936768486617095995412) (lf 2056413) (lf 2056413)) (lf 141303956185273)) (node (node (lf 12282224791) (lf 116561319460940) (lf 12282224791) (lf 12282224791)) (node (lf 4094124077) (lf 9298276005921082507318) (lf 4094124077) (lf 4094124077)) (node (lf 7852564517) (lf 8781587019075087368230) (lf 7852564517) (lf 7852564517)) (lf 17249050873)) (node (node (lf 12282290311) (lf 8264961083723387158552) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874309) (lf 9150666047623862812768) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722662957) (lf 9003056039848619868208) (lf 62129722662957) (lf 62129722662957)) (lf 3277113)) (node (node (lf 61026049810471) (lf 7822257243650597011486) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101206729) (lf 7674611221371986198536) (lf 15101206729) (lf 15101206729)) (node (lf 141303419363505) (lf 9003083094431732973676) (lf 141303419363505) (lf 141303419363505)) (lf 3162479))) (node (node (node (lf 43433863667727) (lf 131952334995500) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 7379517380278345973806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305045) (lf 7010528450110397169700) (lf 15101305045) (lf 15101305045)) (lf 2056379)) (node (node (lf 3959676955) (lf 1135023667417153620) (lf 3959676955) (lf 3959676955)) (node (lf 105015911309487) (lf 9150539925943575281722) (lf 105015911309487) (lf 105015911309487)) (node (lf 16577798375) (lf 7231970447087142141994) (lf 16577798375) (lf 16577798375)) (lf 3318163)) (node (node (lf 15637815461) (lf 8855337958876459368472) (lf 15637815461) (lf 15637815461)) (node (lf 8560262142083443753096) (lf 950352991003951142) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129856700463) (lf 7674728341350577111096) (lf 62129856700463) (lf 62129856700463)) (lf 3375433)) (node (node (lf 105015105904783) (lf 1134993975838081054) (lf 105015105904783) (lf 105015105904783)) (node (lf 8117540287063797563540) (lf 8560136001704948105224) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443662515) (lf 3408249))) (node (node (node (lf 1712265) (lf 1135014320159031342) (lf 1712265) (lf 1712265)) (node (lf 12416639129) (lf 9150539919346505515054) (lf 12416639129) (lf 12416639129)) (node (lf 140752589652184) (lf 6936804524210208047140) (lf 140752589652184) (lf 140752589652184)) (lf 141304224719069)) (node (node (lf 87421510402190) (lf 7379409281792660979736) (lf 87421510402190) (lf 87421510402190)) (node (lf 499761) (lf 9150512912042392404040) (lf 499761) (lf 499761)) (node (lf 132506789404873) (lf 9445669807928862441514) (lf 132506789404873) (lf 132506789404873)) (lf 3293461)) (node (node (lf 90067113590792198824411146) (lf 9150539907251877609496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100949364644900102929465414) (lf 950367286131720252) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 8707800054874742849596) (lf 1974385) (lf 1974385)) (lf 3211601)) (node (node (lf 1369155862660497452) (lf 837765192095219756) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 2023575) (lf 6272631653468280750094) (lf 2023575) (lf 2023575)) (lf 16712114389) (lf 734173610880778264))))))
set_option maxRecDepth 524288 in
private def p25014 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc0028021173e090c116823717f22f4c5eb84bd0bba084439787310dae1b643d687d30e2a16c42f3862917e605345da8251026116c633286690aa62fec2bf85b10b822fdc5f986291bf90ca618783290ab202a430287b28f7b03f45e5811b169a1ef45fa8199177e03d616380f501de380c0c88535089d1ef65a682cd01ea03bc12c85588f7708fc5fc47b3861e0ca42ac834308ca106c1f047918bba021c04b82110df21cee3f5872e8dff088c5e946df8dbe1f62373c51d09ae152424787bb0fd61ea2343c687087e1a3a371c30f065100de01b84008dc3196c2f045ed8eb615a63e187d6896f06ac07e8bcb023606dc1d78bf686d71b843de435f8fd61c4a152c199034a0a945df42958aa20966294852b089d095e38987eb0e5106ee060826e830f1ca40ff41858fda1c7a07ec147030e2fe41b580fd17d2061c5fc81850526095a0c2c18503762efa0e2c0e5056906ee5da815b17ae03f45f48255030e2fe408a84b7173e046c0af822f17e62f4c26c808704161cc436c8715026606ac0e28e00830b056c5eb80fd17d22ed412a818717f2045425b8b9f03760a540af822f17e62f4c26c80870266385410540fd830e2fe412c823f17ba2fd407e8bbf033e147c5da8115096e2e7c0ad8bd7045e2f4c0438251052e082c39986db0e4238240c240fd830e2fe45da84b702b62f5c08d81cd02be08bc5f98bd304a22e7c5e9808709b204545a6818f0316128c29b853305220aa45fb820b0e621b6438a813306be071c0128b95002e023c1fe80fd071a01ca12cc18717f209641b5c23f17b909660c38bf9176a045425b8b9f02b62f5c08d8259177e057c1178bf317a613640438251052e082c39886d90e2a36fc703433b8e5e1fac39d42598a5a07340c74257845e2f4a0c3cbb50dfe061c0af8bf2830f384c5e9822717ba045426c82570cca19ac3348bf517f6133c2e485530a36149c2968bf7177e06fc03b8b9500b636fc38a86d90e3e061c161818284af056c5eb84d90c5212c425b8b9f0f6613dc19c8dc70bda1f4c36b871302b62f5c31484b1096e2e7c26c87b309ee0ce46e385ed0fae1b743ad84f304b2095c12a834306762fb21a1c30f09aa0c9219dc4b7173e0ce46e3815b17ae18a42588be90bc62d3c5a58b4d061a0c54010834306760c841f5878d0f221b9c371879d0eee386c53f856917ea0dac2a2859508ea293c5fd86cd149115a63df857f09b22d3c26785550a36149c2968bf7177e2fc46df856906c60e0253fc57f09b22934095854517ea1554293852d177e2fc46df8a7f03ae2e526e3c3d107a62fb43eac30f09aa0c9a3d9c15b17ae18a425884b7173e1ebc36c87d50bda0f441e98bed0eab0c3c26a83288e7b14b40c846ff976a12dc5cf815b17ae057c5f984b10c52136437f83d107a62fb418784d5064e0ce427b87b30dba1cfc6e346ff976a057c5f984d902b62f5c31484b1096e2e7c37f8bed061e135439e84f706720c9239ec1150f5a1ebc36b86d90e261bec1af80010e791bfe0af8bf309b2056c5eb86290962045425b8b9f00421bfc2bf84f30f5a1ebc36b86d90e261bec1af873d8012025a37fc4b7173e008418a830d02be2fcc26c815b17ae18a425881150dfe1b5c38981331b8e1cf436c87570faa0c7c3aa85ec9b8f371c5eb47559c262f4c332875517ea19ac1138bdc8eab133c2a985270a5a2fc237fc30d09621d543d687d3064213cc2f685410cca155c5fa46df8dbe1bfa70dc46707c938663f5871c9c27056c5eb8251022a177425b8b9f010e083c39786d70e76057c5f986291b8f371c13d44b782b62f5c25b8bf5099e051c0af823d045a090c5da8bf317ba2f4c5fc811509b2094425885dd1c2619943348bfb0b92154c293852d17ee2efc0df82971c2f04cc1068e158e2a1fb439844b7847a08b41218bdd17a62fe433584b71c27177408c815b17ae051c0af8bb517e6094431485e70fa61b5c389872f06be3846004820e9c1f106c706c46707c11d663ed87589c1707340c54e0980b6381e03b8b949c0b08e45fc4e038a6e0642152c2a517b938065fb8dff8a66063a6fec4d709e5156e22f841908f9155e2ab84930ab536fe08b802b037a04d2380c7fd0e0136ee26e85189b7336ec6df8db90b0636f26ddcdbf1b7537ee1d384ef1b5137e63138df89b8700a426c81349b7f36fc2ca85811b8536fe6df85891b8137e62ca8667168937de0bb816f099214626fac5df098a18226f9c7e10fc61d2a6f8c197052e27fa6f7c7e50ecb1f3c3b24ded976a2f2c0d68bbe9bd710841df847c9bd323fc48484ef121501960328de697e337a40df8bf7067e2fc26f4cbbf067e2ef26f3c0e101fd3796299857c83270a9c10f84a10325378e29a818e9bc30ae4331c6630cc212b26efc331066605121afc4d9026d0d661af83ef06b10f6e18783db09a20ca2297c5310a5e113a6eec0e3002d036e21480da9bb71e7c27dc7f30f0913e627d848509f137663f9879e8ef70d8c1b746e58dca1dea6ebc65f0d451dfe32c868c875f14cc0c940dd8316063c07285350a6e113a069c0dd07e6034a159c341063a0ebc3ab87ed0efd0ac6159844d056137560f481449ba7131428c4dd181d204026e7c41704ee18c26e6c58b0b0a361a6e4cdc913e604244c24dcb81c204026e4c10f021a242a6e3cb9f01962f5a6e2c113024d) (q (ReplayFast.packedGroup 6 0x12b273dc4411cf3113434647638fc61d8a73ac54f1ce9399673283489cef118470d4e758a9a12b2739c0b300aa0352738c399146d39be32982ef1cb139b623086cf08fd39ae2b7869f0d460fec31082f100de1c125f9c32f076a2fca734c6110c651c5e17687169ccf15bc036869f07f61c12732c7730ebd0f5e1e383d69cc716b4730c7e10fc61f2a72fc6bf0c2a191272ec5e30c69396e1fe80d48f171e9c3c547738ffa1dca53fc11f14fd396636085710d451f363e787cc9caf180c3464e558c2a1a82394c2e90e511fc6318826984d21fc2729c7b30e91394671e86309c9f03a40834e4d88ca1a32725c5710da5389e1e484670152389a134c7f30fbd099e13383ff04d1035e05280b7083e035a724c43f08820ad2723c3c70bca0f62722c60507c1390e03380848e3b0b8c38e4e41842609fc1244e3f80aa036a71ec4fb0fbd38ee02480169c73038471bc0bf05da0402707c3c91c1d1b5636a825c8e6f1ff439b47d988ce1f6271ac5771c591b5636a87369c67028c718c0e51c4138be04f80168f1b1ff43c683ea9c5b186c30f84ac9c571a243458e298a4e132c2aa4e0d87923832713c41f07c11d463a987509c4b0af404880f69c47028c710c469059a03da3bcc7cf0ef1387e32986a09c3b181423286889c370f0c2404dd185d2374270bc6c31c2b118423f4e138826384627786329c13028c0694e07881a0eac23a4e05879a113a700c049013537f621187bc8e0b0eec1c945b1879216c230bc7530e09184e30b8613095937c605080169bdb11a432c82cb0d1137663fe873704b9371e2b7838c97f7197432d84ac8dc30f343704bf9838234825fbc65f05d21a9a5f9c06d071d2fc61e483e087bb0f241ee47a58f4e1e925f6c4690d092fa629385af0dcd2f5e17787338ae21a92283c5070e6515e62bb857909592f4e2f985fd09592f2e32782c10ce12ed603a80d4973f11a43454b958ad615b42564b4f8856035a5a5c42b16951cc6215873080cb02f40324b4d884e14443244b4b8146035c05880b5002d29fe296818e90c3028c07b47d9814a03da04dc09b002d1f5e23187c188461b1c23f47bd88c611fa3ddc32f06b91ece3f987f08f630d343c2c7850ec31fcc3b047878fc61e1a170c2e1017e3742397c4230e5d1eae05980d68f23137434f47359bb21fc2399c61509fa12b432e856b0d3d1cc605b80d68bdf17bc2fc84ac8e5f1184366847e8e5b1e943d387e68e5302cc6e84721883a1912093c023024d07760ee8dfe8e3f0104389c7130fd61ba2274c4e909ce100238ec65f0e2f188435046ff8962189c27946e78986155236dc52d0aa904a608981288db31c5c3ed87c10ac9192e271864a8daf1854200464b80660512321c5210382016c0c145b188be0f8225bc4270a2e191a152c46309010a8e265825b88d21a220e7c1cf031d08461af870883030ccc00b417f861a0f4c18f40fd88361002002c00502922f5c07e83031795002e32183f10c95001e39687db0f61001625b822317a6001c39086db0e6612dc00580fd1bda001415282a2800b2ed40058bbf022e03f46f684b702c62fcc26c80070e3e1b6438a813304b62fa46df8b950e3a1b5c3948005179607ac5fb858d03fd001e5da84b702c62fcc26c800b01fa37b45df8005000e0a5c1188bdc800f045c0c0817f091a001c00681351c2a084225bc00b01fa37b45da8bbf022e00145eb84b70b622f4c12881330e2a1b6438f87310dce2f7414b8669091a0602373c00b177e045c11e8b9f010e083c2ee87ba8b6303f45eb86ff179512de24580fd001637b45da8bbf022e1cbc2d88bdd044e08f45e98b9f0dce021c00384b68b6303f42d88bd68e5f03f45da8bd7179609445e986ff844e0bec5ee42a585220a92373c00b01fa37b45da8bbf022e0014244848b09b2060c5f9871f0e42058c36c86db17ae1c5439982511c2204c236ac7fd0fb912de1078e150261003e36a800e8547002c5df80fd179608c41118bdd1be22f4a005c0fd1796046c0058bd705f60bd45ee8be9047a0a8c11f8227173e2fe45e980870bba04643738bb5096e094410787310db21c5409984db17ee07841d746e780162f5c07e8bcb05ea2fa417d8bdd0546046c0ec818a8dbb076c019818f09360512335c0eb056919a608a82510419002e3348533001519a60a48bb5022a058c5f9800501fa2f2c5fb858d046208e41118bdd17f22f4c25885dd001614b45fa85d50cd62184373400b80160a4408d819080171bfc00582a48bcf11a434642a582922ed408a8239046e2fe45cf85dd010e0842005c149176a058c5f984d90e621b6438a82a501fa2f2c08d800b036e3802005ce0502922ed439886d90e2a04540b18bf309b204d400582a50e6a1b743d5811b09621774247851b031d0a9608a81ab026604d412d802b17d2077c5ca400581fa2f2c08d80050926132426784d317e62fd45fc8199034a2efc5ee818f032206ac14882a505462f4c5f481190bba179c5eb8149176a136412d8e168bcf03f45e58005099e2fd40d28bdd03322efc249811b03220a8c17a8be8800b03f45e587bd17ba00145fc823905f62f5a002c7bd17ba03f45e581a517ea065c5df852d02360644148818f03562d341948bed000a179c5eb814902c6088c11b8bb506b22f4c5cf81151b8e1e422f3c0fd0b630bec5e540058002) (ReplayFast.packedGroup 6 0x3d7e0ca81a3034233927aec19b033a347a270c40f09c13d6e037808489c3102420b897a89bf138426f8400966f1014205840712b910464bf8411166d045e08b8195024d3d660cd81a119a13d5e18b83d69eab116c22e8b1c8e5b18c4396846a9ea70edc2404f5188123d3e2f2845b1ca106160c2872a9e9b1f7c3d98671057a03da1d9c32f07660d7206dc059050602dc06d4f3981ca3ce27a5c6e306a93d262f286308a23109c28883549d9b101c7664f478626113a7a2c4d30c11375e2b88dd69e87141432a4f418a1a002a79fcbfb0d3d3cf609d816e9e77149c256421381ca084c79cc65f05693cde6e2875d0e213cd621287bc9e67144c0054f31899a0c9219bc33708013cbe2128e168cdb1fbc3364ecb88b21dec76583d48fcf193c3ca43eb87d61f9a3a1c7430ff53cb620f80a508ce0f7c7418bf09e570a240694f298cbe1a9a793c3fb06b93c96197838c9e471e6c3b187e09d1f153c7474f2186c61e5278fc3f107fe035274bc4690bc63a5a193c4d1064d3c7619687ce9e3710ac289828f0c913b1e2298405074a0c5c7634f1980d2005a78bc4691cf1083e019820e9cf338841668e789e2b10ac146830c85931964164868c883b1b1420e430d8c2a0c3272fc42b051e17ec72f4f1380a6034a788c06501353c3e35f86531e1b185434f4f0b8a1a12b2784c0b31bcd3c1e21d80f69e0b1de43d14f0381463bda780c43506e53bfe05a8eb29dfb0fdc2274efb8aba1a9a77cc5270aa93bde14680d29deb0c542f183dc9de70b3434547b1862e11643d883d69ca339441ec4ef181520f7a777ce870cd93bb63b583749dd708ec11a80f69dd3178c1ea426b817e1884176826a9dcf188417686a69dbf039416586591dbd3b961748ee38cbe1a82764c0e50cbe3b22770c3d1062e0c8c6d247038ef21c0a76fc68b0d12113c265852b0aa93b7629d83749db70fec324461d8c3a085c2f042af855e113a195c32b0f193b6632f844e8f0b13146e9849d893a182210ac78507a902ee05d82148a5f14bc1c583669cd309dc7344ed7865e0e3a76ac32d07013b4e26585528da3108c36884829da3118c6f547b781821eda6edcddb07a93a7e02b84270a2e3a7a767c76b06e53b3618b83d706da3b2e3b787889d931a7c1c3844e9d8f0f5c27d879f08d53aee0328eba9d03116418b8e8107ad3b1620c8e169d870dfc2d38ec18dca1f4275fc0a90c113af63b5877a8ec30d243b0836c9d7701e47524eb98172005a75bc3f31bcd3ad63fa8670842b08540474e8389a20c9271ece3d07a939ae23086c30901399e2118e1188c611f26ffc0b9011d375632986a28ffb1adc70847e38d861f8a3f9c4c706491fc609c81f48fdb04e413741bb827e06ea3f0c7e10c591fae35685e51b9d1f8e3108e1e8fc30fa41a447db8ca61a7a2fac5f50d3d1f3e1b1837e8f8b084c13347c38272099a3dfc51706b11ee626383268f6f02ec00b47a9873a15043b4c36d06fe1dcc3b4430d8d8a3a0a159c30d05651e9e22b87f08ea7399c73540dd823e0372283c6c50a0d064e0908192824f130409346dd823e1b7223ac11f1bfd04c608a8130841f04746ea41198232083a106c1190419082e08c820a826b045409a4133822a04ca0c1c11703050c76186831c863f0c3418f4321861a0c82092c11302490e06236838087b30f1c1ec43d5878e0f52235c46b08e903ee23780fa870b11b41c2437f88da0dfa1c1c46d07051d0e3a9874288731e9c21c43eb8f4e0faa3b3c7a70ecd1bb63ed86ec8eaf1fb43ab46fb8fda1bea385c7ed0e151dbe3e7876e8e4b1f3c392479b8fc61f82292c7f30a491e4e3f987928ed71fcc3b547238fe61c8a3cac7fd0f291d063fe87408e4f1ff439347458e8a1f123ccc7450f6d1d763a2875c8def1e6c37b46f18f361bc239fc7c30e7d1bf63e186fc891f1fac247400f8fd6003a3cbc7eb0f7d14963dc8524891f1ea424744398f3210e23cac79508711e4e3cb843887d71e4c1f5478f8f1e0faa73bc4d9026f045409b4e0788d6381a739c0e1016604026e7c6111b9d39663678e769bc710a473947318ca63962143c2870e61192e08e864a8c87045c32141cf823e073a0eec11f03b9377e08e8dde9757047c6f143af823e0eba193c30f064d17861e685e0811f0f3c0474145823a05120c5c11f03150f961e483e487bf0f241ef43e387920f8a1b3c31306cd0c8e1878322864b0c3c192433786220cda0c6c11f0319064608f8190831f047c0c74005800a2eaa10fc121043d1b8630d86e08e7b047c39e4e03823e380a759c017013602c406a4eb188c6386a757c4631d5b108423f4eab8d5237f2754c46307861b24240441d8c2a19221f0c41d08ce0f2405483e09d4f019403a8ea5802e3a8e05c8de69d430ea42a08db09d3f0cbc1da835c8bff0d8c1b643e18bfe0f8274ec4690bf63a6274dc06b01d20b940814791815a097a300c61f0f2117d630085f517293a663298e97859a1a2274ac68f1d1e1a2a749c5f717293a462338df101ed391623383c901523912747c54d1c591a3e2a786030d1d3a3607080651d1738bc7104e898ff21dc63d387709d0f1e2c3fc4e85865a1dec1a587618ec21daa741c6450c9217cc2834e818f0a0d2273fc3bd09051fc620786ad0fe219c206bc27f01ad37ce6f9830a9cfb0eac2d546578ea20c2a32ac6570caa))) (q (ReplayFast.packedGroup 6 0x352430c0e5058e218283fc42508c601fc23e4f1780b23caa76ecedd1e2d0d361d3834c9daf119c07282c70fcb02a407b43d786c20d8c4b9806f076a3b5a1a6c459062e105c70984ef0fbe1f9427d876507ae03241a6507d857e07f4185507b873a0d8c2a084ef20e53bee2a08efb0cdd3d464be895b12e2150427783a706c60cb47614e2588123df47128f50a0f310841d8847ca0ef15042a3899ea0eb0134199835906b60ed41f68f689ddb116470983171dda1f7a77dc413074e1fd43fb879b0f9a3bea839c41308ba179418b8f230eda0db277dc54109de18d418185ac8f2b0cb41b183c708b20c5c1a4875f0ee61e541bf864d1df541b6231906ca0e311742f2831717963a1e74383d4a0df0ee46f783ef08f937be037857b07252fc65f884370bc60c5431a8def069141b620c80a917e141ae1ce85a89f070f047c15069877211f41f783f3071e112c07f506788b23d5a832c0bd0112005a831c1fd0a8a0afc68b86831a4d3dae22e8f6a8ffb10343fe452f887a14ba3d8c4070f613a062038e8081eb047c07a4329899a0ca258bc3ab162d3f461d18fd09ebb06547ae441189c21042734c4171cd13dc62318f709e17114c78541d18a6607427b7c4171edd084e1718212824f044c0934e0b823e382a21bc419086d41861c98335002d417e3e685aca0bb187c30d8bfb172a1a8a07ec3c901f9084e1638212a0b714bc227476986c61da23d4c36308ba1ea282cc30f1de3119c7784fd386c63f4a82bc6b50d7623da36bc3cb062210ac36b505585823daa7b9c0e11ee5414e1ca83c4a0a317ec343504f99f234cc0cb8d7e90c7215443588cb0a8a23d242ac8550a82151c4314855918a150c42a428781460a1a826c5e51b813f062338fc0a097106422f83dca0930c3c823c41908be3bc2822c30f062210841df805706ad410e2f28dbca0830c3c7e0503f8bca3bba73cc4690152181473c503d80b240b281dcda91a62161c6d5503988d240de34590358946125c2aa50338ca61a2a818c82909de204a7d8c4551f613ede7db88e2a05f0f04812502d861e0c44214835a85530aa4227502b88d20c4c1e588bb81ca196422748a991760e6c1d288a8917722ec1cf88a49f83107c7e050298ca60c4c1e58469204f03842275025861e0c4402a842906ad408e1dd8dc786260c446e34511861e0c442884e9d8d7a3a7212dc2cd04b50f7e23383dea04310ac1e583110c3202dc200501f821620a274ec4ad0d72239c35486b31d3a23ba80ec109108d406e3628f0c9f9b3f342a885290d3d3c2e202846a9ddf116c77783d8886f117c1ef429b85ce3b8a14cc29b086e0a6233bc5051e1519be33784310ced40662a185a89fb314cc7ec5017899a1b8a15ac22d056940560f38176a027048408f82b8a02324146e1c10d12f5095e0158256822b04546e1500f827600e2806cffd0251402e08788f8a01304244ce50078212043448e477b88261dea802c7970f59400e38786f10079400601e80930df61baa7ffc0411ffb1bc43874e1989361552321c2390d11147e3848e190c85060e28f8182842308447f94ffb80523fba395c72b03fd3fe601481369fef16347fac4d709e93fce01581c71fdd3fc6067803c9fdf136c09a4fdb80b63f6a7f6c27d0fd93fae26c81349fd308e41364fe7826a13d47f2c7990e353f8e21586489fc3076c0c74fdf832a3f7600d8dc4839f14b40e74fdb8a4206c40ff818503053f5e0158fd69fb3078c0c74fd789b2095e0da81ff04ae04d27eac0410ebb1d743794fd3865a0e7c1c04fcf917e22f400b4b179f9e2bcc1cf8b1687570ea41d54fd1873a0e8457843ab87460eac5764fcf87360e9457e4fcd8a4e1542750c6b11d413f2e18b83a71b3d0d4e1a987b89f9310341cf846a9f8f103422b846a9f8b0294233841f07be2fc4268832500aa3bfc06a4fc3899e15520e8c1d1031d3f0605283de9f7f1f343d1477b874a1dea7dec33f15e5332e6658ce3190e065468e4ccb9996065c0d08c64999731e40cd8cca9f770934045821e9f7301dc040838e9f63103c1d48fb0973f194c5cf4fb791ce13bc4584c73998a31cc0cd8d169f6b3ed47db88b5075222927dbc3ab074a23127dac8e311620e844684fb39092212c7d8c6b70e593ebe0be8cdc841f13941074fad88be106423f43b38a2a0eca7d5c45508d53ea622a83a908d53e9e22a83a508d53e9608e811b02e53e8e24f84a30af93e8623383dc8beb1a2c2fa86889f3f14ac1b34f9d88360d727cdc18f0a6614b42eb4f99893614627cbc79b0c6530ce5db80c9186517d63298e8f0be93e56261817283db04ec0f64e919bba3a427c9ce2d0d493e46033801681cf372c07380bd002d3e3e0718f8d8096005a7c5c64f0ce13e265fd8e358d4238d43514f8780da3e1675380849f07015c0424ecb8f321c423bdc317065a114c765877b0eda1dac3b1879f0692189c2354f81810a0f041914f7f81d2040a7b0c3f307fa0d6a080c0571ec1039e07380b9020137fe0738dfe9efb18c413486769ef7038407b4f7989ea3dde0208f758de21ed21c1c36307053ae605e8eb89ee701ac0814f71877212027b7c4090826256a1f5c3eb0c653db62b885d29ed7193c2a086729cff108473f4f6986ce113a21cc4390ff13d9e3088f509ecb062c0c881e30cba1a9a7b1c5470ce53d8628a83c106b1) (q (ReplayFast.packedGroup 6 0x150427783a720e216b40fd892c9cd33aa4084895f1cd210844be4e698826117418b85e507aa1e1c3fa87dd123d18c623186309ca33a1c337437386c60e9c3fc877106e5384e3618ded0cbe118c165868b0996155476f85271baf0fdc34f4bf189de39a25c7c4910af92e1e1738dd696fb2e1c5be81a5171d060618881808fbb0b14856479381ca03da21bca7f05710b7e13e813905bd10860548436837709f40dd43b187620cbc2108f4a8edf1b0c329825b0c06118c166868b1d521ef41f890f28c6b1e6c3b186351dea0d2239cc62105d61a9a399c62105d61cca372c32d17e118c63648f528b93188434f44318a2a17521ebc3b90ab50cf60ca8c8e80d301a408483d7130e196423482c701ca2084411846f1c623b5c745809109c225ec22c8213127e184413a82d9015e39442f18e97059214ec80b833d13063bb44ae804d08620b9c15b8189220910c60578611125e29fc15c820704ba1ce439b86e50fba398c319908112e50cf629d8459078e15342e485c120ea257418b8f57210e1e0c3c4878d0ede0cf41b843d7821224742a38109058a01a476b84e112f6179433782130fea24fc3cd825f8c2209d431840698212253c06f90f91042208c23780f9123a097c4c382cd0ca61a3c4c1854500d224fc3088275015e41f43a387490e961c043b5879b01f6384c02e895d1c8a25ec1e3845900ae3ebc10083d7010a1e4c1cb84309f5f253c48e82bf125e0bc40c58fae80d3042448e894f21f2097c4c388231042194c347906321f224744a7892f02fa208c41086530d1e260c0fe82cd057e062c6758cdd0d32339c2af8973221201a212fc2bf01be193c85f90bd125e1fbc3fd87010e6e1d043a8829f053a05ec10390c3127e184413a80af04be41f418580fb025a260c0fb805d0ae207c2861c2eb218609c43e150c385d60afc83e830b130607dc2b890c2a17b117485e510da21a07ec0fe8a08a21b2a040fc8a508d1f0b3423486c10d163a3c3474dd9840e3762885c5e50ce1442604f8f979f2e005a883c13b02e544162aa84c320e9440e033813b04021cf40f84e958ca61b0474a8296a10313b41da83589d2704fc840406981763884225801700d20cd41ca8fb90d323342347c653059a11a4360868f1d26096a880c6030bee15e2303c6071c19392e3508e4b0d4d42fe327845d217d43fe2a381f9212143f627783a70b55418e4c186210ca60bac350820120c62472398c2eb0e61398e1ce805f1cc53e5e3db813f009601a419a80388b4f169c76187cb07d23e5a3bcc7790f1139861f38e610b4d43ee084894ea1f30b544a750f78212260a87ac497093e146226fc4df0a31192e0b7864b02f143ce77c869e8f63032c06787b0a1e316cc34f50ef862e2532876c5450b593b7604885e31db93eee7dd82469e7b130c0bc4c4988ce0f947078c4906492f6624c84a50aa90d461a883248b6303b42274437883216c47418436885f0684652437580963cf21b8c371085e0dd25d0cba117b109b61f883f304d943ae0bc816f09c6374a82fd05f0fed0d3e1a787f29c8f102472350c781ca197c15b4d699a2235a42c98d62a1070fcc1f8826d2106431a874c33300a20d6a873c493094218225d0c0cb019e2e82872c17d0351438e26886e2a1c31884352466d8c9e1f9c3364e039c06113c86fc65d0321312626584cd07c92f6662480c917b11f9e23787e6a1bb10242098b02a1b70ccc1ae50d98a5a06321d9c41b0765435e05489e8a1ab25e4869c39b1f553a4e749869ea1a3119c854ce0f2151433e2658608a19b33ac66881a118d5432e19a8394a19305f449750c7827e005a038c071002d431623383e4a18704e40f750c182fa33aa85fd0bd058605f485f50bd8c9e42f205dc0e3017542fe3a1829ea17b0b0c7b150bb9b0a33fc0cf8db0a17315bc3298e950d3d42de7888de2a16b019400b5065a0ca372a859c06d1bcd42c602e8394a15f391480b83589e5b028c7964ddb874a0c5c6ed846a9e5b107c79687d9009e3772856c5470cdd42ae0518832a1530d0c1f250a782360912852c5e31c4d428e199903ea14337747454e458836391284fc17d053d427609f8176a13709a41f3509983f60b4c2af830b0b561f343a64eed874e13bc77683e91d01425e02f8f00a12b179471e509383f607f448750918616394c3374f018abe398c76085a89cc7157c1c147c59cc618ca218c4311e010b7e16f87c4a11f15142a38ae88fc70bac3f14e1f8d86387a78bc5010a122fea666cc7b1eba3332606c0a31e2d301e60d8c0703363032846c31107961002845c5450b513bfe1f98efea1130864058808ea10f34ac17f8d74a10b346463a81a71a59403e0338333201d420e090811d04d9396e68c8d2307a630fa6a6c3ef1cb5345668a82fd0606349268acd1505fe356a687cd0f05fa0bdc1818d169a1f420c68782ff1a99420e17c82f31a1942061998038a07f0d741ab8d49898e1b8a46bc0a511ae236404d462f85ce0a6c7258f28852f194c2b886c10d3d085667f8d49052e3612023c41308ba0c5c2f28215069101160228001008d0f9e31783e70c691ec61d384ef0f6138f622c84091c79389630882750bca389271ec4ef062e38f431a47e781be1f9a3f6c409207d02de1758621016e0a0c3f6483385123c4a418c8311066005a05ac84d109e005a027c0b5009e) (ReplayFast.packedGroup 6 0x1aac2f2840904be3a5c4fe80db1401140e285850317f5425622b86b10a45403e02b900ea0ab1acc82a452f889614ba844c40f21b9419e2039066809f10a40274ee186723b8276fc4691dbd3a161cc8e8485670074159505588ba415276dc3ef1db53ca61738f28a10f15c480d4ecf87463b3a840c13d02ed0dd61008374967b115c2298b3c9bdf0ed46f7507f8cbe039415b80dd08ea0fdc7944f4787963d1a7a2cf45048941ee6c78ce90332348a83ac5c721e141ce09090a6a0e309e449b475b8dfa1d6a291c64f0a86148a837c3fb00713db63ab87ae8177027c05d4e059eca07ba331c4ad0cc63812624c2031ed91816166860501523124343505d865e1be2809cf051f91390e1008e429df73c142354e098dc22e523bbc27f1c11183e3bb87630c1d1f8632987e08f6309f477d434d8f620d32350d05d0d413b7618b8edc9caf1b8c80b8e568ea71b04329846920461d4c85c8f8381ca404a7a9c01b097604a229dc31711850f5613a8279127d03ae8558f5301d60f5429d82fd021a042407583d500d225ac27783390c463e0c36189689f070b34329825b1b1618046e9453b821a042429d460d827e00e229dc06912d613bc4b48653059a11a43618e170902096c34583f1072e178c29d860d0d3d2976849893103f2247a16cc2d914b93d4e85583d51cb241ba3a2c7450e3539f62778e7c9e9343bc4a440eb9ea60f547978f48813b02740754f539e9230340868f4b80d22bc27a4c10920de0f542308deb08e23c8e03489569c3f385c1f88e1e9d6b37c47074e79840a3e0a6f7c32f1bdd3986090811f0561393613086a0903318147264815821225723f4c0a90c0a312473c46f980de15cc382462d884a3ad2307c32d07320d2a306c55d1cc10f7626684cb07b9180e350869f0ae20bc22e7c49b0aa50f9e27783e68a470b0c33943d98b9e1b4a1ead0ab021a01a414f810912dd00b6016801686e710247a4431b8582179477a429fa1560a7c837837320de3b44084810d1276255c7a5827505b2104c754825f12d61fa43a8907106160b1448b43198bca097a14fc60320de0dcc8398109021a084c7548ed11292205440c89571ea6037c16a82c10c9e104c2778f4b1e46259c1e3845b17961fbc3fc87f50e821f9c3c5879b053e0a7429183d507b218b418c831b010e183c306848f0df13c8e768895709de104c2ad9047072e0c5479189170f96150c2d64f4b8bc617948368f4aa0e741cc301c0a30c0541ce837810906e63aa47a9907183fa245a837c109021a418e03489689f5f006c09440eb81d642227b1c5e517953d5e31082eb1c95297616d8a5c9ea704244b546f98df2024a7a8c46310c13d2e03489669e3b118c3c94779862e1de4789c3991e393bee09c862105d609ba723c45b1c8d3bd66f983e69dd3116c5e5472d881e1cb2767c1fd203110d622e8673086a0db2761c3c10bb53ad61e186c909053a5e1d386069cc715bc70947798ef2398a743c3171cc539a683f80d28c0f116418b84ef0c0d398e204845907a93976329868e9c4b38942274e419c8215bc2b88a789c832cb42bd8a809c7b028c1638e408f270b1c3c943618e0202bc06f82dd0fce03ec1b090b09c2718841718f288c0f104c3034bed9f820c3c7e247e18d821d4a3cac6530d820a5c17886a08ed3394c185475f8c223df2034d0ab00d11c1e19783b5207d180e1418f128bef11741628f628b4f0114376870686a3180c2fb84ac80d301a43af83510212118c7688e590ca61b0c70b8fad09020fc420183970d3e15742d3895f0ed225623c4ce591c251da640888130ca60b3412d868b099617dc29d8579125207ec84b45a78ed213bc2d3878906c60cb4761853b1de51e264b88317059a0c8c17e8d7a8b4f13bc3c48363065a169c1bf853b0eee2fb43cd8e5c8f1325c474b8e3c8ed325d44be8363065a116418b837f0ed21dd429d84fb1dd22fb23b2c1fd21151b3e3678f528ebf0d44372c6c31ee10d461b981091da2258c1a885e31d52262c83689810dca09d44a2821302120dcc76889631d52262c1a885e320da26043728275128a0c5c1d384ef082611bc4aa80df0c421d944bc832d0f2a0d24175875f126a1dcc73147659da2258c4c583a708c60ee4837847d07da24d44c589230aae03742a2817d19f11b9618b83a709de104c491854503fa1f142d683e90fa21d9c1a4435186e60424768896308263aa44c584ef074e0d444c08459062e181e1ea878909f61d943ef87e086a3262c37282711da2258c1d384ef0826188c20c855b20da411c0548607062a0d0c1a88f2321d6248c3e581f721d91b967688963074e13bc20984631c7a260420c83d701521b944bc4e258cbe0adc336c53706cd0dce768845d0212118c7548e690a821084743837312b625641e385e506c619b471243739ede150422e84ef074e155c1b9907b062e179483989191e4610d41628eb486e73dbc1b98ecf0a82197c4b88f51123615742af82c5125a0b9c39c82c7127a0b646b74ecf929a41ec4a543738a82117482a907106e625c2743c4211cd2150422e810908c60ee48378e871d9e256c712c94701ca389410989389d9f118c23e83ed0a82117427783a71dda24b44a681fb01ca197c2d6844f0f920d847674eeda12a179417e8efa9d0f3dbc06f82d51d0e24a485f89149d0f117482a87f70f9a)))) (q (q (ReplayFast.packedGroup 6 0x24822fac28b145a283c2fa8e7194a6217442d86b91cba29422faca2d141e1aec35e886510ce397452b446588ca194c2fa4a2d8d6a1abc5294a0f94aa1aec52d4a0d941a0e7c7384a0d945a0e6c513468f85161a3c24186bb14191a3e3478a0e9d1304344d04a0f85120bbc6e486bb10bf402448e468f941e1a3c42f82ef1341217e35486b91d123f9a347ca0f1eda1ae41448fe510be1a3a7f2c1091009217e754885e8d1f194c3478109123d3db61448f6c9d13118474482969edb04244904a0f941e42ac7f28f6d0d521ad46fe891d05de40227f3c2ef133d3f967b686af12420bbc7d7c10913413db649182ef1ea304244d14a0f941e1ad42414f43898616bc2a946f7804e0d140208f7509f113c637b8718863b12cc19f858b063a3db42784f2b8a4e16d42aa4ee795021aec35a8a871e1e2a223adc5970c520d1c27c409587a612e404380950a8e1d6a734c087212d388e26c802b1fcd38362638bbf864a383c37146e78b8a1b9a55ec4d9177d2aee26c8ff8956b13dc7ba8042954f12842ac4a01940241f254fc6b901d50abe1579066936f38dc2268ee692831ae403447958c4209ba3c1c0d31e3e0a0c3ca42af8f061dcc78942ad855a0aba447c51719f51b3630a84b6813b1b3455a8941013a2af44478f2d136d25060878940952717ec166868704b61bfc7a1800a912317ec32986bf04b5223e366810d15691b3604e8abd08d20b3436685fb1576223c4a08f3501461aa47bd80eb136d223e04e888f15791b3604e8abd059a11c42348891089a038434489b70d521b3455d8069154d224604e8abd1c462504447c88f1122042474689b68a6302a470643678a620d9a04ecf2b156a39a44a08a9f1526223c448810d136e019404e80169e572a7c5498e691ea22502734ca9f152604244db8e691cdb0ba42744e69821226dc54f8a9301ca197c6e883f907fe2fdc8348f2a953f2a7c55d8e6d136e04340848ab51282028c1468e689cdb223c4488b4f1282043c55a846308462ac675d847c953f2a7c8558940953f39b47d78ab10bca3ba43fc878b021e2ad42318deb153e3a1c5534faf8cca0a7c4db888f112239fc795c10f156939fe75d855a9cdb1ad43578ab50fae2aea729c6bb01d5386e1fd835699f7109c1ae4cbf82420474133450b8966142a648c0e90cbe0ba415b4c2b891604da60ccce3196e06f460c4c2199f606f465f4bbf826a3f942794b97985630841a28b96944b33bc1a28bbe94130d146484a078cca0a7a502c5fb14070a2c7994371862e0dc24d9c2c1058a2892303c9b3136226e44db85e50c0d28067298522935f23d4424829f11e1269e52c8a57053e267a4d2c86710d60a7c416433b84a20cea367c0a31e550b6616c86cf135e0b4c4d246cf85a20b5c4d342d985aa0b622e7c4910b9d1a1625f8fae8907282422fc45f0d92117c24186d11419120e7d68a071406117c73f8a010d0a283c2f28e870f061dcc367843f0786120c1f8869f0aba15bc7898a048d9f386c22f468588be39fc5008fad140e280c2308e6d0d9e194c24083f1140a1a7c83a855d0d0a178c3bc445f8fae117c50651098e3a39941d7869e9b9b44246e68d7d0b0235fa884cd811b12165c6c650b180ee03fa7aed0b11ebe3d7466150b198e232240cc8c5c867709ec19d90b0a20b0064258834507a60c7c87ccf6d09ed385e329846901c2385c36183ed07e20fcc34f905b1bcd43ce2a3854114953a261f8847e8ceb3a2433a509f881a0e9485e87358e6a3eaa161c64f0586427a80dc717089a38da283c5070cb6406a878c4251c212d3e05980a3051a2d3a877cd91191e067467550278ca611a43ed86a307ee188481382f08dff17f4261800a8bdb165437f45e98c2a1a92049c36906820c72006c00d012505fe1e9817f0bda17a21d6c58506f60eb2876c6b514a143ae82b90dd91de1abc47350c3a1861ad43578a82a1872a2c35d8a8484230844094429f8d5e0a7a85cc70d0dfa025a858c5dd0231049e00e8127008142b625a8128a12f094484b4107889a041a3a9c75305961f82796c0e11c450dbe3b5836e88830ee422046df9c4e08d47964095810e0f4c2ee80950dbe17aa3adc0950eb60c82853c087012542965f283451af53ff623485290a56113c077868886cb0d941ca443986c60f1c21c41279ffa049a017c17902e200bc0a2509786be1cec7fc848b02310dbe18b836ea0d3118c82d504b81be02bc16e80fa9c4b197c71242b5847a0ad27d8c0e11e8d191621586449e8b00ac0da813489d30384081433789d20cda78dc65308c21b0c3444e658a6a0632505c4690cb20b2c34547cb8c421a9a220c06d20d210f4220838f0ec30ff407f46358cbe1a7a285c3450639117e5058a0308be283c3618f2f1c2e194c2308fad1d5e3dbc1f88481140e280434f8397077213bc18b855d140a3c4c1968e6488bf282c501845d0a821aac78d8a070ab6106422f839707720efc5028a010a160cb41b1841309de243c3b08279062a18d482587cb0fea178c2d682ff0cdd3c6e3558a030bca3a5c7688a008da30f0c36849ff8c2a1b1478d49fd8a6e063a4c7cf450491142e3558665053e263c501845d13fa281c2f2850b0fbe1ecc5e5872913fd27f650180d713fa429430882750a8211743558665053e263c7d88a0908be1ca44ff82c11efa104c6f58a008a17) (q (ReplayFast.packedGroup 6 0x239c075884701561ecc81488ef0c9e17dc42e40ab81c20e641b188e708260cb423687751e260e042ae805d136e03fc44683f301564164308878f11b10a0e07d828306de1aec81490dc850703ec288881d01f60a4435d90dd1162211c1028413065a230c1b183990506017c43b8731052e223430580af1186211c236801302121e3c41188d700a61e0a141c8470d52207400983810efa185c825810906120c1c44688230e660a0c0398c0e8a23239c1dec10d10950dbe473902920ad0bb620d9058820f0bb438b80bf020d016602c8517205903ee07d851106de42ac46940fb8a22108c46a883f06de207485580fb0c2a030a07dc81b05aa037c07d86650946125c1b1845d0da2209c2a890550a821fbc3638b910fcd03ee51980ab0d521acc41383bd0e66206c409880906c60cb41cc805f07021c0c07d451191aa20fc288836f103a208c52383631cbe23bc52789ff11c5293e22e830f20aa1fbc7e087e7078e2362523c51111852356288836f169e1f5c41148d38e5e20aa41fc36f21562002288d0ab0a220dbc08688008a230dbc40e883f0dae144444ad0291055144622b86d70c2a0a4418784a307c2207c288879d0f3e1dcc3d98895104e1b145eb88d310120634409881b1e263f4c18b81c119e9225682a881a8a233f247858813072e0e8c2888826907f1ad41b7902910561b5e05986d686df043c41f8eab06de0f8446c436f907e2254755836f205223ba307c5fb0516002a1b7c4a70956125c41f84a3093e207444a8eab1d3a238c3548291061e004c22d861517ae063471c8877028a230c1b788cd11610dbe1b1832d07320c5c307836f0eea0e040e081c71951183e18b840b055e3c4c064860e91a70a2c5a643bd877a144244ac83f0d52225435a81091bfa211a44ac109112a213a468c109109e211c72c8848919b0f0428848958e5e225241fc109107e043c3eb8846912b043c423483f907e1f5c08788949113185444448959c72223241fc7d704e60b4441f810f10ba0b0430a88c3217a1fec3a8830b20fa07e4471887711131b145eb483f8fae40a408788ee903b234440e87d711a520764688a47215620741878279149e20fc52c88952052235471c88890c22411c4664a5991a2295632f846301ca3d1a519c6191465293e85581091039234685588d11039291e855881d148e234608788d0948f42ac40e87d711a61abc46a9029021220fa466c8cd06e617943ef8a3d8f663ba220fc0e91e8d029e20f80a69467108c8464a2d817e423250dc397204a22a250cc52d1fc11db618b8ecd06da1db43b180c906951ea619683170f511aae3558eec942708e432049a388da1e3e1cc832d078e116418b8ebd0f1d267e1cc8a76933302cc85949239246311c0678b9c9247032c0648bd490d703245f2486980ca3a9215dc65f05751f8e74683ea8f9309cc13a8920869b0d3470b83ea869b0fac39787c908e20cdc1a68991142e01a4509434d87d61cbc1a687e302123cbc49047e3866e03aa1a6c72f1342184472c899f086e0cdc79788f90d863eb44cd834d132d1f261f586c30ca61c5c3e484710fc6120c19b8ea91ee210dc0758997133e1a3c4cc47cf89de42623e4ce3921561cbc7b647ab88b23a123afcf83002d0fae1f58a190ebe38e44d1475fa156248c19b875e87d742ac491833707d6268c3afc10b14aa1f5c52d806914790fae8558923015a1d7c52a87d714b6184413b87d714b610dc20983370882291c236832d0f56293c1e383eb09de3aa452c47ab90d621a473f475fa1563f9a1f1c41f1c4e029423380e11dd61eaa053c0a707c51a3e196839903f6157c87e8ec10f9d10de8558ed1086e3aa451744379da2289c7688471066e1a3c51985410ebe26542208a29073a28b4241855f03f610dc2d487c90f6641547368a1a945b3b443af8995122b0bbc7b9475f9da2042448a468f9da21cbc5188471066e01a44ca885110a63a322fac4090bca1d7a21bc39d066e01740358f0109050cde21b86a9066e1a3c75885f4941f149c5c78ef88d1f194c21b84610d521ef475883f10fb60b3471543379d5610da01bc037066d19161838d0c8c7710fc29c44378c7639c421b86a90d761af43478a570c2a283c322810f123d283e35e86bb0bf6295a347ce710c761a3c448863a8d1f1aec4338f508c7728b43478a0f0c761aa421b8f328c7728b450784370d1e21a44358fe30c760c327f1ca2d1ce2283c3548615086e3f8c7f35097821e2482285c01d0a1539c65168a55112228b47388a54945b28b435a90968187004c00a80c32119425e21b86a9212e002c33285130d1d140e30a84270a06192284bd0970936124433286a90d1e13f42b682050ab2174a84bc85d10b61994354868f0bfa2fec786856b17a541d60a28176a0d332bc60881bd19853f9e08789229fcb16bc77c4f5190ca3972742c3171d0917d62fa8a590d72296a2fac6af0d66295a21bc4371d5617d221bc5f50d5210dc7a886af0d723ac452c4f51886e296c3598a570bea1aa475844378bea10dc70f468f8d1e295435e8a588d1f1acc876443785161a3c2fa828904fa3f9435781ab0d523f9c17884371ea2248a21bc2c70cbe3c6c5058225086d3f9e35c86af0d523ac470b8a589fcb06ac7f2443781ca10da7f2c86710ca1aa475887bd14ae0fb43598a5b1d1a3b7c1784f6d9f5e) (ReplayFast.packedGroup 6 0x19c4086883d1072115478987730f3a3f24815853a8ce3043441a46258c2a1b1431a4617907a1504427460b8946127c30a86bf1e1e0a6c2be45f78c2a0a6a29dc6b5109d12f630a84791f462fda23cc6150d8a3b92209d0ab103a011c44f84130c16239a21cc3d31899104e41488c706c640ac76888f72092219c45b8f5511ba151c1968399082a1db21e8c06911850d2e46d85e511e90bb61cd883c8507338466481a118c5017e42486b7081e115c23587a10f360c3c7d987fd06e6178c41c834b1085011e023805f05060bb421c904507a2211c35c8e39082622343fd827505a21d4483e885c88730f444a090451185104e82288c32052415447743d1a08a238a176c05f081e1aec1418047103a03ac60682ed07a2434c1d188c487a3103c35d8fab06df043c40d42ed86de0bb42fb436f8f3e1ecc35d84531ec6043c1b740ab81563d8a141c283008d0dbe44a88008697106c7d04283861e040207dc0b31c7d02ae134837280bf03ec02f88e7103a011c30582ed11ba02ac81788f08157239c25184a70956127c24b8e9d07463c2c3cf87b3021a212c814828311ed017e768804781560c3c7e0804700be0d2c41181092052211a1a5c10f021a40a440040c78946129c255849f092e3a741a588f08157017c02380ab06de031c35c834b8d76238a063c04701563ed41e2805f06de422407d90f5103a11b418783d1116a238c46d88c5065a0f1c78584531d8e0c5c6ed879d0f42367431286290ec61e346af834b018e0a2441343d1808e02ac7da83c500be0dbc84480fb21ea207432984130aba157c1e8830f09de367425e84791f520c5c3d088730f361ce421c888a88f300540098fcf10e23c2c39c87a1110e1e6c21cc61104ea1ff2209c0fb08263ed41e2908921ea2074187843909de36746d586991f461a546cc82d505a212f429d883d08f2221a29dcfa91e0a3c4a25ec53b11b110e67da88b1115a229478587a30f9a10e223cca2d016e10b2209cfb5078a43d46d68fb709de22b44528f0b0f461f3420984398eca214a209cdad0946125c2c085551b610f4681480eb10710dbe07d88e720520ef202fc04701f602ac40e84a3094e12ac24f84970da6017c1b78e9d07a2239c45b8b3d11ee0e8c7e3879f0f66148c43343d1894e12ac24b80470946127c40e80fb01561b4c02f836f1d3a182487a83d11f6e23bc82188d887a3129c2558497008e128c24f881d01f602ac369805f06de3a7430490f5061e0f4445c88df09de368c6de83d318a6028c28843d1903a03ec05580470da6017c1b783a32112129c25584970946127c74e845708d61e7c3d98bcb0a46179442c436f916a23c447188f511b60e7c35d8f0b0bca28f43cf405f81f62074187805f116a23c447188f5073e1aec22b8fc70f3e1ecc5e585e3014e0c6e087882680bf03ec40e84a3094e12ac24f84971d3a017c47388b711ee0e8c7e3879f0f660a0e82a88c680bf119c02f84a70956125c251849f1d3a03ec87a881d2082208c4099031073e0f146d6405f894e12ac24b84a3093e3a741e880fb21ea0c3c13c846701520f94141805f1acd0a0e0878fb680bf017c1878da3094e125c75f8225046a08e46298d4b1b1632840108087057e42e46e2405f861e368c25e84c11b7a08e46504047815603ec8558047116e22d440986b900be40a4084883880bf42ac40988b7082e412445c88ad0212179477488390fea38e43cd825f1109011e07d80ab103a0cb41b7805f1c3e41244d783a105062a7c277884f1086011c41e428388da23dc42588dd118e193c22e905501be10e202fc4630636017c361807f0901017e00990ab063602ac07d90f506de0a4440e84a3093e26bc1d08479031a15f4039841303f6157c30b8283010634f460984ef00be212a141c283184e054461046178946125c2a84479935e42ac87a82eb0402185c34b8699018611e481a8283a07640c427782828c2f26bc30b89a5092e128c2a881fd10c6351218dc0ab01f643d41b7831b0da219c44d782eb2156118c18983cb0e061a4c34b844f018611e481a80ef134a0afc6e647038ce2118c2408497094615444d786170102218c4d281fd1a891b4633889af0c2e118c18984a30796125c34c869b089e15440778863134a0afc6c8467188c60c4c1e586530d86113c81a80ef0d150c6e16780ab01f643d41b790ab0522207418984a3093e004c2be807306361b0c813431b861e41244d7841303f6157c5cb805f0c2e2004425884f108609e4277831a8c2f1acc35c88f6882721f454f882e86df118c7d8836f08261a4c03c84808827372c1f980791c210dbe6f384e907e61a4c3de42838212212a055cea901f60a0c05588b7116203ac41c80fb116e0c3c81488b908ae043c71c8813110a3f043088275115a286c2f2872c815702ac1b7881d05061034869879d0ee63f4c02e80fb08260ef4784860b821e20a2209c40d21a61e743b98fd300ba1e7c3d984550826379c78483f320524164288864f058219c42f285f7821e207a288c10f1055104e20690d30f3a1dcc7e9805d021e0434400877b061e3f0478480eb10850dbe40e80fb05060dbc055438199d634940cc8d9086df0e7c1b788cb2052043441e436f8c9e0b0422b8fc70f3e1ecc33885e3061e231c2f288bf052f02a486240ab918603ec40e8283015507d60ac81f48157))) (q (q (ReplayFast.packedGroup 6 0x405c5b5802d097e044c0008b6502521c3437e822104662d8c5a9808707a6025a00fcb61000212fc092870f0de204c45a9801f00862d945b7815716be05b45a380c901e1010e25f8b61024a1c443cc836b0e1a15a419b8b75022604641f5868316e20f242cc85490a96122424684f50bd60ce418b80428263044c000823316c904660898119097e00045b281250e1a1bf41198b53003e04c41108b6282632d941198b53079610ec1f68087214e025c084810f0bca2684529886515610466000828b16c9044e17f8b6681e300a401e407b879a0f2c2618f3a805b0f24011901716d50006000802c801f11146eb400d868e2db2000c0f100f600045af8b53003e032c0a88b4700ee2d44013803d0dd6003c37d800c801f044c37486eb0e1604a4342848716e6003c115824116c6021c5a9407b86062d82021c32316d50026013804080030f240e18001001209445b183cd049e0f3c10f82a1005b0bf45b3400980f6010c5b580230e1e1bc4384873b06be082c0048b47005204c408c8b51036a2d84040802c82332d1c5b58079005b01041a08b6c801305ac5b08009036a06ca004c1330262122c004802b02322d445b181210059082e5b784d91cee3fe4015820a80871c443cc870f0de20f241148b6d041a2dbc1a987b9168e0ce400d8029019e010a114c3c9069e2dbc871832309b22dcc19c862909ed08361e4901716e213642cb84f509e60ce4314832716e501ee1e4807b0792070a000c3c90002070e26084bb16d6405c5b8400180021c5438583c900f704a40928023003e2dac5a990170ec603c45b3400196d209541e4807b0e761c240008e77026e2dbc24281290046006c5b58353168d00061e48001005204a48568b4709822dbc1a98b6a80f72da412a807b02663fe40e1820b968e06ce03a8b5080f7082c5b38b6904aa122c03d8b63023219a400482d3026101ee2428b6904aa04841148b53041a04c40d981c316c22d4403d8745168d0836015802916a200b45a3420b96d209541fb827107f204b41378447088a0f341e782bd056e087c5b18293041608340048c2a805b0f2c1e7802c8ec7069c0cd8b708eb30fb4227474580360334398d003025103be078801701de023a1d6c36907591c5e26d8ff30acf1d142b347038e2600f2372ce690dd11b5e58886b516111b462e482f08d2f0ce479842ab8c420bc2154c2ab05510eb604983410eb21e041d6460b808e182c1dd84510c15185e2f28e868c1721c430580470dca182c43c804710fe185c43e8463209241e443986ab10dd185e3eb860b90ee011c087810d10122664417453b868a2fd218fc345063d14be2e28556897b188488440938972024a0c1c199030511662938f42870b03041c24443888614ba228cdc7008d10968118046883f116476644138096390a1c2c0511d250e0e24d81448633033402142f788ce1b8a170c42508561b4a14fd0171f3a3cc20c1c1af00b6060a0f1c06b031503a625d8fdc80bf0324620405983c60eba023c0e905c2017c02c8047053e23ba023ca55008d0b86815804681870fc43ed4047808e1aa402f80eb00b1011e02380e900be226c79a80c281d3043402fc0592156011c170880f082e03a444d805f01c2118c7d8864d04f2194c71b88a32092220435788970c223d3c22d85e506e602447a642e194aa03a402f902b11de016485588230c46437413c82e1111a184417b88d90bca0dcc3ef87b311861f7442e42f788ce197c20f42e185c2017a176c2ed05ee0c0c69342ed9a220be46ae40e980be011c074853b008e017c07482ed00b2103c40e830f01c23f0444b8453181a224c7e487a10f3640a471b88a306322202074c0e905da11c402c8623061e0c44174865f083e11448148dd102060fcc1ff805d1dca2fdc369855d0b7a16dc1aa8059081e0e0c4548efa814f029c5fb4383903a22a41c18385065a2292176c6bb00b1035e77280a787fe374202fc0590826211c35d8047106a12f440e8413108e017c176860b002a004c06b883100b2103c22b846b0f421e6c308830f04ea097c1b985e3014d182e1cf902f1071035e1768047106a016471e902b0c46129c24b80d70c110bb602c8413008e20d440e80150026211c400902b109e0bb4109883085db115c356840f05da11ac3d0879b061e1fac6e788430bc60a5a02fc05f008e40ac41a405f8c2e2004305881d0826211c42483a300b2011c41a8623002a004c427871d00be20c230bc60b1092016435c8047106a2124311830f0946129c24b8fc12056210c2a88617109e1824826405f8c2209dc02f460b8826016402388350c4640ac36940a7814e210a25ed02b109d104e0238a551069016625e804700b2182c41a40598826011c02c90210c16030e084880e80b3016425e8413084618543638f350185182e52a8059897a016442381092156208a25ec0590826011c25e87d7113512f625e841280b3104c02c84bd008e1b5c29dc10f101d12f674d84bc80b3104c29d810d1092011c41a881d0d2e185402c8f290abe20ba02cc697103a20f41cd8849008e20d423884a3092e182c2a886171b5e0f14087805910011a5e25384ab092e11c4251849f10923a7440e883d0736011c41a830f0aba182c427810f10023f04421882d1e163efc7674671821e200229dc047082614ec31286708a772334023881d0aba) (ReplayFast.packedGroup 6 0x364a443cb2103f629da442cbf1139d070e6c981c3183d18ce30882750c6522065e48d1b068234623fec05d00de1ff44f045218a4200a426d81bf026b1b6409a487f85a20b5c535487d94ee05f456740958042025243cc6b90d5e2d0243bc27520e121ce30880aa90e309d46f9825e90df184413a80ab88b602aa433d02b1cb920c61c690608f1b08143c643ad803a0eb218fc4b3063d198622d8830824b04947b240c38d86030a10dc6610435024e00e8092909f15b42b5856f008e12b2055c6af015517d622d85f4907f0a2c5494835821e2342418c6af1ec520be25a8e228d1f1ae4347482986f61c5e0e38716904f0bac3e141f39f2207ca40fd0130ffb0d8c3fe481d931a09cc55f44658d821192409c311062618b2114c2291c69203e0be8a529013011c1dd838c8ffb0e6476a47eb85d61ce465f85788e271c4c87983ea8fbb2f4c50146cb8d962812370c6e10af11f3e30c82810c8d0f761e483dd052906360c6824e8f931f2435e86b516511f2659086b316491ee61c780468b5315042d447a1808e3e423cec3171af511b62368f208f1f13e47ba80448f1b145476147838abe41aa3c0c7f70e4a06a23bec31713a51dee19683991d011a963528a9505ae29b23bac4cd06b11a9616982d114c9190e35286430d4d1db66088bf919851d8e77282e907fe393a18ec4d706391d8608e811b040a05c22bcc57b008e15e23a2cbfb1e191d0e1288caa8e771af435a898a8e0f1af435a8ae88b530ea42d446438ca61b4a118c17302ee08c4321417b82f606a202ac42900aa1c1a39ac54507d51c4e879854516751a8621e84490d11089e11386a08e1b39947864709881e1af422b864f05820c2c3a4874b0e9e1ecc3cd87a50ce618cc2cb846a8e0b148c3a182c28dfb29fc19e462d872a011a132c2652156259a132c265021e2c62132c7050d8e2c743648b1b0d5209944eb862d163e42ac37b8967159a09e416084411da224545898aef0dfa29d2382c2a504ca275c45f88bd1d7518b63168e1713ad1bf61d087ce8def0ba432f80e108c6372c05384e907f2416a316c265021a2c62132c7d7163a043458c8265153e2c6a132c1090c5a259a131c66d055100de1318265006d198e33686628dcb10ec1028f8d010915262b7806d07760e44382844b0ec113f60ca8ce885070a0c2a4819b09f915262a48c848d0701542148eb317da428a335c01b0bc119a60cd8cc68bc300a426c8f788bbb2f240cd8bb68ad330fc0ca8c368acb339c0dc8c0a8a97007437b443b862610ea2a4c283032e31da27ecce1032a346a19ed0cd09fa0cf469244fd9eb2065c63e438d86220c4c1c6804689ef3d7427b84fd032e069463344fd98f6067c62c44f79eba3d7c0d38ccc8433086433544e186220c4c02383bb093912fe39e90df0d1512761c68fd90ae627f41c7448d9e92251a245d0d91cca1a2a244c48918fe334c0ca8d0c8913122466081a118b512260cd819718dd121e5068a41146a0e94514443b862210ec0234447836a329a21dc3bb071d0dc61d38370883f107c06480cb1771107e5cc80cf18690e0e1c1818c882313f42f7440b86c6107a1fbc4910939030e0618e148797112434d83948437086c2f0436b8ca61afc34540cd819a1f2450b435399b2336c3138cd4859311a4164425b86a2195412d4327807a1c4c7fd43198922386217dc10d13a10a861508a810d722a0a15bc6b315090a8635e86bb150d0a4e213835683ff1ad435e8a88830b011c7c4857c830706640d78183030a07fa137c41109c210142058984841b1ac4106424f9eba0cda114c65b0cba15e47c942278cb619745ca8f92841b0ea439a8f6a841712bc28e84f3200a15920f3c4d317f5070e1078cbc836706f40e08cba82ff133c7ca4137a0ee265a099c54120be4152098c3b91eb504960ef818a8227076c0c540d9837207fa066c2790f92244203dc4e503ce0512000c00116aa03340b2800116aa033403d823f16e62dbc06c8b6b096608c411e822716ca2d4c5b1862900421774089817e81b300045aa80cd0792015c3ea40cd80f600045aa80cd04622d92066c12516de2d1c0008b5500f609c411e8b53019a0fb41fc80d907920fdc11f8b730c8e18a44bf83d316d604c43ea412580022d545a3807b047a05341138b5316be2d8c00c80cd1cd200a4374803c80f72d9c0008b5500f604945b0823705f62d92098c3c907ea0fb43aa835a824b04945a3800116aa04c41218b530032051c0ad815f16be2d945b7802909b204cc5b5834506321ba41af813704a208bc5b14133805200045aa824316a600641e487d5067208bc18c86e516c504c6092800116aa0f245b98131028e056c0af8b5f16ca2dbc25886290eaa2dbc26c8b47005200045aa8b6b068a13dc3d6835f026e09441168b62826300045aa813102b62d92098c125168e2d4c00c800116aa0f24066814702be2d7c5b7802909b212c4314910516d61f5419c8ab4824b00040ae8b54823313647a24113867e01fc5b640f1896a025e26c84f480f7111c7834043821e0112016c1b71ff5007e26e807a801b1c2c856400180022d9400f814f16be05a45b78043168e00b425f801b02521c3c3788029010200340204043803e00040b38b64805b2dcc0008b65088e10ec775401f80022d945b08113003e08d45b9401f96c2007c0d18b710792)) (q (ReplayFast.packedGroup 6 0x9c692801b1af6429400481270dd21bcc19e835f0f3204647fb8cbd03ba364a021cc8f1a4a130c2e1834f0aaa3be46bd852d1b261304675833d0a3e3f7a003c00700fa001c0218d251b2201fc6c2859f02ca362c2ed8057068635ec1b48fbc808736446928c8f0346001c03d807f1b0a015c2cf80430bb628bc1d28a38808705b468a400781d2001c0af811b17ca3644021808106b20c3c3aa841b21b63a42021c08100ee361460f80270845001e074807b17ca3644003838101e2362c257844909020ce469280431b2611d40f082f91ae1010e7fb87b50de2010a240cd911b1612bc692859907022f941a18d7b214a00742f08cbd03ba174c5798547161d11262348a0b097d108e1a181371af600740c1cfd50125001e6928be51b2203c46c58599000e36142ed842306b21d5420d87bb01b328e41cd8a42800f36446c584af1a4a1664224833900f2307c7eb8183197a33ac0ee8d931fee001c06c44499a4a36446c585990686429403c8c1f1fae060c65e8ceb03ba174c5174423868604dc6bd8369144d03c60b18d1481d32f946c8807b191e03c46928423034603a438786f10672010a211cbe501e2108a022c0cf0089108e03d8c8f1a4a36440d180e90e1e1bc42118d25034603a438786f1003601ec03c8c1f004e043c01e44239b0a04dc02140f19b22323c078819d19d62f942118339033a33ac0e88d930976006c03b8c1f004e010437486f306be1e647f98255197a054c6c544238892108a23dc70b1ea511260e8811f072e0e342248d7b064a0c8c249818f08263a42224c1371b2636442c28369040a2bca078c0f1084702046c242558b023fd2078cc8f04aa35ec5f2801b01d21c3c38886f10f32108c26384d11b1636541a385970eb603c46ad442397ca0c9419c8041004e01dc60f4255991e12ec5f2801b1e6e024a0f1c7991fee364a09bc3470682362c3f98d7a817f095473b407b80f62e2405f84631e6a3ac43de8f7109020fcc76f808100f2379c2ab8d251b220be42118d7104c60e0409b834c81b7197c3518ee3070e0fc423d40d784c223fa05fc07b01ae01ec05f8b8701b5061e20389a281b7109432f8f8301b61894088c56b0ada1f7206dc0db01d608146928a8303f2294a06dc9ab040a34940fc899c817f01ec5c48edf112d01ee0888eb100f502f61af818680f7036c48a80db00f602f413e8d14817b02fc0da407b81b60444032842500f601dc692844903c633ac0e180bc889304043c680570a2a3e947489016836b0384858407b884a019427482051cf2349403d80bd90ea3a4419184491af501ee60f8de7017a06e40da8d9300f632f2224ca7714e20c5c53d43cb8c3e05121b5d0a51b15044606d811101ff03843de83f301fe01e4152411181b60dac2248d85122a13c45908b2d07322c1c0888077079513c648a8d85097a044403b8d2503f6221c1ce8a78822303e408844bd9fa22bec1d38b148223044460f444981b6245404083cba21a3492088c33900ae2f940138111019e03246ad8c4f047608dc6ca8c8f00363ffc34241118b4e04421b5c0db00ca42cc03683fd01720f2c1b5838e879710f41898449002e225c5ec868a86d7036c03680e102060dac859406389e2018a1b5c3ff07fa2e241e5869f070e113c2348896851309d41398b3f169e260a078c16902ce056c0a78d8b17ca323c65e84b51fba3b2c07840db81b60daa130cf2312c1036e75880db04c20a24843843f089a03dc10190df0146401c68a823706790a2613080db113e27fc87d84bd19d60424864900684c3036c423884504c215c48438507087e113407b809f002e440c62442619382227c4d588cd1339036e06d80eb1b92098410182891a29098646982d501be2c8c541877d0c09036e4f98847108a270406d8733040626d468a861104ea09844fa80ab13d2119c05486df01ee313c4838f8f10d509862348e9481b727044f9889f13560b4c6b880db120e09e46ad8261197a08144458d2481b7276442288471f8a27a406d89cf06461e723bec4691152122c034887d19d518165a190bf14a5108e08484228bf327743be89ec86d7224c45f85f906d5108e07584228bf31184329868b1e36132c77c80c286d7181423486531e1e0dac34485270bf21552302c8d10c09234e567806915c523460758dc88c0b11a4329868b0d12132c3028ef90b9118164e084690ca61a242f189b505a218120e1c1ad035e06c40e148bf917e224a466c4bd218122fe3298b8908d21a2c34484cb17b2155477c84a304b21f6c0718e3b01463c7a302c9f113e626744da81fd0c0a21c420489e89153122c4078cea90fb21f451b480f95c6203c541489f85e20b646b8489391263cd444bc5570e6a3642449c89f115227d44498896917b1fb486b48a99f5a3abc19188a91af622d64808905062e23fa454ceaf1f5a118c19187c11af622a42ab8d9120ee22b64ea831713dd22a64ed89bd13be09944e489dd0cc213bc13c88a58bca426a44fc0eb0212108c4b489871306150444bc5571b21108e7578fad0f7a0c8c2118d7b12c225b418b897e912727c42a089d88e6b224c5a087351649225608489f09127224c5288541146d08f611f823d21511dfe3bf868d21be13da449c5430a8e2c8224ac495154d2236446898b0a8e25aa446c5430a8a25ba445c1b5035a06dc60f8ceb00b2) (ReplayFast.packedGroup 6 0x36e26e818d049e14cc14d80da831b132418e4021822200841e185da824f093c0c680e504c63892010c00d00420446088820b000e003402d8127065234742bd8615173e347c2ca81ab06ee0f2c68e86230672109c27c86490f5a05240b0835f195e04545e443cb878a346c58b8734865304441058007001a016c09383771a3e111c2648b9f0c2a15ec2bc851702c6108c1e287d51a3634642cd83288663152c5e443298f921c4c18b83ca8417049c003800d00b60ddc0888b9f1a3e11d466183311a3a165419483370e6a05f438380e50cbe0ae4117820a8223001c0068111024d11fe0158abc824f016c00381271a3e10445cf86bd0e69049e006857100b62ddc0038447001a15ac5cf856f0ada43ac24085db08fe121c69184d3045e38b45fd82271d8611d40938ebb00fe180c11c81770176420c01b44bb966a1ad459744879a3a347c31386671a3a3b0c58883431a320c1c1a28d0d02c22f22240cb9f1a3e16e428a8d1b08fe05945e483431a320da41a08af115ea1ab457b447f88ea093a23dc07f02e5111e08d811f049d063612785330319108e2f8872087972c3c35a8b0686ef093c29984750bee0642194c1ff15010a6e3de83f10536064206dc463049e14cc26e8de5031a039406d869d054a11fc1f68ec881b7197c06d8efd1dc50c76757851882230c7408d856f008e044218ec24f0ae211d20d7c223047238220d6c1af181606b460441af835e111a017c17109ca00ba010c5b905490036003800d00b60ca41e58dfd1a3e414469085831e1a108c010420b8c2a348c320866708562d040f1c10f1315008632d865d0cbe188c28e811b0cee347425784d709e6082c3d681ab0f2e158c1bb802102c205245e48caf0a42399466140219a3a188c08d850303c60d0c1e28c3f1a32346c01083690639108e47a86b511c50f2e194805b000e00341e58d1d1a3e108c34382390c89108e69085831bf2348c211862b04723432211cb27168a151c19b4411973e05060a08b3f0d6a2d121e5c05b001a001c198c1630c890ca6006805b000e174c2eb8d1f02ca2f240a68caf0052348428e8583026a071c03c8c10826b136c09a41418d7621e209ec65f0cba2fec7c98141027a0bc20f1c2430015078617590e083630fbc1f884eb1e7d04de28e8828824f03946f041198aca06c40d78c1c822f068c6c3400d800e003402d8bc91a3e093c224807f0bae346c23982a50e6903c60db8fee81b3135c26d8cb680c30f2c34f4043862218b2006c00700860c246388d1f1a42347400d84bb001a135c12a85ed06720d140308d22801b00343d74063868a0362030ce831a31016e18480068087001c12780630bae016c0218d1b1a3e2ddc69085850a3a112408b80dd08c611cc39a4043800e018c02d8337005203c408c802d0e321bc40218d7f1912006c020833906821fcc6bb405b800e018c01d824f00b632bc093808480b7001c19b805b02ae0182093c6dd0e3a044a08ccd8d0346322a031c063000e0c246388d1f1a42006c25d80790422304208bc4db03561b647fd407b89b6159c7fd40438a3a010a031c007066e016c0ab807900c231c40318c1080c3018403d405b80b6315a078c59d0b22363203dc30518fd018e68f8d0d004e006c067803d08f61baa030c33703460c146aa405b995e068c65c4043805a136c0db86d8807f38743aa400780f6001c021807d007d010e01f804302c23452021c03f00ae00fc03a8c1f00fe36146478d2508e23cc46bd805b17d2362c2d2833f00c233ac19e81af0085018653f81dd035620bc65e405b80ea307c6c28d251712364c2c9805b0bb2155c0308edf0e79016e2618d851a4a364c2c98075183e0184296805b0aa901866928ceb067a3f6a02dc4c31b0a01d460f8d9306f634940dc838d023e14b439e8f850ab237b471884111c0205644688cbd1fe600ac0314043822e1c2c395403f97ca010c01f815f099e051c0ad8d8b1e5632f46ad8d93010236142c58077215608141008c1f019e071c498403f80862f94647801b01e2361401f8d8b068e12d403b8c1f004e4034020403f81e236145f28c8f0036010c5c485c5098614bc7f286e717b21b6c2348d93071a14ac12c8ceb01c603b462780c900ee005c60f8391004a0dec0e0805b162e018419c86f50dda00fa078c081008503a67df8fa880872e2402180e901e204641ac90af0652155c29385d8823303a46c28be501e2362c1a38d250b4a0d0c6bd801d0966178465e81491a2903a62678d2500f2307c0788d8b01d2364c08c83430eaa0f04722855682332f946bd90a501b103a62d98ef881b30074259800980123dd47fb40439a4a2f945c48c8f0036010c6c280d91b1616941a384b50bc232f408e80e906b20c3c80b84cd053e0bdc1fe8331066606046ee8df11d6a096404785df095903a606c8d8b17ca323c00d80431b0a0d1c69284b50b4a178465e8f3101d2046460f8a19067903660218d250986049c06c833d023e29fc296873d0aaa156407284ff09c24174234866281b3130c6c285150aaa3be42958d931e4a164c06c41278986010c5f28b8902320cf453f852d0e7a156407284690cb2113c7ad866c8233361409b847110a621442438f87021a2652021cbe51a4a323c00d8079183e010c6c584b501d2133479883390782002477c81e30de503a664784b517ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4740bc864b09c61724293857d003e0e2c063817e824f083c80d856f00e5046601f8149024d041e14581070a263ccc00686ff001600fc08e8079063a1762088c32904b5041e08380750015041e06d803f001600cc0068107050a051424884e71f9a00fc0058107050a083c7874107801a1bfc06d800b020e192c0bc86191f9a2fa47874107820e185400686ff1f99041e01f814d0c1d036e01f800b03ca07a406d815700f217640df40db807e002c03a806f008e079408e800d0452133c79e40378922126c2ac400b807e002c04080370402003410281ad023a155c00781bf0ca63b7c43486d0806f002c102800d0aae3cac32982a2801700fc00680db0afe10ec005812702ae17641e08f310222075419b81550292055c08e8119199600dc08386230c4e430c09d81af0996156474890e6835f348c27e8c8c8223036c005803f001a10ec08e81d2820f0c241988c10806f320c0f38d188017036c01f800d0b660444005402f803a0c7a005c00d01b616bc01f8571035e00bc0bc810700a6002c19b81dd199612243158dc88017036c006803f0016149c37f8558801715bc2b885af09ca149c21d811d0a9e119473a800b044e0f340ff9017005e05e4080803700a610b20ffc4e50a4e07fa0d7c0db001a00fc2d9814b0109036e23d81af001e204c01f811d001a3c3c32987db1baa0fc41fd8337054204ec0ec842302ae05240aa80db088e1334265835b0d420e541e2841105050a861508a7f0231108e006803f035e1f6c08e88130c36194c2e48dd5001e04ec1738423088f1554295817e8847133c2658fba835f00342ab8423001905fe1d5801682230554042400b8bde002a01fc03f088e15c400685b30b6a15fc53f817f00ea015c08881af066e0a0c2398e41133e29c20d7c00d007e111c2da817f02c2049a0bfc5b308a216bc2da817302fe3e940d78176888f111c23dc5570019111e006803f0847194c2348e290d11104658b8b0716420e6459643ab88d2038c227429599be30dc1e98ce884b735f45ee83451ae508c61d584bc83ff133c08d825a83cf065466f41ad86220c4c3dc403f83ce003401f81ad0282185431a873c83cf003401f81d594fe2e1c39e41ad8e7a14b42aa84cb1bd9063623488ba824f0c2432240db831a07fa01fc03f001a07542678127035a075401f800d099e046c30a88090a0e036a0d6cf0d087e003c2268294824f00fc307812703ce06b401f81d5023601e41c6883e83cf144c01f4127807e075400684cf0236003c78786151e1a10fc22682950b8a172c1c680db8362284c0f3403f807e049c06d8075035907fe69085891a3900fe01f80db024e05043298469046106362c885a31b1100fe0ea80db024e06b40a0865302c618046fb80790fb60fec1f88653007e0d5a093c18d0afe036c03a8309024e32ba0c6c0db102606320eac00d01b607fc20881ad00ea05cc0b7817f0c7a18dc7e6800d066e15540ea8ffc8823144c23d85d883ff036c0068411035a050403c8075001e194c3ed817302fe0fc41ff83fb03fe137a208c0db1012063403c8075056f176428a800d1e620adc184888107950ade404800d0fb63a3c19b82830ea611cc46788af073223020c6c00d022207c40c690c283ff0d5c70e9016824f330c69085211791036e1028201024e036a0dfc5e91baa05060df814083ab2d645bb81950001074e74787da824f01dc09341ad822207c406d418d8fb63a3c43a86bb10f5036e77382a11e1e036a08cc1190ed905ae0db851d073e01ea0a8c3ff20dd04460d6906881b707fc15b4043894e0c4c2bc8042801b036c088815f001a001c0ae815b01021204208800b048617ec36789230e76260a06dc1110102001c00684110c4605ac08881d302a6053c0a884230902002c7418077066e111c0c680db0366152c14d41d3800e0034208816b022207540e985e888ff334c6aa819d18fd05ae088808102d510462088b9f037f1af435c86b3168505ae088800d090e001c0b584810822188c03b807d066e06fc223c1d104c72eac78641bf84c6016a0deccb519c206fc6c0416b82220034003816b037a141428b850d0fe60cdc5cf844703a2016c14d80db08e60d0458586b3160d111e0068007071a111c23f41bd890e0034003811108220a8422381d100ee0cdc010805b031a166c0de8ce4890f08040884481890235fc2ca8d7c8903166c2d08d8688ff1d1447986b511c1111e2238d810b0635fa223c58f0b363632211cedb111d079e08d81e687971b5c35d86af16150dde645819d19cd036e06d8d7686530ca46ba834717b50ca619f834117bd0c762f9884e84c700840d9831d031a098c23f431d895e12d464441b38366361a131c021031a306413181bd096a2eec1a3866a85372e9c5f0819d1775098e62e8c57037a300a02dc05b1afd093e1f88e1a83cf1854786800b1db613ac0f3420b8c4a1c32010c021197106ce643819d19c506360c28c1a801b08140064185980606746054127824e32ec65381c11811049e09381b3037e3072093cce7038e302a06dcc83033a337a02dcce1033a3212010cc57033a329a006c111001a1184819400d8042044402d8007001a118c3e08d1f01b634740938df91a46111c7b882a509a63eb487383f700fe08e42be90150309049e127853308c62ddc0c6829b024d0636127857b08e9) (q (ReplayFast.packedGroup 6 0x46416680ff054a3ac42ab8dfd1e6a01842a381070d6607f404181e4820f05540d7406180c2041a093c119059a0b1c07f82a5072e3ac42ab87bd08063dc47578dfd1f5a3cd415e81270a8e1abc0bc825b03fa020e0418d4482f3281c0f389eb13a205fc4f14127820e09e40bc8a9f03fa1ae4093417f8bca0c5c327836302fd09a608c8fad1e6a118c16682c7054a1f0413483c305da03e4503896d164e1acc15142ed96562a7c59442698232118c3e08eaf054a0b1c1668f351f5a0f0c1dc804704d203fc4ee8901132e26f44ed86af065109a64648ebb13bd09863088132841f101c3d5417f88ba19d41b6413d827a06c2099c5e508b60dcc1348f8a82331b1c21682c7059a046476886c90d5211c485585570646041c0bf838b0662074c150820f03fa42f43f7813305da2a7c1308fcb12fd0bb61ca890a82ff1b2416690ab02320e2c1f441079316041c4c641198d8e0e2c21186650212031476886c902320b1c216817f041e155c17683231eda17e40fe83e7010634b2176c6c9084619942ab810907160b1c08c842d02fe083c768827900fa01d403f81ad1c220fcc025844701de08846b4869905d9111e41d88370d5621020bfced113ee27444e1817f13d510b6768842082ff19843fc878b0c2e05fa211c6c702123b4436486a9059a0d341c589f913f607f413c8417024d0e2e08c807f07150a8e76882a3065228ea1f4c1af13150f9e4e989dd0bf20e9c2a28d9e87af150c2a389da871701d400f403f914a00fa1a4c4931f310a160648c3c84533f647bf41ff8c221e4208cc1190d921aa436381ff03cb0a1421b866521563b4416382bd0aae08a40708e37122a1084066845f06920794490434983f613bc1c582d306923bd41e6c5e504c90e2e50f86ab143907965268a3b0a820792114c437041e074c1148faf153e265c18fc6ab13350a162a181fd21563b4416382bd04b6038471b8441122a108414283cd063e0f5c1a489390716256a1ebc9470d56253218fc96112fe25dc18f8932879b25b4132893b071709d42fa42858a8607f4142838b217a1fec3a883cd04f20d2483e82d305a2297a1e6d0bd0ff61d443fc878b03fa1a94185827301962a848338ab2871707f4132845b0a461fd43fd879b0ea20e2c13c85e51b9e41f41698a6087171a94554827306150a16142838b04f20f3435585f515190f365618ad70d1e29a21c5cac915be2b64536831f8abe1ea2142c26515a60a14547425b8a8607f48558ed1058e0af412d82a1063e0cc41c58a9f072b0d2447f438ba17a1fe43b8854312c20dc44bf413388ba193c8558ed1072e0ee40998de901d6037c4bf8977078e11b2198c96d153e240218fd0ab1da2411c83683d70ab60c542f183970cde1fe43fb87710f9a16b46f480eb12da25dc22e85fe84b719942ab854303fa3b441638229063e096c70883f107e60ca485e81090ff21fec3c58751066209e483e82cf05a60b441a489a91fda26c21a4c4ef074e04ca198c9ed13a6419c1d380c917e90ca6132845b0a461fd43cd810913ba272413c85e507cd096e327854303fa19941cb83b90652117485e810902661fe43fd87710ea20cc413c84ef20fa273416887ed0c0e024412d433193ca17e42ff43298a8607f4132845b0a461fdc3e681090b5a277427789c8863f3b4415182b7153e26ec35589be856f04244e242a3937a03ac56941ff8232199436486c721563b4416382a3123e269c52b80e11c6e09e421081ff01390a8e08c86c90d8e42ac16386a9057a0a8c4c48951035e25ac0708e37122a42f404e8a5d0ff609d416886568547046436486c71da21aa415e82a3056e038471b89150842027413982d1063e151c85e87fb0ea20c2c0fc8a870bea29f218fcb2710e6099215bc6a90d92046436386650546155c768817f0a8e42f411487f90f1604244fb89d10c2e27aa151c6650aae0b1c15e8ae715a2079c13c854701c238dc114809d0bea2b72150c953140e23f2142c2790be9096e13e8ba0845302a483682351741083e2a08543132e281c51d41ff94ae288c4398a4a83cf2b9c50389c283cb0ce418b832317de033c6b080c9046631420eac76b0f6610d20e9c921140e23e20d7c909140e26220bfc9db0d8e281c5934119a1560b3408c4155821227da08cc2c702aa046435482bd02fe1b1c71c8aeb157e20741688ed1088224545888b35151607ec2af830b0e8e1dcc7898b2a82ff046436486c7168905560aa81190d8e01820bcc10913f1055616681190d8e263208cc2cd0d921aa415e82c7069a3b44075811903fa041c20b8279024e38e4220891502f20554185874b0e9a1e6c3e68bf115ee2c0453985450f0505e65518aab155a1a3c533412793be27542a284ef074e16b43e287d107d21d9c1a48315208e22b2083ced108e225bc093810682333b44238898b1652046458784171c721104210809d16662cec30880ad1345055616882d714dd049e220891512c625e43478934823327e40348b28820f262c4b789411219036e85e826480c304244fd403f88b6442a00fc4631d6e11f2006c39307220fbc21e847c800f001c005c00d00ee002a006c00b00ea007c08c810701b6002c01f800d143201e415b8033024d007e083814101b600fc00580330ca6007c0aa820f00c105563108e4c803f00fc08386530016036c00681190066) (ReplayFast.packedGroup 6 0x61c0d7854303922d3c1f0894d08ae07843cf8e071e16251c1d18e9f129507861458b4f07c21dac3d9866f1292178c1d486cd091a10d20e4cb4f08ae1ad429187f90f4a381c3fd87510fde1d0439383e103921014106892b0a461fdc392854321c9072649e892d12b60b440be830b0532094474f81c90abe25c20d7c10f169e0f8416382bd1236244c202820d122d061e0879092820b144c08240fb8172020c19b818707d6115c7448f0900ba02cc85980fb148a28ec40f8a30830f020c05c909682ff311469683d31a85041e14081070fd505e629187ef0fee1c043f387cd20960de41be901882cf1b141d7820a828309f431087b105d60502082c27d0d8a280c3b0841d0be617f4212884f020905063e183f30456191a083c5f30c39041609e8f0c81b71b1450140b9a156188c06d810700c202e448e81091c7204ba05cc061020e0f54082862301b6216c48e83eb10ba28541638611144202ac0848a49025e02a423380e100ca3a9c00b823d017237fc43490b10442192a083c1050c46036c1f590ab021e281c1638623057a23e44878913100a200c0708e390c9e03344888611020e02ac3d3891f1236178c0548531052e383c07383f31c1a3cc475d90b10baa1a642ed40fb9bc608cc07d410784ea184416981fb0e11041631180db020a041c1f54133858e2882082c62300c201ac1778103020a11341ff8e4a820f020c083813308ae103c0a08167058e264c0bc8bcb0fea1e6c12f80b7132105e62f185e51c4e266a0b3c083021a04ca0a0c0830266281c8054133940e04be030899c820f0cdc041c0db01060184077cb432156043c4c640dba156020c09980db01de07e4087893481df020c06d82c701de043c4aa40ef810604cc06d81671c721aec20782bd021e24d44a282d304ea0c2c3a787a501de152486a896e81df020c06d86bb081e262c7d4896e81b704cc0418061057a261c47488ed150a105c13c82c703f22b94169817d021227d471c8ab90c2202b406d830b10e21d1c3a4874b0bc61cdc3cd81ff04ba18cc097820909da12c407786d30afe15245928b31020e123c3d687d309ea061c2f5410786c605f432885610a7a1492077c18b01de0d4a06dc08300c2261c13c8133150a07e41638ae5021227d471c8ab9015a18440be88ef11d605042a4818b16622c9410280db020e33041cc8b39046a08cc70783ca820f01841028cc1030e041a099c083026624540b3c6bb01d60516087890c8267020c48a8061024f261c07ac10913e903be1198cd11876059c0648bc481b70b1c48a818b01e9020e85582c70106018406d8ae3021e254a06dc0db1c720b1c0418061122a019409380ef08ae043c099854912ee25b42a390bd07360d8c3fc87a50ee23eac1b6840304de0c547784133926605f40fc89430d4a018415e86d31312062c2a190951a0e1fbc3fd85cf0e821d440a282990e860c2a077c2c70d4a018415e8ab7130a2a0c13981f901dd049e16380db1c72020c48a8061028243ac35a90c3031615244728ab7130a203c0fc84bb04e62c8c10280f519820e64083c2330796015c61940f5840a3aec66440ef86161d243d990bd1645036e030808321563722041d0ab0d5e0af41638083020e115c20780f51c72036c43b810f124e24dc0fc82d710e20c2c2f185e50e9e25343d280a91c1e11ac4a383a51291036e04186af020e03d471c82bd021e019409380db02660b4c0fc817d06161d1c3a487410f660a6485e82071036205c75c80ee826702a4305880712563ae484f80ef125208ac70740db857a04cc49682d303f20c2c3a487b301b504ce2f281330c22249449d82d321fd049e087864f057a09c413a8303101a2494405817d024e24f42338ea7047a21a403b864a824f115c88587f70e4a24ec2a381a8820f020c07082c70d5e018415e80f51c720f54083894f14d6226444d8a91082e07e443f8611015a21c418585e30bca1d1c56d8737015214c412e83f3040e023c85a410780c238e41ea82c7020e02a40bc8127125d05e60328061057a0b4c0fc817d06161d1c3a487410f660a6485e8207118623046ff8016824f0194305887514c629dc00b887f0c2202b485e8dff1bb21fba083c2bd020e0b4c0fc830b0e921ecc85e866104c9041e03082bd14f6098453140f5922a020e16386af0106041c07a8a07057a043c47d81f902fa049c4804155841a2402083c083058e1abc07a8a07081e043c480909f217a23fc3fc8def0f4a434c48140f5821e0a82041c2c70d5e018415e8083140e270448389ab04f20b4c0fc830b0e921ecc85e89d881070b1c3578061140e27044838279010615c41018107136a0b4430880ab13d227640548611082e018416389c1057a151c85e845d1efa1fbc2f187370ee6383c07a81ff139e04b43fe81f0820f01844228847058e3d5c05d82eb087e11142268e0303e5020e0308a07120e09e416389c10c9e1abc15e86d313e207f42a18179010626d416885f520fa42444f4874b0bc61e6c707810681070bac87080830aba27840aa89d882f3024445e4155a17a0e743fb87cd0ec903d61e480f4824f151c3c090bc82330bac31081391c0a1fc2083c8851369020e2bd81e080c3046413482cd1f5a37f4758855700c20d3419b84370106295c52685411dc1020e21b834d1d6237f47d68a0701fe0c7c4d34061824e))) (q (q (ReplayFast.packedGroup 6 0x3eb43e0805d1242033443940ad8492081c1f590ab123a401c4ce80ad036a091c51082c1020e0cdc71c89150d8a120c0b38ceb03863492124d0ab200e2674083820707d624740da824714420b0439a85571a3e24548864207a156216c42e8e8d10bd02b619b8a53015a09244ce40ad815a019442d885d1c5d02b642d885d1d720194855891d10b6217419b8dcb059e1f8c1258017017637fc50a8207015a09dc30886d51b9d092e42d885d0bca01740838244849301a451b4247a012216c42e82e901cd05563628a030c4a055418e41b590b6217475c81b4848b0194748424180ba10dc19c842080bb0174524806110b2215c23182411336038407b809f2169090602e8a4908c60d343e08a071499017602e810f12350176086899b1e12017442c8857066e42dc0368a2b04ca082440f8a3e846707dc1198234847f0e040cb81a51a0d08f6877823d194a067c635423d8336069c68340a5814a3dea0f3c1e71a6234ec2c28d3c83cf079c2cb858b1a81079e0f38d32846b40ec2c9859f1b6d08ce2c685a51b5d08ae0cf8bfe8453107c5d0819f124504662bc8118844f13dc0c5819121be15dc39c4221899236ea037c06f0f41086628290808417165c68e405180a2436a104c45508a60992101cae3138201a456741ff930a418c48341f393ea2c940348b4283db041c730865f008607b43af4043808e01bc24b804283db041c10c41a98242046c0d441e78b0234d2099c1e7075204ca0f3c96b074625920f2c2e9014f029c1148c908233384c08c41e38d6e39f20f0c2310821075e1e783aa83ab12bc12a40c1818218320e4c107103106c6083824a835f041c12441ad820e09320d4c107048d061e083824482f3018478d4175820e41ca0a1c07f00ea06b44344141a04a1a0a041c083131d04f60838e5682670e6c4ba412f8d6216a2005c00b1a49049e354800a820f0b3404140fb840207b207ac10913b1037e086813c81b702ec85a40b783ae07ac2ea40af821a2402041c083016e02bc0d480da815f018407d80af010623ac47780b71e2a049a06dc06101f602bc55c8083016e2224057806101f60fac1638ae5150a05f40fc8083016e059c47588ef1e2a261c13981b0816f03ec0578061016e02e68558986816f02bc03080fb01ea38e4041828b015e018407d83eb058e2b9455c8915150a05f41398065016e1b3402b8517048208fc0ba8383083d02de03080fb015e020c1f08b0b16721cd45928557062e0c8c6b040af810603ec03080af016e0b1c44c889b1e2a253c05c8061058e226c44c86c50516036c2898155061a17cc120822b028502de07d80af0106018405b82c7129e03460298f02816f02dc07d80af00c20b1c05cc109138102de057808301f6018405b82c7169e253a05bce39015e03ec1638061152203ec05780b700c20b1c57081fd0d6609cc15e891510fe0c2c3a485432122178c04183e115b6185414584b7158a2b3c1d3831703a902de0308132815f020c05780b7052210940a040b7810606bc057c08301f602e406880af00c242ac4c140af8d660f843278061057a061c08382d501be04bc0e4845b0a461c143f787fb0e821d4414e830b03c202dc057817883c342ac4974179a15624fa057c3e103920f1c22d86b30a461fbc1298179015e116c1e3846f215625cc74f857b166e0cac1b041c9a15625ea083c0612156241a05bc061016e208c4108106830f07f4097d0ab1239034605c808301f60f84030889500c20af435980d1030e0424097884513d207f42a1810708b626ac291817d0f01061e030901c81a31acc0309009021227a44da845b05a209cc50040b98c9e020c07d8061057a02e41f08b4f123a25ec4c1854308b61acc33987f70e4a034448a892e81a3018448e854303fa0af487240b98522020c07d8061051602e419b86b3060e2454540818b02fa1cd42ab8cd6817338e404183e101f6018415e80b914a202741688273122a44341858735039102e671c808305160f84327861501f6018415e8915221a061c05c854303920c2c13980d101962abc777845b0bc6148c25b87f9153a1e2c8338aa48393193c03082bd0e8e1d243a087b30ce610cc22d82c314f502e603080fb1c7224540c3910d057a2854139830b0e921ecc82a80b8830f0b441698a6282ab0a2c2fe8f40817303ec0308a36810703ec05c80610106294a0a0c28b0a261d8408240fb81f6061c0aa8140827b043c47e41058d8a1854145810501b6144c09e4155821a043c16386c50c2a0a2c4ff810501b6144c40087ff027b180c2fe841d044e1a6c09e41418282061c086810f215624320a0c187058e0504086810f215623f20a0c18701f60f84087810d21560af44848905080a0552083c1410a0a14345fd8106830f03ec0d7818683630a2c1028cc0835f1b1414580db0a2617cc2fe8241045610943b0841d0287213c6ff81b10e8a050c00b41a9850209ac11580da830f03ec5a7818703c6061c07d8b4f058e0af40878955122a24d45a783e11302114c35e81a91c0e3c2c4b183a31d3e25e20d4c3eb02fa07f43cf8723111a06a20c3c0fb0c2a1ad40878e39030e24545a782c712a2193c1f0897d123e115c15e828b035e1e7c78583970392257c25b851700ae08fc67d8ddf02e9072684f896a835f1ecc4468672830f38e408786b501f62d3c16382bd122a) (ReplayFast.packedGroup 6 0x3e423187c107d10c3e4488989061e15741a58e5300d50d2e448898908d21b0c0bc8ec51d5a3dc42f1897d12be25d43bc896a861f0434061806a85a704340354007820e001a165c30f10610a26090811b01460a340c3406b80ba0b2c4f8828911c201ac18a42cba1ee2c841698b3f140e01a45a082cb15c20afc185c107024d0b4e470801485130b4c5a082c50512041c00386d30426027408385570e6a42ac145898304e63552169c28905a627c471990f685a72384176428991c20d2c4f882ed069627c44708013013a0a248868a8115c20b4c15f8b41020e049c18587490f6642f4590434b95c20afc47081091306041c09380eb002a2cfa165c2cb01490cde08380f6802b0a3400a433182122742195c0010656065c0ca8b5886572ddc0cd8b56852b396c14a8199087235da194c19f19890c7e0938d90863b03cc2d840db9afe32140d18d1a8027004c06d431b802642d2122c013048901c60098070820b004c0824315802621a2189c0130c250c460098f8c861f004c78c430d80260d42183c0130a0d0bb60098e8c85ab004c88042cd80264282163c0131f1d0b0e0098e5c857b004c7cb42bb80264192151c0131dfd0a860098f16853b004c745429980261eda14bc0130ced0a060098e9084ef004c75d427180263c42137c0131d6509ae009865484d3004c5e94261802638ea12ec0131c59096e0098bfa84ab004c6ee4253802612b200bc013002d09363b583708137004c04d424b849632740cd8d008497069c0cf8c64822f092c64381171a39092e12581a1034e34ea125cc9d034a31e2124c197174509060098031002d039e00980e6825f0f5c0974209813a15142a18aaa83c7423c568854315a905d65ad844e825f27e42a289de81d3041c67140c7823e048407282ba816b05f415f8cea808f0b2c023406d8cbe3e0a00fc0770102007a030c75908f9015627b805c808f19647c1404388c601847bd40159696004e00a8013008e0c3c7e0905920920fcc8598208802b1aa41258241084a031a009c04700263dc40098061094e090424b80550c12011c18984a3062201742ac80150afe0edc24e838d0ae616fc2db860b076207e422090f1008601b41628547016a41ea036c055106a20aa021c01300c201541878d331a7634b468f833f058a22e200ac49700aa128c2ac805d00260184023831309560c4443183b900860e34305869903f23ee4231907f02ea347a009c0130c16005403640b584820f34463406d8482015436984970946154403690eb00ba215416281071b2101b6129824100aa43ac46f806d0da60922036c0130c16005602383110df1004e0098809002615bc0234013802a128c009855d0482015436984970aa2094c12d840f04aa43ac2538609008e0c3c503806d11b6093446288491b4e37041b4846b1b6a1e7c1c487b30ec6198444e406d940e103c02381fb021e01b441e8999103501b6074812e802b004c2ae825304b6103c120805521d623d44658fa9075207ec3d187cd0b56078c27688b9207a1442009c25b04820154875881304ba011c00a801300da03ac05a425d90260e3412080550da6125c251855104b643ac2538609008e127c03683b50a3226bc0758db90bca210a12dc253048201548758047061e128c24b88dd11ee231c12d85510da623c475085411b4a0c5c1da88b684b7094c1208047087601b41de425580aa114c22b88de84a7090402a90eb11b223bc12088e7008e0c4c12988c300da2fcc21d88b10d56238a126c05504820d2c478424991ea128c24b8553008e0c3c43188cb1b4a0ea418b8db1076a22e2104c25504a502b608380ac80ab09341248241008e40a412d86c104a60824086884b1092210c41e840f021e0ea47d488010f3e015441c876b1d2e3b74763425b820e1094329903884ab0954075867084ab090480f884a84a7090447383d1108d093602386c30c6211843298061206d09261248753008d0926124849f0956129c24b84a3049a3a72124c24911c60936354824b9ee2011a124c24108e2031a120c3130622011c7dc81070482109481a424784920bfc1818d5484830174855828b0482091c0fe82499a3e0bf468842418482091c2a2836f1185091e12084250636238a120c047047f0ee47334207881a3e9a0e9c33f17d505d616282bf114503360d38c7c815b08fc1c08cd1033e3512052c301024d01760ba90ab020e02b4087810d100a200c49088f903ca38e40528e8d12260334488805d10e60faa0bac0ad03a62d3c051828d02ea04344168b4a83a702b41f0805d080a041c19b889107d6043c0868805100623e40f28913122e0b04106891f0d8a152448c839b1d7636120e1c65f01ca3ce415c82e701b902960708467014a03dc4028803014242d20b3c467020e1f92056c0ad02ce1b2436381c321560d3433281d3134e3ebc21b834d0482281c3558996838742ac231834d00c21bdc0708e3901ee033404881c31366295c4328061086e0d3433284410aae011c51d8a451d760e842a08d7e83870d3419b82411c8e3d9c3c38a11036b1fd43304167815a03fc0b380ad069a0cdc0da81c31342090413c8207132218447b380ab01223c744c94207869a018419b871d13260b0413e8d5a83871f5c05641b58212059e05681672156118c1a687c103a5059e8558463069a1bdc80d89131222)) (q (ReplayFast.packedGroup 6 0xfc43df8c0d1e4a14b432182f104fa04fc0838dc9124603ac09981bd11f50006083852b0a4e153429484a508d23cc40eb82cb0002048c02f81271b0a35cc5c0867d04b20c7422f8d8306220384625883307a60014064901080bf000409184a50a9a149c294852b00ba14b40eb82cb1e6211a40ba80a501c2039412a83110fd220cc2098005035a017c67f8cef187219f4064821519f9017e25285290a9a149c000846900ba14b429581d70596029407080e504aa104c0d68123062200140ba88330fd23cc42508197037e19f402f815f028e056c03b83ab035e087c3e783c79b9203ac15f835280bf31046948d3700be08561e98dc3116906fe10a8d38835b1aa436881be814b14b4052825882eb14ac296852901da0c74052c3e707990006252854d0a4e14a4295805d0a5a075c165846908ca029407680010639029608380a508ca12942a685270a5214ac249805d0a5a075c16584a108d2117433e81ad078e00060ba819b000106b60d681b101ca101a232c107094a153429385290a56075c16584a1024e36145c0867d031a0c740d8840703590b2e16581e088bf0f2418e83e486df075c0c04215820e01742ab84690d1201dc0408c2919fe2e346d9845d1dbe0c740e0822f106608541b7445d820e326c6c2819b19fd10de7ec80848867041c23a823c81270074049875d1fe10b9e85e805c83eb041c03e807f02ca01540fa8f9b0ae2175a0fac513020e01740b2807d00aa07d421b810700ba059403e826900aa14d429b831d00fe0e0403a8433035a041c372804b03ae0a046fa41f5820e059403e85b700aa01d40c7819105ce07d2229c53521ce0c740d6445187da0372223c1070bcd0bae072818a85bf041c0524227843e12840c84217893212942a883808233080416f827d05d6209c65f821700ba155c08c812b044d11161f88f268883311461f81a7185d10ee504800483a7074c5f383471b2d074e1a081d28737047c1cd41ed831e064408381ed046e088c3c982e71c9107b621b818f032201fc20981ec8873104c04f44378a6e14d4083807d04d201fc03a831d0a6614dc08f82c702da03dc2ea846300fe015c06d839103c10a8e151808488670c740c3442d886610b2105c4370b3e082a21bcd7d0b32346a21acd1f1b0e16346c6442da0f610b46a14433a0f606940cb8d04885b067c66744258b2e169468f44238cbe437a0a2c14513e9107e1328547130110762a389d885473f642ea40d58546035220bcdff06351046014871f157502560648094881b07e402e440b814e043c035402f868a12cc87c802e880f09f410f4403859e1f2c16c43818236047c02a40db81b60e040d281a1193101c603890cb002d090612080891ba109061748dd1048213a21d2c6c320650e8e08382e7218d0e2e1d18377033e069c634429b8cb2437a12ec29b074a069c0cd8bc28313047c0c4825c82430484254838a87df0afc16288a086ef0ddc1d142dd887a18ea0d9c107036508260838ba6812f1c6c3cc87150eae0d142858545012d078e0f1820905ba04ba1f5c5330a4e0152005c10700150aee0708469057603da1f4c1070d190f9e08d83cf07ea0fe40a3801702ba01dc01c435586aa0f243aa435582360fd41f6835500f201fc1c4814d06b50d561fa83ed06ae05941aa43d7894a15621eacbad03362f02124c395034209221e8c10703ff0f541e881ff019209261248ba487ab0f541eb80c90ad10f5e2ee819517750f5661880c9174d0f460d0819b186507fe6178197185904ce09981fe879b0964000819716f10f2e2ac846704b10f1e1e382590aa90f1e3408556877b041c02a410b825e22340858734876f0ffc35343b197fa2f7c0cf8bc0875f325c0d38da887130fe41fa83cf07110eae1f783f3007108ae0728ed8830b301c0c281a70455016e02d83ab033e069c63143ab99f2066c64c43a59746067c5d7422b8456301a1d1cd031b1a066c65142a98576010a125c9fd0552062a0d9c24b03650e860d08c5e84e319b47cf8054843712a410d41ed85ce07b20dfc6a9037d05f600e817c81f7019c07d409b8732102a023c04710cd01260248255013603da0aac255089d02ce13880b3176a379a082c15502090e6e24c811b094a156427b43958bba2e921c6c001071a065c0cf8b7a871b2ddc0cc8b84871718240d843898072005a1c3c33f068e2ef40cd8ba8870711fc1c18c5b034e335a1c1c19b033e3202134c26916ae2d740d28b5884d309a40d081a716f509a65c281a316ed086e134821a87030e04699409f813e005a1bec383070e0df45d24387834606945d34383979e2ebc0d08be08703069c63b437d834e2f221a5c4cf06950de6014871f00590dce280908086e30e1c1b3436f924e043c535436d874a0e6c4e5425d84ba3ca21b0c905021e27a21a9c0df13810d4612c84cd0ab10d363628e54811f023c00b4097895e025a194c533032108d611a83291a4e065c6764329834a0ca211acd6f19ba066468b4233821e029a0f3c1e70466166411a434b89921752177c1071ef50b4e11b82231bfd05f625983450bc1029e02e82d312120d2c08382d31212029c174895105de24c40be834d0aae22340c58ce4814f0d3416989091c72029c04e89510aae22341688d6e869b01741a682c513150d36169890906972094176430f85d2039a169c2d3061e) (ReplayFast.packedGroup 6 0x34720cbc1071aa506060838d5882e3041c657416f820e346a0b0c1071969056e0838bdc82b3041c5d94157820e35420a7c1071791052e0838c02828f041c15c4139820e3382096c107181504a60838bba824f041c5c94115820e3432089c10717a903360838c10817f041c6c24063820e356a02cc10717c901560d18002808301040cf81971a2101160d280cc808333040d28cd6805b041c6be8cf70336325a015c02b19e6066c64a402b834e067c6304023820e0b3c15882d88043041c31e863f0d0d006e083833d0e7a2e1c37e400d820e0082004c10708c60e92001c107001201f45f0800d02be361c00d80030032313411b8243045a35546c78d47028e044c314833b1971006e08380591836002403e8be1004e02046bf800d02be361c1a380410dd20d7c0ad81471aaa32e420884d9017e09446df8d6f1a8e33941538e0a801b041c004800d1aaa01f45f08c890036016460d80271fe21bac38586e906be42b40948d87090a054c65c8ff31b7e36340e88ce4801b041c6448107001201f45f0801b00b2306c01380811afe08040b48045029e11d46c38cb919ca13641a3871f1b7d002608380590046347c0e48d8d022a002465c802b191201540068be102e605bc00d8379067204e408385911b2218fc1a4818e801b041c0e48d8d1a3e00b4006402b820e00ac004c107025a041c0938be1022a016460d8d1f0392363464480550036052c6c38063096a35dc0048339064a124c0c7414b8296049c02c81388297041c0e4843502ae091a093c1070392056421a800c805b164c0164115820e045464481c9024e10d46c68d1f0b2635fc1a78d77098201fc5f0801b00b2306c013814b042232e20a5c1071912006c0ab8d55019e1cc2093c11500b200340938139810a041c644800d17c2006c02a8d1f039236340118b85060635540ab8cb902e2043c064806b189a0ee413881be824f041c08a800d00aa347c0b981d90375003608381c91b1a0e0402c8c1b0046014c03f8311014e35fc751837b081600340934115820e04e4015ccb9020e016460d802b1a3e07246c68ff30e321bc408a8593086a041c6bf816302ca35545f0834f1aee00747f84115820e05840c0810717c2016460d8d1f039236340dc81148273041c0e4814d1b0e016460d8d1f1b1a04e40a58be100c60d0c6bb4139829a041c19c81c9086a361c0118057029204e45f08d55013a09d4139878e8393041c68f810706120be46c886991add06fe211831c83770be46b7418182c6091a02cc07900b105c601481b7064d04fe2f2845b1ca1016602c813f1da2156c191413f820e016409f802302e21b4c23486530d1a07248714171820e01dc09f8d7f0046060421281dd1b0d016608380771afe05c42128d8703b6145c0838d7f00ee347c0b885931b1a110c0df813f0702008c5c286d30d321a54348818d0576075c6b78059002e03ec0dd82d883b7041c0df8d7f00ee05c42128d871a3e164c6c6813f0046041c0ed81dd8c7e091a0edc4dd0da6374c3488446837f041c6bf807702e210946c38d1f0b2636340118ed11cce08847ec805482e3008c0b881bd9da206020d6c10f2156029a0b8c1071aee008c0b88181a156102a0b8c10700ee04fc3548d7f1a3e0e04011855b0fae1b0c0b88b05161a2c3c1818a070bea2744009809c82e3041c1a0807517c104fe08382a5063d01160838d8d1afe361c6e6834709ae12d42f084f519721ed40a786f1008a3552089c107019e03246aa8237189903f61a18755088a03f2016c07f1afd008e0838205005a04fc6c385150a120c946bb81811afe05c45f083411912008c28980551a3e0e045c280851fb236341bc8cb902ae076c01981131fc227f4140818d08a505c6083813f03ea361a09fc205005a13b409f807f0baa017408383eb00aa07740f68170827f041c27681ad1836081401680551912347c1c08be102e604fc0ee83c11b1a018c6bb83251f02124c140813b031d06b60838205005a015403a80790545060608383c30b9a0c7a0bac107048d00b6016805c82c3041c0b0402d820e08140168be102c30584123402d820e00b41028d1f0afe07e408a8cb9025b05241234115820e00ec6c3812d09b205f408a81771aee1c6c1a18799067208e427a84b11b1d00b608382051a3e14540b2814d02c61fcc5f08cb91aaa35dc014801d060a36442db85cd1b1a35fc01683410e3d04fe083801b1afe15fc6c385d5068e12d42f081dd197104ce08381e4824f04244f1412380721552052c11b058501860838c73032e0e8201cc06101c60004293854d094a005c01c8181014900e6083852d000201fc040805d00c203b401c81ff094a038c00b807901ca0384293854d01ef041c88186cf0182029c16c82f103fa31ca01cc4a500c2038c00b800100f201fc04080e501c2149c29480390a4e153407b80a5866a029207bc5270a9a0d94052c0c3078900e68818181070a0bc405283b70071029608381491a1d01862348259020e000403c808108d203dc02e85270a5a15341fa832b06ca0d54121817907890006735800080bf03b4030400580ee01f41d54001894a0bb40008c0d1c8a405c294852b03ae149c02e854d094a005c02b818108261efc1ab83ed031a06b41e384a50a521534293852b03ae005c209800100ae391480b818106ae0fb40c681ad063a)))) (q (q (ReplayFast.packedGroup 6 0x46407080b30afe118c70b8acb036a150c16283dc81670a44059820d0026035c85588ff0fae274c41b827304fe10844e6817b13aa05e40618e1f05aa0bc2106c0b301ae42ac1fb40b38afe02cc00f8013021e20447848f2d00ee085a00fc01f00ba385c1cd40b38166010e0218046816702cc021801281670bb4122857f08e20834059805d08560afc12f420d92ae256c4b1840505820832139c0d704fe26c4441827300260b7c1228a9715360ea4785879f0f660c3c54690551546043c796893884e709fc06b89b11106010e192804281af043400990ab0fae035c35c827281af004c3eb90ab01f2042406b427f84fe0a1c503827f050e38e441b90ab11fe043c009846305ae084c4dd8421139a19843fc878b04fa391c04883cd058e0cda16bc2c1042626ea143c2d705ce38e44e98013050e0fda173c7d71c72274a16bc1fb0fae42ac139427f85ae1dbc009810f04fd0b5e16887d716222a7c71c89d485a3011c855896284ff38e4009810d13aa20dc47f846900921dda139c10912c10986009810f021a091447f4241a1a61e7c3d982e68303004c4ff810d021e11e447f4047821e004a01fc13300da188c02381fb05be004c4ea803f030226c412089a90c5e0fec37c4241881a0b5c207810f11fe2fb44e685e506f621c20fdc10d0025018e08689d28027004c4e780631029004e00981331589060638e8e630da5018e0098ac500c61ca44e7406380c62c240c08a07161506060318b091e5a273c16f8f4a80c7004c56288af01a225741878109139d004e0318b0b002622445844013830201ac0098a9f139d06060318b0b115e0b0a031c013139e018c5038b0880c7004c4e780d11029004e457801303022c2c148806307c62d3c1208b0880c72a74168818116160b041858291115e25741398245122a09045788a71161207ec03586c50516018a0fdc2c120aa07ec3b44181915e0bb205dc03f13a602ec3eb89ce817700fc4e980d107ed00fe357803f0302273c22b83a3139a179405d89b104ea1844396836d139102ee0c0803f139e043c47f8837017609fc051826101a50e8e0c0803f139e0e8c1fbc10f11fd0e8e41b8bec830342ac0c04241958a2a744378b02830300fc0c08e390481097e369800684832a7408789388303038413a86110266046405581671606043c4ad4119958a043c4a3403f9d52108420c81b5015209e44e685e521563dbc3118665007e05ec4d8821313760b0413e818103da0fdc87381190af905ee13c84630d5e18447b380ab01221e4c4dd403f93a209e42f286af0abe26a401f89b10c22097c05587df13761c8c02e83a3058a07f42a1817a807f15744e885e504f21abc3328e130e7226ec326865d058200fc2c0827d00063b4c0c041b58086024471c84411536220c72382410f0e06d454644418086024413c86af1ece22ac1924419a1563dbc357895b11fe179402180911c8e13ec71c87df04be24e21c5c547000502a62208afb215625642218b0107162bfc13c86af088a272c02180911c722a647b380a915f10f76001841907b90e2e2208afb114e11141c589ca888b42ac08489588887110457d88a70e5e39645768aff15fa250417689ca8883110408689cb021e3cb44ac444196021104560810d0266272a220c6b5021a272c2208aff081e229c1228af90cc217943fa879b1c72097c54c4441821a272c5a7810f12b110be2e085c300b110460b7814f06820ae21ebc283067a0d1c12481068797125426583cb219d0b3e0c883bc80b30b3c02c8341017d023e12a808e871709dc733437b858a0172192c065013d07560a781b90006175410883c100f20d0c06682b9004e00741a28f7703a90c4e191832509263b5c0c84297830a016c1bd838a8437033c10280a704360c5414b896905fa15140014297875202ba10dc8210752205a10cc20101b9079624c83d680ab42ac49a402f979e00bc6964045887e113419b400b8822002a00dc01b0017002c022805503c90116022842e8017002c0228d4482230a5c10c83130435041e08381108417041c1054435820e11021cdc107073510b6083842c842f041c10b4119820e04621bbc10706ed0e060838380884b041c2244395820e0e52124c107049109a60838268838b041c0e243a5820e0e92211c10720650e36083838c8763041c1d8425d820e0972114c10704510e2e083838a8707041c1c14271820e09c21bec10706f9016e083805a8823041c37e4049820e0122195c10706550dae083836a81b7041c06d4235820e08d214ac107052901b6083806c822f041c08b40b5820e02d20e1c107038509160838244847b041c11e4407820e396a06cc10701b10fc6083877e87d7041c73d43d3820e122a141c10705050f360838922878f041c5be43b7820e42ea0c2c10703090e860839084870b041c68a4379820e343a1b2c107209d0cf60838cca8503041c140433b820e392219ac1070fb10c7e0838b828623041c65b4309820e3052182c1071a9d0be60838d6c859f041c6bd42bb820e337a15cc1071a310ac60838cb2854f041c6b94259820e2dfa123c107182d087e0838d78842b041c6c04211820e34820ffc10717c507e60838d8883eb041c60e41ed820e355a0f2c107191d07760838c8a83b7041c64141d9820e30fa0e4c107169106fe0838d088377041c6be41b9820e) (q (ReplayFast.packedGroup 6 0x20e06d81a300eb0d040ed40738ede102a038c88d021204ba037c34505710006266855700021552032c30502ae0cfc0cb405f82de06e419f82b8807f10bc01f4045800601061628037828a042408e402f805e0424087841d028900be08e8547015e25a2012c38105d609540118025069e104a012c0ed01ca008c0b182eb0702095409d802503560ca40178041006e30f417e81d8806f00dc00c804505fa32b41938d12808b05c41088fef0e2a1bec8538099037e08bc2034041829e0bf45e34037806e2e6c0658bc6806f033c142402f8046058c367802f0026145401b8ba1034a0f3201bc1fd014d00be07281910926008c175838104aa126c22580e3065201c42268339027601bc2098151005e0f143eb8518805f173434f402381ca064424982eb0702095409d851b01c60ca401281ab004605dc1138237047201bc5df83ab21d2004c01b82ff008201140178feb17a234bc04b8d40805f135c09a858109de05fc017404597620d1465840419a7e342c5e68c431a56025469d4037800600cc01a81350b0e16040dc403583fe087c1a281f8806705641588345062100c607280e301c20e041de812b0d9e09540198023006204ec0bb822304721b8403781f080670e0412a80ed077a038c0b1814d045200cc14c82bd0082003c0018085075603041a783df07f600dc21683eb01cd00ce1c0825501ca038c0708031077a05341c0806f01f60eac0f886990f7a0b7c056403185e20b6411a402384fa4272007c11b001e01bc03380e3013a003c01181eb03be046c03382810eaa01bc03a807900160174234846301e60b74019808f006a0b7c01880ad0f7e1b4a018c2df03c200c41db82e104dd00d60f5811b06960874111837304a500ce21f81df03d6046c037807500f20fcc1fe83ff01620d5c34f86a9006202dc18381631b9208a40758103121900c60f0810b06c9008e08d800f00ce0a043aa806f01c601d403c800b00ba008c1f983fd07fe0a64044808d1c220d5c19b833b087e11a4018812503de08d42b881e103c60d92018c1e90d4d008e08d800f00ce008c032808e8047046c0078067013d003e03a8079001601740398035006200cc007804501da017c15a818b0045017e5d58023846a08b411b826700450116022805f038a0196111837880bf062c11a82d90f2a058c17980fd00230d640838012801f01740058073006200cc032801100ea01e408d80ff0cbe0b8c76b80d313fa064c23a818f094242ac0a18177001e020c0798243063a017c1aa83c7026604146e481750bca151c1324143a15601d403c823702c63c7415181e70815003e855805d031e128423a89fd00ea01e408d800b02ee020c079831d00be0d5400786a9026604140f9810d028904ce165810b1715020e0d780830c72098a069c0e5028e08b41118f1d0452034c081811d930e04344864103823a040c4b4411d815e040e2a3817481ff017400580310066019401a82ab03160bc41c68401006e0174216803300ea1ddc13e826d045a434411487550082000c073c295083d010617e804080cb11a400f82ab05e2108c3498447006f08bc7f4401f8592090c718400b81c2017448a8133031600dc08e811b003e059c032800b07de0e6c0f2816500060034858807d010201dc02d818507e60ff4081903f0d320e4c1bb82970462147438b400b80ca00dc00f84a50236126448a80e100ba11a4073838100161b045ec40e78ca604cc858808100ee0fe41fe81031ed21f841c98ef90d3210ca01bc2ed006e019635480ff05bd00de0bd805d122a04cc0c58065050209dc0a1831500ee060407386930d320c6c0708e37013e0bbc20b843d043a0b4c06980370a7208a40ba888d069617542808252830301741de85570b82405c02340378aae00dc2e0907482f70c5403b831b00ba245407f800b05a60e120b2c11b023e079411e4121877a09c433d844e809f0cdc027825482330b9415440bb865e004a04dc543013502d615d813906820cfc09480e902ca1704059c07d077902ae1ca82490412065409440a9840a02a41c082a08153176c34885d4813b027c19b409b858a000a031c09b055e16043bd404787ae0d6400940438512126408d8120807f0dac2e38106802700fc8558013008e251a009c0ab013a010c0318ea905be004c855804704c215244ad80a912ae1014120404780863aa402340ab80863aa400990ab021e204204ec04300c63aa416f803f013a1b04737846900ba0b0c1e980b510d902760218ea905a1018e0218063106e027416189d4813b42ac03188ff008602ec31880468087018c01f80b3158e27440bd8b0d0232027430882750086029c1f18b0501563cb458740438166018c4e888b3008505ee3eb8013016608cc0598063169e274208cc063016638e44e840638166018c06bd0ab0212029a031cea903f500fe031803e8187155c162838a80c73aa405990ab014e1bdc198403f818602cc00982fb0026030c01f818100c5030e174865f018e0aa473980b30186029c01f834d12c1030e06382a9008d02ce02e80c3023205ec23480d7016621844dd4119816615fc73982e91e5a046456540c3818606d4059820d0266251a106c0c30fae011a0dac7d70026035c1fb40c38166035c06189bb11fe011c3c4817b81ae15fc4ea81198a860b142ab8002818702cc0998ac9128e) (ReplayFast.packedGroup 6 0x243ed81890c8619fc125400f84d20ef4855800b001e012c00c80271da2118c06e8413220e0dd409883c3051619b41a482cf055a070a00cc00f04d20ef423483f101ba0dd411d82250031009e0208006801f002c855838104aa027c166833708c6003c0224019a156002c1c0818704fa019c00c804b058e0b3419b8463005d00661de800706fa06940d38c6d086a006403d8029004e315436e8c0080cf0ef41348187051601bc0d890ab00d6020c0338413220e04ec1a783ab07be02141e187bd077e11dc1d28784810b000c00582c5057e00dc718800c8107000c005838104aa0b3419b8463008101ae001838100fe012c02b816d01b60a040098323022e0cfc035407b8192021c800406f93fa0bac0c58bab031e059c0c6831d21ce06c2035c3a10342325201eca25033e00f201fc35900260ebc01e81a7087500f629d8d9e806b00d41a3833f1752069c5f74035803a069c6498c9f175a0eb4602401d97fa0d046d04011868e0cfc5f7819f1779003e017805c801b0d4c06f90fa800f003c003800d02be0042006c007001e00340a98010801b003c01a81d1007e16ec037806b001e00d40e8803f0b7601bc12e8007000600f400e800d00520d040c1406f89863be201ec1db033a0aea01ac007001e00440078205001e01dc04080350402054c53f8003007a029c0ff858502b500f601a800f010208040c7851b14fe000c0a98077000e00f403782a706120ac42c2882880df00740018077010205a40a9807b02c2091c01481c700dd01ee25c83690b0a06b4159403d801e01dc0408007043e08540fa8027040205a453f81ed0126000a01ac035007901be0b081571fde033c381403d807a003c1bb808100060674007800704ba04e403b8094807b001c007820903b6077401a803d00d7020402d403d80060eb401e403f800e00440074035800e003c01a803f00230204008403f8986007a01ec077029500d6003800f0b9617140084007801e081400340338ca60fa2011c201031d001e0198023000e1b8c2688096800f008c191803300063b4400386d301a2032a011c4670fd200d40118ed107c21b4a01ac00f01023a0c019855b016e001a019c4cd001e081400f400f801e00cc80b83c9099a3cc400f8035073600f401f8515053d00fe007803307823cc201ec4cd05ee0ccc12a8350806b003c0198f311c8a405a019c00f007a007c261803507da0fd4019835b002500d6007803d003e133c261803f000e00442ab867b17b209dc03c80b100d6004c1da8f611f3e0dbc1158059006a0c7480783d1141e03da035c00f007a007c26184cf00de016405580bd067a06540444059803e130c2678bd90aae29fc028d107059900fe007803d003e132c0bc8556807b003c01e83c31d621704008403d801e0c2c01f8050803f155401c8556801f003c01e806b0686004400f82a5000d003e00781bd007a003c001805907020504768808f0416137428b850f0132096c369807b06ce075c18d807080f713741c0857506190166768800680a30404009400f807a003c2188051077a00f421b4051801e00f41c0835502021d5426a83b3083614542ea805105ee09541b380a9089d003e01e801300d60d0c00780591d620c2a035c01306fa036c03583470fe6045a01ec03d07820f0c185807b077a006c189800e80f70e0413b803d07860c2c1e080030686003c0568425018101c603a8545081500f61c082770d9e000c01e80710a8a002403ac09d021e02ba035c37d0006020c208403d870209dc035401f801e007c0018381007a09dc855806b80e601c201ec14d02c6003c00f806b00f2000c29f854503fa0ae40668171022a007401380cf007a1ba437586ef06be1d5c39f8ff30642084411086230c7209ec2038251045a06fa035c14f011a0df200fc013000610440d180d30006004c20881a3003e01d406d401f8026000c208819900f6003c1c081630992007c035808e803f13240b18013000610440cc807b001e0e0400f806b844211d429981110651007e00790ab029a004c0018411003e01ac07082a7043e05ac158407b85760d0409c401f8006002c0048070801f004c001857f003e0f0c3188011082216dc0d1807b01c2076c007808480f7000c104814d001e029a00fc57f0026000c00f85cd0b6e10440d18199016a036407082a7043e076c28e8163029a0c1415881b700f60bd44148399073e0be418481df14ed03861a080db02c60c0c0ab40d98346034e104808d82c6036200fc013000601bc00f81a3011a052406980d98606044a069c01301a60c0c0cb40d3868a0c0c18240cb8e6a043c44640b787c20262058c4610d02001a01ac46902a900ce0e48259068a0c7a011cead000d007e2bf80b10ba216f403c83c1002605cc1a18033006a036400f80b7029e095c093401f8ba201e42de83c102e60d0c00983bb0786171c0018381004609dc00f4023800607540cc80bd0251007e1c08173071219b4011801f21be0c743678e21005d007e00f80c1a15600ba037c14f00de06e205ec0e9068a0aea05bc029016e06e40be82b8816f06dc05e80f0816308140b9801106861d5420d80511f4a0a02053c15903fe056c09b8126813b03d44b440998da6025e3298446811f023c2cf85850421023e047816e812b0aec1d6812c811f161c10a408d86fa045c044c34503b5))) (q (q (ReplayFast.packedGroup 6 0x1042ae801f0fa21e9410386990af62a1416d8d9b0096017202dc06b00120104009802302be01dc03e805d00b60e4c1c8802913fa0fec03340098026003c0248023000a00241ec4049804600e40358017054a0b7c037803d01f20174000804b006e07cc146804880df008c00cc06b007201740258db0802701ac009804100de03e415282df021a02fc17e8d65000a005c16f81f3051e00da009c01701f2003c05d807100260064002803680e301f4011406f80d6005c0378471215608fc3618065008901be0868109000a005c05c402380d6005c011847100ba42ac11f806500020116084898c8047005c03580f905be01bc011804500e200140f9805d007a013469c407180460114002801a80df01ac020805d006201340258d3280db0bf46b1406b801601b400b806a80db04248558017000a25ba035c00513bd01266b582fd0005005e00b805c800f0124003406380c6001a018c031000d00d601a800680d3093400340659282001a02fd08b000d015e3e2800680a7381c003404f9bf6001a026c1fd000d012e2a28006808f0e740034041874e001a01ec3a9000d00ce27780068037006c003402f8abe001a00fc5ab000d007635c8006802f001c018809a800f001c354801f05bd001e027804d0016005c00e805d000e0b1403f8053005e000c02b80230d2e017c181828b00c9007600b8041009a00cc0058015006d005e02e8017003a001c00580531b91007600080ef002f002c02e8001002e001c3678036802f0174000800b002e014c01b401780ba0134019800b058a014c03a802f0006008c34b804b007a095400b801d079e119c050804707c900f62a38317007900ce019805c803f3ac400f40418d96007a006c041001900c62bf8030806b15fc01a40679e520032030c86100190166109800c80af144c00f405181ca0032021c0a3008500b623a802d00210136102801e8093309c61185811849011e00083ca80730814018805c801b003401c400f88c6003a006c7d70092002c15b800b00920314006804f00920424023803902f2178c36184690d72002c4de8fad001e3a5c4df4047808e01240058109138d011e02481090afe19940234049a1560124026804f9d52007a026c04d001623f2026c039009a25543598471129201a43eb8952809b11c43eb8e1712a623f44a08948807300e4855800b01bd0126005800c8073002c00680d1001600e2023c0470016017406189bc808f002c4e340458012008405d80128083046417280c6803f002c00f403f81760e3a017c001005d00f6204813e80730b7c1014035800204ba013c001004d00ce000839a806300042ab402d80021162015c3390645004e1ae8012804b0ed4009402380ae004a010c4270025007e06b800513f2276c061805c800f0b14003401b8afe1b4a007cdeb0025002628b8012800b0174000c005000200241de8469001e090c019400f800a0004004838108d20cdc12a804b00610026000800508d2002419b801b004a003a00dc00908d20cdc002800107020b1a004c469000a0a6c1f480010486003a002c0010012006c02c8004803700245ec80050e7a29fc03f84391c61001601c80090aaa132c26684c317b200140008469067a007c00d807f00920a0c03985a50042004c02682cc80430a0c19e833f00be19a463a401f88d23a6200dc005000200e4004855509862f64028801a803b0d84086810912f5006e3b78005000200e40048555099a130c023833d0656002c234801b00e600740768121076a004c27786bf1b910076003800b1c620afc006401b800a000401c80090aaa13342618047000e0cac5ec800b00360dc434c818d00c21ddc16c401b80f211a40518337009e35342259052801300140008e5905be1b0400d4005807202947e1400180020014100818a800b02042348001053600741f48045000a002c102842500fa001c0e8811f1c620f6c01f8639098a008c0a08ed1049e01c45c58008803b01f404080010e7a0a6c53f81cd038a072c29681cf03a2047c23480e5071238c404588311ed100060028081040a01f400e80390dce048c00084cf0041007603e8081000a016c008801f00390086003802d06b2004c512819b0875007e0208013068600f4003401d99ee36a40cf81ba8023057c02d400580420e5c102801117b2007429681d10536063c0c881cb039a38c40e2808b002e0b2c0028e10803b007400880210026007c26184cd00fa001c01580350682324c0cd8cf0806b0f54003402b870e001a00fc205003e004200ec2010022081426785550a562f6418c826b1e5600840af815d07ce0d0c00983970016063420181d30da21b0c0eb82ca802300840098035003a0d0c008401d802602cc003825d06820d1c0d987f3005500460af815d000e00441d8801d0682067c6784035806a11a4022c3e7043100d6010801308d201f403b81d1000e0a6c1f48e83006a008e102846905363bcc31c8349004500a615f800680430e5c102807d004200e401440219da20b7c1cb807d0082019c03b82051c8a01146a48021013219e4035825d2156086c0b4838280d701f41278469023e074416686a706660734228835680cf109411e40218bf60a4c01083eb066606a414e40459c8a11a41ac8653027901060af83591c8a1d52014c5550dce1dd2013c06d07dd006621480128013) (ReplayFast.packedGroup 4 0x2c01b400780ba003c026804705be00c40038d450036002c0228174800f001c007803d00160b7c01880470006020403e8019003600dc02a80270042035202ac0a3006d01161468036807b00f4022803e802f005c02a406380c601aa01bc017006d01a6034806a80db005c0f94067841e01aa032c06500d5017e02f806a80c30c5c035405b86c601aa027c45500d5012e00b884c8093005c4754047809601aa022c04700d50106020806a807b00f4035403f802e2cc201cc017167100d600b890c805b005c4c64029802e261a012c01713dd008e00b89f4803f005c4fd4013802e279a008c0171359002600b89b8800f0094002c0170016001c007800500ee01f402e803f000200a421e8061006d0016002806b002e001c004800b001e27d401e8010800f01ac00580090082001c008c05d0062013401a8d32800f01ac020800700220804016805c8023005c03580410016002402e8001006200d4001804f13f60a2c0364007807201ac03b83910082002c0048011000e005c100805d000200d44fe89ad19f207046d7401180d601dc1c88041040201744fe80108013008c01c806b00921aa400984ed004607dc004804100b6157400f87d10f4a081c032800500ce005c855823f0089019e00b806b0046004c024805b000a1aa400484ed03ee)) (q (ReplayFast.packedGroup 3 0x1f5c02c801f001200cc13c861100ad002e084801300160042007c05d0062011c1808002800b0014062800e800b0b7c00a8029001601b4024800717da00e40308019007e0014003805d0102011c0268031005634b200cc00700c60244033803b1ded0056005810d0031004e005801305be007402e80470062000c15f805100420cd4021810d002a01b2010c013006d007600980198046013c16f800700a61e7c025803717da0094034804700b9004e010801900260ee4002401980420064206800700820072010d0ab08e20194084801a803b016c196802f06fe1dcc3e3805f00b9006e3eb802c803300743eb801e801f) (ReplayFast.packedGroup 1 0x1740008013000a11c4855805d008e00c400182bf000e005c006803500ca006a003c05d0062011c00182bf009a00140038041082a003c084800b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25014 : (runProg 6 (evenMask 217) (s25014,get4 s25014 0) p25014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h72 h78 h84 h90 h102 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25014 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4056,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 (R u72 Z1233 72) 84),(R Z5422 u86 86),(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7070,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z2989⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z4472,(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R u90 Z1443 90),Z5577,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R (R Z2485 u80 80) u111 111),Z7449,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3198⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4929 u102 102),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u32 (R u16 Z1641 16) 32),Z5800,(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u84 Z2661 84),Z7623,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3460⟩,⟨⟨Z1064,Z5045,Z1064,Z1064⟩,⟨Z2018,Z6578,Z2018,Z2018⟩,⟨Z2841,Z7784,Z2841,Z2841⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4102,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1334 90),(R Z5459 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u107 Z2273 107),Z7155,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u78 Z492 78),Z4546,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1493,Z5677,Z1493,Z1493⟩,⟨(R u113 Z2515 113),Z7482,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4963 u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R Z5828 u102 102),Z1756,Z1756⟩,⟨(R u49 Z2694 49),Z7657,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3521⟩,⟨⟨Z1106,(R Z5219 u86 86),Z1106,Z1106⟩,⟨Z2055,Z6760,Z2055,Z2055⟩,⟨Z2857,Z7823,Z2857,Z2857⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4230,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u90 Z1352 90),(R Z5489 u86 86),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 Z2317 109),Z7232,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3099⟩,⟨⟨(R u107 Z558 107),(R Z4630 u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u32 Z1523 32),Z5718,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u49 Z2532 49),Z7568,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u84 Z971 84),Z4998,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1850,Z5864,Z1850,Z1850⟩,⟨Z2748,Z7682,Z2748,Z2748⟩,Z3589⟩,⟨⟨Z1164,Z5263,Z1164,Z1164⟩,⟨(R u72 Z2094 72),Z6813,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2877,Z7851,Z2877,Z2877⟩,Z3821⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4355 u86 86),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1391,(R Z5524 u102 102),Z1391,Z1391⟩,⟨(R u109 Z2358 109),Z7416,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4694,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1610,Z5743,Z1610,Z1610⟩,⟨(R u113 Z2604 113),Z7599,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3328⟩,⟨⟨(R u84 Z1029 84),Z5026,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1890,Z6402,Z1890,Z1890⟩,⟨Z2803,Z7750,Z2803,Z2803⟩,Z3653⟩,⟨⟨Z1189,Z5293,Z1189,Z1189⟩,⟨Z2204,Z6852,Z2204,Z2204⟩,Z2942,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4068,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1267,(R Z5426 u86 86),Z1267,Z1267⟩,⟨(R u43 Z2245 43),Z7086,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2993⟩,⟨⟨(R u65 Z434 65),Z4488,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5582,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u49 Z2495 49),Z7457,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3207⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4933,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R u32 (R u16 Z1645 16) 32),Z5808,(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R u84 Z2667 84),Z7634,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3488⟩,⟨⟨Z1083,Z5051,Z1083,Z1083⟩,⟨Z2032,Z6598,Z2032,Z2032⟩,⟨Z2845,Z7788,Z2845,Z2845⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4112,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1339 90),(R Z5474 u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u107 Z2277 107),Z7162,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3067⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4596,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1506,(R Z5684 u102 102),Z1506,Z1506⟩,⟨(R u113 Z2519 113),Z7494,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3264⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4970,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R (R Z1782 u66 66) u102 102),(R Z5833 u102 102),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R u113 Z2712 113),Z7667,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3545⟩,⟨⟨(R Z1119 u6 6),Z5226,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z2063,Z6786,Z2063,Z2063⟩,⟨Z2864,Z7833,Z2864,Z2864⟩,Z3765⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4240,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u90 Z1356 90),(R Z5494 u86 86),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u109 Z2325 109),Z7253,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3103⟩,⟨⟨(R u16 Z576 16),(R Z4642 u102 102),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u90 Z1552 90),Z5722,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u113 Z2552 113),Z7572,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u84 Z1017 84),(R Z5004 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1858,Z5994,Z1858,Z1858⟩,⟨Z2756,Z7722,Z2756,Z2756⟩,Z3615⟩,⟨⟨Z1170,(R Z5277 u102 102),Z1170,Z1170⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6820,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2881,Z3827⟩⟩,⟨⟨⟨(R u72 Z333 72),(R Z4362 u86 86),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1408,Z5536,Z1408,Z1408⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7420,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3171⟩,⟨⟨(R u109 Z660 109),Z4701,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u127 Z1614 127),Z5748,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2617 113),Z7603,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3351⟩,⟨⟨(R u84 Z1033 84),(R Z5031 u102 102),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1955,Z6418,Z1955,Z1955⟩,⟨(R Z2813 u63 63),Z7763,(R Z2813 u63 63),(R Z2813 u63 63)⟩,Z3671⟩,⟨⟨Z1193,Z5298,Z1193,Z1193⟩,⟨(R u43 Z2222 43),Z6857,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2970 u26 26),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1279 u26 26),(R Z5443 u86 86),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2249 43),Z7109,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u43 Z3009 43)⟩,⟨⟨Z459,Z4500,Z459,Z459⟩,⟨Z1466,Z5658,Z1466,Z1466⟩,⟨(R u113 Z2506 113),Z7468,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u127 Z3239 127)⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4954 u86 86),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5814,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2671,Z7648,Z2671,Z2671⟩,Z3496⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R Z5210 u86 86),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R Z2046 u111 111),Z6697,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2849,Z7793,Z2849,Z2849⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4206,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1344 90),(R Z5478 u86 86),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u45 Z2300 45),Z7193,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3075⟩,⟨⟨(R u107 Z542 107),Z4604,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1513,Z5694,Z1513,Z1513⟩,⟨(R u49 Z2524 49),Z7505,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3278⟩,⟨⟨(R Z957 u20 20),Z4975,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u107 Z1818 107),Z5845,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2719 113),Z7673,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3555⟩,⟨⟨Z1152,Z5249,Z1152,Z1152⟩,⟨Z2080,Z6794,Z2080,Z2080⟩,⟨Z2868,Z7839,Z2868,Z2868⟩,Z3795⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4334 u86 86),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1362,(R Z5499 u86 86),Z1362,Z1362⟩,⟨Z2329,Z7274,Z2329,Z2329⟩,(R u45 Z3125 45)⟩,⟨⟨(R u16 Z584 16),Z4656,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u32 Z1573 32),(R Z5728 u102 102),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2556 113),Z7577,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3307⟩,⟨⟨(R u84 Z1021 84),Z5008,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1876,Z6118,Z1876,Z1876⟩,⟨(R Z2781 u102 102),Z7735,(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3619⟩,⟨⟨Z1178,Z5281,Z1178,Z1178⟩,⟨Z2155,Z6826,Z2155,Z2155⟩,Z2886,Z3831⟩⟩,⟨⟨⟨Z345,(R Z4392 u102 102),Z345,Z345⟩,⟨Z1413,Z5554,Z1413,Z1413⟩,⟨Z2435,Z7425,Z2435,Z2435⟩,Z3181⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4712,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R Z1619 u96 96),(R Z5791 u102 102),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2649,Z7613,Z2649,Z2649⟩,Z3357⟩,⟨⟨(R u84 Z1037 84),Z5036,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1966 u6 6),Z6434,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u127 Z2822 127),Z7775,(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z3677⟩,⟨⟨Z1197,Z5303,Z1197,Z1197⟩,⟨(R u107 Z2229 107),Z6866,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2975,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4091 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1286 90),(R Z5452 u86 86),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2269 107),Z7140,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4534,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1487,Z5673,Z1487,Z1487⟩,⟨(R u113 Z2510 113),Z7475,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4959 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1745,(R Z5823 u102 102),Z1745,Z1745⟩,⟨Z2675,Z7653,Z2675,Z2675⟩,Z3505⟩,⟨⟨Z1099,(R Z5215 u86 86),Z1099,Z1099⟩,⟨Z2050,Z6751,Z2050,Z2050⟩,⟨Z2853,Z7803,Z2853,Z2853⟩,Z3739⟩⟩,⟨⟨⟨Z139,Z4220,Z139,Z139⟩,⟨(R u90 Z1348 90),(R (R Z5484 u86 86) u102 102),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2312 45),Z7221,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3089⟩,⟨⟨(R u107 Z551 107),Z4616,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1517,Z5700,Z1517,Z1517⟩,⟨(R u49 Z2528 49),Z7535,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u32 Z3282 32)⟩,⟨⟨(R u84 Z967 84),Z4993,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1837,Z5855,Z1837,Z1837⟩,⟨Z2731,Z7677,Z2731,Z2731⟩,Z3578⟩,⟨⟨Z1158,Z5256,Z1158,Z1158⟩,⟨(R u72 Z2084 72),Z6808,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2872,Z7844,Z2872,Z2872⟩,Z3803⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4348 u86 86),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1369,(R Z5504 u86 86),Z1369,Z1369⟩,⟨(R u45 Z2334 45),Z7411,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3141 109)⟩,⟨⟨Z615,Z4676,Z615,Z615⟩,⟨(R u32 Z1578 32),Z5735,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u49 Z2579 49),Z7595,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3320⟩,⟨⟨(R u84 Z1025 84),Z5022,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1886,Z6314,Z1886,Z1886⟩,⟨(R (R Z2785 u86 86) u102 102),Z7739,(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩,Z3635⟩,⟨⟨Z1185,(R Z5287 u102 102),Z1185,Z1185⟩,⟨Z2178,Z6844,Z2178,Z2178⟩,Z2891,Z3848⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),Z4408,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R u32 Z1432 32),Z5567,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2478,Z7429,Z2478,Z2478⟩,Z3185⟩,⟨⟨Z724,(R Z4922 u86 86),Z724,Z724⟩,⟨(R u32 (R u16 Z1633 16) 32),Z5796,(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R Z2653 u20 20),Z7619,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3412⟩,⟨⟨(R u84 Z1041 84),Z5040,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z2000,Z6470,Z2000,Z2000⟩,⟨(R u127 Z2831 127),Z7779,(R u127 Z2831 127),(R u127 Z2831 127)⟩,Z3684⟩,⟨⟨(R u32 Z1203 32),Z5308,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u107 Z2234 107),Z6872,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2983,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4062 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u72 Z1237 72),(R (R Z5423 u86 86) u102 102),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2242,Z7073,Z2242,Z2242⟩,(R u90 Z2990 90)⟩,⟨⟨(R u72 Z398 72),Z4478,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u84 Z1447 84),Z5578,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R Z2486 u80 80) u111 111),Z7454,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3199⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4930,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u32 (R u16 Z1642 16) 32),Z5802,(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨Z2662,Z7627,Z2662,Z2662⟩,Z3464⟩,⟨⟨Z1065,Z5047,Z1065,Z1065⟩,⟨Z2020,Z6582,Z2020,Z2020⟩,⟨Z2842,Z7785,Z2842,Z2842⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4104,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1335 90),(R Z5460 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2274 107),Z7158,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3052⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4548,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1494,Z5678,Z1494,Z1494⟩,⟨(R u113 Z2516 113),Z7483,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨Z883,(R Z4964 u86 86),Z883,Z883⟩,⟨(R (R Z1779 u66 66) u102 102),(R Z5829 u102 102),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R u49 Z2700 49),Z7658,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3528⟩,⟨⟨Z1108,(R Z5220 u86 86),Z1108,Z1108⟩,⟨Z2057,Z6780,Z2057,Z2057⟩,⟨Z2858,Z7826,Z2858,Z2858⟩,Z3761⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4232,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1353 90),(R Z5490 u86 86),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2322 109),Z7233,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3100⟩,⟨⟨Z559,(R Z4632 u102 102),Z559,Z559⟩,⟨Z1528,Z5719,Z1528,Z1528⟩,⟨(R u113 Z2549 113),Z7569,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u84 Z972 84),Z4999,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1851,Z5866,Z1851,Z1851⟩,⟨Z2749,Z7683,Z2749,Z2749⟩,Z3596⟩,⟨⟨Z1165,Z5264,Z1165,Z1165⟩,⟨(R u72 Z2095 72),Z6814,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2878,Z7852,Z2878,Z2878⟩,Z3823⟩⟩,⟨⟨⟨(R Z325 u8 8),(R Z4356 u86 86),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1403,Z5527,Z1403,Z1403⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7417,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4696,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u127 Z1611 127),Z5744,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2605 113),Z7600,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3333⟩,⟨⟨(R u84 Z1030 84),Z5027,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u45 Z1892 45),Z6406,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2808 u63 63),Z7755,(R Z2808 u63 63),(R Z2808 u63 63)⟩,Z3654⟩,⟨⟨Z1190,Z5294,Z1190,Z1190⟩,⟨Z2205,Z6853,Z2205,Z2205⟩,Z2946,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4074,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1275 u26 26),(R Z5427 u86 86),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2246 43),Z7098,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2999⟩,⟨⟨(R u65 Z440 65),Z4492,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5584,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u49 Z2496 49),Z7458,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3208⟩,⟨⟨(R u16 Z784 16),Z4934,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u32 Z1647 32),Z5809,(R u32 Z1647 32),(R u32 Z1647 32)⟩,⟨Z2668,Z7638,Z2668,Z2668⟩,Z3489⟩,⟨⟨(R (R Z1089 u69 69) u86 86),Z5052,(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z2038,Z6658,Z2038,Z2038⟩,⟨Z2846,Z7790,Z2846,Z2846⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4116,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1340 90),(R Z5475 u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u107 Z2278 107),Z7164,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3070⟩,⟨⟨Z512,Z4598,Z512,Z512⟩,⟨Z1507,(R Z5685 u102 102),Z1507,Z1507⟩,⟨(R u113 Z2520 113),Z7500,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3275⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z4971 u102 102),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1784,(R Z5835 u102 102),Z1784,Z1784⟩,⟨(R u113 Z2713 113),Z7668,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3546⟩,⟨⟨Z1148,Z5230,Z1148,Z1148⟩,⟨Z2066,Z6787,Z2066,Z2066⟩,⟨Z2865,Z7834,Z2865,Z2865⟩,Z3771⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),Z4244,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R u90 Z1358 90),(R Z5495 u86 86),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u109 Z2326 109),Z7259,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3104⟩,⟨⟨(R u16 Z577 16),(R Z4644 u102 102),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u78 Z1555 78),Z5723,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u113 Z2553 113),Z7573,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3301⟩,⟨⟨(R u84 Z1018 84),Z5005,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1859,Z6005,Z1859,Z1859⟩,⟨Z2760,Z7726,Z2760,Z2760⟩,Z3616⟩,⟨⟨Z1175,Z5278,Z1175,Z1175⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6823,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2882,Z3828⟩⟩,⟨⟨⟨(R u72 Z334 72),(R Z4364 u86 86),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1409,Z5537,Z1409,Z1409⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7422,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3176⟩,⟨⟨(R u109 Z663 109),Z4702,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u127 Z1616 127),Z5750,(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨Z2626,Z7604,Z2626,Z2626⟩,Z3352⟩,⟨⟨(R u84 Z1034 84),(R Z5032 u102 102),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1960,Z6422,Z1960,Z1960⟩,⟨(R u127 Z2815 127),Z7765,(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3672⟩,⟨⟨Z1194,Z5299,Z1194,Z1194⟩,⟨(R u43 Z2225 43),Z6858,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2971 u26 26),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4088,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1281 90),(R (R Z5446 u86 86) u102 102),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2250 43),Z7115,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4520,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1467,Z5659,Z1467,Z1467⟩,⟨(R u113 Z2507 113),Z7469,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u127 Z3241 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4955 u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5817 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u84 Z2672 84),Z7649,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3498⟩,⟨⟨(R Z1094 u69 69),(R Z5211 u86 86),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R Z2047 u111 111),Z6739,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2850,Z7795,Z2850,Z2850⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4208,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1345 90),(R Z5479 u86 86),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u45 Z2301 45),Z7215,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3077⟩,⟨⟨(R u107 Z545 107),Z4606,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1514,Z5695,Z1514,Z1514⟩,⟨(R u49 Z2525 49),Z7532,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u32 Z3279 32)⟩,⟨⟨(R Z958 u20 20),Z4976,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u107 Z1819 107),Z5848,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2720 113),Z7674,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3557⟩,⟨⟨Z1153,Z5252,Z1153,Z1153⟩,⟨Z2081,Z6797,Z2081,Z2081⟩,⟨Z2869,Z7841,Z2869,Z2869⟩,Z3797⟩⟩,⟨⟨⟨(R u84 (R u72 Z184 72) 84),(R Z4336 u86 86),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1364,(R Z5500 u86 86),Z1364,Z1364⟩,⟨(R u45 Z2330 45),Z7286,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R Z612 u80 80),Z4664,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u32 Z1574 32),(R Z5729 u102 102),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2557 113),Z7588,(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3316 u96 96)⟩,⟨⟨(R u84 Z1022 84),Z5009,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1879,Z6182,Z1879,Z1879⟩,⟨(R Z2782 u86 86),Z7736,(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3620⟩,⟨⟨Z1179,Z5282,Z1179,Z1179⟩,⟨Z2175,Z6833,Z2175,Z2175⟩,Z2888,Z3842⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4400,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1419 32),Z5557,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u16 Z2455 16),Z7426,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3182⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4714,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u32 (R u16 Z1628 16) 32),(R Z5792 u102 102),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R Z2650 u20 20),Z7614,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3359⟩,⟨⟨(R u84 Z1038 84),Z5037,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1967 u6 6),Z6442,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2823,Z7776,Z2823,Z2823⟩,Z3680⟩,⟨⟨Z1198,Z5304,Z1198,Z1198⟩,⟨(R u107 Z2230 107),Z6869,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2976 90),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4092 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1287 90),(R Z5455 u86 86),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2270 107),Z7141,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u78 Z486 78),Z4536,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1488,Z5674,Z1488,Z1488⟩,⟨(R u113 Z2511 113),Z7478,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4960 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1746,(R Z5824 u102 102),Z1746,Z1746⟩,⟨Z2681,Z7654,Z2681,Z2681⟩,Z3506⟩,⟨⟨Z1100,(R Z5216 u86 86),Z1100,Z1100⟩,⟨Z2051,Z6752,Z2051,Z2051⟩,⟨Z2854,Z7804,Z2854,Z2854⟩,Z3756⟩⟩,⟨⟨⟨Z141,(R Z4222 u102 102),Z141,Z141⟩,⟨(R u90 Z1349 90),(R (R Z5485 u86 86) u102 102),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 Z2314 109),Z7226,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3092⟩,⟨⟨(R u107 Z554 107),(R Z4624 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1518,Z5702,Z1518,Z1518⟩,⟨(R u49 Z2529 49),Z7536,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u32 Z3283 32)⟩,⟨⟨(R u84 Z968 84),(R Z4994 u102 102),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1840,Z5858,Z1840,Z1840⟩,⟨Z2734,Z7678,Z2734,Z2734⟩,Z3581⟩,⟨⟨Z1159,Z5259,Z1159,Z1159⟩,⟨(R u72 Z2085 72),Z6809,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2873,Z7846,Z2873,Z2873⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4350 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1371,(R Z5506 u86 86),Z1371,Z1371⟩,⟨(R u45 Z2335 45),Z7413,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R Z616 u80 80),Z4680,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u32 Z1580 32),Z5738,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u49 Z2588 49),Z7596,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3322⟩,⟨⟨(R u84 Z1026 84),Z5023,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1887,Z6326,Z1887,Z1887⟩,⟨(R (R Z2786 u86 86) u102 102),Z7740,(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩,Z3637⟩,⟨⟨Z1186,(R Z5288 u102 102),Z1186,Z1186⟩,⟨Z2201,Z6849,Z2201,Z2201⟩,Z2892,Z3854⟩⟩,⟨⟨⟨(R u72 Z385 72),Z4410,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R Z1437 u20 20) u26 26),Z5572,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R Z2482 u111 111),Z7430,(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3186⟩,⟨⟨Z750,Z4923,Z750,Z750⟩,⟨(R u32 Z1636 32),Z5797,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2654 u20 20),Z7620,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3413⟩,⟨⟨Z1042,Z5042,Z1042,Z1042⟩,⟨Z2006,Z6478,Z2006,Z2006⟩,⟨(R u127 Z2833 127),Z7781,(R u127 Z2833 127),(R u127 Z2833 127)⟩,Z3686⟩,⟨⟨(R u32 Z1210 32),Z5310,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u107 Z2238 107),Z6873,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u90 Z2985 90),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4064 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 (R u72 Z1246 72) 84),(R Z5424 u86 86),(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨(R u43 Z2243 43),Z7077,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u90 Z2991 90)⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4480,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u84 Z1448 84),Z5579,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u49 Z2490 49),Z7455,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3205⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4931,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u32 Z1643 32),Z5803,(R u32 Z1643 32),(R u32 Z1643 32)⟩,⟨(R u84 Z2663 84),Z7628,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3467⟩,⟨⟨Z1067,Z5048,Z1067,Z1067⟩,⟨Z2021,Z6586,Z2021,Z2021⟩,⟨Z2843,Z7786,Z2843,Z2843⟩,Z3708⟩⟩,⟨⟨⟨Z88,Z4106,Z88,Z88⟩,⟨(R u90 Z1337 90),(R Z5461 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2275 107),Z7159,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3054⟩,⟨⟨(R u78 Z498 78),(R Z4592 u102 102),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1497,(R Z5682 u102 102),Z1497,Z1497⟩,⟨(R u113 Z2517 113),Z7485,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z4967,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R (R Z1780 u66 66) u102 102),(R Z5830 u102 102),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2705,Z7659,Z2705,Z2705⟩,Z3531⟩,⟨⟨Z1110,Z5223,Z1110,Z1110⟩,⟨Z2060,Z6781,Z2060,Z2060⟩,⟨Z2859,Z7829,Z2859,Z2859⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4234,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u90 Z1354 90),(R Z5491 u86 86),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u109 Z2323 109),Z7234,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3101⟩,⟨⟨Z565,(R Z4636 u102 102),Z565,Z565⟩,⟨(R u32 Z1534 32),Z5720,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2550 113),Z7570,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R u127 Z3295 127)⟩,⟨⟨Z988,Z5000,Z988,Z988⟩,⟨Z1853,Z5869,Z1853,Z1853⟩,⟨Z2750,Z7684,Z2750,Z2750⟩,Z3613⟩,⟨⟨Z1166,Z5265,Z1166,Z1166⟩,⟨(R Z2096 u102 102),Z6817,(R Z2096 u102 102),(R Z2096 u102 102)⟩,Z2879,Z3825⟩⟩,⟨⟨⟨(R u72 Z331 72),(R Z4358 u86 86),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1404,Z5529,Z1404,Z1404⟩,⟨(R u109 Z2361 109),Z7418,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3158⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4698,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1612,Z5745,Z1612,Z1612⟩,⟨(R u113 Z2614 113),Z7601,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3337⟩,⟨⟨(R u84 Z1031 84),(R Z5029 u102 102),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1930 109),Z6410,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2809 u63 63),Z7758,(R Z2809 u63 63),(R Z2809 u63 63)⟩,Z3656⟩,⟨⟨Z1191,Z5295,Z1191,Z1191⟩,⟨Z2206,Z6855,Z2206,Z2206⟩,Z2958,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4076,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1276 u26 26),(R Z5428 u86 86),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2247 43),Z7103,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u65 Z446 65),Z4496,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1455 90),Z5654,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u49 Z2499 49),Z7459,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3209⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4935,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5811,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u84 Z2669 84),Z7643,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3493⟩,⟨⟨(R Z1090 u86 86),Z5054,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R Z2043 u111 111),Z6670,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2847,Z7791,Z2847,Z2847⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4196 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1341 90),(R Z5476 u86 86),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2294,Z7189,Z2294,Z2294⟩,Z3073⟩,⟨⟨(R u43 Z522 43),Z4600,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1509,Z5691,Z1509,Z1509⟩,⟨(R u113 Z2521 113),Z7502,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3276⟩,⟨⟨Z936,Z4973,Z936,Z936⟩,⟨(R u43 Z1789 43),Z5843,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2714 113),Z7669,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3547⟩,⟨⟨Z1149,Z5233,Z1149,Z1149⟩,⟨(R Z2072 u8 8),Z6788,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2866,Z7836,Z2866,Z2866⟩,Z3793⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4246,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u90 Z1359 90),(R Z5496 u86 86),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u109 Z2327 109),Z7261,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3105⟩,⟨⟨Z579,Z4652,Z579,Z579⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5726 u102 102),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u113 Z2554 113),Z7574,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3302⟩,⟨⟨(R u84 Z1019 84),Z5006,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1863,Z6006,Z1863,Z1863⟩,⟨Z2762,Z7733,Z2762,Z2762⟩,Z3617⟩,⟨⟨Z1176,Z5279,Z1176,Z1176⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6824,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2883,Z3829⟩⟩,⟨⟨⟨(R u72 Z335 72),Z4386,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1410,Z5539,Z1410,Z1410⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7423,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3179⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4703,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u127 Z1617 127),(R Z5789 u102 102),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2628,Z7608,Z2628,Z2628⟩,Z3353⟩,⟨⟨(R u84 Z1035 84),(R Z5033 u102 102),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1964,Z6426,Z1964,Z1964⟩,⟨(R u127 Z2818 127),Z7769,(R u127 Z2818 127),(R u127 Z2818 127)⟩,Z3674⟩,⟨⟨Z1195,Z5300,Z1195,Z1195⟩,⟨(R u107 Z2226 107),Z6863,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2972 u26 26),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4089 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1283 90),(R Z5449 u86 86),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2251 43),Z7138,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R Z483 u26 26),Z4528,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1468,Z5660,Z1468,Z1468⟩,⟨(R u113 Z2508 113),Z7470,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4957 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,(R Z5818 u102 102),Z1731,Z1731⟩,⟨(R u84 Z2673 84),Z7651,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3500⟩,⟨⟨Z1096,(R Z5213 u86 86),Z1096,Z1096⟩,⟨(R Z2048 u111 111),Z6742,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2851,Z7796,Z2851,Z2851⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4212,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1346 90),(R (R Z5481 u86 86) u102 102),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u45 Z2309 45),Z7217,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3078⟩,⟨⟨(R u107 Z547 107),Z4608,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1515,Z5698,Z1515,Z1515⟩,⟨(R u49 Z2526 49),Z7533,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u32 Z3280 32)⟩,⟨⟨(R Z959 u20 20),Z4977,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u107 Z1828 107),Z5850,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2725 113),Z7675,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3559⟩,⟨⟨Z1154,Z5253,Z1154,Z1154⟩,⟨(R u72 Z2082 72),Z6800,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2870,Z7842,Z2870,Z2870⟩,Z3799⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z4340 u86 86) u102 102),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1365,(R Z5501 u86 86),Z1365,Z1365⟩,⟨(R u45 Z2331 45),Z7399,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z613 u80 80),Z4668,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 Z1575 32),(R Z5730 u102 102),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2558 113),Z7592,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3317⟩,⟨⟨(R u84 Z1023 84),Z5010,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1884,Z6298,Z1884,Z1884⟩,⟨(R (R Z2783 u86 86) u102 102),Z7737,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,Z3632⟩,⟨⟨Z1181,Z5283,Z1181,Z1181⟩,⟨Z2176,Z6839,Z2176,Z2176⟩,Z2889,Z3843⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),Z4402,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u32 Z1420 32),(R Z5560 u102 102),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2456,Z7427,Z2456,Z2456⟩,Z3183⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4716,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u32 Z1630 32),(R Z5793 u102 102),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2651 u20 20),Z7617,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3385⟩,⟨⟨(R u84 Z1039 84),Z5038,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1969 u6 6),Z6446,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u127 Z2827 127),Z7777,(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z3682⟩,⟨⟨Z1199,Z5305,Z1199,Z1199⟩,⟨(R u107 Z2232 107),Z6870,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2978,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4096,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1290 90),(R (R Z5456 u86 86) u102 102),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u107 Z2271 107),Z7142,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u90 Z488 90),Z4540,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1489,Z5675,Z1489,Z1489⟩,⟨(R u113 Z2512 113),Z7479,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4961 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,(R Z5825 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2682 49),Z7655,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3517⟩,⟨⟨Z1102,(R Z5217 u86 86),Z1102,Z1102⟩,⟨Z2052,Z6755,Z2052,Z2052⟩,⟨Z2855,Z7818,Z2855,Z2855⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4224 u102 102),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u90 Z1350 90),(R (R Z5486 u86 86) u102 102),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 Z2315 109),Z7228,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3093⟩,⟨⟨(R u107 Z556 107),(R Z4626 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1519,Z5703,Z1519,Z1519⟩,⟨(R u49 Z2530 49),Z7538,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u32 Z3284 32)⟩,⟨⟨(R u84 Z969 84),Z4996,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1843,Z5860,Z1843,Z1843⟩,⟨Z2744,Z7679,Z2744,Z2744⟩,Z3582⟩,⟨⟨Z1160,(R Z5260 u102 102),Z1160,Z1160⟩,⟨Z2092,Z6811,Z2092,Z2092⟩,⟨Z2874,Z7848,Z2874,Z2874⟩,Z3817⟩⟩,⟨⟨⟨Z300,(R Z4352 u86 86),Z300,Z300⟩,⟨Z1383,Z5521,Z1383,Z1383⟩,⟨(R u45 Z2337 45),Z7414,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R Z617 u80 80),Z4684,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1584,Z5739,Z1584,Z1584⟩,⟨(R u113 Z2602 113),Z7597,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3324⟩,⟨⟨(R u84 Z1027 84),Z5024,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1888,Z6334,Z1888,Z1888⟩,⟨Z2787,Z7744,Z2787,Z2787⟩,Z3641⟩,⟨⟨Z1187,(R Z5289 u102 102),Z1187,Z1187⟩,⟨Z2202,Z6850,Z2202,Z2202⟩,(R u49 Z2902 49),Z3858⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),Z4412,(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5573,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R (R Z2483 u80 80) u111 111),Z7433,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3195⟩,⟨⟨Z767,Z4926,Z767,Z767⟩,⟨(R u32 (R u16 Z1637 16) 32),Z5798,(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨Z2659,Z7621,Z2659,Z2659⟩,Z3417⟩,⟨⟨Z1044,Z5043,Z1044,Z1044⟩,⟨Z2012,Z6486,Z2012,Z2012⟩,⟨Z2836,Z7782,Z2836,Z2836⟩,Z3688⟩,⟨⟨(R u32 Z1216 32),(R Z5419 u86 86),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u107 Z2239 107),Z6874,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u90 Z2987 90),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4066,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1254,(R Z5425 u86 86),Z1254,Z1254⟩,⟨(R u43 Z2244 43),Z7078,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u1 Z414 1),(R Z4484 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1449,Z5581,Z1449,Z1449⟩,⟨(R u49 Z2493 49),Z7456,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3206⟩,⟨⟨(R Z776 u111 111),Z4932,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u32 (R u16 Z1644 16) 32),Z5807,(R u32 (R u16 Z1644 16) 32),(R u32 (R u16 Z1644 16) 32)⟩,⟨Z2665,Z7629,Z2665,Z2665⟩,Z3471⟩,⟨⟨Z1068,Z5049,Z1068,Z1068⟩,⟨Z2025,Z6594,Z2025,Z2025⟩,⟨Z2844,Z7787,Z2844,Z2844⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4108,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1338 90),(R (R Z5473 u86 86) u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u107 Z2276 107),Z7160,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3063⟩,⟨⟨(R u90 Z501 90),Z4594,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1503,(R Z5683 u102 102),Z1503,Z1503⟩,⟨(R u113 Z2518 113),Z7492,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R Z906 u20 20),Z4968,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1781 u66 66),(R Z5832 u102 102),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u113 Z2708 113),Z7663,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3536⟩,⟨⟨Z1113,Z5224,Z1113,Z1113⟩,⟨Z2061,Z6784,Z2061,Z2061⟩,⟨Z2861,Z7832,Z2861,Z2861⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4236,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u90 Z1355 90),(R Z5492 u86 86),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u109 Z2324 109),Z7248,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3102⟩,⟨⟨Z567,(R Z4640 u102 102),Z567,Z567⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5721,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u113 Z2551 113),Z7571,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u84 Z1016 84),Z5003,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1856,Z5978,Z1856,Z1856⟩,⟨Z2754,Z7701,Z2754,Z2754⟩,Z3614⟩,⟨⟨Z1167,Z5266,Z1167,Z1167⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6819,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2880,Z3826⟩⟩,⟨⟨⟨(R u72 Z332 72),(R Z4360 u86 86),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1407,Z5530,Z1407,Z1407⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7419,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3169⟩,⟨⟨(R u109 Z657 109),Z4700,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u127 Z1613 127),Z5747,(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u113 Z2616 113),Z7602,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3341⟩,⟨⟨(R u84 Z1032 84),(R Z5030 u102 102),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1939 u69 69) u102 102),Z6414,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2810,Z7762,Z2810,Z2810⟩,Z3658⟩,⟨⟨Z1192,Z5296,Z1192,Z1192⟩,⟨(R u43 Z2213 43),Z6856,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2968 u26 26),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4080,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1278 u26 26),(R Z5429 u86 86),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2248 43),Z7108,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3007 43)⟩,⟨⟨Z455,Z4498,Z455,Z455⟩,⟨(R u84 Z1459 84),(R Z5655 u102 102),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u49 Z2505 49),Z7460,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3210⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R Z4952 u86 86),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5812,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u84 Z2670 84),Z7644,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3495⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R Z5208 u86 86),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R Z2044 u111 111),Z6694,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2848,Z7792,Z2848,Z2848⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4200,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1342 90),(R Z5477 u86 86),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2299 45),Z7190,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3074⟩,⟨⟨(R u43 Z531 43),Z4602,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1510,Z5693,Z1510,Z1510⟩,⟨(R u49 Z2523 49),Z7503,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u32 Z3277 32)⟩,⟨⟨Z954,Z4974,Z954,Z954⟩,⟨(R u107 Z1815 107),Z5844,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2718 113),Z7670,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3553⟩,⟨⟨Z1151,Z5247,Z1151,Z1151⟩,⟨(R Z2075 u8 8),Z6789,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2867,Z7837,Z2867,Z2867⟩,Z3794⟩⟩,⟨⟨⟨Z176,Z4248,Z176,Z176⟩,⟨Z1360,(R Z5497 u86 86),Z1360,Z1360⟩,⟨(R (R u109 Z2328 109) u111 111),Z7264,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u16 Z582 16),Z4654,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1572,(R Z5727 u102 102),Z1572,Z1572⟩,⟨(R u113 Z2555 113),Z7576,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3304⟩,⟨⟨(R u84 Z1020 84),Z5007,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1875,Z6007,Z1875,Z1875⟩,⟨Z2771,Z7734,Z2771,Z2771⟩,Z3618⟩,⟨⟨Z1177,Z5280,Z1177,Z1177⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6825,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2884,Z3830⟩⟩,⟨⟨⟨(R u72 Z336 72),Z4388,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1411,Z5540,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7424,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3180⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4704,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u127 Z1618 127),(R Z5790 u102 102),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨Z2645,Z7612,Z2645,Z2645⟩,Z3355⟩,⟨⟨(R u84 Z1036 84),(R Z5034 u102 102),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1965 u6 6),Z6430,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u127 Z2821 127),Z7772,(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z3675⟩,⟨⟨Z1196,Z5301,Z1196,Z1196⟩,⟨(R u107 Z2228 107),Z6865,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2973,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4090 u102 102),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u90 Z1284 90),(R Z5451 u86 86),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2252 43),Z7139,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4532,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1471,(R Z5672 u102 102),Z1471,Z1471⟩,⟨(R u113 Z2509 113),Z7474,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4958 u86 86) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1742,(R Z5819 u102 102),Z1742,Z1742⟩,⟨(R u84 Z2674 84),Z7652,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3501⟩,⟨⟨Z1097,(R (R Z5214 u86 86) u102 102),Z1097,Z1097⟩,⟨Z2049,Z6745,Z2049,Z2049⟩,⟨Z2852,Z7798,Z2852,Z2852⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4218,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1347 90),(R (R Z5483 u86 86) u102 102),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 Z2311 45),Z7218,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3087⟩,⟨⟨(R u107 Z548 107),Z4612,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1516,Z5699,Z1516,Z1516⟩,⟨(R u49 Z2527 49),Z7534,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3281⟩,⟨⟨(R Z960 u20 20),Z4991,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1833,Z5854,Z1833,Z1833⟩,⟨(R u113 Z2726 113),Z7676,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3572⟩,⟨⟨Z1155,Z5254,Z1155,Z1155⟩,⟨Z2083,Z6806,Z2083,Z2083⟩,⟨Z2871,Z7843,Z2871,Z2871⟩,Z3800⟩⟩,⟨⟨⟨(R u84 (R u72 Z186 72) 84),(R Z4346 u86 86),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1368,(R Z5503 u86 86),Z1368,Z1368⟩,⟨(R u45 Z2332 45),Z7402,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z614 u80 80),Z4674,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u32 Z1577 32),Z5732,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u49 Z2576 49),Z7593,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3318⟩,⟨⟨(R u84 Z1024 84),(R Z5021 u102 102),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1885,Z6302,Z1885,Z1885⟩,⟨(R (R Z2784 u86 86) u102 102),Z7738,(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩,Z3633⟩,⟨⟨Z1182,(R Z5286 u102 102),Z1182,Z1182⟩,⟨Z2177,Z6842,Z2177,Z2177⟩,Z2890,Z3847⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),Z4404,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1423,(R Z5561 u102 102),Z1423,Z1423⟩,⟨Z2475,Z7428,Z2475,Z2475⟩,Z3184⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4724,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u32 (R u16 Z1631 16) 32),(R Z5794 u102 102),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R Z2652 u20 20),Z7618,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3388⟩,⟨⟨(R u84 Z1040 84),Z5039,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1996,Z6458,Z1996,Z1996⟩,⟨(R u127 Z2828 127),Z7778,(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z3683⟩,⟨⟨Z1201,Z5307,Z1201,Z1201⟩,⟨(R u107 Z2233 107),Z6871,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u90 Z2979 90),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4100,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1306,(R Z5458 u86 86),Z1306,Z1306⟩,⟨(R u107 Z2272 107),Z7144,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4544,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1490,Z5676,Z1490,Z1490⟩,⟨(R u113 Z2513 113),Z7480,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4962 u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R Z5826 u102 102),Z1755,Z1755⟩,⟨(R u49 Z2688 49),Z7656,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3519⟩,⟨⟨Z1104,(R Z5218 u86 86),Z1104,Z1104⟩,⟨Z2054,Z6758,Z2054,Z2054⟩,⟨Z2856,Z7819,Z2856,Z2856⟩,Z3759⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4228,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u90 Z1351 90),(R Z5488 u86 86),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 Z2316 109),Z7229,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3096⟩,⟨⟨(R u107 Z557 107),(R Z4628 u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u32 Z1521 32),Z5705,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u49 Z2531 49),Z7554,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u84 Z970 84),Z4997,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1849,Z5863,Z1849,Z1849⟩,⟨Z2747,Z7680,Z2747,Z2747⟩,Z3585⟩,⟨⟨Z1161,Z5262,Z1161,Z1161⟩,⟨(R u72 Z2093 72),Z6812,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2875,Z7849,Z2875,Z2875⟩,Z3818⟩⟩,⟨⟨⟨Z320,(R Z4354 u86 86),Z320,Z320⟩,⟨Z1385,Z5523,Z1385,Z1385⟩,⟨(R u109 Z2356 109),Z7415,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u45 Z634 45),Z4688,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1609,Z5740,Z1609,Z1609⟩,⟨(R u113 Z2603 113),Z7598,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3326⟩,⟨⟨(R u84 Z1028 84),Z5025,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1889,Z6350,Z1889,Z1889⟩,⟨Z2797,Z7748,Z2797,Z2797⟩,Z3652⟩,⟨⟨Z1188,(R Z5290 u102 102),Z1188,Z1188⟩,⟨Z2203,Z6851,Z2203,Z2203⟩,(R u113 Z2928 113),Z3859⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),Z4416,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R u90 Z1442 90),Z5574,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R (R Z2484 u80 80) u111 111),Z7444,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3196⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4928,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u32 (R u16 Z1639 16) 32),Z5799,(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨Z2660,Z7622,Z2660,Z2660⟩,Z3418⟩,⟨⟨Z1063,Z5044,Z1063,Z1063⟩,⟨Z2017,Z6574,Z2017,Z2017⟩,⟨Z2840,Z7783,Z2840,Z2840⟩,Z3690⟩,⟨⟨(R (R Z1224 u8 8) u20 20),(R Z5420 u86 86),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u107 Z2240 107),Z7069,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u90 Z2988 90),Z4054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25014 ok25014)
