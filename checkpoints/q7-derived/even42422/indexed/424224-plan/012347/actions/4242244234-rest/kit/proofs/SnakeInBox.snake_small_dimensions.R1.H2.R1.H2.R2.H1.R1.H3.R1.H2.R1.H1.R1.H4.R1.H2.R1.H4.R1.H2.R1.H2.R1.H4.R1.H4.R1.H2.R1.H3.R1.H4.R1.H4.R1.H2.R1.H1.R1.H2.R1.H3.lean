import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34793 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 34560406209) (lf 6697974670850104) (lf 3589)) (node (lf 6556273527833738) (lf 13769684059712) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 33849913) (lf 17065829265454) (lf 33849913) (lf 33849913)) (node (lf 124645) (lf 15352410447934) (lf 124645) (lf 124645))) (node (node (lf 26879528068) (lf 210231) (lf 26879528068) (lf 26879528068)) (node (lf 8385998717799566) (lf 26888671256) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 31327621829) (lf 6768205708162102) (lf 31327621829) (lf 31327621829)) (node (lf 65393383) (lf 9019312169836552) (lf 65393383) (lf 65393383))) (node (node (lf 109205) (lf 202089) (lf 109205) (lf 109205)) (node (lf 24878343847) (lf 12803044298782) (lf 24878343847) (lf 24878343847)) (node (lf 25469513) (lf 8881882342146124) (lf 25469513) (lf 25469513)) (node (lf 67492561) (lf 9019862730960910) (lf 67492561) (lf 67492561))) (node (node (lf 87715) (lf 33874049048) (lf 87715) (lf 87715)) (node (lf 34007775931) (lf 8741138678726686) (lf 34007775931) (lf 34007775931)) (node (lf 59093717) (lf 15347303863334) (lf 59093717) (lf 59093717)) (node (lf 34559356601) (lf 6626916315456550) (lf 34559356601) (lf 34559356601)))) (node (node (node (lf 99975) (lf 207763) (lf 9020281221839932) (lf 99975)) (node (lf 62218925) (lf 17344202864712) (lf 62218925) (lf 62218925)) (node (lf 99907) (lf 14182027140160) (lf 99907) (lf 99907)) (node (lf 27576901) (lf 5991119685426184) (lf 27576901) (lf 27576901))) (node (node (lf 27425576068) (lf 220481) (lf 27425576068) (lf 27425576068)) (node (lf 10774259678340642) (lf 17340694551576) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 20748875) (lf 8883528656810038) (lf 20748875) (lf 20748875)) (node (lf 65918635) (lf 6697968228399112) (lf 65918635) (lf 65918635))) (node (node (lf 7656974857) (lf 200053) (lf 7656974857) (lf 7656974857)) (node (lf 94777) (lf 15416289706014) (lf 94777) (lf 94777)) (node (lf 108227) (lf 14524541333512) (lf 108227) (lf 108227)) (node (lf 64875251) (lf 6627326216400916) (lf 64875251) (lf 64875251))) (node (node (lf 5299825134215644166) (lf 45172264) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 66419373) (lf 14042147085352) (lf 66419373) (lf 66419373)) (node (lf 114379) (lf 16385210637354) (lf 114379) (lf 114379)) (node (lf 64123) (lf 8389845784776742) (lf 64123) (lf 64123)))) (node (node (node (lf 51712645) (lf 218393) (lf 9023442317793340) (lf 51712645)) (node (lf 6319525391) (lf 17347415701600) (lf 6319525391) (lf 6319525391)) (node (lf 8036082504795268) (lf 17072540151904) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64342693) (lf 6625950216243208) (lf 64342693) (lf 64342693))) (node (node (lf 14179607584394) (lf 210255) (lf 14179607584394) (lf 14179607584394)) (node (lf 49637013) (lf 17067426214936) (lf 49637013) (lf 49637013)) (node (lf 54893253) (lf 8739493974675520) (lf 54893253) (lf 54893253)) (node (lf 62245581) (lf 8316999112361992) (lf 62245581) (lf 62245581))) (node (node (lf 49100427) (lf 215421) (lf 49100427) (lf 49100427)) (node (lf 65368759) (lf 7893827524258846) (lf 65368759) (lf 65368759)) (node (lf 45639) (lf 15348102881294) (lf 45639) (lf 45639)) (node (lf 64349909) (lf 6908253586874404) (lf 64349909) (lf 64349909))) (node (node (lf 7663276583) (lf 28505364564) (lf 7663276583) (lf 7663276583)) (node (lf 25954186927) (lf 13769684058152) (lf 25954186927) (lf 25954186927)) (node (lf 32815693) (lf 17622162800688) (lf 32815693) (lf 32815693)) (node (lf 17346902589) (lf 8175853869497386) (lf 17346902589) (lf 17346902589)))) (node (node (node (lf 39657095) (lf 207143) (lf 39657095) (lf 39657095)) (node (lf 32124526247) (lf 45109272) (lf 32124526247) (lf 32124526247)) (node (lf 14114132551) (lf 8738941802938414) (lf 14114132551) (lf 14114132551)) (node (lf 64872167) (lf 6626362533106696) (lf 64872167) (lf 64872167))) (node (node (lf 13380115) (lf 210267) (lf 13380115) (lf 13380115)) (node (lf 16792833582244) (lf 14595931543576) (lf 16792833582244) (lf 16792833582244)) (node (lf 32132404879) (lf 8883529998987328) (lf 32132404879) (lf 32132404879)) (node (lf 62758575) (lf 6203875992292366) (lf 62758575) (lf 62758575))) (node (node (lf 7824008685366414) (lf 26220194840) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 33738815147) (lf 8738939655454750) (lf 33738815147) (lf 33738815147)) (node (lf 114327) (lf 14523474927652) (lf 114327) (lf 114327)) (node (lf 64874167) (lf 8175853064191012) (lf 64874167) (lf 64874167))) (node (node (lf 5334235587691431944) (lf 15416559452206) (lf 5334235587691431944) (lf 5334235587691431944)) (node (lf 8740698673) (lf 15420836846632) (lf 8740698673) (lf 8740698673)) (node (lf 34553051857) (lf 17622164897848) (lf 34553051857) (lf 34553051857)) (node (lf 26268052020286) (lf 8597929704060976) (lf 26268052020286) (lf 26268052020286))))) (node (node (node (node (lf 5639) (lf 67498721) (lf 8316455798995000) (lf 5639)) (node (lf 8245948290253962) (lf 14182435036224) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 25954187953) (lf 14593001826358) (lf 25954187953) (lf 25954187953)) (node (lf 124647) (lf 16797532743742) (lf 124647) (lf 124647))) (node (node (lf 11279883) (lf 219447) (lf 11279883) (lf 11279883)) (node (lf 90673) (lf 30109909016) (lf 90673) (lf 90673)) (node (lf 31325522569) (lf 8738942876680246) (lf 31325522569) (lf 31325522569)) (node (lf 65393353) (lf 7330599735944200) (lf 65393353) (lf 65393353))) (node (node (lf 14430743) (lf 200045) (lf 14430743) (lf 14430743)) (node (lf 33200369319) (lf 14177439076382) (lf 33200369319) (lf 33200369319)) (node (lf 54894285) (lf 8741145926484052) (lf 54894285) (lf 54894285)) (node (lf 67490481) (lf 8175712672446478) (lf 67490481) (lf 67490481))) (node (node (lf 20079519484450) (lf 12528863702046) (lf 20079519484450) (lf 20079519484450)) (node (lf 49641133) (lf 24472742952) (lf 49641133) (lf 49641133)) (node (lf 65389273) (lf 15349719791654) (lf 65389273) (lf 65389273)) (node (lf 33484559065) (lf 6697972254930982) (lf 33484559065) (lf 33484559065)))) (node (node (node (lf 99987) (lf 222127) (lf 8387374836385852) (lf 99987)) (node (lf 89647) (lf 15420594372684) (lf 89647) (lf 89647)) (node (lf 104131) (lf 17343123093568) (lf 104131) (lf 104131)) (node (lf 28625445) (lf 7328125834763272) (lf 28625445) (lf 28625445))) (node (node (lf 20733455) (lf 202053) (lf 20733455) (lf 20733455)) (node (lf 48064147) (lf 14043220831256) (lf 48064147) (lf 48064147)) (node (lf 8247326714725514) (lf 8738943413551162) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16805844557) (lf 8316449356544008) (lf 16805844557) (lf 16805844557))) (node (node (lf 8140307) (lf 209269) (lf 8140307) (lf 8140307)) (node (lf 7664849433) (lf 6556271619103774) (lf 7664849433) (lf 7664849433)) (node (lf 15725791765) (lf 14527762571272) (lf 15725791765) (lf 15725791765)) (node (lf 65922739) (lf 6203878945082404) (lf 65922739) (lf 65922739))) (node (node (lf 31052357287) (lf 26222821416) (lf 31052357287) (lf 31052357287)) (node (lf 17071663) (lf 17065815596072) (lf 17071663) (lf 17071663)) (node (lf 128723) (lf 15349185540144) (lf 128723) (lf 128723)) (node (lf 66451179) (lf 9019316733239338) (lf 66451179) (lf 66451179)))) (node (node (node (lf 43330181) (lf 217375) (lf 8176268870715454) (lf 43330181)) (node (lf 14910510607) (lf 23126883352) (lf 14910510607) (lf 14910510607)) (node (lf 20746823) (lf 6767929756511278) (lf 20746823) (lf 20746823)) (node (lf 29151847) (lf 8385168833792008) (lf 29151847) (lf 29151847))) (node (node (lf 12852745) (lf 218447) (lf 12852745) (lf 12852745)) (node (lf 64317077) (lf 14182002491416) (lf 64317077) (lf 64317077)) (node (lf 62241485) (lf 7895343916161088) (lf 62241485) (lf 62241485)) (node (lf 62233261) (lf 8317823746088968) (lf 62233261) (lf 62233261))) (node (node (lf 113301) (lf 213375) (lf 113301) (lf 113301)) (node (lf 95803) (lf 7049677465744414) (lf 95803) (lf 95803)) (node (lf 60951) (lf 15349713500174) (lf 60951) (lf 60951)) (node (lf 65399525) (lf 9019315927932964) (lf 65399525) (lf 65399525))) (node (node (lf 14107824679) (lf 33337202808) (lf 14107824679) (lf 14107824679)) (node (lf 25954180767) (lf 15418957791272) (lf 25954180767) (lf 25954180767)) (node (lf 115421) (lf 15972895871026) (lf 115421) (lf 115421)) (node (lf 6849983639570135100) (lf 8177090820087850) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 52252295) (lf 199979) (lf 52252295) (lf 52252295)) (node (lf 25681548967) (lf 25786601496) (lf 25681548967) (lf 25681548967)) (node (lf 14114132489) (lf 8880229048160302) (lf 14114132489) (lf 14114132489)) (node (lf 60657319) (lf 8174474916549640) (lf 60657319) (lf 60657319))) (node (node (lf 47003283) (lf 207763) (lf 47003283) (lf 47003283)) (node (lf 93751) (lf 14596199980056) (lf 93751) (lf 93751)) (node (lf 8389164252632206) (lf 7895482428857416) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 67493613) (lf 8385307078052878) (lf 67493613) (lf 67493613))) (node (node (lf 33311) (lf 26222821400) (lf 33311) (lf 33311)) (node (lf 8809175004832922) (lf 8739489411272734) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 8670640303869078) (lf 14525085546532) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 16271600233) (lf 9023164218658852) (lf 16271600233) (lf 16271600233))) (node (node (lf 10492234943714850) (lf 13426115510326) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 17071673) (lf 17070915889192) (lf 17071673) (lf 17071673)) (node (lf 17622443342032) (lf 15352409923644) (lf 17622443342032) (lf 17622443342032)) (node (lf 33880697) (lf 7331842055243824) (lf 33880697) (lf 33880697))))) (node (node (node (node (lf 69253) (lf 17694793515200) (lf 9020280684969016) (lf 69253)) (node (lf 31856089771) (lf 15419385626688) (lf 31856089771) (lf 31856089771)) (node (lf 34544646833) (lf 13219149152314) (lf 34544646833) (lf 34544646833)) (node (lf 120483) (lf 16386432490600) (lf 120483) (lf 120483))) (node (node (lf 104075) (lf 198973) (lf 104075) (lf 104075)) (node (lf 20899323730984) (lf 12805191785496) (lf 20899323730984) (lf 20899323730984)) (node (lf 31329718921) (lf 7473130105772086) (lf 31329718921) (lf 31329718921)) (node (lf 28628523) (lf 6697693350490120) (lf 28628523) (lf 28628523))) (node (node (lf 41758343) (lf 209261) (lf 41758343) (lf 41758343)) (node (lf 33199842983) (lf 17338547064862) (lf 33199842983) (lf 33199842983)) (node (lf 30253882057) (lf 29974111782) (lf 30253882057) (lf 30253882057)) (node (lf 17624191848624) (lf 9020137608869902) (lf 17624191848624) (lf 17624191848624))) (node (node (lf 45435525) (lf 13770109259806) (lf 45435525) (lf 45435525)) (node (lf 99005) (lf 28499290152) (lf 99005) (lf 99005)) (node (lf 42571) (lf 16385209588774) (lf 42571) (lf 42571)) (node (lf 33481405113) (lf 8316453383075878) (lf 33481405113) (lf 33481405113)))) (node (node (node (lf 9703941) (lf 202005) (lf 8388199470112828) (lf 9703941)) (node (lf 14911036971) (lf 14596229081166) (lf 14911036971) (lf 14911036971)) (node (lf 11428727301) (lf 17344196835400) (lf 11428727301) (lf 11428727301)) (node (lf 62247653) (lf 8594763239398408) (lf 62247653) (lf 62247653))) (node (node (lf 27829018251) (lf 211273) (lf 27829018251) (lf 27829018251)) (node (lf 25146779283) (lf 17066889341976) (lf 25146779283) (lf 25146779283)) (node (lf 14654151237) (lf 8880642975636538) (lf 14654151237) (lf 14654151237)) (node (lf 25030561158220) (lf 6909211901459464) (lf 25030561158220) (lf 25030561158220))) (node (node (lf 81563) (lf 214393) (lf 81563) (lf 81563)) (node (lf 16257413673) (lf 7471065300229150) (lf 16257413673) (lf 16257413673)) (node (lf 32940337861) (lf 16247762769928) (lf 32940337861) (lf 32940337861)) (node (lf 13097123769017444) (lf 7329778860313636) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 15829952974498) (lf 28505319464) (lf 15829952974498) (lf 15829952974498)) (node (lf 16545327) (lf 14592978742312) (lf 16545327) (lf 16545327)) (node (lf 128667) (lf 14526162438192) (lf 128667) (lf 128667)) (node (lf 17351060346042) (lf 6697972791801898) (lf 17351060346042) (lf 17351060346042)))) (node (node (node (lf 3936775) (lf 202021) (lf 9023168513626180) (lf 3936775)) (node (lf 14914706959) (lf 13215362726936) (lf 14914706959) (lf 14914706959)) (node (lf 60658375) (lf 6768204634420270) (lf 60658375) (lf 60658375)) (node (lf 29150791) (lf 6626087655197704) (lf 29150791) (lf 29150791))) (node (node (lf 21258767) (lf 212309) (lf 21258767) (lf 21258767)) (node (lf 48581269) (lf 17343110479896) (lf 48581269) (lf 48581269)) (node (lf 14918913551) (lf 7895481355115584) (lf 14918913551) (lf 14918913551)) (node (lf 122479) (lf 8389841758244872) (lf 122479) (lf 122479))) (node (node (lf 8138255) (lf 221567) (lf 8138255) (lf 8138255)) (node (lf 8471209515) (lf 7894102402167838) (lf 8471209515) (lf 8471209515)) (node (lf 111303) (lf 16385203297294) (lf 111303) (lf 111303)) (node (lf 8883537143515348) (lf 6697971986495524) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 14105727525) (lf 13767291998254) (lf 14105727525) (lf 14105727525)) (node (lf 25683648159) (lf 15420031537192) (lf 25683648159) (lf 25683648159)) (node (lf 113357) (lf 15349724510264) (lf 113357) (lf 113357)) (node (lf 9024618900871356) (lf 8175442357940272) (lf 9024618900871356) (lf 9024618900871356)))) (node (node (node (lf 10760713) (lf 216367) (lf 10760713) (lf 10760713)) (node (lf 32128196267) (lf 28476198936) (lf 32128196267) (lf 32128196267)) (node (lf 5912387943877871624) (lf 8880503926069294) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16267921961) (lf 6626774849970184) (lf 16267921961) (lf 16267921961))) (node (node (lf 18969802318852) (lf 218465) (lf 18969802318852) (lf 18969802318852)) (node (lf 8470160935) (lf 15421642156056) (lf 8470160935) (lf 8470160935)) (node (lf 10892384841) (lf 8883531072729160) (lf 10892384841) (lf 10892384841)) (node (lf 62771921) (lf 6697144399978510) (lf 62771921) (lf 62771921))) (node (node (lf 25461273) (lf 27700010008) (lf 25461273) (lf 25461273)) (node (lf 16794286651) (lf 8739764289181726) (lf 16794286651) (lf 16794286651)) (node (lf 31765077) (lf 15352403632164) (lf 31765077) (lf 31765077)) (node (lf 17345860153) (lf 6626778876502054) (lf 17345860153) (lf 17345860153))) (node (node (lf 25144679083) (lf 15419383005238) (lf 25144679083) (lf 25144679083)) (node (lf 8740172337) (lf 17350626701352) (lf 8740172337) (lf 8740172337)) (node (lf 58981) (lf 16247776401468) (lf 58981) (lf 58981)) (node (lf 33878593) (lf 8600953361059888) (lf 33878593) (lf 33878593))))) (node (node (node (node (lf 99973) (lf 201607) (lf 8175856285416508) (lf 99973)) (node (lf 62216875) (lf 17343530989632) (lf 62216875) (lf 62216875)) (node (lf 17618139969720) (lf 17067439878202) (lf 17618139969720) (lf 17618139969720)) (node (lf 8530729332999330) (lf 16799286225004) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 88715) (lf 197951) (lf 88715) (lf 88715)) (node (lf 50684589) (lf 14179586563096) (lf 50684589) (lf 50684589)) (node (lf 8177644761352328) (lf 7895892329801782) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62248619) (lf 8316174478635016) (lf 62248619) (lf 62248619))) (node (node (lf 6565397) (lf 209263) (lf 6565397) (lf 6565397)) (node (lf 8668436978558102) (lf 13767022252062) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 15421268400328) (lf 15346759126024) (lf 15421268400328) (lf 15421268400328)) (node (lf 17623922352304) (lf 8601223675566094) (lf 17623922352304) (lf 17623922352304))) (node (node (lf 85543) (lf 15415081746462) (lf 85543) (lf 85543)) (node (lf 66421437) (lf 12530312829992) (lf 66421437) (lf 66421437)) (node (lf 113363) (lf 15349183967274) (lf 113363) (lf 113363)) (node (lf 8777846451450040) (lf 7331428396203046) (lf 8777846451450040) (lf 8777846451450040)))) (node (node (node (lf 18106885) (lf 211225) (lf 8389848737566780) (lf 18106885)) (node (lf 8468585999) (lf 17345008171086) (lf 8468585999) (lf 8468585999)) (node (lf 30789702341) (lf 17070124232782) (lf 30789702341) (lf 30789702341)) (node (lf 64346853) (lf 7328538151626760) (lf 64346853) (lf 64346853))) (node (node (lf 27829026447) (lf 211277) (lf 27829026447) (lf 27829026447)) (node (lf 48588453) (lf 14043757704216) (lf 48588453) (lf 48588453)) (node (lf 11688645606021700) (lf 7191381591232576) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 62248653) (lf 8598061774306312) (lf 62248653) (lf 62248653))) (node (node (lf 41760403) (lf 199555) (lf 41760403) (lf 41760403)) (node (lf 10985779033828392) (lf 6556821374921758) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 8600134121530516) (lf 17622152314888) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34022484723) (lf 6626366291203108) (lf 34022484723) (lf 34022484723))) (node (node (lf 6587436581) (lf 33874049064) (lf 6587436581) (lf 6587436581)) (node (lf 16543263) (lf 14593515615272) (lf 16543263) (lf 16543263)) (node (lf 25475661) (lf 15972895346736) (lf 25475661) (lf 25475661)) (node (lf 16809515581) (lf 8316453919946794) (lf 16809515581) (lf 16809515581)))) (node (node (node (lf 37556871) (lf 197927) (lf 9023448223373416) (lf 37556871)) (node (lf 23802500751) (lf 14589757504536) (lf 23802500751) (lf 23802500751)) (node (lf 60657287) (lf 7050091930091566) (lf 60657287) (lf 60657287)) (node (lf 62771943) (lf 8385306272746504) (lf 62771943) (lf 62771943))) (node (node (lf 41521) (lf 210263) (lf 41521) (lf 41521)) (node (lf 64322213) (lf 15420031537176) (lf 64322213) (lf 64322213)) (node (lf 11759150178274318) (lf 8740318608402496) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 62772943) (lf 9023572777425928) (lf 62772943) (lf 62772943))) (node (node (lf 15277104901262) (lf 45172248) (lf 15277104901262) (lf 15277104901262)) (node (lf 25684698795) (lf 7190827272011806) (lf 25684698795) (lf 25684698795)) (node (lf 126675) (lf 15348104454164) (lf 126675) (lf 126675)) (node (lf 60983) (lf 8316453114640420) (lf 60983) (lf 60983))) (node (node (lf 7663276553) (lf 14179608861742) (lf 7663276553) (lf 7663276553)) (node (lf 13219822918814) (lf 15420568410152) (lf 13219822918814) (lf 13219822918814)) (node (lf 114335) (lf 15972897443896) (lf 114335) (lf 114335)) (node (lf 9024618093459644) (lf 7331292299425840) (lf 9024618093459644) (lf 9024618093459644)))) (node (node (node (lf 4758337233296296964) (lf 197939) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 32123997839) (lf 23398997016) (lf 32123997839) (lf 32123997839)) (node (lf 31327621831) (lf 8740316192483374) (lf 31327621831) (lf 31327621831)) (node (lf 12673603213496360) (lf 8174887233413128) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 76435) (lf 202083) (lf 76435) (lf 76435)) (node (lf 5588619561984091174) (lf 17347405463576) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 25469519) (lf 7895895282591820) (lf 25469519) (lf 25469519)) (node (lf 62759601) (lf 6626913094231054) (lf 62759601) (lf 62759601))) (node (node (lf 22051) (lf 30115938328) (lf 22051) (lf 22051)) (node (lf 42445340733) (lf 8880639217540126) (lf 42445340733) (lf 42445340733)) (node (lf 25473561) (lf 16385209064484) (lf 25473561) (lf 25473561)) (node (lf 6777925770114281528) (lf 8174891259944998) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 31590275755) (lf 15418170064954) (lf 31590275755) (lf 31590275755)) (node (lf 17331157553) (lf 14042172266542) (lf 17331157553) (lf 17331157553)) (node (lf 54851) (lf 17617452574268) (lf 54851) (lf 54851)) (node (lf 17346904641) (lf 9020142440708146) (lf 17346904641) (lf 17346904641)))))) (node (node (node (node (node (lf 5637) (lf 67500769) (lf 6909080904955960) (lf 5637)) (node (lf 8245948290520738) (lf 13770118172736) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 33849905) (lf 17340707174446) (lf 33849905) (lf 33849905)) (node (lf 117443) (lf 15972899016766) (lf 117443) (lf 117443))) (node (node (lf 52499078) (lf 213303) (lf 52499078) (lf 52499078)) (node (lf 8386960926004366) (lf 27425544216) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 28104297097) (lf 7894105623393334) (lf 28104297097) (lf 28104297097)) (node (lf 61198025) (lf 6486174799520776) (lf 61198025) (lf 61198025))) (node (node (lf 55913093) (lf 207209) (lf 55913093) (lf 55913093)) (node (lf 25684176551) (lf 13215362732062) (lf 25684176551) (lf 25684176551)) (node (lf 11828556983736392) (lf 8883531609600076) (lf 11828556983736392) (lf 11828556983736392)) (node (lf 67492529) (lf 6697969033705486) (lf 67492529) (lf 67492529))) (node (node (lf 91811) (lf 26213896222) (lf 91811) (lf 91811)) (node (lf 49641133) (lf 8881876168130590) (lf 49641133) (lf 49641133)) (node (lf 56994505) (lf 15348109172774) (lf 56994505) (lf 56994505)) (node (lf 33485083321) (lf 8175028698899494) (lf 33485083321) (lf 33485083321)))) (node (node (node (lf 75403) (lf 208131) (lf 7331843665856572) (lf 75403)) (node (lf 49633957) (lf 14183643782220) (lf 49633957) (lf 49633957)) (node (lf 35395) (lf 14594344003648) (lf 35395) (lf 35395)) (node (lf 27576869) (lf 6483700898339848) (lf 27576869) (lf 27576869))) (node (node (lf 73231) (lf 222127) (lf 73231) (lf 73231)) (node (lf 10774259140674578) (lf 12806265531416) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 54368971) (lf 7050093540704314) (lf 54368971) (lf 54368971)) (node (lf 61707947) (lf 6909074462504968) (lf 61707947) (lf 61707947))) (node (node (lf 14955017) (lf 202101) (lf 14955017) (lf 14955017)) (node (lf 8739122729) (lf 17065557159966) (lf 8739122729) (lf 8739122729)) (node (lf 124627) (lf 15349175054344) (lf 124627) (lf 124627)) (node (lf 65923827) (lf 9019863536267284) (lf 65923827) (lf 65923827))) (node (node (lf 5299825683971458054) (lf 24470383656) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 97855) (lf 14179586563112) (lf 97855) (lf 97855)) (node (lf 128735) (lf 17622161227818) (lf 128735) (lf 128735)) (node (lf 32831035) (lf 9023164487094310) (lf 32831035) (lf 32831035)))) (node (node (node (lf 76421) (lf 220441) (lf 9023579756747836) (lf 76421)) (node (lf 14910510631) (lf 17347424090208) (lf 14910510631) (lf 14910510631)) (node (lf 8036632260609156) (lf 17347418060896) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 60132005) (lf 6907425195051016) (lf 60132005) (lf 60132005))) (node (node (lf 14179607584390) (lf 213327) (lf 14179607584390) (lf 14179607584390)) (node (lf 64322227) (lf 17342305170456) (lf 64322227) (lf 64322227)) (node (lf 62235341) (lf 8880231464079424) (lf 62235341) (lf 62235341)) (node (lf 62245549) (lf 8598474091169800) (lf 62245549) (lf 62245549))) (node (node (lf 79509) (lf 219517) (lf 79509) (lf 79509)) (node (lf 33470902967) (lf 8738252460682270) (lf 33470902967) (lf 33470902967)) (node (lf 61017) (lf 14524542906382) (lf 61017) (lf 61017)) (node (lf 34022484709) (lf 7330466055086116) (lf 34022484709) (lf 34022484709))) (node (node (lf 6587436553) (lf 30109943392) (lf 6587436553) (lf 6587436553)) (node (lf 25954186911) (lf 14044563013672) (lf 25954186911) (lf 25954186911)) (node (lf 59095765) (lf 15349186064434) (lf 59095765) (lf 59095765)) (node (lf 16807942717) (lf 9020278805920810) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 43851399) (lf 208167) (lf 43851399) (lf 43851399)) (node (lf 25682075279) (lf 23365963800) (lf 25682075279) (lf 25682075279)) (node (lf 14114132549) (lf 8879679292342318) (lf 14114132549) (lf 14114132549)) (node (lf 62770887) (lf 6696731277808648) (lf 62770887) (lf 62770887))) (node (node (lf 39660179) (lf 212315) (lf 39660179) (lf 39660179)) (node (lf 16792833582228) (lf 15420568410136) (lf 16792833582228) (lf 16792833582228)) (node (lf 32132402831) (lf 7473132521691208) (lf 32132402831) (lf 32132402831)) (node (lf 32138698415) (lf 6626088460504078) (lf 32138698415) (lf 32138698415))) (node (node (lf 15897) (lf 25007256600) (lf 15897) (lf 15897)) (node (lf 33737762475) (lf 8879677144858654) (lf 33737762475) (lf 33737762475)) (node (lf 126663) (lf 15348108648484) (lf 126663) (lf 126663)) (node (lf 64868023) (lf 9020278000614436) (lf 64868023) (lf 64868023))) (node (node (lf 5335924988247821320) (lf 15419380908078) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 17071677) (lf 17070110579752) (lf 17071677) (lf 17071677)) (node (lf 9022690991124688) (lf 15349993995324) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 26268050971710) (lf 9020142172272688) (lf 26268050971710) (lf 26268050971710))))) (node (node (node (node (lf 9735) (lf 67498689) (lf 8386824543696952) (lf 9735)) (node (lf 23801976485) (lf 14594341644352) (lf 23801976485) (lf 23801976485)) (node (lf 25954185905) (lf 15417635553334) (lf 25954185905) (lf 25954185905)) (node (lf 118467) (lf 17622166470718) (lf 118467) (lf 118467))) (node (node (lf 73355) (lf 220471) (lf 73355) (lf 73355)) (node (lf 12869161) (lf 33331146776) (lf 12869161) (lf 12869161)) (node (lf 31329723081) (lf 8879680366084150) (lf 31329723081) (lf 31329723081)) (node (lf 17073763371208) (lf 8597237140579336) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 14433815) (lf 203117) (lf 14433815) (lf 14433815)) (node (lf 25683650215) (lf 14589757509662) (lf 25683650215) (lf 25683650215)) (node (lf 30253883081) (lf 8881883415887956) (lf 30253883081) (lf 30253883081)) (node (lf 61186737) (lf 8316450161850382) (lf 61186737) (lf 61186737))) (node (node (lf 10280713976038404) (lf 13424767036446) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 34006726317) (lf 25009615912) (lf 34006726317) (lf 34006726317)) (node (lf 65385161) (lf 15349988228134) (lf 65385161) (lf 65385161)) (node (lf 33484559033) (lf 6909078489036838) (lf 33484559033) (lf 33484559033)))) (node (node (node (lf 6836920372497540) (lf 206089) (lf 9020693538703420) (lf 6836920372497540)) (node (lf 6589011495) (lf 17069853438028) (lf 6589011495) (lf 6589011495)) (node (lf 100933) (lf 14595417745480) (lf 100933) (lf 100933)) (node (lf 30722629) (lf 8172550771186696) (lf 30722629) (lf 30722629))) (node (node (lf 10615537167) (lf 204101) (lf 10615537167) (lf 10615537167)) (node (lf 63794867) (lf 14180660309016) (lf 63794867) (lf 63794867)) (node (lf 105037) (lf 8880230658773050) (lf 105037) (lf 105037)) (node (lf 16805841485) (lf 8386818101245960) (lf 16805841485) (lf 16805841485))) (node (node (lf 15482395) (lf 203659) (lf 15482395) (lf 15482395)) (node (lf 16255315497) (lf 6767377853209630) (lf 16255315497) (lf 16255315497)) (node (lf 6128983214411523140) (lf 15352396292104) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 8813030826419378) (lf 6485353923890212) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 31050256007) (lf 26894700584) (lf 31050256007) (lf 31050256007)) (node (lf 17071647) (lf 17340694551592) (lf 17071647) (lf 17071647)) (node (lf 108187) (lf 14525088692272) (lf 108187) (lf 108187)) (node (lf 66451131) (lf 8175029235770410) (lf 66451131) (lf 66451131)))) (node (node (node (lf 51718789) (lf 218399) (lf 8177093504442430) (lf 51718789)) (node (lf 8468057615) (lf 11978407427096) (lf 8468057615) (lf 8468057615)) (node (lf 27041351) (lf 7471617203530798) (lf 27041351) (lf 27041351)) (node (lf 31248999) (lf 9018487536109576) (lf 31248999) (lf 31248999))) (node (node (lf 21241353) (lf 221519) (lf 21241353) (lf 21241353)) (node (lf 49640101) (lf 14594320924696) (lf 49640101) (lf 49640101)) (node (lf 8318658068976836) (lf 8739768852584512) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34019330733) (lf 8388192490790920) (lf 34019330733) (lf 34019330733))) (node (node (lf 113341) (lf 215423) (lf 113341) (lf 113341)) (node (lf 8471737907) (lf 7190414955148318) (lf 8471737907) (lf 8471737907)) (node (lf 12041175985327126) (lf 15349981936654) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 65399509) (lf 6627328363884580) (lf 65399509) (lf 65399509))) (node (node (lf 14103629321) (lf 33868039804) (lf 14103629321) (lf 14103629321)) (node (lf 25684700847) (lf 17068231524392) (lf 25684700847) (lf 25684700847)) (node (lf 66435797) (lf 16247773780018) (lf 66435797) (lf 66435797)) (node (lf 6849983639568037948) (lf 6626917657633840) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 6977933276680327) (lf 203051) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 23533014671) (lf 26862440472) (lf 23533014671) (lf 23533014671)) (node (lf 5912387943877872708) (lf 7473129032030254) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8671741968485542) (lf 8385581150655496) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 7400970914441363) (lf 211297) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8470687283) (lf 15420836846616) (lf 8470687283) (lf 8470687283)) (node (lf 8389164252630158) (lf 8880644854684744) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 62773969) (lf 6626363338413070) (lf 62773969) (lf 62773969))) (node (node (lf 49695) (lf 26894700568) (lf 49695) (lf 49695)) (node (lf 8809175004828826) (lf 8880226900676638) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 111193) (lf 15349719267364) (lf 111193) (lf 111193)) (node (lf 17345866345) (lf 6626366559638566) (lf 17345866345) (lf 17345866345))) (node (node (lf 10492233332311050) (lf 14044993460278) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 17331158585) (lf 17345794844712) (lf 17331158585) (lf 17331158585)) (node (lf 17622443339984) (lf 15971287879740) (lf 17622443339984) (lf 17622443339984)) (node (lf 33880673) (lf 8176266991667248) (lf 33880673) (lf 33880673))))) (node (node (node (node (lf 71301) (lf 197891) (lf 9023166903013432) (lf 71301)) (node (lf 45438629) (lf 17068242825280) (lf 45438629) (lf 45438629)) (node (lf 34544644785) (lf 13768904970298) (lf 34544644785) (lf 34544644785)) (node (lf 124611) (lf 16798749354088) (lf 124611) (lf 124611))) (node (node (lf 44899979) (lf 203069) (lf 44899979) (lf 44899979)) (node (lf 25950510765) (lf 13217510218776) (lf 25950510765) (lf 25950510765)) (node (lf 8177645701663940) (lf 7895342573983798) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29152811) (lf 6908799584595976) (lf 29152811) (lf 29152811))) (node (node (lf 48053911) (lf 197999) (lf 48053911) (lf 48053911)) (node (lf 33201942183) (lf 11980315843614) (lf 33201942183) (lf 33201942183)) (node (lf 54893257) (lf 15343537888264) (lf 54893257) (lf 54893257)) (node (lf 16386971771056) (lf 8175850111400974) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 60119717) (lf 14044987168798) (lf 60119717) (lf 60119717)) (node (lf 66421437) (lf 30109909032) (lf 66421437) (lf 66421437)) (node (lf 63051) (lf 16797526452262) (lf 63051) (lf 63051)) (node (lf 9024343486091480) (lf 8386822127777830) (lf 9024343486091480) (lf 9024343486091480)))) (node (node (node (lf 18092549) (lf 205077) (lf 8599305704218684) (lf 18092549)) (node (lf 8468586023) (lf 15420854419534) (lf 8468586023) (lf 8468586023)) (node (lf 5840188786643076100) (lf 15420588343372) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64344805) (lf 9016975707610120) (lf 64344805) (lf 64344805))) (node (node (lf 23529856647) (lf 213321) (lf 23529856647) (lf 23529856647)) (node (lf 32664022707) (lf 17341768297496) (lf 32664022707) (lf 32664022707)) (node (lf 5984586550283113540) (lf 8881055292500026) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12815647313021004) (lf 7331424369671176) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 79507) (lf 215971) (lf 79507) (lf 79507)) (node (lf 16257413657) (lf 7893277768440862) (lf 16257413657) (lf 16257413657)) (node (lf 32939281045) (lf 16797518587912) (lf 32939281045) (lf 32939281045)) (node (lf 13096848487663700) (lf 8174203796737060) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 15828877395078) (lf 30107549736) (lf 15828877395078) (lf 15828877395078)) (node (lf 16545311) (lf 15417615608872) (lf 16545311) (lf 16545311)) (node (lf 8811378329097370) (lf 15350796159024) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 129661) (lf 6909079025907754) (lf 129661) (lf 129661)))) (node (node (node (lf 10228231) (lf 204069) (lf 9023993147353156) (lf 10228231)) (node (lf 5444222897855679502) (lf 13765120637976) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 52792967) (lf 7260785847333934) (lf 52792967) (lf 52792967)) (node (lf 29150759) (lf 6696456399899656) (lf 29150759) (lf 29150759))) (node (node (lf 25097) (lf 214357) (lf 25097) (lf 25097)) (node (lf 64320165) (lf 14045636759576) (lf 64320165) (lf 64320165)) (node (lf 11759150178276422) (lf 8739906291539008) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 29152847) (lf 9023160460562440) (lf 29152847) (lf 29152847))) (node (node (lf 16530959) (lf 30115938339) (lf 16530959) (lf 16530959)) (node (lf 25685227187) (lf 8738527338591262) (lf 25685227187) (lf 25685227187)) (node (lf 126681) (lf 16797520160782) (lf 126681) (lf 126681)) (node (lf 126583) (lf 6909078220601380) (lf 126583) (lf 126583))) (node (node (lf 7661177353) (lf 13770113454126) (lf 7661177353) (lf 7661177353)) (node (lf 13219823971502) (lf 17069305270312) (lf 13219823971502) (lf 13219823971502)) (node (lf 129757) (lf 15349992946744) (lf 129757) (lf 129757)) (node (lf 9024618900863164) (lf 9019867294363696) (lf 9024618900863164) (lf 9024618900863164)))) (node (node (node (lf 19149321) (lf 198961) (lf 19149321) (lf 19149321)) (node (lf 32123999887) (lf 30089957400) (lf 32123999887) (lf 32123999887)) (node (lf 28104298181) (lf 7473266470984750) (lf 28104298181) (lf 28104298181)) (node (lf 16267907625) (lf 6697143594672136) (lf 16267907625) (lf 16267907625))) (node (node (lf 9716662359303172) (lf 220075) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 7395364375) (lf 17070915889176) (lf 7395364375) (lf 7395364375)) (node (lf 13040393805) (lf 7473270497516620) (lf 13040393805) (lf 13040393805)) (node (lf 62771889) (lf 8315625528123406) (lf 62771889) (lf 62771889))) (node (node (lf 49729) (lf 28496930840) (lf 49729) (lf 49729)) (node (lf 42429610554) (lf 8880501778585630) (lf 42429610554) (lf 42429610554)) (node (lf 23374361) (lf 15971281588260) (lf 23374361) (lf 23374361)) (node (lf 6777925770117435480) (lf 6697147621204006) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 23533541003) (lf 17343528368182) (lf 23533541003) (lf 23533541003)) (node (lf 17070649) (lf 12530343767086) (lf 17070649) (lf 17070649)) (node (lf 54887) (lf 16385215355964) (lf 54887) (lf 54887)) (node (lf 33866305) (lf 9023578146135088) (lf 33866305) (lf 33866305))))) (node (node (node (node (lf 71303) (lf 203659) (lf 8316593774820412) (lf 71303)) (node (lf 46488229) (lf 14183106911304) (lf 46488229) (lf 46488229)) (node (lf 17618139969712) (lf 17342317787194) (lf 17618139969712) (lf 17618139969712)) (node (lf 117349) (lf 17623919951980) (lf 117349) (lf 117349))) (node (node (lf 105099) (lf 201023) (lf 105099) (lf 105099)) (node (lf 25816292524) (lf 14591904996376) (lf 25816292524) (lf 25816292524)) (node (lf 8177645701663880) (lf 8881054755629110) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65920747) (lf 8386543223336968) (lf 65920747) (lf 65920747))) (node (node (lf 7656975893) (lf 218023) (lf 7656975893) (lf 7656975893)) (node (lf 8668024526163094) (lf 14041900161054) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 43603) (lf 14523467587592) (lf 43603) (lf 43603)) (node (lf 124531) (lf 9023985899595790) (lf 124531) (lf 124531))) (node (node (lf 7394316839) (lf 15419376713758) (lf 7394316839) (lf 7394316839)) (node (lf 96941) (lf 12805191785512) (lf 96941) (lf 96941)) (node (lf 113355) (lf 15349720840234) (lf 113355) (lf 113355)) (node (lf 9024343482937528) (lf 8175853332626470) (lf 9024343482937528) (lf 9024343482937528)))) (node (node (node (lf 70277) (lf 213273) (lf 8600954971672636) (lf 70277)) (node (lf 14914708015) (lf 15421668114516) (lf 14914708015) (lf 14914708015)) (node (lf 28641168005) (lf 17345002141774) (lf 28641168005) (lf 28641168005)) (node (lf 62245573) (lf 5851894024521736) (lf 62245573) (lf 62245573))) (node (node (lf 11978432910470) (lf 212301) (lf 11978432910470) (lf 11978432910470)) (node (lf 48588437) (lf 14181197181976) (lf 48588437) (lf 48588437)) (node (lf 54893259) (lf 7261750335934528) (lf 54893259) (lf 54893259)) (node (lf 62248621) (lf 9020274242518024) (lf 62248621) (lf 62248621))) (node (node (lf 41760395) (lf 201607) (lf 41760395) (lf 41760395)) (node (lf 10985779033828376) (lf 6767927609027614) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 8599858840176788) (lf 15346492262414) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33484564181) (lf 6486041118662692) (lf 33484564181) (lf 33484564181))) (node (node (lf 7661178405) (lf 26888717896) (lf 7661178405) (lf 7661178405)) (node (lf 16539167) (lf 15418152481832) (lf 16539167) (lf 16539167)) (node (lf 32817757) (lf 16247773255728) (lf 32817757) (lf 32817757)) (node (lf 17346914925) (lf 8386822664648746) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 39654023) (lf 200999) (lf 9023998516062316) (lf 39654023)) (node (lf 32124526251) (lf 15414394371096) (lf 32124526251) (lf 32124526251)) (node (lf 8106588688450694) (lf 7190829419495470) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64869095) (lf 8596412506852360) (lf 64869095) (lf 64869095))) (node (node (lf 18702447680520) (lf 214359) (lf 18702447680520) (lf 18702447680520)) (node (lf 64322197) (lf 17069305270296) (lf 64322197) (lf 64322197)) (node (lf 11759150042745870) (lf 8881056097806400) (lf 11759150042745870) (lf 11759150042745870)) (node (lf 62772911) (lf 9023985094289416) (lf 62772911) (lf 62772911))) (node (node (lf 15281266963606) (lf 51206168) (lf 15281266963606) (lf 15281266963606)) (node (lf 25684698779) (lf 7261196016713758) (lf 25684698779) (lf 25684698779)) (node (lf 108183) (lf 15349983509524) (lf 108183) (lf 108183)) (node (lf 65400563) (lf 8386821859342372) (lf 65400563) (lf 65400563))) (node (node (lf 14107828777) (lf 14182430317614) (lf 14107828777) (lf 14107828777)) (node (lf 13150432353438) (lf 17069842143272) (lf 13150432353438) (lf 13150432353438)) (node (lf 115297) (lf 16247775352888) (lf 115297) (lf 115297)) (node (lf 33873471) (lf 8175717235849264) (lf 33873471) (lf 33873471)))) (node (node (node (lf 35982468) (lf 199987) (lf 35982468) (lf 35982468)) (node (lf 32128196239) (lf 24472742936) (lf 32128196239) (lf 32128196239)) (node (lf 28104298121) (lf 8741140826210350) (lf 28104298121) (lf 28104298121)) (node (lf 6489412817325690920) (lf 8315624722817032) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 55913107) (lf 209251) (lf 55913107) (lf 55913107)) (node (lf 5588619561984091158) (lf 17350626701336) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 13040392777) (lf 8740320219015244) (lf 13040392777) (lf 13040392777)) (node (lf 67492585) (lf 8386131711779854) (lf 67492585) (lf 67492585))) (node (node (lf 26147) (lf 33328787480) (lf 26147) (lf 26147)) (node (lf 50690747) (lf 7895889108576286) (lf 50690747) (lf 50690747)) (node (lf 31765065) (lf 16797525927972) (lf 31765065) (lf 31765065)) (node (lf 34559356661) (lf 8315628749348902) (lf 34559356661) (lf 34559356661))) (node (node (lf 31586604683) (lf 15419384053818) (lf 31586604683) (lf 31586604683)) (node (lf 33849917) (lf 14179611221038) (lf 33849917) (lf 33849917)) (node (lf 6381115388755739682) (lf 17620555333692) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17345856065) (lf 6909217538604082) (lf 17345856065) (lf 17345856065)))))) (node (node (node (node (node (lf 9733) (lf 67500737) (lf 7331293373167672) (lf 9733)) (node (lf 8245123388097674) (lf 14044585826368) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5769115597764849712) (lf 13218612281398) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 117411) (lf 16247776925758) (lf 117411) (lf 117411))) (node (node (lf 52499076) (lf 214327) (lf 52499076) (lf 52499076)) (node (lf 8386960926002318) (lf 27693980696) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 31329718981) (lf 8879268049220662) (lf 31329718981) (lf 31329718981)) (node (lf 65393381) (lf 6626912288924680) (lf 65393381) (lf 65393381))) (node (node (lf 77335) (lf 209257) (lf 77335) (lf 77335)) (node (lf 33201943223) (lf 13765120643102) (lf 33201943223) (lf 33201943223)) (node (lf 28105874121) (lf 8741145121177678) (lf 28105874121) (lf 28105874121)) (node (lf 62235313) (lf 6909075267811342) (lf 62235313) (lf 62235313))) (node (node (lf 84517) (lf 26217626654) (lf 84517) (lf 84517)) (node (lf 96955) (lf 8883525435584542) (lf 96955) (lf 96955)) (node (lf 65385173) (lf 15349182918694) (lf 65385173) (lf 65385173)) (node (lf 34559355625) (lf 6627328632320038) (lf 34559355625) (lf 34559355625)))) (node (node (node (lf 83595) (lf 209815) (lf 8176268602279996) (lf 83595)) (node (lf 62216869) (lf 14595952257100) (lf 62216869) (lf 62216869)) (node (lf 101059) (lf 15418977730624) (lf 101059) (lf 101059)) (node (lf 30726757) (lf 6624438387743752) (lf 30726757) (lf 30726757))) (node (node (lf 12336655) (lf 198981) (lf 12336655) (lf 12336655)) (node (lf 10774259677545490) (lf 13218583964696) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 61710027) (lf 7190831030108218) (lf 61710027) (lf 61710027)) (node (lf 8812479994762410) (lf 7331286930716680) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 5047131659050690568) (lf 205173) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8739122713) (lf 17340435068958) (lf 8739122713) (lf 8739122713)) (node (lf 108179) (lf 15349711927304) (lf 108179) (lf 108179)) (node (lf 64349875) (lf 8175713477752852) (lf 64349875) (lf 64349875))) (node (node (lf 5299825684776764422) (lf 26220194856) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17071675) (lf 14591904996392) (lf 17071675) (lf 17071675)) (node (lf 114331) (lf 15348380230704) (lf 114331) (lf 114331)) (node (lf 63035) (lf 6626779413372970) (lf 63035) (lf 63035)))) (node (node (node (lf 84613) (lf 210207) (lf 9023992073611324) (lf 84613)) (node (lf 8468059663) (lf 17350645315704) (lf 8468059663) (lf 8468059663)) (node (lf 8036632797480068) (lf 17350639286392) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 8601235784829092) (lf 7329637663262728) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 7259959083209862) (lf 215375) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 47008405) (lf 13769684058136) (lf 47008405) (lf 47008405)) (node (lf 58038981) (lf 7262025213843520) (lf 58038981) (lf 58038981)) (node (lf 66443981) (lf 9020686559381512) (lf 66443981) (lf 66443981))) (node (node (lf 96923) (lf 210303) (lf 96923) (lf 96923)) (node (lf 65372857) (lf 8878989950086174) (lf 65372857) (lf 65372857)) (node (lf 45591) (lf 15349176627214) (lf 45591) (lf 45591)) (node (lf 34022484693) (lf 8174890991509540) (lf 34022484693) (lf 34022484693))) (node (node (lf 14105727527) (lf 30115977312) (lf 14105727527) (lf 14105727527)) (node (lf 25954184879) (lf 14182002491432) (lf 25954184879) (lf 25954184879)) (node (lf 59095757) (lf 15349991373874) (lf 59095757) (lf 59095757)) (node (lf 16805837373) (lf 7331841249937450) (lf 16805837373) (lf 16805837373)))) (node (node (node (lf 52240007) (lf 216361) (lf 52240007) (lf 52240007)) (node (lf 32128197295) (lf 24441802776) (lf 32128197295) (lf 32128197295)) (node (lf 10890807817) (lf 7472854154121262) (lf 10890807817) (lf 10890807817)) (node (lf 62770855) (lf 6907837511914504) (lf 62770855) (lf 62770855))) (node (node (lf 47000211) (lf 217435) (lf 47000211) (lf 47000211)) (node (lf 16792832002196) (lf 17069842143256) (lf 16792832002196) (lf 16792832002196)) (node (lf 8389164252632262) (lf 7895344989902920) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 16455422287022) (lf 6696457205206030) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 17055257) (lf 26221245464) (lf 17055257) (lf 17055257)) (node (lf 6697975103968410) (lf 7472852006637598) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 102039) (lf 15348377084964) (lf 102039) (lf 102039)) (node (lf 17075645566134) (lf 8177090014781476) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 87595) (lf 17068648362030) (lf 87595) (lf 87595)) (node (lf 17331158589) (lf 17344989535272) (lf 17331158589) (lf 17331158589)) (node (lf 15491736383696) (lf 14526165583932) (lf 15491736383696) (lf 15491736383696)) (node (lf 26267245665342) (lf 8175854674803760) (lf 26267245665342) (lf 26267245665342))))) (node (node (node (node (lf 9739) (lf 34559345345) (lf 9020143246014520) (lf 9739)) (node (lf 25413638827) (lf 14594751899712) (lf 25413638827) (lf 25413638827)) (node (lf 34544647865) (lf 17066903007286) (lf 34544647865) (lf 34544647865)) (node (lf 124651) (lf 17620557430852) (lf 124651) (lf 124651))) (node (node (lf 79499) (lf 201017) (lf 79499) (lf 79499)) (node (lf 17064495) (lf 33868019736) (lf 17064495) (lf 17064495)) (node (lf 29180138121) (lf 7472855227863094) (lf 29180138121) (lf 29180138121)) (node (lf 120427) (lf 9019449608791048) (lf 120427) (lf 120427))) (node (node (lf 41758355) (lf 204141) (lf 41758355) (lf 41758355)) (node (lf 25683650199) (lf 15414394376222) (lf 25683650199) (lf 25683650199)) (node (lf 54894281) (lf 8883532683341908) (lf 54894281) (lf 54894281)) (node (lf 67478193) (lf 8386818906552334) (lf 67478193) (lf 67478193))) (node (node (lf 10280713976038404) (lf 13425303909406) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 66419387) (lf 25814925352) (lf 66419387) (lf 66419387)) (node (lf 17072551995592) (lf 15972892725286) (lf 17072551995592) (lf 17072551995592)) (node (lf 33484550841) (lf 7331290957248550) (lf 33484550841) (lf 33484550841)))) (node (node (node (lf 68101) (lf 220433) (lf 8177093236006972) (lf 68101)) (node (lf 8468586027) (lf 17069861826636) (lf 8468586027) (lf 8468586027)) (node (lf 11428729413) (lf 15420051472456) (lf 11428729413) (lf 11428729413)) (node (lf 30722597) (lf 8313288260590600) (lf 30722597) (lf 30722597))) (node (node (lf 23529856651) (lf 206149) (lf 23529856651) (lf 23529856651)) (node (lf 49112723) (lf 14592978742296) (lf 49112723) (lf 49112723)) (node (lf 14649955909) (lf 7473130642643002) (lf 14649955909) (lf 14649955909)) (node (lf 25030561158244) (lf 8597924335351816) (lf 25030561158244) (lf 25030561158244))) (node (node (lf 15480339) (lf 211321) (lf 15480339) (lf 15480339)) (node (lf 16255315481) (lf 7048852832017438) (lf 16255315481) (lf 16255315481)) (node (lf 6128138514200037396) (lf 15971274248200) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 125557) (lf 6626091413294116) (lf 125557) (lf 125557))) (node (node (lf 31052353159) (lf 27431573544) (lf 31052353159) (lf 31052353159)) (node (lf 8471211551) (lf 12806265531432) (lf 8471211551) (lf 8471211551)) (node (lf 128715) (lf 15349722413104) (lf 128715) (lf 128715)) (node (lf 65922747) (lf 9019454172193834) (lf 65922747) (lf 65922747)))) (node (node (node (lf 51726981) (lf 198949) (lf 9023580025183294) (lf 51726981)) (node (lf 14914706983) (lf 12528165338136) (lf 14914706983) (lf 14914706983)) (node (lf 20745735) (lf 7893829671742510) (lf 20745735) (lf 20745735)) (node (lf 27577927) (lf 6203875186985992) (lf 27577927) (lf 27577927))) (node (node (lf 25103) (lf 201041) (lf 25103) (lf 25103)) (node (lf 49640085) (lf 15418957791256) (lf 49640085) (lf 49640085)) (node (lf 106063) (lf 8880506341988416) (lf 106063) (lf 106063)) (node (lf 34019318445) (lf 8599298724896776) (lf 34019318445) (lf 34019318445))) (node (node (lf 29577262228) (lf 217471) (lf 29577262228) (lf 29577262228)) (node (lf 8471737899) (lf 7260783699850270) (lf 8471737899) (lf 8471737899)) (node (lf 111315) (lf 15972886433806) (lf 111315) (lf 111315)) (node (lf 66448101) (lf 8175440747327524) (lf 66448101) (lf 66448101))) (node (node (lf 7663276581) (lf 33874073724) (lf 7663276581) (lf 7663276581)) (node (lf 25684700831) (lf 17343110479912) (lf 25684700831) (lf 25684700831)) (node (lf 113365) (lf 16385212734514) (lf 113365) (lf 113365)) (node (lf 34023009005) (lf 6627329974497328) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 70153) (lf 204075) (lf 70153) (lf 70153)) (node (lf 32123999911) (lf 27400359960) (lf 32123999911) (lf 32123999911)) (node (lf 5911824443228325896) (lf 7895341500241966) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 119401) (lf 9018899852973064) (lf 119401) (lf 119401))) (node (node (lf 76309) (lf 213345) (lf 76309) (lf 76309)) (node (lf 7664854567) (lf 17070110579736) (lf 7664854567) (lf 7664854567)) (node (lf 8389164117101710) (lf 8741144315871304) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 62773937) (lf 8596688190067726) (lf 62773937) (lf 62773937))) (node (node (lf 33305) (lf 27423184920) (lf 33305) (lf 33305)) (node (lf 8809037429298330) (lf 7473126884546590) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 25473621) (lf 15349987703844) (lf 25473621) (lf 25473621)) (node (lf 17345866297) (lf 8174478943081510) (lf 17345866297) (lf 17345866297))) (node (node (lf 10492234942923786) (lf 14182432414774) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 17071665) (lf 17072526508072) (lf 17071665) (lf 17071665)) (node (lf 52837) (lf 15972898492476) (lf 52837) (lf 52837)) (node (lf 33880641) (lf 9020691928090672) (lf 33880641) (lf 33880641))))) (node (node (node (node (lf 75397) (lf 199555) (lf 6909218880781372) (lf 75397)) (node (lf 31855040165) (lf 17068653080640) (lf 31855040165) (lf 31855040165)) (node (lf 13288409755824) (lf 14593538697274) (lf 13288409755824) (lf 13288409755824)) (node (lf 124579) (lf 17623379935336) (lf 124579) (lf 124579))) (node (node (lf 53288587) (lf 205117) (lf 53288587) (lf 53288587)) (node (lf 46489261) (lf 13767268129816) (lf 46489261) (lf 46489261)) (node (lf 7614145052117128) (lf 8880504999811126) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62773995) (lf 7331012052807688) (lf 62773995) (lf 62773995))) (node (node (lf 48049799) (lf 201071) (lf 48049799) (lf 48049799)) (node (lf 6697699689188502) (lf 12530071661598) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 59089613) (lf 14521856968712) (lf 59089613) (lf 59089613)) (node (lf 17624191836336) (lf 8599299530203150) (lf 17624191836336) (lf 17624191836336))) (node (node (lf 60115589) (lf 14182426123294) (lf 60115589) (lf 60115589)) (node (lf 50690733) (lf 33331146792) (lf 50690733) (lf 50690733)) (node (lf 12182188888462362) (lf 17622160179238) (lf 12182188888462362) (lf 12182188888462362)) (node (lf 9024343486091448) (lf 8597928361883686) (lf 9024343486091448) (lf 9024343486091448)))) (node (node (node (lf 9710085) (lf 206101) (lf 9021518172430396) (lf 9710085)) (node (lf 6589009423) (lf 15420862808142) (lf 6589009423) (lf 6589009423)) (node (lf 5840189336398889988) (lf 17069855797324) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61196997) (lf 6484113215203336) (lf 61196997) (lf 61196997))) (node (node (lf 27824823943) (lf 214345) (lf 27824823943) (lf 27824823943)) (node (lf 8527424342803602) (lf 13219120837656) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 11687544482993220) (lf 8741142436823098) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 25030561155148) (lf 8175849306094600) (lf 25030561155148) (lf 25030561155148))) (node (node (lf 79499) (lf 217465) (lf 79499) (lf 79499)) (node (lf 16255308313) (lf 8737702704864286) (lf 16255308313) (lf 16255308313)) (node (lf 8600134121530564) (lf 17610473252360) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 13097123365570644) (lf 8385310030842916) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 15829951136902) (lf 30115938344) (lf 15829951136902) (lf 15829951136902)) (node (lf 8470158879) (lf 17066889341992) (lf 8470158879) (lf 8470158879)) (node (lf 113245) (lf 15352406777904) (lf 113245) (lf 113245)) (node (lf 17346917949) (lf 7331291494119466) (lf 17346917949) (lf 17346917949)))) (node (node (node (lf 10231303) (lf 207141) (lf 9023170124238928) (lf 10231303)) (node (lf 23802500775) (lf 14039999593496) (lf 23802500775) (lf 23802500775)) (node (lf 60661447) (lf 7894104549651502) (lf 60661447) (lf 60661447)) (node (lf 31247911) (lf 7329775102217224) (lf 31247911) (lf 31247911))) (node (node (lf 41481) (lf 217429) (lf 41481) (lf 41481)) (node (lf 64320149) (lf 14183076237336) (lf 64320149) (lf 64320149)) (node (lf 11757088458443790) (lf 8880643780942912) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 29138479) (lf 8601222870259720) (lf 29138479) (lf 29138479))) (node (node (lf 10066995192540174) (lf 26213891096) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 25416263339) (lf 8879264827995166) (lf 25416263339) (lf 25416263339)) (node (lf 111255) (lf 17622153887758) (lf 111255) (lf 111255)) (node (lf 62071) (lf 7331290688813092) (lf 62071) (lf 62071))) (node (node (lf 14107824677) (lf 14042169907246) (lf 14107824677) (lf 14107824677)) (node (lf 13219823971486) (lf 17344184225832) (lf 13219823971486) (lf 13219823971486)) (node (lf 115423) (lf 15350798256184) (lf 115423) (lf 115423)) (node (lf 9024618898766012) (lf 6697973597108272) (lf 9024618898766012) (lf 9024618898766012)))) (node (node (node (lf 19157513) (lf 201009) (lf 19157513) (lf 19157513)) (node (lf 25681546895) (lf 33317474328) (lf 25681546895) (lf 25681546895)) (node (lf 31325523653) (lf 8739903875619886) (lf 31325523653) (lf 31325523653)) (node (lf 12674634408839240) (lf 6908249828777992) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 18977855382532) (lf 221537) (lf 18977855382532) (lf 18977855382532)) (node (lf 8470154775) (lf 17345794844696) (lf 8470154775) (lf 8470154775)) (node (lf 21274189) (lf 7895482965728332) (lf 21274189) (lf 21274189)) (node (lf 67493585) (lf 8597100506931214) (lf 67493585) (lf 67493585))) (node (node (lf 18979) (lf 28505319448) (lf 18979) (lf 18979)) (node (lf 21732014455354) (lf 7895476791712798) (lf 21732014455354) (lf 21732014455354)) (node (lf 25473609) (lf 15972892200996) (lf 25473609) (lf 25473609)) (node (lf 6777925770117427256) (lf 6908253855309862) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 31587130027) (lf 13426116558906) (lf 31587130027) (lf 31587130027)) (node (lf 17331157561) (lf 12805221676078) (lf 17331157561) (lf 17331157561)) (node (lf 58983) (lf 16795921606716) (lf 58983) (lf 58983)) (node (lf 17346916961) (lf 9023990462998576) (lf 17346916961) (lf 17346916961))))) (node (node (node (node (lf 75399) (lf 205711) (lf 8386962519522364) (lf 75399)) (node (lf 49636013) (lf 15420057501768) (lf 49636013) (lf 49636013)) (node (lf 17618139967664) (lf 13769710276672) (lf 17618139967664) (lf 17618139967664)) (node (lf 28627557) (lf 17624188387438) (lf 28627557) (lf 28627557))) (node (node (lf 88709) (lf 209815) (lf 88709) (lf 88709)) (node (lf 91699) (lf 15416541862936) (lf 91699) (lf 91699)) (node (lf 8177645701662856) (lf 8741141899952182) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62772939) (lf 8597649457442824) (lf 62772939) (lf 62772939))) (node (node (lf 6564361) (lf 210291) (lf 6564361) (lf 6564361)) (node (lf 8668436978551958) (lf 14179339115550) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 58963) (lf 15348101308424) (lf 58963) (lf 58963)) (node (lf 30729779) (lf 6626089265810452) (lf 30729779) (lf 30729779))) (node (node (lf 5298136284355380230) (lf 17068644167710) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 66419373) (lf 13217510218792) (lf 66419373) (lf 66419373)) (node (lf 128733) (lf 15349989276714) (lf 128733) (lf 128733)) (node (lf 9024343214502072) (lf 9020278269049894) (lf 9024343214502072) (lf 9024343214502072)))) (node (node (node (lf 39129733) (lf 214297) (lf 9023167439884348) (lf 39129733)) (node (lf 14911036943) (lf 17345813477460) (lf 14911036943) (lf 14911036943)) (node (lf 8036632798268098) (lf 15421662085204) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62245541) (lf 6203737748031496) (lf 62245541) (lf 62245541))) (node (node (lf 14177456166022) (lf 216397) (lf 14177456166022) (lf 14177456166022)) (node (lf 64320179) (lf 14593515615256) (lf 64320179) (lf 64320179)) (node (lf 62233291) (lf 7472856570040384) (lf 62233291) (lf 62233291)) (node (lf 34019333805) (lf 7331836686534664) (lf 34019333805) (lf 34019333805))) (node (node (lf 49102491) (lf 212349) (lf 49102491) (lf 49102491)) (node (lf 10985779033821208) (lf 7190140077239326) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 8600133718083732) (lf 15346760698894) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65399539) (lf 6626778608066596) (lf 65399539) (lf 65399539))) (node (node (lf 5513169417) (lf 26894751816) (lf 5513169417) (lf 5513169417)) (node (lf 5730834862954798110) (lf 17067426214952) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 24422989) (lf 16385212210224) (lf 24422989) (lf 24422989)) (node (lf 17346914877) (lf 9020141366966314) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 43848327) (lf 202023) (lf 43848327) (lf 43848327)) (node (lf 25682075303) (lf 17063668104216) (lf 25682075303) (lf 25682075303)) (node (lf 102985) (lf 7261198164197422) (lf 102985) (lf 102985)) (node (lf 61198023) (lf 9018624975064072) (lf 61198023) (lf 61198023))) (node (node (lf 75283) (lf 217431) (lf 75283) (lf 75283)) (node (lf 64309909) (lf 17344184225816) (lf 64309909) (lf 64309909)) (node (lf 32132931275) (lf 8741143242129472) (lf 32132931275) (lf 32132931275)) (node (lf 62770895) (lf 6624851509913614) (lf 62770895) (lf 62770895))) (node (node (lf 15281266963598) (lf 23396637720) (lf 15281266963598) (lf 15281266963598)) (node (lf 33738815155) (lf 7472302250819614) (lf 33738815155) (lf 33738815155)) (node (lf 114375) (lf 15346766466084) (lf 114375) (lf 114375)) (node (lf 65400551) (lf 8597928093448228) (lf 65400551) (lf 65400551))) (node (node (lf 14105727497) (lf 14591925725230) (lf 14105727497) (lf 14105727497)) (node (lf 98881) (lf 17344721098792) (lf 98881) (lf 98881)) (node (lf 33866321) (lf 16385214307384) (lf 33866321) (lf 33866321)) (node (lf 26268052024430) (lf 8316454725253168) (lf 26268052024430) (lf 26268052024430)))) (node (node (node (lf 26879528068) (lf 202035) (lf 26879528068) (lf 26879528068)) (node (lf 6697148857535630) (lf 25009615896) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 31325523593) (lf 8881878315614254) (lf 31325523593) (lf 31325523593)) (node (lf 12674634408824872) (lf 8385993467518984) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 76421) (lf 199017) (lf 76421) (lf 76421)) (node (lf 5588619561984085014) (lf 23126888478) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 21273161) (lf 8881057708419148) (lf 21273161) (lf 21273161)) (node (lf 62247633) (lf 6627325411094542) (lf 62247633) (lf 62247633))) (node (node (lf 84643) (lf 33337176088) (lf 84643) (lf 84643)) (node (lf 25953662637) (lf 8740314044999710) (lf 25953662637) (lf 25953662637)) (node (lf 23368217) (lf 17620549042212) (lf 23368217) (lf 23368217)) (node (lf 33485089513) (lf 8597103728156710) (lf 33485089513) (lf 33485089513))) (node (node (lf 25144678027) (lf 17068651507770) (lf 25144678027) (lf 25144678027)) (node (lf 17068593) (lf 14591928084526) (lf 17068593) (lf 17068593)) (node (lf 118501) (lf 17622165946428) (lf 118501) (lf 118501)) (node (lf 67500793) (lf 8175854943239218) (lf 67500793) (lf 67500793)))))) (node (node (node (node (node (lf 34309) (lf 34560393921) (lf 8175718309591096) (lf 34309)) (node (lf 8245948021818506) (lf 14044996081728) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 25954187961) (lf 13768368099382) (lf 25954187961) (lf 25954187961)) (node (lf 120551) (lf 16385215880254) (lf 120551) (lf 120551))) (node (node (lf 71179) (lf 217399) (lf 71179) (lf 71179)) (node (lf 8386960790473870) (lf 28499290136) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 29178038921) (lf 7894517940256822) (lf 29178038921) (lf 29178038921)) (node (lf 61197001) (lf 6697281033626632) (lf 61197001) (lf 61197001))) (node (node (lf 8139287) (lf 199021) (lf 8139287) (lf 8139287)) (node (lf 24878337687) (lf 14039999598622) (lf 24878337687) (lf 24878337687)) (node (lf 30253883085) (lf 8883531878035534) (lf 30253883085) (lf 30253883085)) (node (lf 67490513) (lf 7331287736023054) (lf 67490513) (lf 67490513))) (node (node (lf 20071465632772) (lf 13423693290526) (lf 20071465632772) (lf 20071465632772)) (node (lf 66419387) (lf 23398997032) (lf 66419387) (lf 66419387)) (node (lf 59093705) (lf 14525086070822) (lf 59093705) (lf 59093705)) (node (lf 34559355577) (lf 8175441015762982) (lf 34559355577) (lf 34559355577)))) (node (node (node (lf 99979) (lf 220075) (lf 8317006091683900) (lf 99979)) (node (lf 8316454742348964) (lf 14595960645708) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 102083) (lf 17068245184576) (lf 102083) (lf 102083)) (node (lf 28625477) (lf 6694807132445704) (lf 28625477) (lf 28625477))) (node (node (lf 20725263) (lf 200005) (lf 20725263) (lf 20725263)) (node (lf 49114803) (lf 13768341875736) (lf 49114803) (lf 49114803)) (node (lf 54367883) (lf 7894518477127738) (lf 54367883) (lf 54367883)) (node (lf 121453) (lf 8175711867140104) (lf 121453) (lf 121453))) (node (node (lf 79387) (lf 207221) (lf 79387) (lf 79387)) (node (lf 16257413687) (lf 6415534129699870) (lf 16257413687) (lf 16257413687)) (node (lf 109141) (lf 15349980363784) (lf 109141) (lf 109141)) (node (lf 64874163) (lf 9020138414176276) (lf 64874163) (lf 64874163))) (node (node (lf 24607805063) (lf 25812566056) (lf 24607805063) (lf 24607805063)) (node (lf 17071671) (lf 15416541862952) (lf 17071671) (lf 17071671)) (node (lf 108235) (lf 14524551819312) (lf 108235) (lf 108235)) (node (lf 66451187) (lf 6697148158074922) (lf 66451187) (lf 66451187)))) (node (node (node (lf 100997) (lf 215327) (lf 7331843934292030) (lf 100997)) (node (lf 14914706987) (lf 21216902168) (lf 14914706987) (lf 14914706987)) (node (lf 101959) (lf 6556823522405422) (lf 101959) (lf 101959)) (node (lf 118375) (lf 8174062599686152) (lf 118375) (lf 118375))) (node (node (lf 7689) (lf 216399) (lf 7689) (lf 7689)) (node (lf 64317093) (lf 14044563013656) (lf 64317093) (lf 64317093)) (node (lf 62233285) (lf 7473131447949376) (lf 62233285) (lf 62233285)) (node (lf 66443949) (lf 8177086256685064) (lf 66443949) (lf 66443949))) (node (node (lf 96917) (lf 211867) (lf 96917) (lf 96917)) (node (lf 33336423094) (lf 6768202486936606) (lf 33336423094) (lf 33336423094)) (node (lf 60999) (lf 14525079779342) (lf 60999) (lf 60999)) (node (lf 66450165) (lf 8315628480913444) (lf 66450165) (lf 66450165))) (node (node (lf 7661178377) (lf 33331168888) (lf 7661178377) (lf 7661178377)) (node (lf 25954184863) (lf 14594320924712) (lf 25954184863) (lf 25954184863)) (node (lf 66437853) (lf 14527773581362) (lf 66437853) (lf 66437853)) (node (lf 6849983639570143324) (lf 8176266186360874) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 43855495) (lf 197931) (lf 43855495) (lf 43855495)) (node (lf 32124526223) (lf 24979722264) (lf 32124526223) (lf 32124526223)) (node (lf 14112033289) (lf 8739491558756398) (lf 14112033289) (lf 14112033289)) (node (lf 64868007) (lf 7330049980126216) (lf 64868007) (lf 64868007))) (node (node (lf 47001235) (lf 218459) (lf 47001235) (lf 47001235)) (node (lf 16792833575060) (lf 17344721098776) (lf 16792833575060) (lf 16792833575060)) (node (lf 7825252091006094) (lf 8880507415730248) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 62773993) (lf 8174200843947022) (lf 62773993) (lf 62773993))) (node (node (lf 25443865) (lf 25812566040) (lf 25443865) (lf 25443865)) (node (lf 8809175004832938) (lf 7895064474849310) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 126615) (lf 15349182394404) (lf 126615) (lf 126615)) (node (lf 127609) (lf 8389845516341284) (lf 127609) (lf 127609))) (node (node (lf 10488934797427722) (lf 17343526271022) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 8740696625) (lf 15421642156072) (lf 8740696625) (lf 8740696625)) (node (lf 17622443342040) (lf 14527776202812) (lf 17622443342040) (lf 17622443342040)) (node (lf 131713) (lf 8386960908909616) (lf 131713) (lf 131713))))) (node (node (node (node (lf 4650039322884967428) (lf 67486401) (lf 7331430812122168) (lf 4650039322884967428)) (node (lf 46488235) (lf 15418975371328) (lf 46488235) (lf 46488235)) (node (lf 34544647857) (lf 17341780916278) (lf 34544647857) (lf 34544647857)) (node (lf 120515) (lf 16248993536104) (lf 120515) (lf 120515))) (node (node (lf 87691) (lf 202041) (lf 87691) (lf 87691)) (node (lf 17064489) (lf 12530312829976) (lf 17064489) (lf 17064489)) (node (lf 31327621769) (lf 8880230121902134) (lf 31327621769) (lf 31327621769)) (node (lf 29153899) (lf 6627324605788168) (lf 29153899) (lf 29153899))) (node (node (lf 48049811) (lf 207213) (lf 48049811) (lf 48049811)) (node (lf 33201942195) (lf 17063668109342) (lf 33201942195) (lf 33201942195)) (node (lf 59089615) (lf 8883534293954656) (lf 59089615) (lf 59089615)) (node (lf 17624191848656) (lf 8597925140658190) (lf 17624191848656) (lf 17624191848656))) (node (node (lf 20079518696452) (lf 13426109218846) (lf 20079518696452) (lf 20079518696452)) (node (lf 50690733) (lf 26888671272) (lf 50690733) (lf 50690733)) (node (lf 63069) (lf 16247770634278) (lf 63069) (lf 63069)) (node (lf 34559349433) (lf 8175715893671974) (lf 34559349433) (lf 34559349433)))) (node (node (node (lf 5509637) (lf 198933) (lf 8317830725410876) (lf 5509637)) (node (lf 6589011471) (lf 17344739735628) (lf 6589011471) (lf 6589011471)) (node (lf 13578312261) (lf 17069318926408) (lf 13578312261) (lf 13578312261)) (node (lf 26511909) (lf 8383657005292552) (lf 26511909) (lf 26511909))) (node (node (lf 27824823947) (lf 209221) (lf 27824823947) (lf 27824823947)) (node (lf 63796915) (lf 15417615608856) (lf 63796915) (lf 63796915)) (node (lf 14651005509) (lf 8880505536682042) (lf 14651005509) (lf 14651005509)) (node (lf 25028547102796) (lf 9020136803563528) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 15480331) (lf 213369) (lf 15480331) (lf 15480331)) (node (lf 8739115545) (lf 7189590321421342) (lf 8739115545) (lf 8739115545)) (node (lf 6128983214411523092) (lf 15972884860936) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16808995413) (lf 6696460157996068) (lf 16808995413) (lf 16808995413))) (node (node (lf 12530342511750) (lf 27700010024) (lf 12530342511750) (lf 12530342511750)) (node (lf 16545335) (lf 13218583964712) (lf 16545335) (lf 16545335)) (node (lf 104091) (lf 15349990849584) (lf 104091) (lf 104091)) (node (lf 65918651) (lf 6627329169190954) (lf 65918651) (lf 65918651)))) (node (node (node (lf 69127) (lf 199973) (lf 9021519246172228) (lf 69127)) (node (lf 14910508559) (lf 12803044293656) (lf 14910508559) (lf 14910508559)) (node (lf 54366919) (lf 8878992097569838) (lf 54366919) (lf 54366919)) (node (lf 27577895) (lf 6485350165793800) (lf 27577895) (lf 27577895))) (node (node (lf 41487) (lf 211285) (lf 41487) (lf 41487)) (node (lf 64322233) (lf 17068231524376) (lf 64322233) (lf 64322233)) (node (lf 14919441935) (lf 7473268886903872) (lf 14919441935) (lf 14919441935)) (node (lf 8882779749193900) (lf 9021511193108488) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 81439) (lf 219519) (lf 81439) (lf 81439)) (node (lf 8202774059) (lf 7471889933956126) (lf 8202774059) (lf 8202774059)) (node (lf 114393) (lf 16247764342798) (lf 114393) (lf 114393)) (node (lf 66448085) (lf 9019865683750948) (lf 66448085) (lf 66448085))) (node (node (lf 6587435529) (lf 13217536180270) (lf 6587435529) (lf 6587435529)) (node (lf 25684696735) (lf 14595394670632) (lf 25684696735) (lf 25684696735)) (node (lf 66435789) (lf 17622163324978) (lf 66435789) (lf 66435789)) (node (lf 9024618900871388) (lf 6697698719199280) (lf 9024618900871388) (lf 9024618900871388)))) (node (node (node (lf 6558215) (lf 208171) (lf 6558215) (lf 6558215)) (node (lf 25681548943) (lf 27669319704) (lf 25681548943) (lf 25681548943)) (node (lf 5912387943877872648) (lf 8739766436665390) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16267921993) (lf 6486037360566280) (lf 16267921993) (lf 16267921993))) (node (node (lf 11415071237) (lf 215393) (lf 11415071237) (lf 11415071237)) (node (lf 8470687271) (lf 17344989535256) (lf 8470687271) (lf 8470687271)) (node (lf 107089) (lf 8881881805275208) (lf 107089) (lf 107089)) (node (lf 67493609) (lf 6626775655276558) (lf 67493609) (lf 67493609))) (node (node (lf 49689) (lf 27431573528) (lf 49689) (lf 49689)) (node (lf 96829) (lf 7895339352758302) (lf 96829) (lf 96829)) (node (lf 23374409) (lf 15350793013284) (lf 23374409) (lf 23374409)) (node (lf 16271069753) (lf 6486041387098150) (lf 16271069753) (lf 16271069753))) (node (node (lf 5372024291182003210) (lf 14594749278262) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 17331158577) (lf 17347405463592) (lf 17331158577) (lf 17331158577)) (node (lf 54885) (lf 16246165788732) (lf 54885) (lf 54885)) (node (lf 33878625) (lf 8177091625394224) (lf 33878625) (lf 33878625))))) (node (node (node (node (lf 83589) (lf 199939) (lf 7331431348993084) (lf 83589)) (node (lf 49633963) (lf 17343120734272) (lf 49633963) (lf 49633963)) (node (lf 9020487664496816) (lf 15418172424250) (lf 9020487664496816) (lf 9020487664496816)) (node (lf 100003) (lf 17623383081064) (lf 100003) (lf 100003))) (node (node (lf 53302923) (lf 208189) (lf 53302923) (lf 53302923)) (node (lf 50684591) (lf 14042147085336) (lf 50684591) (lf 50684591)) (node (lf 8177095005538440) (lf 8880642438765622) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62248651) (lf 8175436989231112) (lf 62248651) (lf 62248651))) (node (node (lf 12528190825606) (lf 205711) (lf 12528190825606) (lf 12528190825606)) (node (lf 8668436978558118) (lf 13217266434078) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 59089609) (lf 15346490689544) (lf 59089609) (lf 59089609)) (node (lf 17624190787760) (lf 8600948797657102) (lf 17624190787760) (lf 17624190787760))) (node (node (lf 15691169481860) (lf 14594742986782) (lf 15691169481860) (lf 15691169481860)) (node (lf 34007775917) (lf 33868019752) (lf 34007775917) (lf 34007775917)) (node (lf 114397) (lf 15348110221354) (lf 114397) (lf 114397)) (node (lf 9024343486083256) (lf 9020140830095398) (lf 9024343486083256) (lf 9024343486083256)))) (node (node (node (lf 18098693) (lf 208149) (lf 8319479992864828) (lf 18098693)) (node (lf 14911036967) (lf 17070130262094) (lf 14911036967) (lf 14911036967)) (node (lf 5840189336935760900) (lf 15420856778830) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61196965) (lf 6624850704607240) (lf 61196965) (lf 61196965))) (node (node (lf 27829018247) (lf 216393) (lf 27829018247) (lf 27829018247)) (node (lf 49640115) (lf 13768878748696) (lf 49640115) (lf 49640115)) (node (lf 11688645606021706) (lf 8881879926227002) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 66444011) (lf 8386955540200456) (lf 66444011) (lf 66444011))) (node (node (lf 95899) (lf 219513) (lf 95899) (lf 95899)) (node (lf 10981929802813464) (lf 8878440194268190) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 7755433910044820) (lf 17620541702152) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 13097123769010260) (lf 9018628733160484) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 8104935922943110) (lf 33865660456) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 16543279) (lf 17341768297512) (lf 16543279) (lf 16543279)) (node (lf 25475669) (lf 15971284734000) (lf 25475669) (lf 25475669)) (node (lf 16809519725) (lf 8175716430542890) (lf 16809519725) (lf 16809519725)))) (node (node (node (lf 18632199) (lf 208165) (lf 9023994757965904) (lf 18632199)) (node (lf 25682075307) (lf 14177439071256) (lf 25682075307) (lf 25682075307)) (node (lf 54365831) (lf 8879266975478830) (lf 54365831) (lf 54365831)) (node (lf 27037223) (lf 8174200038640648) (lf 27037223) (lf 27037223))) (node (node (lf 21258761) (lf 218453) (lf 21258761) (lf 21258761)) (node (lf 49629845) (lf 14595394670616) (lf 49629845) (lf 49629845)) (node (lf 11759150178276366) (lf 7895893671979072) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 12885122300288046) (lf 9023435338471432) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 25677344399) (lf 51138584) (lf 25677344399) (lf 25677344399)) (node (lf 33738290867) (lf 7050089782607902) (lf 33738290867) (lf 33738290867)) (node (lf 108231) (lf 15346762271764) (lf 108231) (lf 108231)) (node (lf 31780407) (lf 8175715625236516) (lf 31780407) (lf 31780407))) (node (node (lf 14103628297) (lf 14044991363118) (lf 14103628297) (lf 14103628297)) (node (lf 13219823967390) (lf 14183613110312) (lf 13219823967390) (lf 13219823967390)) (node (lf 114383) (lf 14527775154232) (lf 114383) (lf 114383)) (node (lf 8918858818762940) (lf 6909079831214128) (lf 8918858818762940) (lf 8918858818762940)))) (node (node (node (lf 9808654857) (lf 203057) (lf 9808654857) (lf 9808654857)) (node (lf 32128196263) (lf 33855393816) (lf 32128196263) (lf 32128196263)) (node (lf 27030030985) (lf 7895891256059950) (lf 27030030985) (lf 27030030985)) (node (lf 12674634408839208) (lf 7330462296989704) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 18977856170500) (lf 197987) (lf 18977856170500) (lf 18977856170500)) (node (lf 5586648824694721558) (lf 17072526508056) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 21274185) (lf 8739907902151756) (lf 21274185) (lf 21274185)) (node (lf 67493553) (lf 9019312975142926) (lf 67493553) (lf 67493553))) (node (node (lf 20003) (lf 30107549720) (lf 20003) (lf 20003)) (node (lf 42445339194) (lf 8739901728136222) (lf 42445339194) (lf 42445339194)) (node (lf 31769177) (lf 16247770109988) (lf 31769177) (lf 31769177)) (node (lf 6777679273082794040) (lf 7330466323521574) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 25144153739) (lf 14182433463354) (lf 25144153739) (lf 25144153739)) (node (lf 17070641) (lf 13767294357550) (lf 17070641) (lf 17070641)) (node (lf 58987) (lf 16797532219452) (lf 58987) (lf 58987)) (node (lf 17346916929) (lf 8175717504284722) (lf 17346916929) (lf 17346916929))))) (node (node (node (node (lf 83591) (lf 206083) (lf 8598068753628220) (lf 83591)) (node (lf 31859237549) (lf 17344194476104) (lf 31859237549) (lf 31859237549)) (node (lf 17618139443376) (lf 14044588185664) (lf 17618139443376) (lf 17618139443376)) (node (lf 30724709) (lf 17624993693812) (lf 30724709) (lf 30724709))) (node (node (lf 105133) (lf 211265) (lf 105133) (lf 105133)) (node (lf 10770410849977362) (lf 17065815596056) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 104011) (lf 8881879389356086) (lf 104011) (lf 104011)) (node (lf 62772907) (lf 9019861925654536) (lf 62772907) (lf 62772907))) (node (node (lf 14955029) (lf 199029) (lf 14955029) (lf 14955029)) (node (lf 8668436843023510) (lf 14591655979038) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 109267) (lf 12662659117064) (lf 109267) (lf 109267)) (node (lf 6669628066400871474) (lf 6626776460582932) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 5299825684777029154) (lf 17343522076702) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 129725) (lf 13767268129832) (lf 129725) (lf 129725)) (node (lf 113307) (lf 16247771682858) (lf 113307) (lf 113307)) (node (lf 128635) (lf 8177090283216934) (lf 128635) (lf 128635)))) (node (node (node (lf 43324037) (lf 217369) (lf 8390123615475772) (lf 43324037)) (node (lf 8468059687) (lf 17072546181216) (lf 8468059687) (lf 8468059687)) (node (lf 7473132551373956) (lf 17070929539156) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64342725) (lf 6485212726839304) (lf 64342725) (lf 64342725))) (node (node (lf 14179603649670) (lf 218445) (lf 14179603649670) (lf 14179603649670)) (node (lf 49637029) (lf 15418152481816) (lf 49637029) (lf 49637029)) (node (lf 31864494789) (lf 7895069038252096) (lf 31864494789) (lf 31864494789)) (node (lf 66444005) (lf 8176261622958088) (lf 66444005) (lf 66444005))) (node (node (lf 49100435) (lf 213919) (lf 49100435) (lf 49100435)) (node (lf 50688695) (lf 7471615056047134) (lf 50688695) (lf 50688695)) (node (lf 45651) (lf 15347297571854) (lf 45651) (lf 45651)) (node (lf 66448115) (lf 6697147352768548) (lf 66448115) (lf 66448115))) (node (node (lf 14103629349) (lf 28499330644) (lf 14103629349) (lf 14103629349)) (node (lf 25954186935) (lf 17342305170472) (lf 25954186935) (lf 25954186935)) (node (lf 32815701) (lf 16797529073712) (lf 32815701) (lf 32815701)) (node (lf 17346910781) (lf 6909216464862250) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 52236935) (lf 204071) (lf 52236935) (lf 52236935)) (node (lf 23802498703) (lf 17338547059736) (lf 23802498703) (lf 23802498703)) (node (lf 9816541705) (lf 7894516866514990) (lf 9816541705) (lf 9816541705)) (node (lf 61197991) (lf 6485625043702792) (lf 61197991) (lf 61197991))) (node (node (lf 6040083) (lf 218455) (lf 6040083) (lf 6040083)) (node (lf 12944004434068) (lf 14183613110296) (lf 12944004434068) (lf 12944004434068)) (node (lf 32132931215) (lf 8881880731533376) (lf 32132931215) (lf 32132931215)) (node (lf 62770863) (lf 6625951021549582) (lf 62770863) (lf 62770863))) (node (node (lf 15281266961550) (lf 26218093592) (lf 15281266961550) (lf 15281266961550)) (node (lf 25684694683) (lf 7894514719031326) (lf 25684694683) (lf 25684694683)) (node (lf 126687) (lf 15347303339044) (lf 126687) (lf 126687)) (node (lf 65400503) (lf 9020140561659940) (lf 65400503) (lf 65400503))) (node (node (lf 14107824649) (lf 14594747181102) (lf 14107824649) (lf 14107824649)) (node (lf 8740698681) (lf 14596199980072) (lf 8740698681) (lf 8740698681)) (node (lf 12393708111573072) (lf 16797531170872) (lf 12393708111573072) (lf 12393708111573072)) (node (lf 26268052024382) (lf 8386823469955120) (lf 26268052024382) (lf 26268052024382)))) (node (node (node (lf 26879528068) (lf 205107) (lf 26879528068) (lf 26879528068)) (node (lf 8386960926004390) (lf 25814925336) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 29180138181) (lf 8883527583068206) (lf 29180138181) (lf 29180138181)) (node (lf 12674634408300584) (lf 8597099701624840) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 55913093) (lf 201065) (lf 55913093) (lf 55913093)) (node (lf 25684176563) (lf 11978407432222) (lf 25684176563) (lf 25684176563)) (node (lf 25469517) (lf 8741144852742220) (lf 25469517) (lf 25469517)) (node (lf 62247601) (lf 8386544028643342) (lf 62247601) (lf 62247601))) (node (node (lf 85667) (lf 33865660440) (lf 85667) (lf 85667)) (node (lf 50690747) (lf 8881051534403614) (lf 50690747) (lf 50690747)) (node (lf 31765017) (lf 17622159654948) (lf 31765017) (lf 31765017)) (node (lf 33485089465) (lf 9019316196368422) (lf 33485089465) (lf 33485089465))) (node (node (lf 31590276779) (lf 13769684058147) (lf 31590276779) (lf 31590276779)) (node (lf 17331155505) (lf 15416561811502) (lf 17331155505) (lf 17331155505)) (node (lf 120549) (lf 15350799829054) (lf 120549) (lf 120549)) (node (lf 34560406241) (lf 9020279879662642) (lf 34560406241) (lf 34560406241)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbc8f860799c721629d121a7857e87086e9079c01673b844675287e202285ae11285b27669d923e1832631284267338d220798a4e2949d7a212888a2558d6639bd21a40e912a1bc41e70059cee1119d4a1f8808a16b844a16c9d9a7648f8631284267338d220bca19686c8d5a483921640a9036433906249183d639b8006006866a07961b316c9d9a1119d4a7648f863128d220059cee29dcd5a148a1c648445af0059cee1119d4a1f885b276682fa0cb8c6e31e9d8e76483b63e1971a5cb900a38c444716c9d9a0059cee0be9a5216b859671c9d2a02284460cba16231b9d7a7638a520ed8ede5c88a765ca45b316c842686c61d30318365871d27643a61a37659c52049a0d9862c35e0d880363038411861ccbe76345b332082fa861a19673382f20059cee16c9d4a862857e43385a640a9d2a44887e21b9618b733869e8626197733801673ba132117a1960319c51865dcce0059cee0be845284c84620d98cca7655243412922147dd27242c4677374867614850bb40d90b9417cbf641291f540ccd220f450277339cee84c845a1859d6519dc7f2767457f0f48d221129d91024d276434401710d809215f9d6612e82fa005a18515fc092865a1c615f40170059c723209d9a10d80928588c6e24ba1a24179d2a7638ede30d8bfa85d9cce8659d7a01b88460be83620d9809e0319c52044924219d9d661859d120708e3a0078e6640c9025490c5d20059c723209d9a10d80928588c6e24ba1a24179d2a7638ede30da19615f9d66185924185dc2fa12aa1ce0cb8bfa2ffa175865c4360be82f20bd9cce74484aa873832e2fe8bfe0d8854e86561cf00880260d98c0e10261c710d82fa1a4867673384aa86584022ff80260cb46771a686a219d619712a840519de196744457f0059c7210da16275ea1b67668a52315905e74a82fa022832e31b8c7a7639d923b7a1c619d9d4a15f92437448e3a8728e6643c903349c923d19ddc722948c5674a87be3e18e6e4909032446a0c219d61c731e9d922fea1b6766809210d905e74a82fa17485d60da836274480c611484aa15f9c527339d4a04487be3e1a1c61ba61cb070853d852c47e7338452126849685261b3320a1b1871c3ce870e18244861bf0be832d86ee0c207840930249d9a86dcc8210da1b30bea185866d70e14b9719862c58e744409372a84360be80928629d8d024c092744857e752a19a86bcf863de9d923819d9d86ac7e653f619b10d905e74a8ede30f8392327a19a33b61a7212809a3218881868ca4e2949d7a867c84a0268c86221619b10d905e74a8ede30f801671c91fe40c92124908e6e3988a4e2948bee75e884a0268c8622289562638d66764619715f9d4929dcb0a29d506b42c902a47e8ced410d04241a619310da18f0bea18b31ba187022832d860d27243340930bb801671c84364179d2a0708e3a176854643c902a48fa16275e8c562948e663b78eda7638e12767401710d82fa02480167648c7a0cb617f42da17b49d90f5005c09210d905e74a82fa16b858a16e9d4a7449d9a3e182f638e8c4a0cb8bfa2ff8c6e7638ede398923e40a90b243c801672aa17a15086921a79cce047840d85ec5d2175836212e9d65005c2f60e485da005493b0a39d49005c93a005854585dc36600d840985ccb0685bcb9a29c61674959151417c2fa8589d7a8598026016809271c857216985967449d9a75282f60708e3a29481ea417902a43c854a1a4869e1a59cce759a16b12b8401859e16275e82fa0cb85a215c85a61658bfe30d8c7a71c9d127669d4a76481c229482f638e8f8639a923e40a90f215286921a786967339d6612b8405858c2fa0268c860cb615f485a15b49590a1855cc5201a831d854cd4604b840d853d03647c8bf5852dc52765812634f8409851d0ce49c920d850cb862c08bc9422c2f202a84820d041874a39089060c18200d818584fe09682a87ca81654cb198864e19994c975bc65619a95491fadd4a76787ea74a5cd70298c9e0d05c5f36e8c31713c12634c8411710dc4e7109c5e1229cd5710c4a21239c41713dcc6713849275b613b3328d2a372613748d916d84cdcaa73b8456733612f0e28372723612b2ea8b124048bcd849cbaa2838946273612309882b1847cbae83a611b24288ea2b45b636d99b622b461173508409844c7b26b6610f1b6a10b3d78f5a30c610709d805524ecc9e0d1492f24e8aa224b61032128a6631f888983ec452052a0f983fcd3a34d8b6583ed49605494ad09ac26609a805583dd1da33fd27e4684cfb33f8bda33e51932508969413d04e46460f32eb889e2518a0a27360ef3d583e21c586d583ac89e27560e73d58fad838c94626560df7269cde0e49cf1836cd3e104519b100840a09b8d423518b651b3d14e49d91991b2c6ce2d886c9835cd2235660d33248d2636b4d9713c836d35ecd7a3658c31833c27a0ad60cb2bf865a3ba60c709882b5830dc7208f9d29046c11a0488b6582fc2f2123869a0f460bb0ba8315) (ReplayFast.packedGroup 6 0x7599caa1bb9cce107811e49284028528d3e12c9d967148ca6222c0aa0d246ef11f869a0f483ce2f980120d241d30059c8a0ba8c5a01a831e429922e419830606e81d215481ea014802a0119a526958a4e2949d7a22286ee733488b107924a8548bfe350888a2628b651bbca5275e801672282ea316806a0c790a249591264858d6631d9d923e186ee1bca2321a687ba7659d6613287a5359ca5275e8a4e014802a0059c8a316888a40a89567648f863488d65870ccb630c524b107840d209c67615d9c7215b9d4a15e9d9a4928ece155801672282ea316806a0c790a249592168709d8e3b59d9e209868d86bc8a6015524b38d801672282ea316806a0c790a648b924a86b8e61870c0167228c5a3798dfe87b46770c1801672282ea6949a5673b86760dc83a272a9d8e1808cbe0da803a03480ce870856a15d857a3008e4e71c9d9a2b4806a316831e3c890aa34591d222ea11a4569d7a885c8462948869870dcee0059c8a19d837272a86020c183a27638cbe0da80c671480420d884520ba8692157857615e9c72766806a3168a66733831e0ff909a4288c3249c925631890ce449a2227644a670ba81120f390d649590a20c7467773b8676870869288984528929cce299a23a0059c8a3328cbe7659d8e311a215892dcee19da1c2889845213486aa8929d65889c6020c18a660d762170059c8a0ba8462349a2460f44a671a4801672280c6714856e7528a6642690a249c925643391268899cce1178112885624743592564288311870c6761808306870a2463048361891c306180856a00e835d884c3063038c1a0db803a15a61c373b8676180a212891a2560319c5215b9d4a299909a49c90ce870a24e733624773b8676180a2120059c8a0ba8cbe763a24e15b8c467338312752a2464269d6649c84ea4339c52870c112870625719d86020c1836988ee23a1808306299909a49c90ce87081127148d9613aa2537659d6682fcd2682f624f73b8676180a2121349d6615ba24b752a24729987c2871d09e8718521870c01672282ea0f5a216349869a8709d95884c306114a212890c036011836e3048569884c4520c1a2420db803a031856a7148c1a117a211890c4523038cca1049d961189ccd19ddcee0c19caa19d845211aa13211b84667149d96759812634f86b2104467719d92724268a6588ec56e7524a670059c8a88b857a766457f31c8016722805a01c806a75e9c722128a6615f622f0ba8c5a0c4467772a9cee0c1801672282ea15d856e15e9c727529d9a01a830e42790a249d925643a921688ba23a733a24219d9d963298d2688062430059c8a3169d9288fcf86835623b0059c8a0ba9d4a01a830e42892564858c5a88e8d3e34ca1ef87ba23588edd4a0059c8a0ba9cee01a830e42892564499216316811e103841210c9d923e1a2361389d661f086f188ddd92765a2333478d5988bc01672282ea73b9c7201a830e42892564499caa1a4a22a8899ccd88ad0ce42c83d20f38be60048341889c6921ac9d661f086e5888c6920059c8a0ba903273386b21aa9d6675287c23e186e9887d0a2886d25644986e5885c2ea0f362131049ccd883cb062b4620b32f82fe0059c8a0ba831e30d8c523168c5e7649d9a75e8e4a212a20735d8c31494c2ea311831d480c0d20da504b025a1013ced04a4944f2b3ca8aa63ce4283495920109fc28209f80550a3c28e71c62030bc90b2433834200483d587fc2c619b61fb76584f671461f743590ba42261f33499d9587bcf8676461eb13580c61028c0e0db61e711d8521878c6921bd86e67525087114829602a9d664218341877ce4a7665063418a1db4959125875cba63eb61970ab8175493c2ee114833e0d085e202a9d661379c51421cca61389d950a5c4520bb85de0cf833a32980aa76584e6714428b047870a0a5828a854840e414cd422d9503b495921540aca4e2949d7a16cc84a15fc98e22244472118c56294886d005c08a005432f49c90f1079d05242140170799d2a1119d4a16c9d9a00582fa8759c7215f924e15c9d120bd8e3a070903a40a90f2152869e733832e31b8e31493c5b276681e674a924e38ea195493c1e674a924e865c572744524f15f85b276684467529d923e18c4a8759c720799d2a0bd81c240e902a43c854a15186921a786961749cce759881a4938c6e3219d8e75e88468769d9613887a5493c446752a1d671c81c20bd903a40a90f2152869e73382fa0cbc4260cb504339a81ea410924d40ec5b27668446752857e7648f86312a1d671c920e48f8e6a2938a5275e884a321888a255903915fe1d671c81e674a844675285b276682fa31e832e10a8572733a19674482f21a78e3a070854a15f90fa49590d5876cd1e3248d5a2fd920e49c91ed875c1e61689d29870c4ee7594fa33e88b3a3ec61b3433902a44886e5455c84a222503b16c9d9a1119d4a7648f863128d6940dd15616bd22e49241e70059cee1119d4a1f885b2766808a16b84261129cce8659d92)) (q (ReplayFast.packedGroup 6 0x75987d61619d9a31682a61a4805a74a82ea71c85ce01a86aa0c79cce426927243391365c6971219294c144dc05a74a83060059c8a0ba83760ea9caa7638cbe8618362714845204483cd161c05a74a8586208dd4a1ef980a5c6865253f47d715382a7759843a0169d2a0c1801672282ea1f583760eaa23e72a9d8e733a186714848a044882275287be1a694fa0f38652434927644d82a5208c05a74a801672283aa763a24e37f9d911f5dd6610e970e733a256752805a74a87d289485824279276446a0c21f594d22089d9d895c69a5c5570f5c39d65894c01672282ea16185827669c72316806a0c6570f10e805a74a83065c381d2852d0b249c909a0c3570f5c38402101a14a00d8c0e0d99ca988fc43a0169d2a0c1801672283760ea9caa7638cbe88f620b3329c523b6c0c60db47d70169d2a1f5867a3b6a209893c016722843a0169d2a0c182ea0dd9caa32fa186714a23e7338d22044848a0f590d649590a2855828d88fc4aa10080360d9620b1619d99877c3061858cbe12e836186ecd26880466f7659c5210fcd2612481120f5443b10f9caa19b84be1079cce10e9d4a2f6c0c62f6830e426927243383060d9835e3328616894618712f8cbe8744bdb0169d2a0c1801672283aa861836519bc43e72a841e7339c5219b848a124a1ba759466f1079cce044843e72a801672282ea10e9d4a19b8bda0c3909a49c90ce0f58d2686edd96332a2550c3c01672282ea0c34bdb0059c8a0ba9d661a683ce435925642883123148442764466f0169d2a0059c8a10e9d4a10f9caa86e841e73383060ba83aa7638cbe8959d661ef869a0f390d6433925649c90a2448a20a1ba80721109d7a764884a31a8f868778c3110fc41e733805a74a8016722837619b843e1bbdc5219cc0aa12082ea19c83422f68be60c4867689846730ba90b242d927249d909a43483122f7a26119bc01672283760ba9d66177843a75286ee49c909a0c3c31288b830e3149d9a15f9d9110fc05a74a8016722837610f841e73386727658dee10e9d9e016801672282ea1fa84427648c520c4909e49d911a19b46730169d2a0059c8a0dd82ea3498486329a2020cf927242d909a49d90d20f58006882443f131853219c843e37b9d9510fc05a74a801672283761079cce0ba8d26121a20249c909a88f95261f99d4a0c4843e3149d9188fc05a0059c8a0baa0c20c4859289348030308ad119cdd9e14c85d20169d2a0059c8a0dd880219c865a830a25e1a486a6752a23e88b8f7a42986ea44ad22e44a625f07283060059c8a15a8e3639285827669d4a316a22e3de90a616b8e6119cdd2a20080167228376534466f0169d2a19c866e3b6a0c288fc59276661bb0169d2a0059c8a110843a7649d4a88f9caa0dda1ba174a25d898c11212083d5897c01672282ea314805a74a83124289256449909e49d911a1f9866e83085927668f861bc61bb1079cce88f9caa1109d9210ea1b9880c48688061bb0059c8a0ba805a74a8c520dd8312429922e4198d1a3068306897869215a81ba072a1b9880cca688061bb0059c8a71c806a86e625f0059c8a0ba9d2a7528c520dd8312426927243390a249591260f484867658dee76787ea3df86e988fc05a74a8016722843a75284427648c523468c0e1079cce0baa23e0c780068959d661ef869a86c83d9895c30612e86160d8623f10e9d4a346801672282ea4269272433a2560f6869288f625730383060449c5203184be0d9623f346801672282ea0f683d61a684527598616884620b0169d2a0059c8a0ba831e0c38c460dd9d8e8829ca90a5cb8629c41d30059c8a12a84ae72a9d660dd8295016c1d21538059889c12689560bf2e98fa51bbd0b243386ed359c01672282ea82f83ce76581121339c511abcbe60d242a70a98779016c016722a2260169d920059c8a15e9d9a31681d21a482ea0c790a249591261ab9cce1aa86b27529d663e187c61ba46af4289256485909a49c90ce0169d920059c8a15e9d9a31681d21a483060ba90321ab9d661a9a23e75246778609099016c1d219d826e01646af122847e3599c520319ca919dc1d219d801672282ea1ab86c61ae9d4a7339d6615d857a71c9d9a01a8c5a0c7909a49c90ce82fa25b3769d95016da52695a152016515b4749159895c4b2102405b19d8442016624f3169d99016c3060168d32893811e102624f07486b219da23b12da239892d1f6426623b7659d6638188273ed9d9d016e23a016802273381d21a486760c18825494c01672282ea11484ca87c83d1209c01672282ea37f8dda7639d964948d26426927243383d21148486209623b050810e73381d21a486760059c8a0ba8dfe3769d8e7658d260f690d649590a2494a22701a857671c5253005925272262230ba831d87bc5760a6615325e89922d9502b0df9ca9359c45211f88270d79ca915be1820f541d30059c8a15e9d9a316857671c806a15b9d4a19d83060ba831e426927242c90ce20981d215a85d217f8602) (ReplayFast.packedGroup 6 0x714843a17880aa43590ba0d241d31609d920039d66114805a74480167229a5269581d249d909e43490f610e9cce0c086a61a59d4a10682890a3dd4a872828d1a9c05a744800e75984aa72a85e20059c8a0ba853e19bc00a0c7443b0ba86a240c41d30039d6620981d23849d8d074d0b61609d920059c8a0749d2a1679d4a10e806a16a9c71074c00e75984520169d120059c8a0ba81d20ea9cce1a8a24640c45830039d66114805a744801672282ea15f8dfe763843a752866e73386a21609caa12f9c5204483de435925642886b60ea86a51adc01682e9c89160c00e759805a7448dfe763857e114801672282ea178837e160833d19bc00e88e4583892831910ec05a7448016722800e759869611482ea0c7909a49c90b243383d21609cce72a84b2178888a71442a70d280120f7400f0a9800e73342a70a9801672284ae1349cee0dc9ca9003c2a60059c8a0ba800e49590d62f69cee0dc9caa13b84ea19b400f0a9805a744801672282ea42891f210e881212e84ca72a9d960dd8d263299d2a0039d9a24e86b6764400f0ba8e3a003831d24ec01672282ea2f8481310e90fa42882a60059c8a0ba9cee0e6837274a9caa13b84ea7659c5210f90de44e92222049d9288d893a7668be316aa15671c493b0059c8a0ba8f868559d4a1669c71204c05a744801672282ea2049d9a38e831e002806a1529c721a78939204c01672282ea1adc57e0c7443b43e82a60169d120059c8a0ba8be23169d9a10e9c72070854a1a79d4a1ad9cee0e686a51adc2a60059c8a12e9caa0dd86a71679d2910ec0167228c5a7668c527648c5e75e8096263a1010a9c01672282ea0a99caa13484ee13a9cce7659c5210f90d649590a20c342a70a99cce0059c8a0c386724269c5249c84f686e9d95003c00e2fd42a70169d121389d96329a14a493405b0059c8a0ba805a74a82a673b839a1a9909a49c90b23b69caa10e86b6759881273384de4219c51204c6b6759843a3b69caa1a9909a49c805a74a801672282a673b839a86e867287e443b3b686a60169d2a0059c8a0a99cee0e6843a84c909e49d90ea1fe85211aac086015443b4099c523b69caa10e86a6426927242c805a74a801672282a673b839a0c182ea1aa8126759a0da765846e32988120cf87ba17487a5409ceda72a843a1a9909a49c90b20169d2a0059c8a0a99cee0e683060ba846a19c80aa73383423299d96047a0d93b6c43a1a9909a49c90ce0c1801672282ea1ad9d66185902688491363b684127149cce10f9d963328361409c6b675986a64269272433801672282ea13484ee13a866e7334edb031835d1bbcd32047843210346b71bb84520169d2a0a99cee1f380161ad9c891bbc05a74a82a673b87ce0059c8a0e686aa1bb9ccd1aac05a74a82a673b87ce1aa88130169d2a0059c8a0a99cee1adc39a1ad46ab10e82a673b830611d8472868443b0169d2a0a99cee1a4843a75987ce2049cce1aa9d4a88786a52f7ccbe3b648130169d2a0a99cee10e9d661f38016722839a1bbc45a1ade1c61a9c05a74a801672282a673b839a0c3443b1a4805a74a801672282a673b839a0ba86b2733830e4269272433843a765846234983d110ec05a74a801672282a673b839a733830e42692720ba843a11484ee88a9ca910ec05a74a801672282a673b9cce0e6830e427927647f909a49c90ce10e8bde2f98d22764805a74a801672282a673b839a3748dce7679d8e3b88ced10ec2a60059c8a73383060ba83da0f4811284c902688242a70c1843a0a986a63599cce5c3801672286b612e84c61bb9ca91adc2a60c1843a1a98d6673386b6752881214d4d67047a1691add70e0c3909a49c90ce0a986b62f6c4ca87c8d651adc6b6764970e0c3909a49c92523769d96349a2022f69ca9494c6b6764970e0c3909a49c90ce0059c8a0ba9c5210fa25944dc30689046b75c3830e426927243382a60c1801672282ea3488d661ad8036043811644d83d5359c01672282ea11484c60f5811271446b7016843a1ad970e050808683094c1208c02205046b734880167228c525c3830e428925648586b91a9d70e0a9843a016801672282ea1a486b21a99cce752830e42690a249c9256433921649486b67648c5234883da04381127148d661aec95635746b70a986b2733801672286a67528692016970e0c3909a49c90ce49486b61ae843a0ba9a52695a15220883ce04381123599c515c3c2a60169d2a0059c8a0dd83aa72aa1de76348236959a520a986ba1ada1521ac9cce1a9843a0168306114882200d811644ddc5212484827659caa33286160db48231149d4a35988227144d6774a8142008808605d8786830a1a9208c492896458311484aa3599ccd0a9c2a61538581161e1da428458316087ba0a9869216186f6752a21e0c345871a4805a74a83060059c8a0dd83aa72a9d8e32f836212a9cce44d90ce49c912216147d72c58ad1161c7ba8784583759843a0169d2a1f585861608821161c016722843a))) (q (q (ReplayFast.packedGroup 6 0x1c88ffe5c9870257e90265cba16e406972a5c48eae5309cda2d593425c7572328d885a29553432e490265cb901a5ca8e5a39793425c88b0229c5cdb3ff97262e4870257e94c2409972e85b901a5ca97123ab829a4d0971f8329717496928e4a28edb3d08ed9440c07605050d34a391013ffd0d21c0d0323ff97261c890325308b92098a16e1ee901a5ca97123ab829a4d0a0ca496928e440928a1c087461db901e86688354d0d0265cb901a5ca8e5e0809721409d0324d0900e40953433ff9726530a17e5c4901a5ca8baa40c9d9a530865a2c3971e2aa8ba61cca16e4d08262831970e848829a1e49716045810610080e67369d3e757869e15d9d1986ac26e84661a342c925946cd28e46c8a9585bd01a5caa16e3f4972d85bd4c240c873285ba17f0b195f985be16e5c98baa3f38b922f38aaa2f48262848829a045808628a814185bd01a3f7972985aca3e85b614b2ea8a2e2c38bc5450d14645061330768299846cba61cf8299840d29a463d23646360c33a78b963e94703406972a3ab8fbe3cf8f423d2972e5c5870209e970e1e1820a1b494c214e865a17d5d9b4038b8e2f35d9702f80fd333e10a3335d131df86fe20a5cab09890f171cca462d94ccf1e586d21b58566333580b340980a3d38fa52f6cbaa2c48bd9695ca8e237580b3428c323e7cd6e3d48f9d5c3cbb25c3571b2af8ace5c3c786833429728f8295494cb623e9524f17d910b499910941ed26641e52473ae8eb630c522307d8055480cba63d5871a3e951f34959245478c4927ef51a728f8a7129aca3e29a410b47991e1041c1060088109459ce7a3a48c3144dc54e1b251333d186e23e4511b2e98fa9445c54e1b450f32ec878e08982b5406d4c243c971a40682ca57e50ff451911543dcb163448f3543cc8265c9901a434c2d657e466f19b91a1209cbaa2c48825433cd3210250bf47590b34a39289428c54e18c50973d590872e78d8a3ea50833af8226153868218c502f3ac874e3ef501b2ec902e3ff97262c48bce40690335c682da530502f2e490275c98fff0b794c13b6ceb21dc8fbd333c3fe30c4bf303d89312fbc35218f4be33ac874e10e45832ea85812f6cb922f3493b2278935222d27e49e48272e4901a2f34813238877b46886b749f91651abd26646946a71e68226833443b3d08fda10e8fbe49e866f49f9291160cb1216045b739c8e8630c459b4799095160cb8e3ff8bcd15fd1e2479926d10ecfda10bcf423e443cf2eaa1410c7ce960c6cb0a3cb431709d82b50c3c0720c5428f2c18b9a29b428b3348cce2b4410f0bf8cd2480400f3088c0e02e8365002c10e73b8016722800a76383a20c3909e49d90ea426927243c828a0039d66114805a74482ea148874e1f0828d002c42e0f39d2a0a2843a71c831a0169d120059c8a0ba8582152800a0c78c5a15f45830169d1238e857f16a9d990c6c10e73b800e759831a75287c20a2854788690f910ec42e0039d660059c8a0baa1567648df63739d9e3ed9d9510bc00e759810e73b831a75287c20a2a21d0f3c00e759810e73b831a75287c20a284520169d120059c8a175839a0f3441b47990810c6c28a0439cee0039d66114805a7448016722831a74a85d60e687ce0f3c30e426909e49c927644c911a87f87790c6c28a0169d120059c8a0ba859e7668c5a38e859a71c806a070831e152832e42642a731aa11a345428b00381d3759805a74486a273383021a59d4a10b9a526958289043c00e75984520169d120059c8a0ba810e7668c5a38e81d21a886967339d4a12c84aa12d9c5272a9d9602a85e2329834a42c90b649c927642690f6151800a070831a71c83761669d29074c05a744810e7668e3a0059c8a31684520ba81d273382a672a84be1069c5204483de435925642890fa19b85490a9c1d2733805a744810e7668e3a0059c8a0039d6611482ea178854243f922e42f90da0f39c521339d963498ca60a943cf04480aa1ab83dd074c05a744810e7668e3a0059c8a0039d6611482ea12c84aa12d9c5272a9d9617880aa329854285f8349043c016722810e0748c523119d9237f9d8d043c00e75984520169d120059c8a0ba8be61069caa178810e76584b61339cce71486a202a81120d290b649d90d20f3410f0169d120039d661069caa1788be62fc8d1a114801672282ea3498d1e7339d920c084b2108857e71480aa0d290b649d902e10e86921a5840e752810e00781c216d9c7110ec4520059c8a0ba841a72a8be60169d120039d661788d2673384b271480aa0d290b649d90f62fb8541106c4aa130a1f273341d30039d66114805a744801672282ea074841a17885d672a9d2a12a84c212f9cce7659c521a88c920449d8e0f790d637f925676490a224e441b1069d961309caa3278de6763441b2fa800e75984520169d120059c8a0ba8ca672a84aa12f9cce71486a204483de435925643e8541074c582764841a0749d95106c00e75984520169d120059c8a0ba84b613084ce7339caa) (ReplayFast.packedGroup 6 0x22789cd8a8e1728a7e2563e9629b22489a989cc08221f527f08a927d898cb124048bc583de0f6295623345d896d889e102269621b45e91a987ec9b28408fc187ccb7a216a27229651c3470929d87ac2023a861e30868055874ceaa873cf423ef61cb2aa9841862c552075618731f888185dc94627261572c4a1432e48bc922fceae2b98a363978b7e722925a49791b233f88be295612f098a119848cb6e3fa8e5e2efa0f6297611708681d5844c77a23660eb29ea1a617360db3d28fbd016c05a00585c1832cc6a2205d9b3fa9d6f3979c89736c9422695cd731a887972cc89e2495c5f02f8ad1611cb3a29a580b31c8c763c98ac6249528f2e18bc549fc21e015527734a9c5d49ccffa6024a671178a65466c30246652672b79845498ceb273652572eca1110c3cc5e0c3524b0c0a18948ec30287a523730ea231359c41e35952330c0924948bc2ee89852271989d6d484c38684b42f70bda1c9482c39673551ef0c0a1cd479c2ea855433b0bb8339365c2fe36545430bd8541152c2f6152453f0bd853d0d0c2ee0d0434b0bb83490cfc2ee0cf43d70bc83d50f6c2f20f643d30bc83d10f7c2f20f74867211886521ac84621a486f211886d0c4c2ea0c44a5f28d8a5d295ca3629551c347991c1411d1e6411511f495911d453d276453509f49d909d474d276484517b48d9179432d23643251b749991b5473d26649851bb49f91b945dd27e45d4e3f4a38e3d46fd28e46f513b44e9231472d13a482515f44e915d415d1d2415506748b90652fdd2722fd51c749c922538fd23a38f4bf747b8bf52cad1ca2ca51c34738b2946fd1c22ca51bb4718b292a5d1ba2a551b746d8a95411d1be2a5401f411801d15bcd220bc8f7e835856e48343470bb8345722ceae8325c4f286a0e90c5cbb20c5428f28f828d614cbaa766444701b84452f7c2fe2f7443f0bc843d613c302889584b0bfa1d1610cbb2848583f0c09c4d60ec302845572b0c0a0d921ec84a21e48872128885395ca4639541d729281d50dac2fe0da436f0bf836d100c3021004bd32ea8bd12f2cbaa2f24bc72ea8bc50d9c2fe0d943630bf83610d7c2fe0d74a7b28f8a7929bca3e29b4953214895121fc84a21f48832128881273cbae2734bd72ea8bd522dc84e22d44130c08411101c302101440f0c0840d102c30210249d32eb89d1272cbae27249d72eb89d5276cbae276562f0059c8915ac30615a42bf2ec82bd0accbb20ac42b72ec82b5288cb0e288528b1e697291bbc3021bb51830bfa185454c41685d4bcf1c0984a2ea8b924548fce4a2984e852983a2f38bd22aa89de87c8a1e28aa1fa458984260f962e4a38892250a122460814626a584727ea21953fcb92852528b454916f3f38bd9454cb922ea94fe1c0a29261380e28a5983a0418ce64549da62f489de87c8a1e28a8e16458984260f9cb24a38892250819a878515319aa29660e8ce62bf8b922ea90066148eaa3d08ef2496925e49a928e49f92364a2916e3eea19a36898422878bca8508aa261189ca28d8b7e3978b5e45462972e48baa2c38a2e2f262932e4a1298a3c0b203d802605e42c32ec82c1602cba63a3873e6028f298a2c746831cbb28314a732c28b9a28f820229c628721688d98a0c9422594a733a58a710aecbb20ae627f3fe8ba63a3873e85c8fa63eca25549ee1a23ba51a301d80f5454d1a249e8a5e076829a1b7870a4548f9189ec73e3e9584b53f82de61253432e68a3e08093413eccd7e3a68fb1608c8fa2b44a232ea8a21454cf46608503b40e915145fd1e645f514745192851adc89246488da1ad917589dc3367cb62731de88d589bd0263bb4a232e28a222f2626b1958eae3ba626718b8f91897cb8a2838995896cce63bc62573d48f4e30c62532cfa24f2d88fad45ad26645a624735fa24586ecb8e86e624735b8c3183acdc283a62432ea8b8e4018bcd88fcef2496a23b4a3928a3ef50fb49590f988dcf4a1d78eb23ef622b195a21f3ab8ef1886cce603a885a2386213877916183acbb205ca0e9296ca36296620b2ea8bcd880c0ea74061ff22488dd87ec9de8528a1e28aa1f260e984260f91620538892250928e87861f38528a1e60ea19a610503f00791d240f61c73188c3146bc3be725507f84d907d451d1e646b505b451905972cc702041a1c67405c937689c920df9cb1878d18226a61df4a39181876cf561c39115871c0e203a9501433c30243361bb401a149736c76e736619b3398af603a889227b88dd85fcaaa2b38f2d85cceba3408f2585bc37a73760cf2eca0cd847def20efa0dd736c33617e5a57286a11d5cbd29a438d236438462f18b9279488d0263ba46ab07c86a9081c206488572b2ec822609e82c15c9d00a14b882d5c7c5ce18085c918bd27e497462b18a8ace18b57136958ee557ecb3a2cf86d1530ca363978a5d4d0ce9e29c46a72ec86a540cc9be06047031c095fa0b194c1409ccfe497501b1c882991c0c70272a90313ffceaa10e4b5728fa1711c0d032)) (q (ReplayFast.packedGroup 6 0x612656f2eb8bb295b5b431148bae2ec845a11c9b426a8a56f04980c6062656b95a9bb26d483a26b3656b95a9b720ea9ac595ac39a0ed9ae92a4db5e6cb848e6de45f36e08ed66dc45ef17c8a9217b65670e883ae73741032c58101958c06282e655f03480c6273655b34c842261365578578d5d954c906869654f36a8fc1952cb0a2e58e8a29a654736e88aa27261d33f4a1d1950c91231a808222149732b7897194fcc6231c8f25269d29a4a7918e04289a62a08bbd94ec11e10465370208c6a244888194cc2d652664d33aaa4d194bc4b6102652b94a9e9a799838e723652b94a83760e99cad94add2e0de9f0d949d36a948c2de4ab651f2e58b9e455651b31d8c7e3e864ff93f83a20e283ba71d64ff93f83ae0df9c9993fe4fe71e651734fa3ad944c5ce072c1ca15a650f0df838a79e650b0cd8701941cc7a86f5e7f0df838a79f65037c4848a771643f90fa4ab0b7a4a993fc3967944d973328d9593ecb862c0a20993dccb63b264633aaa4618aec27a1b486ca8ae82b993cc73220d60db3aaa0d993bcb722ef64eb05a815e01564e728ca4e338c89be38864df2e68a6988cca263628e31424e232476508f2e6a4792c8d092463908e053889246d8b2226a63c38f086d135ecd7a3ea64db2ce8b3e1b564d73f48f42934ceea8688fb9933c94e0154d2f34b8951932cb0624d64c71dba2258d1c0868d1622736a8892250a2263f2610792882be0ae822284164c3045817d92fd1ca42b64bb0988ba20a664b71e1883592ccf4a88e64af09e82b992ac2d652764a70b589fe52a5c3f3aa9c3d928c27208682b5927e366219611709ca115926c7860ae6497086970d924cba61cca48f098829926bc94226b648b3638fa9921c3e21b26427084a425878c22287864832b88af656b50474118ef18fdcb8a8fd62c7224a2c52a5e1362a5626f2b8a26e297647f05c82b991ec26e1bf829925ccb7a216897191dcfd23f7996d623e47662387761d89671623d64e1d9988d91dc76e1d78772594647356082ce5a9645b2bba45991bcd8e113646b0259155919ca1a38b64633ac956142fd0be2ef645f085821252e645b2b88afe57849172de8a5d23cc91623c8ad1915ccba32d8ad1079c1e609264532db8a5d2bcd5e62bc9a11886cb7a25ba21a29763cb319a3c970fcfde70f644f0bc830d912c312161c5861bc63938e48249911cd8a363814188ee23a2ef644355782c65a0643f5a882c655f643b2ec87b570fcb6e8bf5c3770d8f8670f64372168a59451d14610b64332df8b8267d527b3d0927a3ef457f3ba857e2ef642f90b94ba0b595ed90bc2de90ac2c65c0583b1b4983a1b264270839685908d5f2907c2c65c1641b216a351905ca1e2f4641310c90cd903d5f60b19709902c782901c3e21b564030b196f943fd0fe4a863ff2b8a3fb3978b7e8bf63f728a8bd18fcdc8a8fbe1a288d524f3ac924e4a548772278a1a24d428f21d81fe0a363eb2a88bc58e6e39a249602319a876280863e73a68fa18b4d242357508786e8b8e28a8d8a8b490858f8cd8a83852773e98fa22d68f4e49d63df3688e218e2c6863afa38988ee23a47563db2e78d8a265527749d89c98f5ce5e3ba63d300980f9007d15e00763cf049805548ec12648e63cb3188fa18f1c17227663c304998398efcbf645263bb2cd8bc58edcf4a1d88fbd8e7e39e3e863b33f798698ebc11e102507343490718eacdc28e9ca1227463a302e91a18e7cdfe3ca402b011802a050639b02091558e5c8522d96393036892d8e3cc823a8638b40590f58ddc7328dd63873aa8ee58e0c85a811637f0d38055853e14e1b950a32aa8aa61df90a1876c27a87663771dfa3758deceaa3ba637709b8f56445637318a85c245486c90ffc3fe1b55fa70e79fa58dbe36e5438af261e636f2b98ada544636b888a36745790ad8d8cfce8d6635f31d888109dc27605782b18d6cb928826357053a29925cca5688689718d4cb7a464a21a29550274098ee546fcf4646f5047411926d8d3ceb246d9295853e14e449634b31f88798d1c08e29b63432b189358cfc89e272633b25091bd89ecba6396a2798cdc08e21f63332249cd98cbc2c28cac15a0598055893cba68934d970318d95893e11a1cfa24d8c9cce688a632309a82991c3cf561c38fad838ca12838571303a8ce65c4631f33987018c6ceb2873631732191558c4c93631aa30f02391558c2cb2625b63072c093418c0c73e3ea48132168b7a2048a598bfd22229762fb0808a6d8bdc08e22062f34518f8d8ade2b64a662ef05a98418bac11605062a7286a2a58b9c226610459f16a859e0a662e302080f98b7c0b203e62db3d08fb98b5cac63cd62d32d6899602388858b3cec21558e558b2c11a05062c72a5a136237528f2c0928d8b0cc328afc94a36c89c98aecf5e61362b746389ad8accf423aa8fb98abc27a0b041e707992a1862cc123a848e3238877b1de8a55087c21e86262ab01d814200d80f9270e0fe2708951887c65a88762a7) (ReplayFast.packedGroup 6 0x9845c373d98baa19f86824089c35967c81e9639bc69679b160e083720e29ba66b69c061699c123de8f867058df6702659f207a17a6ce9bc611ca58e9679c0e10f90d643790fa44ea5a67048f7a3e19c167028df63809c06700a62f267a0d1969e5a66f09ada16a857a0e8839e6ad9b8a9a081c21a785d214f65a72af8ac2169858e18ca685967dbc69638bae2af8ac2995a13a3329c0a0d88f8670485a6967447396984721179b39969db5e1229b2d85ee17a3d98baa98ba6aa19fa5a59aae6aa963662f963a62e9aac4266f0669f0ed83ba69166876d79ba60e083b20eda65998be62e960665b9a09b1598be17a207a58e2d28b46168857616a86d2492a6529a88df699c988e6d783726b6617b2078146963a6626f0a65698b9c369a1a65a1a28fda85e668799e9b81996cbaa3f5a5fb3f498f585ecbaa9a95c3719f911670da17a6d79b826d687ca98451172d28b46445617b2ea8bb285ea5c759598be0b3952585ec6e297e87de6fe5c372ec98a259482ca548481f3d9a58e2ea8bb220787b21eba5be17486921539c361a08606408a662996a5ae9a7a6a285e9b066ca9b221fc847a9a9617b2eaa17a0dc846a6bfa686971a6a73f598bd85ec0aa6d29b7a997849e32985aa0d29ab242da17a0bd66a36b59b5a0dc9b119a7c81e9a6c41e96f665b9948422996a6860df9c2e6f68f7e7075c37207a5822ec87b21eb854e2b08abe18da5be0fca58e70d9b3d9a3e68e0ef83a66ba668f69783aa68b5c370c08f662d18abe2ea8a9e0c9a66216e90228b3a6663cc5b3f1079bc1207db3e206881e70d9ba29639bc296085ba1129bbe3e19bb570ddb3e206881e9639c360e0a68e99b9b119a3e58e6cf881e2069bc29a3a69716ea5819a3e58e70d83b60ec83826cf881e2069bc20c9a68e9a4c58a960668f0be8b462af8e561129c2699ca6660039a623e19a6599cdb1e3e19b25999ccbe9865c277078f867095c379639b3e207881a6f09b5a96085ba6df8f861129b756f0e56a6f09c366d483760e9a6716f0e56a9a39ac56cfe58e6cfa6666f0851295a9c369a3dace0e083b26aea66a68b5c370dc839a0e79b0a99a9a456f0e6666cfa58e6f09c369a4a68e1109ac59a4c4426d4668f96383760e9844299ce56a6c1a66a68e5c379639c3699ca6879a19afd99cc3760e9a65a18585be99c80ba9a2c07a03d667399c9a4999fc0ba0d95bc39a384429a29afe99f9bc19a3e56a6b19b5233683760e9a6826c1668b9a1a67e70ddc366e8667f0ea83760e9a689999cb4a2ec8b2e19f87b6999859e99f668b9a0a6599a1dad63df9aed9a0c3620d78cbe02e9a5d99fc4326fb667b6bf83720e79b2a69ca67702e835d999cb4a2d1a57b1b685769605b3f2d28b462eca6626cf867e15c9b9f1b687b56cfe58e6cf9ba210d9b5a99b9b970e09b116cfc44a6cf5b476e09bc20ec83b60e09a7270ba66a6ca5b3f9988b4a2d18baa2ec9bee16386da6cf8f7e6d1a57a6e75b3f2ea8bb26e59b3d998e58e10a8416999a65a6fb85a699ba66270d83b20eda67202e836632f9c1e3df9c2d99cda623df9a7199bdb5a6e883b20ed9a4a6f6a66b02e9c3332f83656fbdc326fb9bfa3dd9be1999e6666d69bfa6f883823dd9ba21699bed999e6620e09c321699c376ed8f7e6f05c3370d8f7e3de9c31998db823df9b75997e64e6d6665b6c49b2a3df9b1d995e656113a5ae96ca651995cbae373a13a994e6529959aba0e89b19995c38a0dc9ae9994dac66dc837e6c1664f6e08f7a6df664b2d18b2e92266479918fd63f497d9991d7e23f797dd990daba11b9af198fc15205296116a8c48e1229aa198ecb2e2a7858a16391a598dc7c61f69b5997de5f66d687be6d466332ec86b21eb662f98ba60b9828476983660b9829b5d98bdaa270384726de662b6d787ee6f166273168e3a39866232eca61f1d5874e1d29671986c3660108c31985c7721d7968d984cbb26288766595656f135a56d970c0a6970660f11484a21269a8295b9b05982c45211e846e6a5a56e6c5660702ea603332836597fc48a04483d50d1c0a60d165fb6f187f2705628f2eb8bb28a3418b2eb8bb202c818997dc7c21f39ba197ccbae2ec818197bc9fe27a89fa67465eb3248cf1979c0c60458189978c0aa127a5c1977cf7e70565bf2eca5be1ec65db279a239975c7e66d465d35cd876657f65cf8568311972c19a69d65c71fc8df66bf65bb6b59abe2eb8bb20609a7696e849296887ae629869a6b665c3329834196fe5a21eb65bb2d28b462ec92561ec988e1c186d5623cbb262358a72eb8bb2594814e62965b722e8a3196ccbae34f8cca37265af2eb8d3e32c8dc996ac1265ca65a71a09021968cb4a2d1a5a13cbcabe2a78f363cb8d0245965a315386d9967c58e18c659b0d08cf2965d1ca431659310984366cb658f2ea8bb2962e58658682de52365870b582c653965832d28b2e1cd829995fcb4a2d18baa2ec8b2e0a6858a1b6a43d6e5db9695ec69e90f657716e829995cccca)))) (q (q (q (ReplayFast.packedGroup 6 0x6a5a5be1f28ac22af856e98c863696c83022ec87ae0fc83ee1a485d211ca58e6f085be1709aca6bc84226bb9b3e6d18c1632f835a9a39aea01e9236015920e06e832e14f5b470d9a61a02e8c669a35b3f2ea8e7e39e90226299afd6cec56e0559a9696fa58e0c29b3d6a5c7ca15b81569638abe2b091166a5863a2a49ba66b683aa0e99ab3701a66a69347cb15b81569638b4a2d18bb21ec87ca6a59b466e99ada0dd83aa0e9a6596a5c4361f2c56e055a58e6d69bc2109a59d15bc1569638b4a2d18bb215b9b5a1f287b26d7a59e2a486d215ca6566dea60a97d47cb055856e11ca58e2d18baa2cb86821f290223638fae6dd85a616aa6566b19ab26de8c524798d1e69fd0ae4908d591f2c682055856e11c8b4a2d18b2e6e098a61678fa515bc4729638b462ec8b2e15b8dda3798dee37c8faa1f287b296f868218184166299c2e6ca837e6bf58a72ea98a63f88fe668758a72ea99be3f799c11f2cbaa1f291162a498a51f2c7ca2ea98a76f19c1670087f62ee99bd1f2e6ae658456f2ec856e1f29c0e2a4a6ae62947cb15b87ca3849c229638bb21eca5be18184166c8837e6bc47cb15b9c3a9a69be670387ca9ab9a7d15bcbb22eb81822d28b468518436107844296ea5be1b58a926f19c167029b3a6a58c52044849215b59ab2eb98c636a99a9851cbb22eb818211c8e06384841e2d28b4696f86d62a49c0a6ce9c066a58c3a84ee0d670de14610f5b479aa8a9385ea13a1d89a7d055c5322a481561a2867e11ca58e2d28b466dea65615c9a766c19b46206a6ba6d75b479929b8270d833695b5a7733283612a4c1561a2867e11ca58e36885322a4a64a6e09c3695b9a760cd9b2e6d19b0595bcbaa63e8fde63f5c372ea99423f7993d6d1c3620d78cbe02e9b723889a3a10a83ae6b15a7712484866899b052a4cda2206900a6d799629838a91658cbb259b8772627415705585326d6415797c87ba11ca58e69d85326a09bc26d481566de99626dc83be68e80ba0d790da6cb842a6aa9b75658c5320559b7a9639bc297c9a8269d87ba11c8cbe0d8a592436c43e436912a1ba869a1a79b5e1859b49055c5326d4a5f26a09a7611ca58e2eb8bb296c8cca6cb83620d9a5a202e9a3a0ef9b72377a64a20b86166d2869e65898ae05596a96aace6e48d5a7714ca5f29639a826d49b060e49b7269d849e1209b7a96b9b2d69ddb529639b060e49b7269d9b7a6a7cdde20f5a7797c9a826c180aa6d4a58e6f087ba11c8ca669d843e6a6c4266cb5a7743590da42e912a0d286ea17485de1a4a43a6d7447369d8471207c126062447320784729639a926d69b966d19aaa6f19a9e6a69c356e5db5a99b9b966e85b472079b5a11c9a92963867e6a7a6629a89b37031835d6a7e58e2d28b466f1988e1b486d60fb857295b818a6a85a9b119845a6c4a56e6cd5a7720784729638b4a2d19a9e6899a9a6d19a7a0e083726a29a7619f85729989a969aec6d26235b476a6a58e11c881e6a79a262d28b466d1a6528a3a61219f8572998a69f1b4988e9ae666315c867e2d28b462ec881a1eda6621b65b9f2d18abe2eca2ce395855e1ed5b478a39a9a96384722079a9e6899aa29a79b4637d9b9e9afa6723e183866985b9f9639aa22078abe2b0858e18d84262d28b461b6a43a20a5b4796384722079a262d28b462af8ac22eca6626d1882e3dea6be16386366e766bf6ef83826c9669f96384722079a9e6899a9a6a8a5e7168a5816a6e58e11c881e6a79a266a09b066a6a5e668e837a0e39ac66d485a69979b7e37d8f866dd65e720784728a39a816a6db066dc83968a39a39689cbae2ec9a269799a81689e69e9af9a9a32f83620d9867e02e9a8a0ec9a259afc3b60ee9a8a689867e99d669f2eb8bb29796613984a69e69766bb69383ba70166b71f0846669f66130ee83b26ec659f6d78b4a2d19b2e1b5869a84ee13a85ec75285e613b2ec9a7e1dd968d6aac81e3d9a58e2af8baa2b08bb21ec87ae96fa6320fba56e06286361a090229989aa76a89b0668e837a6b15aa36a883720e19a2d6a8da320e79ab96a7c81e11c8bae2ec81826a087ee96384722078bb22eb81826a085162eaa5c569fcbb298498a7445a5f5207c4723d9a58e2eb8abe2ea8ac22ec85320609a922079a9e3e18f7e6a99aaa4088e123c39a9a6a283be0ea83926899a7669e80ba105858e0d7a5be18c481f2ec8bae0609a9214c8b4a2d18422376a5be69f9a961b59aa21f1a61111cc47214ca13a207a59e6f184722d28b4610786d62eb8bb262986e2595a5df05398b984ec81e9679bc611c8bae1079b3a12484827039b1684e8dee9779c099accd1e357659f11c881e96785329abcbb21d487621dd876e5a3911659d659f11c881e2d28b46967a6ab10786d597dd892595874e59358931d58772624659f85e8532984617b2ec874a1d5965111cc81e9638b4a2d18abe2b0a17a1b584729679b5e6239c366f0a5a79a48631967c81e85e84722d28b461b5a59e6239c3697d882a) (ReplayFast.packedGroup 6 0xed8cbe70946772ec867664287725aa481f6e99a220e08cbe6c546772ec86751f2cbb26d79b7e6dd9b7a3e18c4a3478d5a486912a1ba86771d9875e5a2456f6d69ba20ed83b20e09bda69283f26c445531cd815610a84671e28829116cdb6352442b1cd8156963855266a845a43e842a6d78466445a6962ec87aa6d68baa95a847213486166cb844e6d28df6363869e6e0a476654446766a8bb2154842a6d787aa1cd9b5a11690fa055a58e2ea8a6695a847213484ea13b86166cb9a826de9b4a170869e4368f0a6538fd66e0442b11699aa154a58e10a846629987c9119c466963855266a845a10a873643e81562ea881e95a847213484ea185844e16f85c237e8d9237d8d8e412867615b9afe6b898a63f48bba66e481f963855266a845a10a873643e81562ea8f2e0d3a58216e881e40885ba0be873607c90461129bee50c4467963855266a845a10a8abe2b086329a4846510acbb21ea842a6884a671cd845a43e8abe2b08f2e299a5a53cbc45a9639aae9604a670c982fa0558b462ea8bb20d484d213ba6968b38a66508931e0b392d1299cb462d08c3235d8d491f2c73611690fa66a8552055a58e95a847210a82fe11984d213a861611385c231c8f0a3a587ca16f808616c856e19d47cb1cd9ad66b29abe1a793ea35d8f2d15bc39a31780726e89b326a29b861a78a65119dba60e69ad9116d9aa15487369638bb26aca58216885aa11986821ea845a6b644672ea881e408856e11998a63f48fd666e44672ec9c166bf87aa181846515bcbaa408856e1f25ab366a85521cd8bb26d787aa1a089a2445c81e4455aaf2af8ac211c858a18d442b2ec87aa6d79ba60e083b210a5a276899b0a0e29bb1689c3820ed9b19688dba60ed9c0566ac7360558b4a2d183e21b6a69266a8b461cd8b4a05583e21b6855e0c1a5a2963a56a11384723188cbe0da804288159ab2d187362d281560f8a579658cc160d58055640dac668e83ae6dc58bb02e80f5623ccbe0da52572ae8a9e32f8dfa24a8d15445cbaa4089b8299798a543ed0fa1fba5d543edb5a1fe9ba12a4c0ba02c85011f2c7ee6fe456f3f698a5154c7360558b4a2d18746901873698d856e1d181562af8ac21f28a9218e86320bf834e154904796081fa04c80552a4c1562af8ac2960857607e81f204c863e0bfa37d268cb4a2cb859d207cb462cb8d8e3eb47cb2ec93ea1d9931d1f0d6ba21696ad19dcaba2af8ac22a79ade6d8839a6ea456f2eca622985a6222ec9676150c766640453f10f8676888447311c9b526b183766c1447311c9aba0e69b0911cc3820dc9acd119c3726ca445b0e883720e79c0610adb1669383f332f83ef02e8369062cd220f541571cd818a97983f20fb8156144a58e10aa68611d846611684726c29b226c083b696b9b1911cc47669d9b4110ac3ee90e8692062842695f43f30fb83f290e818a2d28b4610a84261b6442b06283ee0fca43a1a486b295f43f39638472055818a0fb83f21448b4a2d18b2e9a1988e65886d21b5858e10a8fad0fcc53e2d28b462cb8a9e15c85a616891a60fc86d26239b167049ab66e283860e28e3a0709a4e701a5426ff806e2948c5641043f32ec83f114fcbb20d8835e32f80ba9848572169853e0fcc7b22d18b2e2068fa60fc453f2d28b469a743f32ea8bb263e966e0b395410fbe58e05583ee0fc85120669a250fcc3ee19f818a2b08abe9a486350fbe58e05583ee14483f21fb9b950fcc3ee15b818a05585122d28b4615c86061b48a9298a43ef1f0856e174818a0c983220be815614484729638bb26e587ca1eba5be98c86920fb83f296c86ea44990fa14f835a9868e366e7854239f99aa6e6453f0d98c1632f805606e853e6e183b66e447cb2af8ac244586322a485566e983b60ec9c06693800e99947c3979818915bc18a9798abe2b0863a18da63296f418b05585129639bc2995856e9a887c219f818a0dca6421fb8baa2eca5c5062e58e05585126f087c21a0867e15ba6523369aa29a886429958bae2ea8bb26889b2220787ca1eba5be0fb818a69e87ee62f965654998ba6308aee3aa8fde08389a241147cb4458a926c547c39638156144856e9a89bc211c8bb249583721f287b26c587c26ab47cb055a58e15b9aa24958372144a6566c8881e9a89bc211c87ba1a287ca6ab481f11e846269e881e6c05aaf2d28b466c5988e1a486d21ba857a15d91266c99aae8568c5a01aa221495e58e055856e144a6a29959bc211c8b4a2d18b2e9909aba495868a1f29ada62399621b486d615e84323eb52572ec87b29ad92551f2c5126f0881a99ea64a95b456f15b83620d78cbe02e87ca6ba9a970ee9a2d1f2c3a20e7a68115bc5126f0867e18191162a49ada0e8839e6ac4157055856e6a5a5be1f2841e6d447cb0559a9696f87ca2b08abe15ba63218da5b20c08bb21eb83f20fb869211c9af20c88326105842a6d29b7a6dd9b3a986a6966e75b3b1748c1632f835a0159b7206e923614f90fa4855af36ce8156)) (q (ReplayFast.packedGroup 5 0x17ccbaa2ec86766d7881a8a3a42e0419a8217c891e0679b69299c56e1ba9b7e1cd9b5a10a8322055a64e3e1881a6dd8dd229946eb1cd8b2e1ba83222d2829a168a28e9724c4b3328369207cb462cb842610c9af63eb845a6bb47cb10a832219f8b462d28736055a40a6ba9bda701844a20746eb96386ea0c287c9299e28e10c8505207cb462cb9c263eb86751f2e3a299446eb963842a0c8867e0dc83f28a3819a69e456f0c885aa96043231cd842a0c88553405883d11cdb5e6df9b76116cf8619d432310a8736055a58e0c8a56a11c8cbe11680ba1198369116c45a1549ac60e99a39154c3b20e69a2d116db526b3839e691432311283210fbc91e03f434b1d188290c8e58e1cd855215b815610a87ba114834a16383226dd9b4a6a68d221a7a1b20f443230d28322163a58e1cd855215b8b462d2815610aa40a2ea8bb290fa42e0fb9b861a79b310fbcbaa2ec866a195a5329104323116884a0fb834a1638ac22d285ba07583220be81560f984d2136881e015445b963873610a83260fb8aba2a7883e8e8a61232f8d1638389290fbe58e1cd842a05583ee68984268a39a9e14043ef0fb83820e19a450fbdb0a0ec9a310d2e58e1cd855215b83260be842a0558b462af8b2e2a783ee293a63a29a8e56212834a1168a661ba9bb60e09b1d116cb462cb8fae15b8b4a90287ba2d087ca30c83ea1164a672d18b4213484ee352a3a230c8cbe98446eb689a6be3cb8c4a1ba9b866c28e3a0e18e6a69185ae94d921a2558d691bac3b20e09a3224481050d2ca9e2cb8a6a2128abe2d18e564698a4e1cd8fae963856e2d2815610aa40a1ee84526d49b7e6dd9b4a3e18c4a38e867639a9b5e48f8f3a47d912e1ba869e6cb83ea0f984d230c82066c18c8e02785da0d243ef2d18b2e1cd8fae963855215b8b4a055842a90287ba2d0882a20f83ee6d49b7e6dd8f863128a666c1838e0e49a3a6dca5423839b662659b6a257992a1959a05299c4d213a84ee6cb9a8284e9b790fbcfce1d18a660fb8f0a39b8f2e3e184d20da9bbe2a483b26994f0b13b8dde68943ef6ed83b20e09a620fb9b1d299ca6636f8e6e6ed83b60e08f0a7074e6f39b8baa41182d6685993e687996e88d86562b892966ee91ce48da229411cbae2ea8bb25bc97065aa96fe5c2968a3d28aee2db86563ab9bbe88e8c4a2798d693cbe6be99c8f860e09bb5207c0c610985051f2cdbe1f2881e19d8a672998f866ed83b60e09c263c2ccbe6c74a676efa6be) (ReplayFast.packedGroup 4 0x629c14e05297f5495caee848520b48281562ea923f0b5921b0b19511482c1562ea8bb252482de590512f2bfa3ee8875117047a4121e086ed43ecbaa99150db008904700d814116cc08e31d85b13ced99227e997d3cbcdbe36d8c313c2c2de5264e6f62f8fde6304e6b0b7949535ac6d62d2c11e9044abf3528c31299c2ee48249a315387b11bac6ea6404597165881f16882991f2e4be33b46f3022a50519dc11e10045f3181856f32f8361152ce3a15244733f99885116cc6e10ac07e86f43231d5874a5a54157055852a0c889a20c8a58e1cd842a2d18b4a055a40a19f856e17c845a9799a3a6df9b5a1ee9ac66408c5a018a222429912a11c881a99786f111cdb5a11c9b5e37da65e19d445b17c856e10a832219f8b462d28736055a40a96387ca9799aa211384d2207839e6929a4e699845a698481f6b5881e6b647cb15b842a0c8868a19fa58e2d18abe2cb8a9e1129aa20bf86ea32f8c620da8022010925635d8d9230c9156395857646946eb1ba9a5e0e79ae917cc56e10a83221cda58e2d18b2e3e98fae206844a37d990217c86eb0e89a9517cc56e96387ca0e79a5d15bc42a0c8868a19f8b462d28736055a40a2cb856e1ba9b7e29985f24028fa5))) (q (ReplayFast.packedGroup 2 0x6a2cfe63f794296a0c9e28e05a7b363873a3e85a6793f9cf27a2837a7bc5a631cf8fa1697c73e82f5a4f2e68a6d692d1161b65a3368c92f168ec78220d5a330b1933568bd40e216941948cc11e48c5a272b68bbd688cb7e8bc8a5d66aca1a72c595316386c9640cb8629b502f3f6902d) (ReplayFast.packedGroup 1 0x6abe53a1135aa314c883d6a7cba62148a4209b9a9b3d58b656a5c84a214a3d9))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14317174956040),(3,31586864777),(5,14315832778760),(7,5857004023020260356),(10,53565587),(22,4402844529701462024),(36,201515),(64,17140310936708),(65,102537),(66,220001),(67,52260007),(70,17209723298955),(85,114349),(96,27694546063),(97,211743),(98,20493045880330),(114,16655125669525),(116,7331424369669640),(117,12252775786643),(121,6902614705527334920),(129,7507624615810182),(135,24602290323),(154,13353362459780),(157,27824827531),(159,6838640511356036),(160,203625),(162,8142874722520726),(163,55939717),(165,16797808044692),(169,2291836020967344802454),(172,21381065870),(173,25543128214),(174,25543128206),(175,25543126158),(176,13078081645710),(189,21035958691349),(195,20075358734882),(196,39217811493),(197,25543126155),(198,9024343486081720),(199,17625670855352),(200,7190414955151935),(203,199475),(206,10347922430381574),(207,10351222040580135),(208,10351220965264902),(209,10351222039006729),(210,13288140267583),(215,24473325190),(216,30917876903),(217,30915776134),(218,30917873286),(219,15829952974470),(243,59091664),(244,20492646374443),(245,20492643227146),(246,20492646372874),(247,10492234943714826),(251,16039725567108),(252,31320526473),(255,4511881036793994906),(256,12805221734026),(257,16105367754923),(258,16103756617354),(259,16105367230090),(260,16105367754378),(262,219929),(266,30646815369),(267,13378874294450236),(270,2255959553416133692),(271,40026002959),(273,22280833894933),(278,31317904009),(281,6803527818895535),(284,8881878048503873),(335,3912343030603268),(336,3465321322580306975),(337,41221651002),(338,21043878585874),(340,17137103106224),(346,16655125669522),(347,31320530087),(351,605581067610863456788536),(352,66450145),(353,39358332989),(357,29576481434),(358,219935),(359,32941109914),(363,204661),(364,62236869),(365,4566420599288202402),(379,10911423485731878),(380,16037322251431),(394,13081444705446),(395,195449),(411,196437),(412,2960316451343),(413,25010198699),(425,49114783),(426,13353360888966),(427,215893),(429,850138314648433494024),(430,25041432794212),(434,13081982624938),(435,172869),(442,8178122433302569),(443,62223531),(444,62216357),(448,88104),(451,17418838718651),(478,11583642247670340),(496,1958964517782580133918),(498,10317281478887464),(501,4494255868357217430),(506,2364936863649405895176),(512,4439367835580964487),(516,960818955081270700040),(519,15143566396058),(520,27425576071),(521,65389249),(537,11406618723912196),(538,11406619797654020),(539,11406619798702596),(541,15971963998856),(542,15696548434117),(543,14595962014340),(544,15695473642116),(545,15696547383940),(546,213885),(557,15833181032070),(559,605618014049836619541513),(568,548755403131451269744648),(572,4439755275993715350),(581,11970669802986004),(587,15970888681608),(590,8177645703238280),(596,16108059989642),(604,4088820295309897),(616,6768550006840478),(617,3534861210083680886346),(619,11759150178277902),(624,1130697148568463250890378),(626,16383207118022),(627,14321487285390),(628,16383207117966),(629,16383207115918),(630,16383071587470),(648,59087561),(661,11970670340647492),(662,11969020535539732),(663,11970670340647444),(665,20217631100425),(666,16797136956100),(667,15147331848340),(668,127701),(669,1145665438431517629480),(670,16797136160916),(676,8385998717784711),(677,11583779148172310),(687,605607921918219961953244322),(700,8741145926480468),(712,2649236575334363840022),(714,14926569911391258),(722,62217387),(725,32805065364),(753,17622442815696),(754,30256771280),(755,50419776),(756,34418833616),(757,34418831568),(758,67236577),(759,16036111404687),(760,4406030335506487),(763,4439682704594263702),(764,4186954117812391044),(765,7011619336587609122),(786,32125832838),(819,1088250721305269230191770),(830,24755145314344),(831,213845),(843,16314218419850),(857,13150431041186),(858,4511951405538172058),(862,620167088573457360630143650),(869,32125832847),(911,7444247202308596786),(917,17212950832818),(922,11978420804638),(923,4475465347226697774),(950,26268052778527),(962,12528176622622),(970,17625670340792),(971,8531072653024930),(974,4042416647720444480),(999,17626207213276),(1000,17626207213756),(1004,17626203273404),(1023,2256065106532400188),(1030,29578572948),(1033,6147421822285566040),(1034,1921456566119264700936),(1035,26267649344055),(1036,16452052139151),(1037,191301),(1038,187205),(1039,7298155903778819076),(1040,1145809835097247196164),(1041,27425574532),(1042,32936921749),(1043,219983),(1044,4241209726855632538),(1045,207625),(1046,221969),(1047,7335878509758284834),(1048,162581),(1049,204565),(1050,10387650223065128),(1052,159513),(1054,215833),(1055,168729),(1056,17136700190367),(1057,4620603362861226684),(1058,10351220562611727),(1059,28639065748),(1060,12427517419887178),(1061,17626196965563),(1063,201509),(1064,14938079588535),(1068,211839),(1070,203559),(1071,13484423646326864),(1074,217897),(1075,16309915047562),(1076,211767),(1078,53565575),(1080,217903),(1084,25952075418),(1085,17625670849208),(1086,17350652658216),(1087,196407),(1088,27425576073),(1090,215863),(1093,31860293291),(1094,17626208786620),(1095,203577),(1098,204605),(1099,4511928658193945),(1100,6849983638758523451),(1101,13081982627498),(1102,208751),(1104,222017),(1105,12006683782985788),(1107,201541),(1108,23801450149),(1109,15696548432516),(1110,207685),(1111,208709),(1113,8777776389260450),(1114,215881),(1115,65389185),(1117,213837),(1118,217933),(1119,219981),(1120,31319215759),(1123,217935),(1124,11687544483519044),(1126,4006951485453719178),(1128,70278),(1129,16797136956052),(1131,2364142396675182580260),(1132,14539266403634198),(1133,14820741380344854),(1134,14680279306769434),(1135,7444350964144305690),(1136,13484010655749146),(1137,199535),(1138,208745),(1139,215929),(1140,201581),(1144,2198555448270330287631),(1145,39220169237),(1147,11980319313541),(1148,203637),(1149,199463),(1152,34426185915),(1154,223),(1156,8174062585270823),(1158,30109909023),(1160,6147421822285557816),(1161,13218598908457),(1163,20492642438671),(1164,31455797931),(1165,25030561684073),(1166,12530075127439),(1167,58808351),(1168,208749),(1169,8777913827689634),(1170,12806296000167),(1171,13479882648216598),(1172,9024618089248923),(1173,4406374609231892),(1176,10911011032551958),(1177,11548800530551337),(1180,17419498778786),(1181,317525520886103497605936412834),(1182,1182847685964609911864),(1183,6838365632402564),(1186,25146769038),(1187,34418830032),(1232,66433237),(1328,6129301867162806804),(1330,24459379257),(1343,67224265),(1406,15212555105970),(1419,14311925762056),(1475,25953123990),(1476,1778637373695376494727721),(1477,25924455394847),(1478,33202468511),(1479,8597930657007764),(1480,6128983214411520585),(1481,8914934548230319),(1482,16448965138058),(1483,196399),(1538,2365677181333579866313),(1544,2273154701721233337481),(1550,1755833985655236539530),(1551,16311526184591),(1552,41757838),(1553,17281394518724),(1554,30915776143),(1555,16104159270543),(1556,34016178369),(1571,31320526470),(1572,6767929756245023),(1577,14179611196943),(1582,43848324),(1600,15490929232020),(1620,8633253144384677),(1624,4167494818740114564),(1642,15971963998916),(1672,1182847721010469317140),(1673,12393708111571536),(1675,3826243522003241536),(1676,30115970144),(1678,9020487395795119),(1682,2310119225394956428442),(1683,29046966420),(1685,31998186126),(1687,34426189044),(1688,34426185964),(1689,4185544333167976489),(1693,32125836455),(1694,34426185901),(1695,20151478309988),(1696,1921998826287383482940),(1698,17068653085281),(1701,34011716291),(1702,4565468900026316442),(1703,34015381179),(1704,17618139443373),(1705,7858231926919209),(1706,4370504658223165),(1707,2180937797416389270180),(1741,24473325199),(1804,31318429318),(1805,49018590735),(1807,2183830284432338964),(1808,4294123577359228424),(1811,27835850399),(1815,4439367835568378503),(1820,8812821709165722),(1826,13238136269205017),(1828,2199347737119679861256),(1834,50687647),(1845,16040145817797),(1846,11759150178277958),(1860,13288006053552),(1883,6777926045389843993),(1893,26895782532),(1894,6777820214174445081),(1951,3428939450392531495),(2025,2364504092013674908169),(2056,1210681579462879942038041),(2094,20079519484420),(2095,17626208790716),(2096,17626208774844),(2097,49888918),(2098,16039071025796),(2099,25550470806),(2100,12885122159762475),(2101,25030561155115),(2102,26268051733563),(2103,2143143165751239660040),(2104,16247378778820),(2105,8918445423950011),(2106,2254473452981572432020),(2107,8914727983733402),(2108,27836912270),(2109,12428067177802308),(2110,14177430941711),(2111,8425243860378778),(2112,196431),(2113,6838846670838916),(2114,8847113526539938),(2115,1088250721305268557792410),(2116,6146011623851591688),(2117,23932512403),(2118,66401428),(2119,1097289300864635915751974),(2121,15489719176334),(2122,65389276),(2123,66403988),(2124,29577262101),(2125,217929),(2127,2365369913320377720897),(2128,59093200),(2130,34418833609),(2131,539329297474675428062242),(2132,8812409389685402),(2133,65389264),(2134,203557),(2135,187173),(2136,51730597),(2137,203589),(2138,32805857940),(2139,1700275777848295575077),(2140,17625670340312),(2141,16383207119558),(2143,17625670316183),(2144,199467),(2145,16863704746628),(2146,8883537140631764),(2147,61167781),(2148,61170341),(2149,6732192562353286),(2150,22556249461289),(2151,28506688165),(2152,196473),(2153,27432946341),(2154,66418324),(2155,3627909143811658884),(2157,64316069),(2158,66437833),(2159,30646815364),(2160,4458087161577702562),(2161,4367839247170372770),(2162,56966798),(2163,26268052810814),(2164,51304002110),(2165,17419646130364),(2166,17411578097311),(2167,211791),(2168,6836922120737924),(2169,10703685583397416),(2170,8883537143515285),(2171,15143566403226),(2172,960818955081270725652),(2173,10527142423055887),(2174,1182793253124677598222),(2175,5912387943879447048),(2176,4617887830962888745),(2177,4367838971611929250),(2178,34418833624),(2179,4439367629423348886),(2180,171849),(2181,5840788570236004868),(2182,1071859813390835029012),(2183,6777925768231022105),(2184,39217809924),(2185,1127379907709361224751),(2187,39222267941),(2188,9024616474710704),(2189,51304756791),(2190,1182793535769634971710),(2191,1182793642767470853176),(2192,66437848),(2193,8918308121838754),(2194,151333),(2195,34021169300),(2196,17418838702235),(2197,8918925657080994),(2198,3470297994296360726569),(2199,8319001532142788),(2200,33479309520),(2201,6795940444041689148),(2202,6777925769841634857),(2203,1118157804029904973844),(2204,14595962014345),(2205,2364575797764532493865),(2206,34426188917),(2207,17419504551074),(2208,5984586550283639364),(2209,3026854291336740506632),(2210,41757759),(2212,127713),(2213,115401),(2214,11757088458445326),(2215,1211263736361292946569378),(2216,620167079386043755004524706),(2217,27836125838),(2218,27432933513),(2219,13081841052814),(2220,26268052812398),(2221,13483184410629134),(2222,3429363253233670303),(2223,31595798214),(2224,2236207380934359090338),(2225,558200063828146558086152),(2226,4511425704498387076),(2227,33618519735),(2228,27983484602444),(2229,9024341599686328),(2230,26268052810862),(2231,26881102468),(2232,26895258246),(2233,48053902),(2234,27425578628),(2235,27824827527),(2237,30655221957),(2238,29584632516),(2239,605581067610519321735188),(2240,17626208786652),(2241,66437845),(2242,11689678548803661),(2243,30657321157),(2244,1996074744839839255176),(2245,14595961211524),(2246,26268052782135),(2247,23117222473),(2248,3970006381315034244),(2249,6777925766079606313),(2250,3500961729889246852),(2251,917894696594268122326148),(2252,11759150178277961),(2253,28507738309),(2254,7444245411029359130),(2255,16383207118025),(2256,8706511870202504),(2257,29584632453),(2258,16864779538629),(2259,13481672848207382),(2260,2092772303757417028),(2261,11757088458445343),(2262,67224280),(2263,16313948932740),(2264,59093121),(2265,166693),(2266,43646994948),(2267,30120433753),(2268,2253932140246605849777),(2269,34007774903),(2270,13238136269221944),(2272,1921998826287517700668),(2273,13238136269230168),(2274,33473004215),(2275,8883537143507109),(2276,678095970097398053490404372),(2277,8811378329093786),(2278,1097695851433646593772681),(2279,4620604808514072753),(2280,85641),(2281,16383072375950),(2282,14252499361422),(2283,31452649643),(2284,8739766170600012),(2285,26268050945583),(2286,17622441763019),(2287,5858697831980762146),(2288,898987000655481112704143),(2289,8388132652801695),(2290,17626204326588),(2291,3500820990655270020),(2292,26880053894),(2293,3470298135244037990968),(2295,17623922335855),(2296,17415609883332),(2297,17626205113020),(2298,17622442811591),(2300,4511930268806681),(2301,67224269),(2302,1182847685960851025940),(2303,2310249386641485844),(2304,8740314044999705),(2305,4510297602473679514),(2306,4510403155589946010),(2307,17350635616376),(2309,34418833615),(2310,2092772303757417033),(2311,8881876168130585),(2312,17347414390880),(2313,8738252460667415),(2314,8741138678726681),(2315,33344797816),(2316,8740320220344413),(2317,6128138514198729236),(2318,15350127750318),(2320,15417631883318),(2321,34019284100),(2322,4369742692634661),(2323,20075359522853),(2324,11970671011736084),(2325,8213862748890262),(2326,30120407641),(2327,17063668117015),(2328,33333767704),(2329,9023585683083952),(2330,15696548432533),(2331,8914589067859108),(2332,8738527338611258),(2334,29578589844),(2335,14250479009434),(2336,14595404378648),(2337,6697975103970989),(2338,9024618894555309),(2339,29577264788),(2340,34007760532),(2341,25953123987),(2342,13287999485070),(2343,10315903189158404),(2344,49888915),(2345,14040005124632),(2346,25005965882),(2347,25550470798),(2348,1182720738959646817339),(2349,9020487395795103),(2350,27563998868),(2352,27694538374),(2353,1127379907709361221167),(2354,8177439543233672),(2355,3736136272356904068),(2356,2310143833263353912),(2357,2256065247204388920),(2358,15212555105962),(2359,32805857988),(2360,9023448244117647),(2361,1211106722651470253088911),(2362,3735817413582200452),(2363,12393708110520397),(2364,17626193820848),(2365,17075645567670),(2366,67224277),(2367,6203878968185385),(2368,1755833244294187865638),(2370,23099891239),(2371,3392910653373043239),(2372,2254868888900379174564),(2373,32123738283),(2374,17626203261628),(2375,17416687291012),(2376,51167784),(2377,58820136),(2378,4185825808144715817),(2379,8425169088501386),(2380,12528176622616),(2381,31326309001),(2382,31455796395),(2383,9024343484254936),(2385,31058927306),(2386,34022468292),(2387,13449242626260015),(2388,14389802781321),(2389,20149464254540),(2390,31856088719),(2391,14321487269511),(2392,20079519484425),(2393,3320851135188718117),(2396,32123735695),(2397,16865849068186),(2401,58740767),(2402,58801192),(2405,185127),(2406,970295055908914351622),(2410,16448965138063),(2411,16455286217899),(2413,15421268400201),(2416,10351839440555529),(2419,53310672933),(2420,6556271620414504),(2422,605590290314053105261118),(2423,3717733458185305615),(2424,20218434833935),(2426,12674015933009960),(2427,15420864111181),(2430,4475464104235286574),(2431,20492647683599),(2432,32123735686),(2433,32123735689),(2437,6768202486939191),(2438,4367733418490416802),(2439,12806291751487),(2441,13097123768985125),(2443,6597182546201040399),(2447,14177430949903),(2449,17350652920360),(2457,4367733624648847010),(2461,24473325193),(2463,30915776137),(2466,39129734),(2472,4023837646518253609),(2473,4041992640100859950),(2474,4510297602474203802),(2476,25028816324684)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34793,get4 s34793 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34793 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3288ee610b87761b9912644882824718cf22248dad0a3c7661dd98a9094ce6a0a3825252d9062423a1aa5c1508f52d906291e908e2ce96f63979c8a49690b287487461db96426fb9665418d0625c187322e9900a5a8a2364a591ce4949c89418d6a288d92964738e3e7228e5a397961a5bd8ce617dcb565b342530a38e6a69782c680886fe0858eae1dc8eda4a492964a78cfe222910a166825254e8782418864270885f5418c52e6c042532e0869205282aa423825291695e239794c2295842e1b9806e4185c1f2d59c1d708c53a70860c331c8ea1808e1aa57c5a5f80882c657c8ba6402957e095875a1c8821688d929e846859a2d78b620aaa0c26978faa052819e05395e23968d4e54e8972575a13b6ee95b1837c65a3ab91ce4429c8a17d8e5a14e85c5808c2c655f8f46095875a4bb92f21c882163b692924a7895a16695e20aa95122e68146704829a2d7814a053953a5758dc22a2c8ae276428f39a828e5a087222a2877e1539c2357ea4792a2c67e1c894b62bf96a22a297064028eaa3d297275c987466c992964739dc23ba8e5a69e96415c9d00a5c9966680896192a2c67e1c894b62bf89563d98a8a1d18eaa85192964739c223ba9dc319a9619708ce5a3979c225bd4a8b1c8867e5908a7f14c88290a3ce6a0b1955e0a395f2402873219f883e14c95110a3c95684e957e3d1825619f87222e092ee4bc89563aa876687492924a5929e25691ce16695e25448a3e2e691a614c81563968a7e3ba8ee63368a8a0a38b0620a8132704878a49f88a6539953a2b483b60e483be052862683780b27704a8b56c8ce65394a7f2a28a7e2bd82aa46e95b2051814e24fa2a657552530a68e5a49460eb0f884fd705c16e0154e6b39aa21e0b58aee3ab82de5298b7227d8bbe47791ce87c91d642c8722255a0ea52f900a70594b2709a27a88d8f5652760eb3ab94a647791ce87c8722255a22a3968e5e52c8b9a83a61f3190a1f1897d17625a625b2e68a79887ce6a0b582de2bb8b7227f8bbe47591de42c91ce88794be88d949e83d8e5a88a621f47791ce887a22b89a948d887ce5a3978b5652c620f2158a528e461f3896948d876cdca38b61b32288cd585ec76288e60c3402a0c13c2c2660874d6b35a8fa939ace6a3c261476c9a1d23d296a939ac9fe1c8895684e867e2bb8b722ef91d642c82d63aaa4aa3d2a3b66c9874620a852e39a613b19f87221dfa14619f87221dfa139851c54e1b2842616f613b15386ca16f811e0228141848c52e20d4f0b0b58f0983dd00a4805bbb2869bb97e7c73e7055f433aaa3b57b3e2ea6105e6b3d29da327fa239071c26283182ba04581c572cc7468745c930d48cd5418d0620785c3f3d0a23970ec0ba03f495b2228cfe2e08ae23978a562569bbd709c9f6216a0f62ef5c232e691a770891a5256c95a3e35c232c1a0e9707e1a629e53432c19341705cba60808e9e83a5c1304e87368c85c0f3968e5e6de9559702cb0e2858939701c51e1c04b1f2c7a309700c62e3e35bff5b182c65685bef09b87129015be72138a422b447fb2ff8c0e34547db0c182fe18d47d31f687e61f487fa7ea47db1f69f9e1fba0011f6c7da1f19f996f6c93624a8c6a4555bc702c9bc301d80fd6efca362de91b9235caf62e0885a397877b1de88d56eecdc28cf5bb73f19bb384089ad46fc25646f5a232b89a214c5c5ce16f8e4a15a53134c4931601543fb0fe83e20505b971d286e26e55bab1e7a0cd6e9c6aa8465ba32e69b9f09b870a6e6c2020a642a32508892235916287791b20a889a96e1c71a86a80866e15b973aa8b7a39784396e4cb0e2858bc96e2cb8221689c16e1cf5683b86d60fe81416e0ce5a6decb926de5b7f0b494bd6decb0208091a56ddc2261e8a0c56dcc2d25245b6b2dea435071c22207180556d9c2d20b994b56d8c2fe9865b5f0bfa6656d4ceaa9355b4b2bb9c3d04acb3604a48132b788116d1cade87c580b3189809658c2fe6585b431d3a615624c7766245b3f0eaa565086c21a0ac4af39168af16cec6fa9024e3f2bfa21d28eca3a38f5b2b3f89b29400c7264005a272db9a2540bcf4240b5b3334fa52d6cbcafe92050a319f90a10c3c79a87642eb0ba830d359c30235959032c099016cacf4a1d29b273aa8fbd6c8c9d627488ae933522328fa20d270ce5e4888a5504ac12a2705b1f17385be3928ea16c6c27a0ac5b172129b0b2e6a2f9522d48a3fc8fea50a548b50c8ff652250034009b073a38fa16c0c78220a5af74a4888a3e35af30b193016bbc84a214a25d6bacb0e285a1416b8c2c64ba5adf2c08b8629a5adb2129ad72c08b868be5a676999c920e583ae79a5acf3d88b65688ce5e6885087421900e6af5acb2eb9a9d6b1ceaa92c5abf0b582c64bc50871cc80320138c060b59abe080a4463e885aa20f853205090864e25abf2e98032013829a2d8a4463ea5abb2d88fa9699dda27d0837a7b3521393f9a664849e660e79cad6add2e20b794691afc6be2d95ab34458835) (ReplayFast.packedGroup 6 0x4a162f327a89a94a1c2c65688b825628af627e9286565885a3978a5646a8cfe84d925e5c494d14a1c956887517f27e89428d5496f4a1917e25b628f2c3889e285892986bc84e86b627b401a48988ac26e0a6621f08082972e48b028d1829587cca162278b0e8e69c09659c85a659614704c927d84ecdc238960cb3ab864e3ba60b30b18186566829e6d95b1f1738c726c74f933978f91268c6da26886d523cc8f2345602346391a92cad18e2ca5e470a283696b3cc2630788526b35e3703a89fa3398811780cae28bf5c232768dea2735c0304585996e2d19e46a90b245e9b265c5cb2625a55ab1d1a0d946edbc62868179166c0b205d4187061971646e8599499c0ea53851c3026a31546ed1ba0b191c21cc900e6148b0e2e48bd22b5a4163828fa23ea8e5a3cf8b623d5829a0768eaa16a88321d19c026c992924a58cfe47389163b98ce656b51c32e4901e8a58bd256e94ee0418e1633980ea76951bb2e482c64998732614900e6ef88362b58b0e19091ba1d189566fba4160419c026e2956e56b91c256a5b8b33980ea6e29d8a703c85a55e5c0353894ce53791c328d8b7a47052672e495ea407a2969058bd256e95de2778942053889226a918a45a926653b51c30958f4a25091c26c95bef94688796efc732403883d6e2ceaa3d2876688f51bb09b86fe2e9a1aa15d91b96e1c26615a5b0319b8915697e5121705a2304581755c9c72220f57174a08599555ce4e3b2554f0d783620338289530c2c653b42972c0829686199014a0d01e93e52770b1951949bc2862d9525331fa2f546ecf561b686d2445881a3ea50ab04b84113b7c7661dc990535acaa62aa863521ac2c654345fb240a0c9061c18617e42532b894c1083c072317886a45690aa82e41870808ede190820e1ee829e0948b92407a2969058d6a1ca853220d91ba19f8e5e1d18b922f489de3aa81861e082c657495ae54d8f42889418739781060b19c0e55e818653851bb0419db60699fe935ac7ba0a782522e4901e8828a9a2f489de8a582023b7810690586420838baa25591ba397872207e857619f8eaa35a8142328811a1b28f3e1e082c670395d256ba4c654d4d6b3978eaa04182c67038d6a55e8772061c25606151bb76d81fa063a2ea78d4edf1ee829e09491263b744671498465449c72a428d01e6a8508f1df9d12153a3713b7c20e1ee829e0948b92407a4162f4872220f852e3828e16449908e3b7a07a3e1a0b1423c29e06098a678d420f3b38f6608085aa07e87223ec87ba0a782522e481da407a416882883e2a6852e14c908e1a490a2449820e1c0865653d420f196866a0839761449c29e06098a6780508f2558f6642391233918f61423cb922eaa2c9418c0b203d4fb32ff8c1a3a84e6b11387012c7c34e18e4a9f1078ca1187cc7e8c3461b187861a2b4459b1ee829e166495b2e685a6707493f2a78b6517ec7ba0a782522e4901e8a5a41693e87220a6824e24f8642041895a3ab82c635a8b1e14c88361d181872e0818639795d256b8eda3d0894203a929269a91b9061c2163ab9b2e2e08eea496925e0618cfe0aa814e17e4b1f1ee829e094a296407a4fa2e487220a6824e24f864225682c62c74d6b6cb94e26e294d52c7db2e2c78e5e5434b1f3ab97163ba495b1ee829e094901e8a58b922f4a4fa1c8829a093893e19f9b2e277a4160b19c0e556954e906955524fc95620f883214c87468aa893e3d0a1d24a4895a543493f24f866a1c0493f791823a74f45fb574972256a425309481da16685fa2dc8aee2c782de52f900a2e9873235a826e83d8f563968faa35389fe2ef91da45d8cfe25b891624f894252c94ae28f8bae2d94d6b52f87324028aee2dc949e27f8bbe47590b23aa8f4a8eda23a52587468484d5736a815226b440734c84052c7c2de07689fe495820252c45fb076895652d8afe35a865a0848e6a5c1900a2e9873217ea0f63d58e5a3ea9c8a353925a497926e42c91761068d56092874606a8b1e6c945fb0768afe3ab865a08496a21d7a2364a591ce41e910a38f824a17e83965864e6b1968eae076a3fe08096f535ad4b6255968235a97062e98e6a1df8d5539aceaa1cc900a2bf96a23d2867e5c94d6b52d81da08096f63aa9dc28ff459b0b585991abc9e693b459b1ab825235a82c657c900a2e98732166826e83d8f563ea859269286d1166c216076957e1d682563d2a2364a4929e0808cfe166a45a57882aa2de9bbe053814a90d893e575a13a54e4d6b0768b820b18eda4a48cfe080a45a53095e11abc2d61ab4d571bf826e4028f566e18d69354dc023ba4ca304781411abc2520b1955e07686ae55f86fe1df8202153a37691695e21b295f22de94c246790b287495121dd83e254e46af4bb92f207682561d98f4a6c9929233f8722080a45a5788b7a2569bbe245a43657c894239695b24028ba63ec95d6286889e49d420f3d08eaa2e0820e2bf8a3639794c28ff9a224678cfe1ab866a3558d5242c91b249792828748fba)) (q (ReplayFast.packedGroup 6 0x42c9cda2a38fb918cc6863af86319b3cb929b366db1e188319b5d01e53f61231e4a1219b4d01e8fd66cf0a6a6cb07e81c59b1c79220a654f36a8942269a54d83bc27a83b66c33638ffa5fd66bf2778bd183bc79e83b66bb03483659adc22683161533d5826e854a1119abcf561c58fa99a7c2260ad64ff1d8a4fd9a6c40a1e0840d87de1f648b669724781055e7c4d632f98492afca422918b4e2d48abd499d266038979d499d26656b669331a888597fcd2297f503725788ca2194e67294a21640d8e659a3caaa183a6810f6cd220f6668732fa681608c9226086683043836a0338ad1182e15e88844cb13184ca182548b522a67b50894863fb947d99ce67299e98f63fb98bd99ecff23fa98c199cd8fe63e8ff663163d365f89ee668511728da2c532dc0368f4460b1828f061a3a66e32d8dfe445850193dd5f23f495ed908cfde3f4a421009c03600980f532dc60a3c1a6721a3860a3c18cb699ea4f62478c02345667b2068e2999cc60a3c188161a3666f18483f1431c92204143d743190de004c34200483d58bccb0e2f148db53aa2f25f682da5e58b9223697c699ad01e905647f1e4a47d236e2f25f688da8a597a5236d4ea0b697960b1961e72a976a3ac82122be80e622489ee99a91b246d91624a588da99b97d221697b604f870199bd4ea0b697960b1961e72a976a8bc97da6e8a4fa5de8fce88d666b53a82da5e5a2f25f68a364a097d18bcc2de53a4bd74078bd5461c0b2930475b25088928bc918645d8759999cf765f85b730b69b71998c1c2078665f0de839e7bf5b676d994a20b59599996dd5e233a055995c8a224c66530138032050402f012802e050664f00e804605f57fb1e097f9992c10e0da8cbe24c66433f5970998ec3367ce475b21689690aae10226c425709582161d682a921ccba221c663730e8c9e2348cf198ccc42299886645390b598ac0ea27e80155f9d01e5f9501b0988b9a08090195f9e3f65f956275ff82d65894d43350840d988ce8e8e75a4b1cc826e692661b2ec82628e3661719f8831129c33612966132c48bd5983c9ca27488ae05d660b02a846a0d065f779d9e9a0e29e5597cc2620ae61132e9871b3d5871a3ea580714a8f2e38857fb14986fa20a57f71ce9b0526dcfc684089b55fcc8ce21957ef1ac97295f9cafe5fc8b925f9a24286e90062c097ee90597fa21680e65fd8b7a1ad57e75f997fa93e901e5fac2da2f357e76018afe39797e62f3901e53fa4162f497ee5fd89de216a372039889284457e76018fd23978ae20b49b9658997ea1a9a0ca5f961a30b694f1351cd4610245bf16f85c5832e0ca60ee1a240b413709b813604f9839979cffa43d65c73f98fd666d65c33f5a5c596ce5b23fca5c1914c03e012817504acb5e04a580b2c598096dacada91442732b79b69086c27208650ab35190a95c4caf65c448bf08488bd2c8c9ee2c86227278a225931ceb293148e32b788e11adc9e21ad65d704180098b5caa28b565cb053814a63a4dc737189d9971cfe666150971c69095970cfe6670579f039979d3e5cf423e565bf3a3920196ecfd656865b33f599c1969c65249865a32dd8b6e686659f010804e21381762736593405868a20b65671e5a566333466319986625366397343a395963c08a88a65833978f8d8e5cd0630c638f290a39516fe38e16f657f27c997595ecd8a289899595bc66655163a7251a3a595ac9466ee63ab251a3a9705c98625e89c9058c16270565670d48509950d14e47f5dfb0649df93c2c1f23c24a0b2518a0a8cf4d832eba54694b487328489469518bae227a2be94b8d8221ca0e194bcc328429c71944ca1285d5ecb7639eca0de9f3d409d026297650722a8ad193fcf4a88f4bef1e58bed935cc7645564cf193866655764bf44e90c5922c1865ec42a321682a188fceaa88f5c0f70395716d8ccca6d8648306195a58e6c54e8e664770e1a5c190fc3060c086c990dc89227888d9904c0c60da507f092907e87f640b4a591ce3b96407874a3ef19b82518f5c7461b78829200c0ca20063273a0a2cd354ceaa3d089c215f895e354626b2b8a3d5659caf68c9595f2b88e5e89a59576559966657513339791318f6cb8a28a8bc98edcb9286b639b1e58705046c11a254639303181751c1c7069215baf2169bae8cc637f55d89e255b6333278a331094cb7e094637744e90ad15fcaee15f60233708e21150c7721505baf8089bad8dcc85a6eb6357250a2f18d1c7120a65baf2b88b7a295571746791aa42c917a5c58fbd6a1dbae6d381a26a1622b1098ca186bc70a88a60b331d88794a1e1ae24c4187061928682c6307052a3058c8ce9a39f8c314a1c2d24a163070539531897c942053a2f14a1c2c64a1a322564a306565a25e86e9589897cb7a27a8942216917e89791858c8c2c64a1895686e9006287958a4a389fa565885a8cda09d8c1e3064a163172e4a30f401a415285cb0e2858bc54a1c2d24a1630b35189518bfc9ea46462fb2159ad54a1e296) (ReplayFast.packedGroup 6 0x62080e2194a5a62bf9112106824a076a1a92eecfce071872620fa6222ee5e273a39e2548fd23e7979edb0b794f548fde5e48f9dca0718fce1e3872620c5e5f48f981672a9641789e39e20f5dcf0b59dcb0b794915fcc0665fc5be7010805208b9be5701c2c659058a77c383a27b758037b89dde1209f49589c3a27974f9f13b9a75072c60669d41c73f381ca2f681c5072c1ca2f38fe654481ca2f3847207187023f38f9e4e1938a3a38a7289f873e61e8b163e8985a36280ee6199bee216810670189fa73a8e0a75e4f9f07282e22f34b970889841101e54a3a28b96946a2a10a8c6fe68e41cb1a281c70a88f9e0718406072879259082c69e441cb0a88fce10181c69e2852e93c41c70a88f9e071921a59041c71c08f9e5f985160a8a7a260583360729882339985a3b5938a4e184063368fce9e28ba61cca49202181c6205a7a688c9efa7b380ce0d74f9f0a88bbb0b7a791101c2a29de41cb0a8a77a0a881ca4e28fde4e441cb9f382a21cc8ba69e1a7a29e3a77e1c08fce2ee97e69ef83363e79626205a1aa9e9a0f63e88fa660ba43a1ed8d7e36284062d48f4e8959dce0728e2e69d9f1e7c1869e7b656277cda6766cd9d6a0639e253e7c7323e78dfa3858fa29e988353e7c56e5f998823aa87322e98f9e9e988367cc8dfe06781aa3ea9dca7298b629b882993e7e3ca3e88fa63e78d8a3cf8b5a3d3a256619a396951985a889986d2eee7ce0a887322e9a7869e8a78e9df87023f38bba83d8fa23e98f9e35f8d8a2d48b463cf8b5a3d3a2568ec96261d188161ed98020cd98a637ea3969518fde3ac9872889985d629d8a6773cdd67b38aaa2b28ace5538cd5629cfce38b9a767cf56271cc8ba63f38fa62d8829a0218fa235fa2562d68d8a1c0883607181423828dfe589a7ca00d811695183360d798a67734bbb9f382a21cc8ba69e8a78e9df8fce9e9883616a829a9248b625898faa1db8e0a37f8bba82567a716aa1ab86aa4921ed5f3f2ee9f3d9dfe7ce1cc8fce14b88361e482a29e4a77e0b1a7a59f3c2a29e267cb9e996459f1c3626cd835e305802284167879e1938d68ec52e68e67c3286a33d9efc7461db883614b97e59e3e78e60567bb53d821652467939e495119edcc663a8a4333048d150a8e7a20a891171ee868d0a8e7a22f387224458fce2e48bd2277a35a2b58aaa852a4fa9b4a66a7b382a258a82c653d42a31c0a43261f985658f8eae0a864331c08a3690c8eae9ed95020a894919edceae1c0821203882c68b142a333982a18b1d63258e8ce68b15ecf0989ece021829990cd516622a432617986a61c80ee9ecc85a1ad51172f38fce8d68aaa44595169b4a7ae9e651173f38bce8d68aaa9e8911653da6d29eb82c658a51173f38b922f489de2f3a35a2b58aaa852a4fa1c08eae9b4a30e9eba7b233982a2524963e58e821203b91150a8c86a28d82c654182a254267b354082c658c67af92481fa7b367ab216810675f66ef2dea6ed9e8c67e9e867a73f796419e8e7a23f88bcd9e8d51619f97e961dcfd261d679f277a7819e6c2c659167970b795159e4cfde545678f3f798199e2e78a3f78fd2621678b6208fd662267873f793859dfe77e62067832e48bd111ccfda11c58033f798019dfc2ce591677b2f3a7773f88fe662067730b695159dbe60e060676b5d5973a3fc974d9d9c98217e67632738dc99d7cc6a8bd675b4728cf9980cc9e0e480aa1209069966c4c298065972b48612791508b3279089299cc9233c91fa47d8486299508b33ca59642262174718dad868ca0a0504e6301ba215132cde6132450f02d80f5132c4ca1434cf70df8c9e02aa5992fac90603e454b070854916bcc5a23383ae86890a642b85ae4728e622fa8cf52d5c08e2208b56455675732790699d4c0828d7674f2b18f25950e54233e674b0a090d59d1ca5201b90430708e3a41066af363a6ad8d9e3660ba67438788ad19cfc89227b89b187ecdaa87e49b736a889225089b59cec3360f0527b3978eaa49e673702c91a18b3cf4e8b367334038bd19cbcdaa3f2641b2bd8e5e9064d3b080a169254cd3a254654f2dc89e695366cf09886fe1e1a6cd9cac76236a8f4a3f267272c58935580c7621dd96019c8d74e0b794c59c7c3060bf86295fccc425fc40133298d2612180119c6df6e7c784827845e639c69e620e59ec99c6c30a0eb9ec941ad06a0d05f8b3f88eaa3f15ccf7e288ce73367178219f7a1219f2d3ffcb7e3978ffd129c51612967138ca84de928670f03184d60d7404b00f804a05f5e032de9e018d1c26e8d1670b0639cf579fda2e5014b6779f9ee5046c11a2d948b723d80be22d61a3316a5615ffc2fe0c085015f9d7e65ff50831e690815f9d4f286898020b697e62f361a386888262f3670719480e2092670306198d99bfdf1a0dd9ea99bee36a21966f759982c654e66f314c97fd8fbe3ee8c666ef27e88e321688e18f9cd7e8f966eb36ca33d0d1c0620d1a6e7892a0b99b8c07a41866df11b8dad736e1de))) (q (q (ReplayFast.packedGroup 6 0x2309472615946e2ed8fd2061a6d251148c3230946a40380428d68aaa60d8a5b83198421e4a4c1230d85651b830a4f68eae4fb8aee421932a3d2875e3f78fbe4a492964a78cfe473907a042985e5188a362db9a26277a4920768a5e29692e2196821238f91b633688c28839435617d08640693290c2d85e19f884a4b887226b5946261d94720c2988740788310c2d85651b8afe1d18fd20c2a40561ddcaa60d585f72a9abe4ca58572099ab560dd0864ca581f2d48b462b457473478c52356a15e9584b3f2cf9ab95c9c6fe1b25533361a20554ac4be6124bc72e38bc544ed13a43754c730f88ce398442b10584290abc15e0ab8b9299a507f1138dce48442af098815e40782ae0ac8aaa8d648131698f25203dce21d6c19a71242af057901e9e794c61e482ae051815e407880e190a4fa8fd94fe1e387462098b928d69ece0a6875a2b5859e0769a7a54c86aa54a881262598ca639974a0848ce641f4813204a40663448134ae8812339974554cd8de635a406638552b63398f263a8ade4ae54c7057901e8fd8b928d68aaa44987227b34823045882293052bb224885a250a43688489a91d6d52a54b953654c8b7a1d64b9f28d8a972248a9690d46ab1aa94c6039973d1aac0e203a9529057c7861e4815e62a87921e1985d057c7225c9878e1e487462e7981e60382de55092be4ae953e9188f4a2dd8aee88e89f228089fe54c952a54ba0f292e815e05a86a9607c78e1e4874662698f654e981e63e4b9f40297261e482622e98b9e9bc883e1679a7a5f94b9f92481da1e387921d1901a60d8f4a3ac82de54f95362bb8fde6c98b6e88e929227c89fe33f953254b8b9e29657276159725618c2de550585f0b79521615c7221e482de40594f214c963960dc2de5474407101884a9525827405868a789572740587929bc868a5c9581f2bf865a3f4927a40698ed101cb0a101580f3f78fd663f423f08fa405592cfd249e505f0bb8ca641756477208386796563b1a2883d58ad62a790824671b562b08f823a7475397051984149ddb366104bd71bda4b5283d29a463a33126dd8522aa970d095c1e640181e609589b62f398522aaa3f69eb49b71608a0e0b695160b689b5283cb8e8828aaa0b692b64ac8262610815a0599ba5095c1e649d9b722f3900e8d68ad62a68b8e2f485820718baa4e5951652494f69ee8eae2f58a0e854950a53e814e09553972f489de8d68ad693e81c622e80e60b1964658f962a3ab8a36084a66a8b1870149dc1e649d963a592980e2f3900e4e5580f58e829e6dc564b58e82ca2f3900e1cc878a985563b2e39b7607194922bea2422c0963e401a30e8fd963a58d9633039951b2dea7b14e6c3767e8537b39fa2cd49dc1e649d937a16095154ded37a2f3900e72a94924e5e3f62f5537b40189b72ed97e61d48eaa2e3802a86e95028c3a3f6542950605489b549dc2da079937a2f3900e19fa29607185829e680e600a8702041866a74f41e7079981e49d964a546937b72a97e9079d51a07982c659241e754682124e6939600a9632621937a071988a2bd865a0b680e62f38b92098a6ce1c898360a6a23607681e558cc2de546537b2098bce0b695194ddcb0a85a527328b83cd071e29654081c65fa508f892a561071e6d60714bd72ed802a541882606195152e2c67e1bd908d071c1c65404b232878bd50c2c23e49e41c7209985e2e493764de802a0b1963272aa6ce603982688d92964739c8a406872239698563979862614900e3e88aaa2f489867b3402b3f3802a2c881c60c28b8e3f88bce79794fe28a95028828aaa1cc9ece0b192710c2cb22071802a3f38fd253f9861071c1c600a8fce2e48bd20c2a20a2aa8b223f88bce8fda41661d87327b382c658e430b00a8a1e54241c72c8802a2ed81c63f38b927c1830a2e28fd23f88eaa5468bce79787326ef883214b8e0a1d197e63ea8f3e8895f0700a8b923f3a6bd0c2c2c62c8830a462916a86687010c2c8922c8802a2ed81c60c28fd23f8964a2f39bbe9b4852e58d97e626ccdaa8cc430b3f3802a2e4a20a2aa984205189b22c8802a2ed81c63f38fe236a8bce0c297e545bced68d44b8b00a95062e28a2a7974b2345b95160b6916e00a8fce53f985e00a8bb63f381c62c88bce0c297e645ba6d261a89fa7c18aaa5c398323d28b9272aa416606a4c661c5f333ac876e8894b2345b96460b19515095cb220955f078d88029797c02a3f38bd149ce1ba58c516f45b80291decade21689e222487792e7c8562e7a3e1352cb3a3524bbb3ae8d023cd483b1e2a67d00acbba00a82de20e523f084a5a520ecfd654644737379c9e0dc9c7d00ad5127018bba544a78a1c0802a29ca36d00ac47200a8bcd0c2c52e1e4883900adcaa605865208481c63f387229b6a12220f97e6144a5a6444910e038841a432824a9ce81da0c2931692e80292eed23e2ee8bce4e293869dd81c649c523f2ee8fe62f34bbb48f85d20718fce1c9883e20c8bba544821214ba6221c097e6) (ReplayFast.packedGroup 6 0x5f900201380420428a864fd878609e82ba05f8a5a13393dd400c7861a9938a3058042149836a83a4fbb0ed83aa71e4a874ce8a5a04282ce01380424d6817a4eb8a8636882ce27c82d64c9933e3f58f422694a8740082d63d08fd627c93264c689a636a930e994852a4fe49a72dc89422699cda3ee91d62a18bbd4fec3e214187824fe53af04282d64c68ffa96f53a74eb885a4e953fb0b9931d4f7c6f6964535b296935a4f5c2de0b992d14d8cb1624c535b4b5804e01087861bfa4ae4c8817d4d5c532964533b0b7813e4ad5323405a1214b5c10a3efc2de4b24d9b3f98fd650c4a5b04293fa29692d61e08fbe09b92fa0138042366817a83193072aa901e8d652d7296810a4fe826e4be804e010817e366e49a4ce4a5b4be82da50a410b0428d9a2968fbf51f82de4be4a5b0428d9a4be810a3668a5a4ce48c339794750c2ceaa0c247331d7a2390c2caee3d28fde85e410b0c28d9a0b3804e010810a0a78732230817a9b480320138fbe14c81413efcc164078b923098bd22778c066b68ea224aa6d23458b6a6b88fbe0b192d53efcce66bc8e5e7f8819a78b4b6b4d593624d6a41a4dc48c36af81091ccc10a4218309057c1da08092564cb410b042830a36692aa3ef92aa2128c16301892a6b6a6d24c8932e4c980e64c18d16339a7a9042c30a36686920b38a4201380422ec826272a8a5a1cc815e14b817e610a5f22aa82ae6c59ace2e88109057c72272a82622ec86922909ace3d28b6a2e68ba2916810a057882a20d86423f38eaa23093e6521945e1d7a5d9230c8c24f894761d79279230d45a1d793de23093d5516ceaa49ea23a279944d042cf4a51c8eaa3f4a72a1d892964a791ce042945a4f8a54e4f5545b916945a1ab92f275b9475516d2de5169c8951ccf4a4f99486517875e3f7a54d1cccc1e0c2900a1cca1221a4804e1048ba6924884a00c885251ca5f20aba446609a57a994853220f85a211358270c287324028032013a4463e8a1220108c1672a836e3078dca9248a5a36682ce03e85ba609a52636a9a65609cc163018d1551cc04e010817d296c30a010901e296a35944cdace6148a5b2aa8a593efc2de4cd430b3ef830a51c892a46f462f18b913151acb06937492b212803221380422c38a2e24a462f18ba2693efc30a51a8fbe60953973979db53efd3964018b9230986923078f629868fbd4e5e3f636682ce0b688922ed92de4be89ee2508fe26ca81864a692aa463a35a26a8aaa4e5533b0b1933960dc74a3ff58270c282da4b552af4b892ad51ad46a51cc2e60c2545b396884a5168e5e513946f080a25951ac30a46fc2da4bc430b36682ce21280323058c06010942a4d4830a3f391be50180fe34589ee33980ea7639d7e51a9a8a508546b28aa4fa68b492b03d892946fc30a366942a6a28fd2508a1ba50c430b4fb91be2ec9352366942a1a4884a2908c1630182622e4a2966b3a2425018d160c290062c08ce668ba0a146fd1be4c754632c19b15511ce5e506543764085ba6b753ef50d94214d7c2260af52e303980e24d5500f13c817d400c2d64cf4d9b40392e24fb935e4c092de4008d9a4ad535f0b7935d403d35e4fb900e0b792dd403d00e4d79abe30986923078f663d88ba298682de4aa52e34d792e250d53ef4d792e24fb94370b792d14fbc68a25582ce4d789f2403803201090164ed93ee3ca80f63448a320b793024ab92d63f580ea76753ef4d793b63968e964fb82de2dc93024ba92d63f594132b69c254fbc84a00c884e0108b163448bf14f6c71e6a853b71c998254d7d00e30986924b894221a280521c893b672a856a4f8935e40588314d7c2ce307804e30580420ab87920548daa372817e0db935d4edd00e68c535f77d9dfe1769dd14cac2d6508500f4b8932a2098692403931d4cad2e220991bf0b192d145cc2c64b749672e08a362168ade46f917246789663dd8a554b8d2e23efc2d23ef52e30b982da1a492f2403cbb22908b9209885826b34fbf0b692a938fc2128d3a235265c84a2148ba22654d532ea8b9209ba38d0b3c2ce50482da4b845e32169d890c2ca2a6a542cf0b394722e9830a0b394723d5a61a60d440b2ea9a9d0b3d85651b85e251a840a19082ce5188e5e35481da6d24d5310286420b3985651b9462178946a0c286fe09b829a2e89446230ce5e2dd8fea2bb8d510b3c5e251a830a6c592e22aa82ce5c39329102c30a6e885e251a985651b830a1bf826e2dd8fea2bb840a076829a2e894463d08eaa99489fe14c834a88e440b615946e5188e5e178946a6da919e42c92563d98c263018ea20c286fe3fa8c1e0138042901a2b21d1882a14b85324ed817e102819e1239dd9178cf660c2985651b884a3098c061bf8b9291e81da87a8eaa3f49ade518a3fe90186421d198850c2c5e24ca901a0c245e34b88e3e0b394690c2c8c251c985651b94623978c263018ea20c293da014856a4b8803230580424d7836a03d80e27459cb617883360b19d724ed87924ca4e3f)) (q (ReplayFast.packedGroup 6 0x24fca9a24f53af0de93a7329a5e292f8dad4e6c32617053433b393414d6c04201381754d0d32e3f78fd266f533f2b797214cec85a686532f3f98fe23f69a1d4cac9fa75e5327661885a66d434732983454c7c8ba8d7531b0ba8a5a81353130f486bf1b086bd4c3cec287052df2318b8919cde0e7da9f1a19c9ea94afd2de4af50bf2dd8aee42f91714c2ce5e8dc52df014884e2148a1e2728da2301a1568c583ce4f293ce4ef8eaa3f48f4245c8ae23978b7e4a4929633f888a4738a563e38ee63538cda428a1f24e952bf4f182de4af4587161a221403c11626f80c640352d72b3a68d4aac06698c49c32df89c12e2c0722e244073fe8405315cc569d1477b2de87794a9c6fe9b65037313903549ed3427e74c5f2dc941121bcc5e21b41cb13b81c946dc94a9ba4e633158e6145ccfd28ac513313897ed3efc8523ef412b2d381291bcc44a1bc412f04ba309351c12e35150a36bb8051425c51a2f350935ffa565421c21283750272b89025270cae227050032909acd3efe59e0144bef3b18bed3bacb8e89e45431d58541256c202256486f01c886d3b2e1029cf483b32f883a0fc4e671f7a1e5354cba22e691552e2cc5e92782e92dac0ba9664a7b1e982ae1ed4a6f02385b2263a4ca8d744f313ca571296cc5282e4a3b1178112062492b4839216860a15a062800688848c37a6839679544730e1838211c48973158e65133c4ce225a11e0ed83b272b48971339c9e7b783ba7c344cf13388960e1838a74b48971339cde0e59fa1133c3820e4838e73c442f133842e97d83820e49e89133c4ce629839a0ea9ef1133de5679483b6799442f0dc837e4e6440b314a5610f4c4e696a42cf5bd970639797010a7d6c65ae8e5e5b0415f1188d261a783d1042c8c2521405305780520429abd05ec186514410b014829e1338ece0428c26305840a3019ada3a88b922e28eca2ea9be62c3a47a0b38032013804203e817a25589ea0508d160da8b6a14c9002168921105ec0529b49171057c40a014829e1338ece0b38c260138c06010815e10b94325089ada3a8941a3978fd2061817a503814e28a9e2a24a89ee5014843363a1111c4cb8e3d5871689e440b01482d210280524219329102c40a042442f0b48051042c05204282c64b2415f0b58053042842e014815e4fd8b920988bb22909ace1c48aaa8904713042842e29080522ec826205793f62e49ace4018052098810a057842e4fd8b922908bb26b384ce4b287124fa86663f8a61a3cfa0c61d19b264a591ce2bf8eaa3ba8e5a1cf8032013a4463e84713014810a057842e4fd8b920988bb2290804244c442f05780522ec84ce1c492f26a794862969caa5c393e22aa8eae1969b1651d842e07686f73f4a3fd10bc15e1c484ce0148bb26a78a5a5c38aaa6c5947672a93e21bf87861ee94864bc92a604282ce210a47a92e95fa514853a3f48e5e1968afe6d48da63d08b7e28d8eae89a89c2496925e21786f6222889610b8a3a8534a5b1c4815e0148bb26a7948613392f22bf8ece508a67a1998a5a4f88eae29b8a7a51d8a8760ea26929ecbb26a794862128b9a29e8e5a8324a6f4bc93e23ab94221998ece99e9486076a3fe080947529ac0e21459d01296c6a6014471301486a61c448bf3979b511c4c712133805229a8aaa09e8a868f68ece2128c2630180428d6892a6c58fce40794063a8941a4b494324f49a2e6f08e5e22f9d851c4c4ce1c48ece445471313380520b38a6a2aa87128d68e1a85047136b6a3da09e8a8600c804e2e48bca28b81426cb8fe28d1871207687d21d1879e29682da4b0a3ee4ba4a6b014804e0109baa05f9b19296d30251e93e64f38eaa5108a360848daa22491b64a59f89057c0524f5810a0578fbd1bdceae08491b11abca6a16e8a6d057c78692b86a6057804e010817e133852e00c804203e8ece3058c061bd882a0da8d16948921215c870686f415f0b7815e4b584ce2ec86ae4ba8e5e6a79301057d4624b587860578bb213382ce00c9caa1bf9a9e0b793024ba92c22dd8eae29692de279925615f81da190a47a20a8a9e9364a5b2ec9a9e4c0a4ba07689f249546af396884a51a42e336a87523f1415f3f784cd014c4ce296810a4c682ce0148032010804e4cd92aa0b8933e1ab931227c8d52057a1ad354cb763fa8aee2ef91d642c854e1c29cb257e46af2dd8fea2bb89f22ef91de473884a7669c8a4cb8e5a51b42e34cd82e227789e66a593250b8d2aa4cd86ae40282e24c746af4cd8aee3f7a1124258d4e4c989422dc90921ab4a5b042931a296840a4cf4a5b6b684ce296931e042931a0b3932e3978ae23fb8032014804e0108d523cf90a2934927a36a874e4c393128e69309428c6664aa4a5b2ea810a4c684ce6b686fe2e49a9e4cba47a4cf8ae2076a4063aa8fd21d1a3fa1909885133ca5a13350031be90a12a1cbaa2148a422e39a99133ca8668c8a8629692f20b684cd296e29229644cf296a2922a194222a1810a4fd878609e804e01082ba) (ReplayFast.packedGroup 6 0x5e8614f961810675782c6847c0ea56c60e783ea0e5091c816041a01a0919d5d840d61a5a0966699da27583dc19a052a6f27f160f30b1a0e96dad6e26da96f96eadbaa5a760eb563818656760e754b818654f48331a18831365c456117846236560df837818690b60df0b195c5832d4aa52c885a52960a35b5885a5bf5fe30b1958d7e9c19a7885fa30419f9f7f181a6757505342a90511f0c7c25ac5f8b0e19e6d7cfc76e8c65f0f03980e25e05f070399d8d7bcd29644292617b3c7621db99051cbc72e4029aa16edcdaa27a81526ed5e9b28783cd154c5321544d978218d9678849e77389fb22329fad160c52a16047171c58d8e839460b09e8609193c64e95b49a727989a518bcb7e18b5b23329a6dd225c06e225539b6a79b211cec73a4e65e8b30ea6b1532c7ba53250bf3fa90bd592cae259252d72ad92d5736c39698d58e72139cd9609c0626094f5b3d698e540dc06640d51b7023a7652d0ca1a46d412b2d08129132e66e1325e6790fa6c918bcfee18b4a670e58a65692cf566925e630bfa7c533dcc4633d5e5f124a62d794c0da7985e43278a41978bc3029c45e2b19386665265dff3b19dfd789cf5a8c95dff2b18ec28b0566b267849e4e94a0f972966a05496ed0b8cdaa28382e177dc55a84558d736a98d5776cbae3b1a505679c9426795cdb3018c26736472721388521c95dd38958ee9679c9e28a6464b19299e5766e5c63f69a15761c4da37259f736a99f575fcdf281a4f333af86823cc58e3638992a0cd97b9649e53a5c858db63699260cd97b15d9c9ce014464b192865e5d9431f3af86820c752bb2b789e24ae539b3a6939975cc7fe8004ebb3ae8eb654c564f1d4964d75bc7521d39899745c74e1d29905736cf2e214a3c60145cb3147851a5d35caf8169eaa0df9f19709c5128f75c0f2aa8ace3c95be73448b1666a5bbf1d4874a62a5b4f3f68fe664f58930cd9b4e5539edd593c7ba1d398925935bb30a286356ead69221696950a2cad20a2a6b9451d1462975b6b21696d16d1c8922789b451f3e0421f3a01967ec51a1479751478ddde4789f4967dc15212959e7679955d67ce37e55c59e719194e5177df9a7ea85de7b859c709d816a01547133d98712095598f36a89ea6ec9171656c9ee66759233f89a11635c1529cf56db0dc9ea9570c8a237244fb0f88bb28ab850613e8aaa2b38dbe9a0544f2d68b5e1b4544b1fe840d3b2e72a36a81523b253573f98fde66c49b734f8cc6372472727680511c7c71e4d545833648e210aac2aa67c82de57042ab0aa9baa407998d0aac7260aa99fa26d998e3f4858126dc7260aa99fa3fb8bda67d47276ef96da0aa99fa513944a53f99c66ea998e3d08b928d69caa9b3a4162f48aaa648995a67989de831875e22498ca0ab458320999f50aac2aa6ef96d90aac5825709be686e99c64018eaa2e389b66daa66a65689de67988921c9a122635a72a36a81520aa5be70b6998d6efc2c6570458316099f56eac2da5705b731d1a6b56dacb8e9cc5b6713a98496d4c37e727412f04b86bd1abe1a61ab486f8d9886d6d2dd5e7af83ae81e5b2f16d8fa16c6c2260ac5b172368fe26b35af396e95996bbe5c666b5ae75e68fd65e45ae33f98fe263d5adf3f993656b3d7963f797916b2cc0290c4c3f30f8ed641a5abf7dd847a7755abb32fa4116addab67a79e920ec9c956addab674f839a7405ab70e99fa56a7c84e21489ca0144d4304786ee3508fa93b7cede5a0875e5a85a9b2a8a74d4cfcb7a4cf5a970c08f2e5ca5a7b703956d68bce2a32c8e313cbcdc20148f2d0a3da2e0a387625995a5b11a9ed531ecc6e31ea4e168bc28e5a85a2b8caa105672cd0216d58f32fea18963ac0e6582573709b8f569aa5603580a5d15ccd75a5cc875e5cd575b1d8876e5d658e71578e55633d8ce0e983b27a258cf7e8839e7a658cb054a1f9629cb7e3d08fda1998eaa397a26689a58976d998960b782c65af58970b69b65532d75e532865e1919561622cba61c3588708987a28cb5877098a1e28bb9ba5617cab283f9245615ca1e855585313980b226f983b049817d5d7d75e53494ca53a575f60e975e196979560ec64a5329769609cc460eba0b95ffd9723f999c95fbc0c28654af32bca45a2b68ae657b5723113802951edb367885473327a1f551bdd5a7578f7675446a381086a27fc546b0bf830213f46a31a89f79517d45e728506b02a8c9e11a9069517d45e7c74d973659f2d518c4821249f25517c3ae796545b6b28051182c79e8cb423b314860a35741ef08e81ed0cfc46e0cf5443241a2714fac3022918a424fa54136b483a26f553fb4fe83a20e79a594feda2a0ee9ae54facd3287153d70e293d54f9c61615153df316a221175c60613a9b35151ccca13b836d0cfcca60cf42f7175869615182f54f5cc9e9824083020a4d54f4cc460df8c9e33c53cf22e81054d0c46e91d532f4d0932e96c99b94aac8ce4aa43ef01d80ba0fb53cb14c80294f1c91e6f053bf23397a5)))) (q (q (q (ReplayFast.packedGroup 6 0x1c7ced231b808a0be811628c8de2050899a8218d1e4119f2e32f80c66ae8d166d98f0a1c7868201587ce4d450474d0a4be6c844fb757815a13e94653dbca329388ed30649e2132bc1ae81a44fb13ea08131ec08e2a744fb7af8c5275784fa81a90461028c7a42690ae46d808e4719242472a07a2a79f7a3b488ba32b4ed381a8bb68618a328228df2266a0d68218b763db8c9297aa0d233b8aea1238ed288e50473859b4932be5ea37ca08531ee05681a9d5e31482ea42b91ca31e40f30b780f131ece1637ca07a82188ce97a44fb7af9d5e6fd9bfa2778c7a815808e13e9b4a0de83a69d7890a23a9f2e8069bda32f92d648886125539e4614a904513ec08e3149d5e10290ae49089fe2a784fa3574c7b7af8c5275780628da9035210c45e1159e2213c9f2d20cc8c6219482301fa2dd13ecd227de43df31da2f50a2cf069a0415b13e8b92056a14a0419d5e0a288220f79fc61c0839e0ee9ebe863a0790f7c3de382a7810f7c8221148b9285281067578692820870220c9f2e12f84ba13084aa78886ca8219f7a0448d1e0f790de4908842858995281594368229266294858a79348437af9b4a3148e169d78d5e81a895e81548330de83967afa19281e482314a88410a2c4fa2e4a14a0419d5e20c88227f1828a1c048232e4a14a0419d5e14da66a208818e788428b6fd9bfa0e783860ec83ba7af9f2e806a07a15b8cbe31b860e1848d162c4828920cc15a13e883221048972e4a14a287a4e231ea61268b8d15210dfc62e4a14a59648331108b92852810620c841e10d9d5e7af9b4a0de83a67cba01a15b85f244d483310784368209f7a14c8b92852810675786927af840a426a1820f68112788a12a2f4a41622581821a99fa11f0dd5e05081920459e211c1df2e34793a5192e15652944fb20c815a1a988320569bf6192a1221c184fa60f47071e7a0426fd84fa1d3981513ec52a1e7a43e6398706156813a8ca84f9192c832056864a1e192a62f5a5f214ca0ca8ae857686b8b3693688220459b329f0464b192990e62fa18a5e49e220cd81528329f2e6689a76695464b0569fa272c9fc614d884272c9bf66fea0ca1928b165539f2e75b880a44f90b21f08cae0cd902e5f74caf0b6955d20cc83205640af32b80ae0d04d674f59f2d20cd1ba20c852e6254833625a6f6359947a1df8832837547b9bd8d6683d9e220b1a1c5359cd661dfa615359d61a5a0a1020cd9d5e7cb818e51e424766499ae216997d056c246098815a8d6a7822e4a2962aa8b02287829a83198428cd80868b79d5e35984c65194d670a680868b79d5e93080c67cb9466757a0563858df2359a07a8219f7a9968c4229954670699fc5225dd5e14c8e1610d9f0e6d294d1151c9e2519415b09185466dd854611482462259fc60569d168109ba605c84f613784ea8219f7a8549f2d6e9de222258f970669fc5056c8967f1a12209899925079422653990e1d7a236066a0424a4929a788888a463815a05c816613d9ba666881b206999be679a06a7578b823e5997e353891e38861533498ca614781b206983d681a9d5e4728a3222e8906247a05681e8c4297a489714b852a22584c68109d1660f489714a852e1149e2260f9d167e8864a810a01a12e9f2e225a0cb87081067579ecf038a151225cece22e8d1281e8cf67afa16216985a215ca0568229e4e7fc8e3a225583f5e4959a0389d5e365c0264404bdf02c80769308a1a8b745470918d961519bbe2f782da571957e3d29ece60fa1c17b3c1468799ece57545472f7854672a999265387623d2959a85a983e832616b05199a28799ecf6ed8a8e87e583f286a06a06aa7367574d97091a2e61514bdf1519caa1f045477b3a16a7f188360ab8d967de854660f83d2388a0862f7a195151de22151984185adece14ca16a6cd9f2e9bca50a605616b6fd9bfa788984297c8aaa0ab954e7cb848285a4547088847a11aa0861519f2d879c1aa4619d5d871d55e6cda27653961c304194e68479d5d865c46e7cb618b64398be6cda2765e4617b3c280557b3c7a68109bbe7b398bd85acd667de47c362f82da54e424709187c1855e48256d614f56280ea53458eb63a94a603a948d83cd4aa27e94a563ac0e263a60e7839814a97760e75ad815259560cb0419f0e7575fa3532868e80647c36258b928a5a4fa84aa3368159fa283c87c17e8e4fa8cda0560b482da832565b06681a67889bc675747b70e2912d091d65a7e88246209828e81087b68e2a14d091c2467e8c52e58e4247209828e81087b61a1a38a20f824652d565b8558b9253fa416596a0e614b9fa1839c18278882c6839565b53fa35a2c0a3368158ad62e48bd29059b6a6ea8f4a596852e7f1883e20d86421d1810688f9d5e99683ba582565b815a0ca0609e220669fc60918e16041a04281ea65a1d89659855e15614b91bb7f181b206681a681a9e2275780b204591b9855e0de855615f92288d9855c28e5c09666810961a1459fc6205a01a19a94b5854c0e6) (ReplayFast.packedGroup 6 0x6f1400f00789567a292168569ebe6099d5e0a0920e47d800e7cb837e4f4a5e20ba88ba788a05602ca2e1003debe6099d5e01784aa003815b107a3ad02bc05e86480ad04ddff21118e3a8ef40af820a086017801e02b9d5e7af8c5225581367de815a788843e43792429ac415b3149bc622e8912815a6b201c903a21941377af8c5234789566fd9bfa107811e2e8919a11484b212a9e227cb8ca69a5a06a9ac899e885920d02bdebe314a08601780ae7de81367cba716029837a329908e0d041370188c52460853e78840af017841e02b9f2e0de870102bc11e017841e00784aa1c0840215b83a680686061808135017c0ae1bc805d02bdebe7f1815a81e83a202ba06a017801e2558235056c05e37381590fcc99225e86ee1af8b4a01d81c24188509070cc620c08b4a02e83f25e781c1056c05e1bc80ae81a805e7f1801e2559ebe056a07a0e8823726392de815415b7af80ae81a9fc605684f9070c0761bb827e424415b7f1a0860179f9e00789560569f2e0dc898e070a0567de8b8a22e8235070c4321c0415b02b9a9e0179f9e0079bf66fe83f20bf80760459bc649f88fa2488ad235c8ec28e540af070805f056805e7e7801e82080ae81e433b3208f2d02bcc3a7f189560839f2e0e28c9e02b9f7a1098701083c07e62e415b7e7805e056845902bcd22115a2d20f5405f7f1820e8209fc67af8c527e7801e2558076260a05601c80ae81e83a22968b8a42690ae22e91f64909e8a357a0863489f7a6149e224f5805d02bdebe01ca0827f18c5233683ee7cb83722968b8a21b909a42b8ade47d92429aca08639a89de0369bf20479852788846a02aa60a02b833a32a88de45891b217a85e681091327fc41c3261801d056c13e00740f3240a1a5007c15a00781c21108d9603c41c31bc80f2070a06a7f180761c7814204584f91c7c0f2070a06a7af9fc601d843204c9f7a1c7a07a0e8882222e87c2815884a16c8c763548be62109f2d2f9c3a21158001210c2fe02e826a0818299000cc4632793d247e91fe47d909e0d0800282e48230e8a75281588c61f0471f10c9f7a94da0561c78dce821471f01d9bf66fe871e22e88fa24887c20e683728069f2e99b850e2b447c327f8b891c7c07608d83720174237913909a860843e6f19e21070debe7f180762ed823632881c108dcbb610c81c37de81c237ea07a31183a208d88ba241a5ea81591fe427a44d08dc46237ea07a0e88a329d4899a815a0d28dda44d03cc0f281a81aa75740f338280f2022844a1f09fc503cdd5e7f18cae7579fc67af839e0188dfa81e8c4603c88ba82e8c460e790ae472a5ea070cdd682140f37af8c467579fc60e78dd682183de815a65a97a80a347f909e0ba401f056801e01d80a203c8436009814103ce0827af80f2070a07a0dfa3a27cb41c37af81c281a8c5294da05601c895e08d88ba9be423794da05625780762a79f7a3489bc63799e223579c3682141c301d9bf66fe8e1681e83aa0df871d06fc6122b440f38208c5206fa06a070a07a03c88ba3878b6a7cb93d247f909e0c440f381ea08201d8a9e7de8d223879bc62da80f278841bf01d8a9e7de8c523488e1681e81be22e89068158df20baa08642b91ca97a41bf385a07a01d8a9e7de8df28218c926f180fe78880ba87d9f2d028c01e820815a2ed9fc602881be08380766fd9bfa88a9f7a08da07a0e283b61c7df2e80680ba1c1c50e03f88f6246a59508dcd2224793c628c9bc602e8de22669e227cba08628e913a6c841bf2ed81be01da22a7de8e3281a9fc6820a536815895e38a884227c974237097ad06fdfc606f88ba2478f6e7e941bf01da22a7de9fc68208a32266882278881be28ea07a38890d636e8dc242ea67e35941bf11693c6378842602ea0869c58705028dfc60079bf66fe9ebe028839a0e88372806a07a7cb80ba0fca66e18398226f040a38209ebe007815a02881be08d44fb0689e2108ddfc6083c1b281a41bf22e8c526fc89de241891e815a07a01c82ea08390a642b8ada689906649091ca47591de33c8cfa4738be63258c9a35691b2495a26a08d81be07840a38209ebe028a06a38c81c394da0562578a022e240a32ed8a3282080767f19ebe26680a29398f9678840a394d8de2815a0860ba8d1e42691c66c8805f70e9f2d007dd5e13e808a0178436864a07a1c783960efa1b6858a1be7cba01a822a0562fe915215c85a2211806654a9f7a7fc9e4e78882f204481c253180a2007471f10d870103cd4727cb405f13e9d5e0569fc603c83ba0eca07a8068c6e16885721699e4e7fca08a2d5805e070a05629481ea03a906e4578e6103cdfc67578bb603c8cae7f19d5e1c788ba3b48f6f820a07a30e9fc6022811605084267de8d223db9f2e4038e213dbc4563278cf247283d51c7dfc63db9d5d03cdfc6757a08232b9fc67578ed22ed9d5e1c788ba46da056019808a0458de282180f27cb8cbe61287ce2149bba01440f30299342430905603c47cf0be80c685e9ab9)) (q (ReplayFast.packedGroup 6 0x41192423568d6231389ea80185fa802428b0a2801e003853e100419315c871e06487591c7de167829dba7879df21c1cf7631546b37548f76756467b0d3a179184e6a6631453f02281160508612022811638880c6623867e14f461320f853e17ac5ea75383b280345eb0ee83b6747453f32f984a1f3805205c80522148c6e225a7c2345a6c23669a310a2c01e003828a388440306987590a2c08a86381320a29a9e1f3806271281a2005428b863808a0558c6e88a82fa32f8abe14f85a63e885ea6ae856e0cb8506100911632f8f220a245f33fb8ff65f7440314890e686085f210082ae1a28d1628ba589100d79a064840278545eb32f92d6184868223c453f863813232f808a17a84b66d9853e1f7a00117ae18e04c808a31ba22a1ff853e0cb87fe14890ee44791b632f883e17a45f37309d5228e9c4917ad78617a8ece34594fe6b345eb5e5867a3448a725e09f0e5e385db2169d4514fccbe6d987ce20b935112dddfa747432f6af84621179e19017dd4e0649e11007c00e5c8801e0179e7a12d85da14f9ee294383767ed9f9a0cb9fb29cd85e70679ddd0cbdb566d6813e0cb45db01785da7ec84b67ee9fbe3479e7a007853e7b8a50e7eda5367eb85df01c895e08e45db12d805e007853e7b8a50e9a59fb514fe3a212dc05e738800e017972279e801e0de9ee20eb9fb65e784690cbc11e01d84b62e8850e43189764f1891e02f80b22b4850a3c186be512405f007805e14f85da796a50e7ab832e76fa6960689ea90cbc0b24f1832d176e3a2017453f00783a20dca7368e89dc67c7a6960689f1913ec0ba01d870512adc4a0689d490fbc3ee72083ba7ab43ef0e8839e753405f0fb84aa0179c8112ac3ee007839e1d643ef00780a2003972204784d60bba70e03183660898c0e104879a83340a3591839e0dc9ca1007ce2a00780a27389fbe79e84aa7778e2246d83ee7eb85da7b844ab00780a273880b201d9fba7ef9e7a3148bea7eb82ea42b91ca8b788ba247a5ea7ed432f06c9ea9028ce2a0cb80a20669e19028c00e007832e755972201d9eb613e9f268b788ba247890681ca05202893d10cfe1124cb432f003802a0cb833e0669dbd0cfc01e0cb84aa720432f003801e5c8833e0cb8e2111ecc923299f1d0cbd1b614f847a0cb9e1681385db978a24a0ba432f11b91b6314832e0ba819a782447b7c59dc60ba847a42790ea201852114fd1b60fb9d4671282ea11e909e43a8e661489d421ff84d217c9d1d0cfc33e14f454b3eda03514fc01e75484ab02c93c6388433f003801e5c88e2213e833d0cbcd1e42b909e49090ea0cb433f46d813a14f82ea0cf90ae49084a914fdd46247a2dd0cfcc5234782ea258909a42b909e47d924243a8d5a3dd853e11b833e2f8852114fdca22479bc513ed79e38844b72e8919907bc1ee7ec440b04f8029007c01e069895679e9fba7ef8d1e314a55610244ab314a6b110ac8ba22042ef135a391007c00e00781a679e9fba7ef9fb631497461028f7642b9fc2472a5ea22e88ce4949fad090c95e7eb41ef0659ddd018c1ae0649e0d007ce2a003801e0699fbe3299fba34791b67eb884679e8c5201883320bb972207b931a5d183467e6909a4298f7617485da1778bf64199fc27e58e3616486b278f856a09081ba07841ef46d81a679e9fae7ee9fbe018931a314884634790a642b905e5d190664908e363d9842a3198f163a885aa29381ee78f432f3568fda148401f003832e007446b0639ddd111e256446442b7ee9fbe7f08d1e3dd8d59100cf76787432f5c8979e0699ee1017c19276f401f06381a6777400f003805e376801d08dcad204dc076143401f003805e007a08208da07a30e89560a09f7a0bc8d2210a9ebe10d840286da162822a056211832e7578b6a7cb8c9e04d432f858a0560e583be5fc9f2e806914a07285a215c832e7939ff21a88549100c42a7af843602282827de8c3a1119d5e2da9f2e858a05637ca06a231908a100444710a9ebe10d89561119f2e37ca06a73691fe45397f2858a055111c4f2788819675f442b0a09f7a348895610a9d5e2da9f2e0df82827de8d2230e8d5e973921510acc3a255a556609428312d8d3e05642370038de6017400f00386f2003801e7af842a81e82367cb8986263828281aa05645688c648193d10a0cc462558986263a06a815807220c4237821842a81e8c927af8c46003805e00789560a09f7a261898e81aa05601c88c6219914a45691c64819e5e33c9e2208d9b490a0c282003442b0038dfe017428301784aa2d241370e4a01a168857204d9e4d02bc8d2299400f821a082017801e25580ae81e9e8a4839216860a1660038282757807e13e9f2e11a842a1058c823218702822a0560e4844680685a279344fb01f915211adf7a10f84034189e210a0c00e821801e2559e8a485a1665fca0560178436858400f821801e2559e8a485a15a483a18247d805e7af9826757800e7de843e78882367cb837e004423712f80b29308a0a) (ReplayFast.packedGroup 6 0x12a90f62868cc237244ab5c88d3e12a8a1e12d82922019af2041962912dd72234f84aa26e8bae378a53a09b84b61b086be24f8ab23cd44b75c88d3e12a8a1e36e8de23ca83020f5845e45944ab3728a322c48bb9117cd9a508405f017840a003445b04184010f4c4aa5c8428740c8bd60f4405f0178286007800e12d8dc236f845e1168e32100807e0e1a55214388b628c891a007883e20d85a6072878a18f85a217a463f0669e120e29dc517ac00e43e87ce0668ad2555871d116c45e007800e0a1805e12d82fa3788c6e2088f2e291806201fa536248850e11688fa0558ad23938e42003883e168819a1c7445f003801e0a1805e11784b712d8e3217aa58e100838611ba60606445eb26f903272a8bd620f883629ea4c202c85a6145901a16891c221944b732c8de220894fe11b851612d806299fa58e064c192775845677144b731b808a20f906216985a2256886d117c4f620d41931179a59017c286007800e4cb8b9285281062088e32287805212d85ea0038106869805e16985a206445eb0be84f213d808a045814217a868e49f832615c863e3b08f2d17ac5ea0f588f112dc00e4cb801e0a18b92852882238c8a1e0078822003932e041a1a612d87fe017868e16985a215c871e8b987ae83987de67ea0323b5a03d1ffc08a0148b920be84f20459032098a35a878829a2a9a0c6168858a18d87a512dd32e2e4826e2448182207805f17a84b601787fe3b89795244c6a61a385ea20188f35e68fd25e5482332c8c6e34545570f48d3e42aa7610a1c01e003972204782861558d3e2ea8b928d68a9a99a883625484e29a686be6ab45575c882861558bd623c8821155c11e15548f35c883e200a482311b851696246c709b859d155d72a12ac4e220d406301884a90a1d32e0a1868e2e4a14a93e81065c88d3e155a7b663c8e322878dca1398401155cf0a2e4a14a93ea3360418baa04783029e08de22878c8a01485da15585ca07e927e015a20a2a68aa22a980d618f812e0f4455715385566a542874cb8b92852a4fa04197220478d3e368853e38c83ee2878952176828639698f237284e20f597865e397825e59bae5e242872e4811e17385c20a181f244ca20a2a98aaa24f863a1b18e5215a47cf6f59b0e6a38c3e6fa45db34f8cca761453f378a781083c3be0e49ce20839ee103cc426350406f168806e1698b567eb406749f8635007c01e388899238885da0078e2a0199fba00388227e6a29220f80f10e3c91223c40f33888e2a7ee808a86397f604c84267d28d120419ce21d680f27eb8c4e7ef853e0e387ce7b8453f14f8a523f997b11f3ca6677787ce4b88d9a4bc4a67347843e43780ea490a5c23568fda65f4a5314f9d9a216a5c25e8482346d8821176c01e38889920078e2238a80667ee800e1768a522408821294c00e86988237eb806f168806e78f45db20f8e2200789920078e2a019800e20885a278f889625e8a2e86981067eb99021699ce24998a527f0406f313806e16985727f085da7e548233888c6e38a9fba7e6882228b8d160418cbe7389ee20e39fbe7b88ca6029a1a67eb8c4e022a22a7d284860d090b6474a0d63f68fd266080e656748233888c6e38a9fba7ef8d1e0be932e3d98ba63eaa18e46d8f4e3d484267eb882228c9f4a3138d16266a0d63238cbe4839ee2471848636b48432109792210979a3fa9795111d32e1118a5b6a294223f8947d28ecac62fc4067003840a01948870268a72221499304fa18d25ed32e003497725691c10bbc1260bb4963970997d244cfe63f69a0123cd99a3f599911d6cb0a2e686ad1aac75a57d45fb2b996310f5c7de75c40670198e210e1d4fe041438316d92463cd8aa23354067019a69638a428b16ea119019c28a007800e0f580660e09d4e0e29ca10e0c3ba0e19f1d019c00e007828a0f5808a01985fa38a40670199ca2751838274785a616885720ecc6b27569c6e3159d09019c3860ec9f227c59f0a0198c4e16985a215c9f2a78e9f02176ca523dd90410f5c08a88a83d6140832e5d08e2a38891b686385da5d388f29b08fde5d445db28b9ad65cf86aa176974923cd7569da974e1ee8fea004975234486a9225c5a63e8446f603a5fa63e43d7022a22a11b81a67309d527559d4e72880121218c3a3488c920f5924247292363fb8ced11bc46e31b85a6168895a3e8886f2d588670699c6e1ac9d5a7518a525f547c31f080e65ea484317c97da3fc97e114fd78614f979911bc08a88a846e21081a600448431ff851a747a0127c2a00e30e80a620ccfe29d5446f045883e11b482328680528e547c31de8fd67b3477b3f594e5004dcc27559ca2115852243b90e642ea182004475b3f595ed11bc08a88a814211b8cda0be93525e18e2a46d853e5e68fa25fd911a3d38e9e3968f526b3a3965e38a1e5e0877a5e2453f14f97963448a725e0978e2169d467c394d114fcfea5e48a1e28b9ad65e29782790978d11bc7fe747a0168049f0a7d78d1e11b8ca60f58fda))) (q (q (ReplayFast.packedGroup 6 0x1b80f238c8a2a28b805e7ed9fba007800e09082f28699fae93e833e7f085a67e68ee208397d25ed885a5e9433f3b58f76103933a68142f31149fba30e972279e84da139a4fa8cd9ee27779fae9438c9e02a80729b98341090cb9228a8a1e28b9fba090a1a67eb810673888ce0cf82f2103ced63dd99e10cfcb021ab42f37f08fb263c8dc9090dfba5c89e7a34fa4fa8cd8dca7eb98f27f08ed63dd833e16b9a066789a1a4ae9a0d03cc01e14f806f103800e007805e03c82427ee833a36f8dc236d806e38c805218c800e7f08f763ca808a7ed8c3a0148ece6d59b5a11188ba2c58a263c9a22a2b192467d28c860bc8d227eb893221184fa7b88c9e33a91fa47f8bf64538e3a3989f9615d9e3d111c6c67eb85a215c9e3e3159f95103c0f258e800e007805e03c806e6c1824238c9fba10284aa7d28d220229fb630e8ece10388ba2c5863e2868dca2ffa1be04c87ce29c9a764709ee21e28c9e7778cea9d2922d103c38e11786c628c875a7eb8dba36c845a18c9d9a7f0885a3dd83d397099dd01bc00e007805e03c82420f4805e01b43d3017801e3789fb27ee80f2003824234486c67eb895e6c189920e342435c883d21369ee21399dde02a84e21149fba79e8c5234f8ece0ce8dbe37080526cb840e7ed8836090440f943a755090cdc20148dbe138811e34f8d0a3788d1230c9fb2090844604f840d111c26e842855e1b442430e3a75e09043d35c8a51604f813a0c6a1120478d3e7ee833a1118bd60f49fb620f868669d9ee2943a5890f4ccb23428de20f48fbe30c856669d9ee26388fd663644475c8a51604f813a0c6a1127ee9e7a3148ece0e383d27ed8e321119ee29438c9e33b91fe42782ea6099fae7388906041444733284f299f9dde0639ce10f4cd0a3788d127ec888209042870de9ce103cc00e0ce801e0a18dbe36d8dc2014805e03c83d220b9fba1119fb638c85e613d9f4920be3223e844f730e84f6777882e169886e7f0482f7e6882e3b884ee9809ee113dc08a13c84f67b8882e41885a67389fc20e58ed699945e711484da109a58e7b8a1622558a267eb81064aa9ce1111c00e007805e03c82860f4806f7ee806e0034287003801e01780f211182850cfced63dd98fe0549a0d0a1dfba7ed8c3a0a19b566d685e67d2833e77788b62cf8fa22e98faa3d38896320a0fe7e68ee29809b627b848b77779f4a11b9802122814a3329a7699f9faa72a9ce20729f9a3b883be587433f7eda4e20cf883e23685a63b59fc1179c4aa0a14447017801e00380f20a19fba01bc83e2648c6e01b42877ee97220c69e7a945a1122f5813a04f846e1119fb638c8286777814a21b9fc21798a1a176a63e9439ee1179cbd68619fae179810673845e70eb88ce58244472f58de27ec85e670081aa73840f3003833a00780f236f84468f9932d03cc05e00780f2003433f13c91867b8839673840f322d8e327ed833e6d59b5a0ce8a5a4cb8b3e3e88ba6225a0fe320808a7e6a32286f8c8e3328dba04f9ee20e480f122dc33e0ce8cb231b84450cfc33e0c6486f3b58f7668782de1aa40f37ee8c3a844831a28c88ba33c91fe4748ba68448f667eea0d603c9f49115dcc21159ca10cec2fa0c097210c6d72234f99250a2ce760c6405f007800e0178ba63ea8f4e3e8828a0ce886d221c8860dc838a7ab488779683a27c7433b0be833921bc28a370805236f8ba63ea8d363e897220c0a3210a2cfa22e98faa34da1126498b3e0a248676b88e6d207e18e86f868a3a48f29204df1a2579f15201e05a7c6a046310a7551ffc8123cd405f003840a01746c7321888518fcb161b1445b258885a6bb405f017963a11646330be9165159c77e49f856618c445b017801e003845a18f8e32344800e984838e31ba2f61d688061f7daee25889fa8e046c36f79bce2579bc918fc01e18f8de2003805e116808a1b08b161f7814200da16286f8c8228e8f251f7cb161168dc20148db636f8de20be91663c98326491463f007800e017845a1b0802a28b8b1628684aa378808a04c86c63728bfe29c91561e287ce69d819218fa7691f3cebe1a090f51e2c08a0bea64e46192851b1c6c62ee471f2eca7411b0c05e8a486c11b1c5a685c46c3003801e0178de2939802a117845a02282fa04c85eb62584b78789841117cd9a5218fda11744ab109a515116c45a12a8e32344972213984b512ac45a5c884e61368de212a8a2e201863e6b944ab1168dc28a48a31116d72234f830294ea51609b813a116a61238c9a2e0e3a5ae3428d1237284aa2cd85ea0189d9627345eb6129bc6028a76a14681a65e0979227d9d4912ac4aa12dc10601844ab04a984a6f1a52e02884b5116d722945813a34fa53a37884aa1168a1a2c58dca85c8bfa3308cc61b18b2e2cc8d522b4850e995445b37885ea2e4a4e611645eb12a85ea84a8a3117acde25c88d3e94e8ece2eba4e226e8a1e17aa4ae62545eb07286be5049ad26f79bd66a39b0e314906912dcd9a4da44ab5c88d3e) (ReplayFast.packedGroup 6 0x3d83b104dc00e00793ca003801e04d80f10cede120df9dbd0a0e05a7aa83ae752413708d8de64cb84fa04d8b6a1309a761a085e504dc23613e932e3b382823798df20ce847a103807604d8f2a418a71a184848a311837e1329ed67c89dc67ca81123dda0d6483921686091f20f6a6261a49f0217f87a504dc4fa1038076418847a4cb8ece0e3a71a184848e04d8c460c4867242b89fa9d64137152837e3c68efe04d9b127c89b0e2048ad223b9251123c6129c68446327856e712848273042372cf8fa22e9a57608d448b1229dc611f9dd5122c4961229ed508dd3ca2e98faa34d8b5a37c848e14a85ea123813a3e88de608d8e8e6c590621034237123852a0a08ba68448b3e379863218d823616b84ca5d6935e58044cb7819f121209f6108dc282379840e08da71a184837e9409ed508dcfa23a18faa34d8b462d48b3e4af84ca6179b2e331863e3c6823518fe5e604146378448b3e1e99b1a1eb46336c58866103a71a18481360df9ed6771848a7c482b21eb461379c9e5a1209dbd152c54a12645eb3328dca9578365123cba63ea8d363e88536994802e36fa32103cc01e03c8fa286d801e00393ca12344ab43681166888142021a491123c0f2007800e1238e1e00a852a2e98faa3d4a1123e8923204e81323a384a9179c5e67ab9c820ef9e95179c5e60e983aa75345af5ce8fe65d344cb4f08fe64e744ab2969b1621985ae0bfa3a213284a9179e00e0eb9d1d12ac86617984aa81c9f6e1249e11179c2fe29684b61eb45af1038bde0c6448f007800e03c802a14a8ba63ea8f4e3d48b5a8448fa22cfa3ca6d78e166a7852a2e9923204e81321238e8a6728d123be8f169a485ae012a4522728aca1f687a60ad45af274831a16b448f219831a12387a65fb829a16485e61678635179da9e2b1930e272804916bd3a24ec93ba6a093a9159cfa22cf859d152c3920df9e9514fc3620d78bfa008a1bd0d0dd9a6bb40f303c801e00384360228a9e4368142045834214ba1be2078bfa0d9831a11b434303c801e8648e1e003932e02284360508122045a19285880260d08aa22b187fd0ecc54a0ec853e0e5a06e81d9e4a1c19fed14fdf227ca9e3a1c19f0112ac4aa0eb9d5671284a275044ab7ad9dbe1289ea1103c40e51740f3003801e0ce80f1103c5660df839672040f300380f200a43d31de94ed0cfcfda0f440f30cf800e00780f23878532103a07e81b9eb27dc8c9212a8ece15b9d522f79e1614f84927c8837e9da456f31183ae1f2982512ac84299c83ae1249d522f79e15103c01e14c833e00384aa103853e0c6847914fc13204e85320bf872617a44f703a80e2970a11d127dcc27558492712447b1848fda3f998f9116c486728440f03c8e1e2f78ece04c813a14c845e13d845a12788ba2868b1693080ca24c84fa699847a1f387a61598c3a33a91fe474840e14f904a1878b9a8d145677ab9d4e0de9f1d14fcf761ac9eba0eba075127d7ee117849e13e854a0e3853e0f48a720bc453f29c853d152e04a75183967c5453f3f58fda091896203a9d4513ec4fa1de82da0b7979113ed7de0b99799116c48e9da845a3ed9a65123c4fa1239f2611f9f7513edf6280e84867c444f70bf84cb6cd80c685e44ab007853225e449f8bd8a3221f8c0a2e69896671826207d8299126df1e79683aa7c2448f126848e7b5445b80c9f120e59d41103cd1e35692363149ead0d0c9da4d88a310cfc01e103800d0bcc45a2169d99090c2be625420f33588a205dc8aa28c40f338580f281fa05e7ac81767dc8d26083853214b90da70c9f221218242785899e4eb91a2754424314c90da14ba07e68882ae152420f7dc8d26385a05e6f89bde083845214a90da0909f220bc9e16267966a4eb8376754a01201d80fe23e892204d84ca2b442f31318549090ce168179182785932e34481966f09d51083ce16817820e7c8848699ca76a344837a0419d51083d18232fa67e7858196754417703c9eb2385a05e81f811e1078a9e4368076754820e14b91ee05686763519f2234681760de966a785420f7548e16817834212c819678540f34f2833a14d840e04e8132385932e0e38d02344a75e1b080f2204820e2579ea68149f66121a76a0de8106751420f0bc8f16041824103cd32e6a782fe54a856e99f83663af927e034820e4cb9bd20cf8ad21848f223c480f1111df1a7288196771417760e81762728aca5c3440f10780290d0c41e14d431b0c69f267b58492771433f8189f6a124848678391827c6431b0c694621219e190bce0627daa00a7c6a6fe0bc433b14a80290c6df761279dd50bcc4869da42438189f6a7529eaa81984860de8f765d5420f2579e0a0659d4503ce0621fa9f6a7839eaa819a00a1248f760e9975501bc9fe27a99d1017ca0227b99e9007c0f201b805e003801e14f8e3228a833a2e38faa14f8e3228780527eda1ba3d58fa20838c828958cca3a3a1a67eb9fb622581067e69ce21338ee24ef420f0bc831903cc06e2e4a12a)) (q (ReplayFast.packedGroup 6 0xa0813601b97fd004c92e0038d8a04081760ce801284f431b14b82f106fc60e06f42f3000a3a210042eb1bc81ed070c2f208d409f00381c202784ca4cb409f00082ea02e807602742eb0038dfa37f8061070c00e373872637e8dfe0008062070883a141428728f85b106bcc0e3674193255898e125a05278284927d941230038c76048813611a41232a88ac694f40ff27a89fe66840df566865a64340a7816801375288ce8114003003802a36380123738dda1bc85360c68d92048a646064811610c8dd634a800210283d2029a7360ec87c211540a73758dda6d69b567b89fb27d2847e27a89fe27e9faa4da97c25e897ee3ae89c61f54003004800e3738dda1bc853600a8d8e9918ece0c68d8602987ba37584523cb8eb603f85b20f48286000852243ba15a0ba81ae0378805000c5367b89e7a7ed89e60004193003802a11280120038dce376853600a8d8e9918dd602b831a3ae8d8610c81921028f2e03f85b20a184010c6d36e3f593650a1c1064688b1602f892505dd7823f997a1029c00e1bc80a503fcb0a39d8f2502bc84e2149765029c00e0048dce3768536028c4ca13e402f1168fe23f999fd004c00e1bc80a2003802e004898638b4013004800e00b8d8a36480fe029852e00990cd029c00e00b8d8a02880ad00bc02e02880a614da64658e84f9029c00e0048d3200b84223678e0a02880a6602810603f40af02b84f903fc01200380a234c840e0cf84f9029c286991402f00380fe004800e363811e02880a614d80120c09b161018e2e0038d8e9948d320c08d7e4918d8e1bb85b200b920216d8f1a335a65605d40a7003801234c833e003801202880a502bc012003a55a12680ad029c3020c684063b3a55a3828d8e2d2811e16c845212b840e040833a1119d4a02988050c6cd320c6833f14b81590c6cd8e6c58287047840d028c00e1bc80a1048d7ba3f597b1028c00e02880ff03f801103cc5b603c40a304880a2003801237e9a9e0a184320c6800e37fa6a234c8c623678d024fa8dfe37e9a9e0fc431b0038d320c08c6237e9a9e14f4123028800e4cb8d8e3628012047c11e44040f3895a0bd028c0f204880a2004800e37e9a9e6ac8287344800e37e8c6234c830213e8d8a101856e5e1861282c978e8e09781048cdfe00340ff1bb9a3a2d240f30038dfe03c9ab200440f30038dfe0289b15027cd1203f4013004801f1bc800d004c0f2007809e048802a0038d8e1ee840a06485ea06981b20048bde0cf4123027801e03c84fe11482ae96240f3007809e03c853214b8076048831a6f19186045a1a103cc09e007800e38280f2048c52e9c8402f3ca8c723628d6e00b838103cc0f20cf401f0078536028848e027801e028800e0a1812217c846d0a1c0764188501007c00e0278dfe382840e00783ee72b881606780763ed906278141233628d6e3638d7e0a1a6a2028853600ba65243680762e9826a03fa446341a396048a25671c42873638d8a37f8e0a14b801e0fb9cae205819e3ed84aa781409f027828617f85ad184db1615b8d125e4978627d978116bc4fa0038d8e16b909617a453f2e9853d17fc09e0a1854a11e85f314585eb7b89f4a1219fbd15bdb162e99ade14f42870a184fa152c4ca003453f34099ca8a74287027800e14d8dfa0a19fb25b69f1914dc8867b8a50e7ed4287027802a140800e36484ca277853638b40a30a180a27b845374cb8d126f183de08d80a227944cb3638029027c00e02784c7110853502ac5b68a7409f02784c6114800e37f8e0a02a84fa3629b163b381020cea05a7c69eaa311a7569cd80a6752433b3628fe64d997b210189fa27a97a25f0889e9c98b1602099a9040d7925e189fe80b8fb681840ab0038dfe9cd840d027c31a02780a902bc33a77140ab003847a3638535027c31a1c9800e37f8e0a14a80aa6a49dc66a39dd67869dbe7839e12311837e1328fe64d980ae71280763f884fa6c5a7563628d6e2e98d7e02792468b281023e68f25132c4ca5e440ab0038e0a37f831a126853e1529f2681c9eb681880aa3118cf69d58a0227e85f236297b1152c31a1529f1a7aaa05a02a8c4620c454b2678fe65f0a3aa69597b227e97a114fc31a5e484ca7c69eaa81680aa3118fde9d544cb27f89f25e1a3a65e2449b0038dfe382819e72b43ef7c9a0720df9eb50cbc32e47841ef0fb9e7a73883ae7ed406301881ee738446b4cba72608d4403100880d0bac2ea72044031008469125c8ce95097f10bac2ea75140b702d9c5d064c192600448f3448105122c0ea6614287028828679e445b6648fde665440b5d38fd65d543b32c5a72624e95c103cc1aa03c437701d9c390cfdf1a7da848681842370cf896103cdcc21169d55007c49a152a00e0dd9ead003c00e102801e00393ca03c413704da04a2349d4504dc8c62329d4d03cc136003801e03c823637984360ec84c214fa1b64cb86823ca43b3003813600780f208d801e10d808a858a1b6379800e436932e13e8f2a1688572) (ReplayFast.packedGroup 3 0x3b3806e2d286f211080aa102849e06490da0d98bfa06b40ab0a081aa0679c49018c09e152801200380622d28dfa0cb82ea102409f1008dda003406f7849d4e065a059004c0028e8831a004932e00382f21bc8e0a027831a00484fa0a0806e263892e04d823501bc09e004800e0bc86f2382831a00084ba13e828204885e61108d9e4368c0e0da860e090401300382f21bc8e0a0c68002130809e36280126c5802e0a089fa27a89fe01b9a566688fe2682406f6768fe265f401300382f23628ba635b8d7e00082fe1bc8e0a0c684c21c984ba027840602a85b2334892e2758012))))) (ReplayFast.packedGroup 1 0x27cd8e12a406f070838d018c1360294013000a3a2003854a004806237fa64638286f202a4013027854a0048002003806237f8e0a))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,9022617694044732),(3,17623920244796),(4,9022617687753276),(7,17622300183100),(9,71305),(10,88193),(11,8741144871633484),(18,27694548623),(20,105667),(23,7895482961795145),(24,4186672297880359484),(25,1163494810061402775557252),(27,2328332451686077497925),(32,16315023723145),(39,8917960085560463),(40,16316631155240),(43,54625934),(45,8670640303837831),(55,4041993188775329849),(60,1211263826574161495029922),(63,7895481351182912),(66,4547524318470662752),(70,2310066204542041168026),(71,27425592969),(74,32131618447),(75,2051559162755627710123),(86,31453437099),(87,10492578945065515),(88,3735818307338051204),(94,4042416295539687455),(97,8812358572575),(111,4006810751190003367),(113,59070536),(114,32128201383),(121,66148476),(123,4185967232827815977),(131,2273245126590174959782),(134,41756302),(141,8881881823117896),(142,7504669985284),(143,4406372992578073),(145,2069861580121076435520),(148,23381431069204),(149,59070588),(156,23376050819604),(161,62236357),(162,9024343485819576),(163,7894104565923903),(165,15490524221588),(167,2328764796420014506014),(168,34410428079),(170,28507678796),(171,25954172462),(179,2328765220006869123102),(184,2310000204312773167),(187,22995090575),(189,2256137342969365),(194,4263987181024815),(195,34006199967),(199,34425121463),(208,8881883433730644),(209,2003120387992078857),(221,52514441),(225,67224201),(227,8881882359988812),(245,3429363040469153841),(246,20493049026058),(247,31863181509),(254,14043917932164),(256,12942921240636),(266,15695472822345),(267,8175442374248489),(279,17347424125057),(281,6803527818895021),(283,8883534307066414),(284,1700276840812974985767),(286,8881880744657454),(290,4546678509606556169),(297,5444222898795205134),(301,6836922118378628),(305,31860023982),(307,8175442374234153),(316,62738063),(317,4547523493436346889),(318,17347423306280),(323,39654020),(336,13219151773215),(337,4042484460955146825),(338,9024615396475452),(340,17137103106221),(341,4313547969621744811),(345,9024617015507129),(351,1182775522677467684920),(352,9023585682546349),(353,4369742692633092),(358,11978432910473),(367,2328765853329610859668),(373,25684168335),(374,32132126375),(375,7504671312421),(376,2364718857424806908424),(381,2254545507407510933534),(382,5851778945561),(386,1792709036090150429828),(390,4006810751191576243),(391,32939022533),(395,2256065243031828024),(402,2291078250185218887704),(403,6556816410702905),(408,14035033555513),(414,3501244099297088644),(424,2364612604068494342203),(426,8883534295265304),(429,1660426326808758280),(431,4006951489216804523),(444,121509),(445,4406377427791892),(452,66437819),(453,17418834507437),(454,17626205108411),(455,1163698193149439382459524),(459,34007773357),(460,605590290314053105514039),(462,17416811799725),(493,1182773442601170521625),(500,13081981837377),(503,160001787766204786807633138188348),(510,33347719880),(512,8670640303840903),(520,17074569449637),(538,28499290143),(540,3736207126443148442),(559,4406376354851384),(560,2143142813759340562441),(565,1155104911853104697926),(568,1071787896534285455880),(586,12849799669241381),(601,610339731838715503605279),(603,13412679838374474),(605,27432153765),(613,31730014915),(616,2309308401263407873178),(617,4511998192950861),(620,22962928652847),(621,16451656047787),(624,2310249386641492024),(633,1921998832548505221168),(642,31998188233),(643,8739903885602831),(645,17622442811081),(662,17072546218113),(666,4617887830956069401),(667,8354667072948872),(670,13150432353326),(671,13288409755821),(673,1182847685960443129911),(674,16383071558791),(677,558052381683405743467528),(700,33344825433),(711,4438239733020961927),(712,30255718081),(714,11795160795485210),(719,17626205091995),(720,61710025),(729,1755617073029946302505),(741,41753735),(743,558052435726601271913480),(753,17626202222800),(757,17618139177119),(763,8140465103265430),(791,4511584128113225),(798,27432149675),(813,52500105),(846,64073941),(850,8390129952855210),(852,30659676804),(853,22963063396911),(858,14936870577318),(864,566856016033880803338175642),(881,8141842048179854),(911,2308944878365339161),(946,8119520622127),(951,7894105639665727),(954,17419641125037),(962,93843),(971,16662251265698),(972,17143959761079),(982,33081648827),(996,3507191623460580272700),(999,32128199847),(1006,3176313734648058376),(1007,27968494750),(1023,4406372993367100),(1024,8881747069334682),(1030,55935647),(1033,1182775522678407211540),(1035,51303973431),(1037,22279761463817),(1044,2171499380147937171098),(1048,37556868),(1055,1130382759981512578371625),(1056,33469329055),(1057,1989853603096474496298521),(1064,31734471363),(1066,27295046827),(1071,8606203822672),(1096,17351061132474),(1097,30249676973),(1105,1182847508252284188692),(1115,610303198920563813554756),(1116,51304002158),(1119,22962928652831),(1129,4403268462851485844),(1135,30115938369),(1136,28507736741),(1156,8174891275718697),(1160,8670639898856598),(1167,21310432104985),(1179,8811378329097365),(1180,59091657),(1181,12530342510230),(1182,34013026488),(1184,59091649),(1195,26894684169),(1198,2996110820121608),(1199,51207214),(1205,15835324567191),(1217,59081367),(1218,11971292707461705),(1219,4457805617201508002),(1220,2208392868297508214415),(1221,3393263881845549202),(1223,16313948112969),(1224,17137103101599),(1225,2328115855856634202688),(1226,3753900383104436232),(1227,17350652952705),(1231,23380213668425),(1237,8740318610768468),(1238,26218151055),(1240,8776878598490248),(1245,33484286612),(1246,66447031),(1253,2365583548558642293256),(1254,4294759441364491396),(1261,66450113),(1267,70217),(1270,34410426541),(1271,39222266372),(1273,16449637535366),(1275,30115987520),(1278,8177296181584425),(1296,14596634151561),(1297,3825926647516031552),(1299,13975604524722),(1302,66422459),(1306,16380783058595),(1307,2365587071120497211400),(1314,8883534312603777),(1328,33855393823),(1330,33333740089),(1350,3102076522762760),(1354,30916562575),(1356,8530935482505890),(1363,7825802244218023),(1386,26276509315643),(1408,12805218008616),(1417,1755436854615883403814),(1426,8606197251128),(1427,12530340102719),(1476,3473901120498780115497),(1477,3147479865665548224574),(1481,13288409490602),(1484,12806295944744),(1485,8914728121098925),(1495,17068247773736),(1529,23399022638),(1530,50419737),(1534,13288006049453),(1537,1211162135224064717707938),(1543,17281662946454),(1549,4406372993366075),(1557,65389263),(1560,17340694577710),(1565,4564939341284840580),(1569,1792636978496113550468),(1570,34021169339),(1572,275345815272691159627464728105),(1573,58818718),(1577,4406372993366041),(1586,2310141010788252719),(1587,4185826495331062281),(1589,44849467951),(1593,26218415263),(1594,26884979721),(1608,4475466715567794241),(1621,2328115997152212191802),(1622,3826313670095573568),(1623,6777926045389844009),(1624,8139638313653380),(1625,13238136257932841),(1635,4406372191198734),(1649,1912738515754624294532),(1650,4566420599288988834),(1657,22962928652814),(1660,3718157473740518424),(1661,10631117545430569),(1672,23395376774),(1673,24206461151824),(1674,3501490389229839492),(1682,8917958608647858),(1687,4404040798633553060),(1694,3826243864794264600),(1697,7438220904176696),(1702,17625670340807),(1703,62496963),(1709,4618172059567063081),(1710,31320526479),(1713,1182774782155175263291),(1714,33349817032),(1718,59091651),(1722,59088585),(1724,8881880732827672),(1725,6904026835098589276),(1728,13483597802805780),(1730,56732356),(1733,17072545399336),(1735,2328765677407750408340),(1737,26268052025918),(1738,51302924859),(1742,8809381025897114),(1743,6486037373407781),(1744,13219145481783),(1745,3665026476184084),(1747,8881879390650934),(1748,1700095637231528856072),(1751,8530729735642279),(1754,2291222509001033943582),(1756,48053823),(1757,48062111),(1758,64078549),(1759,17338547077656),(1760,59091573),(1761,16655125669531),(1762,3147479971218664491070),(1764,30256766665),(1765,4406372996514363),(1766,29583833242),(1767,57780923),(1768,109243),(1770,1959036858786611754014),(1772,1163753641889579661876374),(1773,4511719149042735),(1775,7894104549655103),(1776,52499078),(1777,52502153),(1782,1996074744839839223940),(1785,33474581188),(1787,4620602260527876796),(1791,17343119423552),(1792,23395376777),(1793,15416289706009),(1794,15973171958408),(1795,17625670340759),(1796,7753916700240006),(1797,16387099433670),(1799,8600133716494996),(1800,17688741645454),(1801,17623922302513),(1807,1182847578965163417662),(1828,4439931887864606383),(1843,1921998196476869644842),(1896,1182793535769634970174),(1904,4040792724870544409),(1906,23126917662),(1907,45169761),(1908,2337664474506245266082),(1910,8142461599575702),(1917,25140471955),(1919,4457592790163484322),(1920,1182775522675853127700),(1929,32670840503),(1930,6414429654905374),(1931,6837817086647940),(1933,4263160532193812),(1936,4406372997044809),(1940,4186670233060135433),(1944,13081173905055),(1945,6838850167848597),(1946,1182720738959646030907),(1951,3826243866034473536),(1958,59091663),(1970,2143575159334322085929),(1974,24472764982),(1980,13479470195036694),(1985,4186668163422786073),(1987,13769681941001),(1996,4297932587429423),(1999,26268052778543),(2000,26268051732015),(2018,2364179410627099641865),(2040,14044563013663),(2056,9023448244117679),(2088,2328115853520171993630),(2096,8883537143519956),(2103,4475466169712689183),(2106,2291077966644354498072),(2107,17411172293279),(2108,7191377029119000),(2116,34426181819),(2120,17618139438751),(2126,8319482703208623),(2129,6838367111687812),(2131,13769681940489),(2133,2291078248119333305880),(2135,4475466165677740063),(2154,8914934680870036),(2155,57767572),(2156,8671741968487078),(2166,2365406789293817028782),(2172,4187377981426866377),(2174,1182792197523585392142),(2183,30254930120),(2185,2201913813255879727),(2191,2310143831646960696),(2199,22962928651295),(2202,6777926045398510136),(2211,15489718126728),(2229,17625667178168),(2236,17622442811593),(2238,59091525),(2239,22827235056196),(2241,14179574231055),(2245,66437839),(2261,22962928651278),(2277,8530729728574626),(2278,25146777261),(2285,59078292),(2292,4042487016464622144),(2293,13287601241661),(2297,34426178236),(2305,8606197251092),(2306,6904026559683809368),(2312,17347414393465),(2317,5911824375046506504),(2319,25550747299),(2335,14250881662618),(2355,7893822558208569),(2357,16315023723140),(2365,8883534295253016),(2367,2310107476888678447),(2372,31998188230),(2394,27836912303),(2399,3718016174550978624),(2400,3507191623460584470613),(2403,53565093),(2408,8883532682281565),(2421,14320540622856),(2428,49888910),(2431,20493050336783),(2435,4294759446740548746),(2442,7329706381972009),(2446,2364611826561819893289),(2448,4548365023690408478),(2450,3898195630326878342),(2452,53577388),(2455,4617889892538796553),(2456,18973426985476),(2458,30256766657),(2464,4439649723683007655),(2465,4439755276799274151),(2471,25549422234),(2475,17626200897197),(2477,49901215),(2480,66450093),(2481,6803527817059999),(2482,13357122403989),(2483,7929841251599519),(2484,59087553),(2485,59085505),(2491,4088545416614408),(2496,2069716404444506119199),(2497,5047131592479484948),(2498,8315624722817039),(2503,25549696675),(2506,26266698544687),(2507,13448829772528687),(2509,73353),(2519,31326310597),(2523,4294759099380866698),(2524,33331146817),(2528,67224272),(2533,33331146849),(2534,17065557159961),(2541,8883537141147848),(2544,31998186697)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c39bd91f2c76a725837272e478b7388f7a73f476b740a65e7a4435f53a964a53b42171be82161e1a43e925a4ae0d7813a150435f1a2821672a87860d7970e1e2901a1f0813a3018c264da93e24bc947e4af810a3a8833614380e272d42171f282151a1cae629742171a282161d186862e6878a190875a0b187251d6d7025c1964a5bd472757b95f259295e1085c68a19f821511bd5ee52d818657142171a18ba21e2875a085878a1da42171e286861be95fa14ea4da085841e20d42171908fce52d8ba22e6846e1dd87d6085993a59299311a1c78a1a1877e04fa47a1a2875a1c9876b0b196665c087da5c1475b99187cd1c9d4b6076864211b9ba257c95ee3f4875a1c999391a1c67e1a1446f63d846e9c046871a1a47a1a287691f7c50e71780f51dac1da04f878a1be86426e885761b2841e20d8fce1f3a41e1da96665c087db1cf96811dae42e1c9ceaa061a3fe0aa46871e2876a1a195f252d95ee3f487251dac78a190868a6e8953a57c94b655795ee578876a59247d7680818668747cf85796191e2c78a1f2c7821be83e2936972615da4791e2c78a1f282de4c087c11f2c2de1e2868a72a864240687c24af92ea4b0876e59292f91f0c13a5c38aca2ad8aaa5c686fa1e1a43e04c871d1e2c67e0b7878a1e3c2d652f478b1a282de190a5321e282d6523478b3f5878a52e875a54f478b3f582d65259ba21d6876e59294b11dec76e98e421708587724938ed91d9d23e1db90fe8c6475b0859ef23b6473f48f876e442929687447373f4993d1c9c18604f95c51c8d01e20d470b31b9b5d1c1cf566ce407f145989101ec07e01e85cd1bbcfde99046df1d181da90146c71d1a40519cc54a5cb86711b0ca0295f46b33c792111aacfd61aa43671e483651abc30630282fa30a8ea217046ab3f7994119dcbb63f786a919cceb21dba72d09ec79a09e845a183928a153a3c1197c45a2ff83263619aad193c52e9b1463f2de88e1037e4ce03746371169a5d18cc45a4c5462f11691a5016c45a01644071978405064cfd20644513116971d0ccc5120cc46133148929183c45a44d46032b092d517fc45a8f945f30048ee9172c45a17245c711685c5173c45a17345c311685c10f7c98e0f745eb30b98e5179c45a26845d7116908516fc01277442f71ef82f516dc45a16f45af1c29e6515bc45a6c7454b1db99f511cc15266343470de83450ccc33211c454305c80528ca43ff3d783fd0d7db360d782228ab40033f380010b8ceaa0b8453f0b794f914dc76e55144f71768e21134c9f266244cb27f83090ecc74a0ec44c71d7876254744c30b6957d116c45a1cd87225fa801254444bf0b782e6568445b0b9845912ece962c28f2512bd7ea54444ab0b695f1127ca0227f9971126c2f206144970b695b5123c0ea4ae446b0b695cd0dfcade5464237147a201004c0122f682350c5c37e72e42f325089e22594283287a78108dc7220a082360c5428b2be80e627ea28508dc70a0b6873e0048b9293ea14a0b4847e11a86de0a282361cd82f111fcfe23f695f511ac0128fd43539878351117ceaa3b241af2df81ad116c7220a0440b10295f5115c2ca57244533f08fc63d08f4a3ac9909112d04e4a79b29111c4460109bc1111dbc232d802200f80b212d44231478646202440f404959d0cfc33e5b8440b52f81865734407489865264443f355aa23655243ef878a0c50f5e70a77943d313484d697c43b31d98762595438358182c6534436b7f896b10d4c5420d443679289a290d4db4259d433f5bb9b6a8a0433b6e094b10cbc2da527431b3749a9d0a0c7362f340131cd80120a090120c5c2da1cd95150bac2da57d42830a282828a58fce1b787361c282ea28aa21e0b682f30bc83165438ffe6e587469ad864d0c5c2aa60d95710bcd50e3aa82f26e59a7a27042f30aa862e55c42eb0f381221d18ffe0a5c2da543428b1cd82550a0c6de401870a04d82d28a58236090c3ce0808a2a0a5423708d874a3ff819508dd49e629969d070c2da52f41af2e082a906ac2da52b41970b694b1064cae23978b7e451417f489975d05de0ea52841370b69b7d048cb928318aaa2f241032df8f9103ccb928728bc902ac2da0b4948d029c2da0b494b9027c09e27540a366089fa665409f2748aa22cd8bc9007c0e203a95b5004d01e2f3400f22e8d15000c002007801200384be1318012003801e00084be031809e3768e0a14c952a6cd8bfa3038cd2367a176060817e089878e0c5409f004800e007800212f8d8a027401f007a736004401f000801203180a60289c32152801e07b84f9028c02a0038012029800213a86f202880aa13e932e07b8d1208d8dfa3af845e0d482fe36495320e383de27980f21808f163c881026118e5503cd32e0f5828a1f740ab00080a20d4800e02982fe03c8a5a02a40f300080a20d4800e0bf8d8a3638d6e35fa65203c40a300386f2000801202980c662381ee028410313d806e75140ab4dea245029c002004883e1758835) (ReplayFast.packedGroup 6 0x48f8002444910e10690ca09283c60f081de3388585124d5421c995ce2e4a66a8a595de7cc95b90d7c75e3f782ce61842f372a958662b881e1e080e2145996e206a2960e1995673a42330079caa04b872a14c813e04e901a19082320bc835e4d1934a5da97620d99732592435f3d1875e0d7a12217a836640784924d9435f0d7849a5d497b60b797da2e4a66a8a597c67cc97a5126c49259297ce0aa974a2e4a66a11c97bd124c2de0d7c35e53842f304b872a14c801e72a813a08c901a0988642123849a0bc849215285363f385f615e993917dcfce1cd857b2e48386038851615e453772a853664e901e0e18a6914ddcaa2bf8535152c2ae1c8989914dc76293f964a33999328a59919124c12e1ca8532007813e04e8232123849a0bc8f464068262190875e1248fce20d82ae0cd8536038851617d99fe68480023ac923e3de9106443910a33f90ca43892964cf83c61528fca6768cda6828da291945f73f38b920e1857b167878914dc01e14c872a04b813a08c848e12682f23f48491131db3672644931d79caa12482ce0ab872263d44931d79caa03882ce0aba5f2798906273987b672942f372a901a190849272a901a09886421d782f21c98fce2e4a20a20d859e2aa82ae61083361459b361be449b72a901a0b7864219d82f2124d56255684c659242f31d782f20b3953d123c5321ca85ea1e4836697c82fe0be830251a906241f42f319082ce59295350b3c336124851615e423372a901a098864208c82ce2e4901e88283860a6859e84888362aa81da1688a7a1d198426cd82f25dea4065dc42f30cf80e214587890b3c23220582de4fd93f20d9873d08cd57a4b192ca0d98535053cf4a0b3401f007882e053801e1fa414f00785321ca812e190a58a2ed8b9299aa6d6407a6d293e88361d1814e587964a585414f05382320b194e908cc2c653694de535849a538414f0b194cd007c68a007a40e007814e3aa82f23f386ee5c18b9299aa6d69b4a20a93e96f25b598ea52f96e62b596fe78da0a228d82322a542f304b96aa52f82f219f96890bcd12e0b78ce65c1a6d65b542cf2dc9da1053c01e0b38fce0b1867693d8b9299aa6d69b4a4fa57795ba57395ea053848d0b3c01e0b182d61f5401f19f813e0078fce3f482ce5a194ba1bb96e25c0a45e0388eb22e4a66a9b5a20a93e96ee5b48ad65be9b6a2e742cf202813e0078fce3f482ce2018b9299aa6d693e85f60b195da56d82f257945f70b195c90b3c2de19d401f1ca853204f867e20282ce007968652e96e291780e23ac82de5c08b9299aa6d6407a20a0e1a4fa5bb96d22b59a6a6da8a95007c2d690b8b9299aa6d6407a4fa00782c6572a156579837e57642cf19f8f46190883a21082ce2e4a6d6407a20a93e88362b58746592a23e33996c90b3c46e5a0a3f244b8e5a0b38ce608085f5210cf462dd82de1cccaee52a949a3aa89fe1cc483b19082d6061a0de407a4fa20d82aa1d1964920cdd020669c65202c12e20e8fce21088322028fce20c88465a880e29b5a6d293e96925a5969e3398e5e9bb48473f382c620cd58255f8b9299aa6d69b4a4fa55d956e67c8831210cfea91c483b19f812e92a883a2028afe0b196a259c80e22e4a66a9b5901e9b4a4fa0e182123ab9a6a5a696925a59baa2a5483b560949e55f81869b4957120cd5722248ce6235957920bc826962481f0b79585205c2de5dd48135c18186680480f20382de907480f1e395f1202c2c65a9480790a95ed1ffce5e8fc47d704f840915ec81a15e473f65a957e641873e62a47cb3aa8eed1c1dffe1a79f8514dc70614d95211e0d90a62b876e124470759295811bedefa3de9ee11b4cf7e76a44931458336124457b15e9efd124dee64929a766cd9f4e7f38492778457b4929a766cd9f527f9849277b412f04b826e1c1878215e877e206a1aa8448592692457b04b86fa3d5878209b857a1b4478309b812e3d586fa622920220684321b5476b1689c1d0cfc7ca1daa65e7e2412f1be812e1e083e21b2a4da09ba1ed085cae222f412f085812e4c1970d04bc2161be813e1f5812e0cf87eb53096210cfcb9209b829a0768826190833e0b1961e57f960e1bd847258596122c08b210cfd48e2098bb653a833e53647d71be8b9209b829a205841e15d972504bc21604b87ea1f592825bf47d70858b9204b813e1be826e0a681da0b187d51fac2162e4812e04f86fa09b829a07687d6190867e2b982c65a2966e038821248f907209247d72098bb610295ce57d8fce53fa4fa56e9e3657a412f085812e1f5867e04f88262ed9ba20aaa4023f48186598873e59f47d704b821604f88261f547db061952d1f5cbb66e895e60aa94b20cfcfd2061412f19f87d62b98b7e29386fa0858b9209b829a076813e2098baa19085a21bda426407a29699aa35a9e088360078a9a277824a04b9076113917635382c60cf46f73aa86f51f5c6fa0858b9204f8826190901e8a5a66a20d8746592801e57295b628392ba57647cf)) (q (ReplayFast.packedGroup 6 0x4738466190a26909ec11e0b7827a123811d09ec2a20478ada2db802a09890f209594f6280827a2ef42a304782de11b84a609890f2405811e2b68b6e00a94f62808bbe47590b288d94fa0a887861c094f27988779129ddce047448f0b5949111be79604744673d0a1d28f5810109ed1de47399661c042570b7811d071c2d6047c02a0478256071848e11b8e5e2df827a0768eaa8c7902509ec4a6047827a2f381c60048b920a6826252480e6119846e22e802a9b4901e8cda2aa1789635129c11e09e8bce9b4848e00a81860b19505123c11e09e8bce2099516047827a2f388269e684a60a58a36047827a2f388264e4938e12381c62e4801200a826243ca6ce0a695166069832076808638fa23622388924a481f261c8cfe93a82728499869129c466047448f047827a2f381c62098af62be95150ffe4a2150a5f109ec11e2e4827a84aa77109ec27a199811e095846e62987c6592427b047827a0b492b609b846e2e4825600494920a686de16b427b047825653e874a1b8848d08fc6b20cf411f12b811e62084a660583fe079951209e982e00a82c61ff96424068295047c4a6605951209e982e00aa2364a582c641e964229c811e0a581da2b9823d129d51272a9c050ffd3b60ff982e09ec27a54443ff00a921a5909caa406a49254498162bc81da88d929641e823f08f8701047c11e60b826284681e6116a4ba436986640682962b98a3672a981600aa23638f92922238cfe1ff98820ff8e5a187933e6168b1634491a224c43ff1a2845a92e85ce022a2ea610901685f427b701811f4e1938a047981672a8279047d7ea116938a1e185ae91ea4ba936a58e0478702174878697c845a4e285ae91ea4da48e95fa157a4ba61981460ca81e66e8829609b938600a876603897e691f83fe12c986e48492ba8e598590cac78616ba49109ec54e3c2845a09b802a420830e089827a4a2879a4088bee18283fe1b28cce1c084d6613832a01d833d126cb7670f44931298701123c2563ff846f0a5846707188ba09042970a5846661e93824df802a2f38826071987e21a963e9b39caa60a950e604a31e44b44670b7950d106dda60de9f45104dafe70b83ae69c43c77949eca40a962d0e9cf42269436752ea40652c435f03d834b4188b950abcb522d1a456895428f18585c101fe25635e401f01f801e1cb407f0079126007872a154807d04bc0e2975407f04b807e72aa42d092c26e1b5422b9c7813a04c815619e8639055c13a851412f04b872a0ab412f01f9caa1ca801e04f8156204853220a9d121d18ece0b7812d055c13e01f872a00784663b39caa055834a14c9d120a3a1d24a4929633f91ce45a846e0b196ce5b7930a27e96f62e6820218b8e5a5c49619055c13e01f872a00784663b39caa09287461df853220f83a60d2846e0b1933259996de11c815619796ea286889e77f835e2e68202488822a704435f3b39dc21d6434b01f9caa04f872a092877e00784662dd82d60b794aa52584ca527407f007912601f42cf1db9bb508fc2129c1407f01f872a007855101fc07e406a42e01f901a08f42af00782cd08fe42208fa44208f807e1ca801e0ab834a5c1835e1d182490d7e1d24a58202175434b0b182af0ab823f1ca801e08f82cf3f39aa1092c01e29f423f0b7807e1e38b760b58f426e8949e04f873101fc01e01f8fce4f6407f01f823e64e9a1e57ba42e10498f61d997d908fc07e1ca824a0d984120b3990664f9932557835e08f96490b3c4121ca83660d2865a08482ce0f198fa65ba0da4a5910a49897dd104c72a00785269b143c719682ce59298ee1d997cd0d9c01e1e18a7d0d2c13a00786ae4bc87c20d982ce1c98656539424b01fa442007807e0ab824a19682c61d697fa3b7424b196824a0b187590abc13e11b407f2bc801e1ab807e96882ae0b7813a04f95624bea46257283661f089fe54f876e92c95810abe42e01fc34a0b7813e053813a00786ae01f92c255483661f089fe547830a551407f04f814e055872a0078532193882a1e182ae01f94ce13294d901fc6560cd851601f9ede2aa92750d2c2de1e38eaa2bc872a00785320d28b763d0a23a04fa4a50f0d05210443a72138852014935a70843871459ce90d7c75e1d898990bcded280983a676942cf1db875e62a424b1db877259942333aa8e5e902a1d1077cb7215f414f2dc8b6e0aa401f1ca801e2e9900a363856504bd5f656195f25738eaa3f78aee053401f1a2801e04f9caa04b813a08c81de4dc977e4db976e5ee94ee0d98f4a5d582de5f78b9299aa2965f29f325ea41df08c801e72a812e1ca853204f813a406848e19791560bc81de57d994263f82de48f9a1e4448b9299aa2964139a0e63599e1077dcaa4068eaa077956664d992a6278f4a2bf8b7a1d8824a64f8b9299aa29664ba226647424b1aa9e69077dcaa40686420d7875e3d2849203881de2e4901e882838620d8aaa0ab98420cd851613141df0388afe08486421ee98fa685833614582ce) (ReplayFast.packedGroup 6 0x66693265e6848a4ca421708581261de873e287899a04f873a04a859a0bb841e2d2a58e3899aea9d78bb602a851e0de9cfa73b9cf671e9cea34785dd0dec77e0de9ef67bb86ce7ba477f7a19e8e1b39e811cec41e287873e08581262e4813e1de9c0296382ee983a416377921202a4557287809d085c2160d9caa2287a141085ca1e2738b362f28a1e2738b3689889d6368873e84985561de8bb62c0836611f821602943672878b022738b36898873e42a85561dea1ae07687520b481360b68365085c6660b2966e085966111fd49654f847e1f645571cf8a1e4018bc61ce8aa236e8712155477b28780f2014816a01047731d396491cfca1e370873e027475f07e81f201547373c2868d1b3c7361b390351d6d78227e97851d0ca1e37da7811cfc16e2e4873d010c1f207e80411cfc30204e84ae07c80411cec9d62748aa28ee473725788ca28146db04580c6015427f09f86d91ccd35666b472f1668182253a7c232d438b0e296250e6c39a73c472b6458fd664345070ec81e50eed8ce0ee83ae79d4207081850513fc7aa13f472732c8cbe13f43bb0ee98cd1c8caca831471f15084b5081c60614041d7075805507fc1fe28f820612d80ca17d456315880551c5c5360ac470333583ed1bfc45a92346fb168857284546ef12d86df07c85411b5c7a20ff402b5cd8029055c15600a422b08a80291afe48600a458316080291acc71600a45bf16f80291aae6ae00a468b1ce8029152c54a00a467f83b8029149c52600a467b8e6802917cc5f200a44af12b8029109c42600a443710d8029110c44200a443310c802904ec13a00a44171058029107c41e00a43eb0fa80290f9c3e600a43f70fd802919dcd7600a452b14a802919bcd8600a43270c980290f8c3e200a407f01f8029000c45a000465f1e58b1d196c45a0a6465727a9bb62a398c9193c54e170463b2a88aca2b19bb10abc29249b401f00782ad01fc01e01f4157007815508ac01e08a4163007816118bc01e93a460b0078679019c01e01945f7007871d12dc01e12d45eb0079dfd16fc01e16f45e300799c5175c01e67245cf007987516bc01e4914587007988515ec01e8cb45670078609154c01e4c3454b007953114fc01e8914537007a1e114cc01e78b452f00785ad149c01e601451b007a395132c01e36044b3007a6c9081c01e08144af0079c11124c01e49f427f007827d123c01e841446f007a255119c01e459426b0078269113c01e8424447007a10d0fbc01e30c405700780550bcc2f20fb83aa0eb9d3d0fbd1ae7a7436f1baa6810c6c01e0fb42cf845854105ecd8e00a414391b802904ccf0e408410b113802902bc13200a40532e48012923404f3ac82cd010c01e0c0a3cd007c32a0079ada1234033098811d007c0520428a1e9e0810a014801e2878319007c10a00c80522879a9e37b8dde014810a2879a9e3708fbe4af801e1468c06428a1f200484b21248bae2148a4230580422e4812209884460a690021a986be0db844e16894ca13392ae737403300c804e02b8141007c01e02bc466042401f00784b212b9431007c0ae00784925119429007c10a007817a119d0a209ecd9200a417b12b940d007c01e0ca84923f49429007c10a12480522879a9e368817a007901e50a941a501917219b9309007c17a014810a2878956309849230184b23a8884a307a0a682b895e82d8d9e0079e7d05ee296042c4b21248052214832a522810a04f817a50c942a506940e3978c5e501a7c236882790a8c752874427b04290be27f810905ec2e6042c10a04fc13e00a410b12484b20ca948a51d947e04294223098c063a8817a51485ea4af851a0a8827a4088052212a0a6257885a82b8a1a50e42a312484b20ca948a3098c063a882a211b9fe90a8c492408427b12484b20ca948a3098c063a8902282d40af12c801e00c804e05080522eb8a1209e8ba202b9a9e265935a1198dd20a844b3014a31600a801e123c48e4fb417b124947e05e933512bc032013801e05044930ca84ae12c84926158051131e6c200a44b30b784af0ca92d201498560b992f1129c8c675a44930b69421123c2e646f446f3828dda6a74467014884a213a0e23769c150cac01e00a42a30988bd640042971d0802909ec0522848dc26a742571fd8001079c1e6594875662841e71dd87525a3411f2e6845a6e6402b04782de04782d600a419f2bb9ac500ac19e2f3802a0a5901a52441c73ff87e6592402b00a8bce067c2e6047402b071802a72a819d00ac11e0b5802a067ddca047402b067802a079945a0ca402b067827a47590b211986fe00a9f3e09594f24c8852e0a8951509ec11e0b7802a0479a26067827a09b811e27f89f24ad92b2540950621c9509067c11e14f84663ac811e2b68b6e00a875e92c89f204782de542811e2db8ada3ac802a1d7a4b227f82de09e9506540811e2db8ada3ac802a1d7a4b206782de88d929a4388a0a368a56a12494f1119deda04742a33aa91d647691de42c888a))) (q (q (ReplayFast.packedGroup 6 0xb681222e4a14a041825a04f948e83c94a663a82367678df22879db252b8daa14a9495059cb9284a812209680a63f68f660488b92852825a04f8bb60598186090825e0aa41670598fda3d981222e4a14a096813e2ed82da192847e52a82a211c929206a8cfe287930a4a394b1059c12209680a60b48eaa048825a04f816606482da52794aa1d29b962e081fd064c12209686e20cb4167048825a2e4a14a04f83e20b682ca88794b1048c19605983e20b4805206481660859012401804a048813e06a8bb611c82da11f419305982164049006065804a0488fce04fa29609b8b92004829a02183fa0b4970a59b96f20b896d5059cbb63f381220ad8186401804a070804a05982b606481222ed8fce0618272065804a1d382ea080a3b50bac6d259f41930ad819609b8b92004a13206442cb1b49e2a1dc949909cc196012827201281650add01201280a509cc746183964d065c04a06541ff0ce8439065c1224048fce2ed80a606181661d2832d059d0062ed8fce04890120298186070a296059824219987e63ff94b1059c12240190123f38bb6029a2960618242070964a0654123012813e05982aa401901207f96e25b994aa199964a1d4874e0c8812219e967907fc13e05982aa40190123f381fe097c7562ed825e0b28409097c66259241ff04f9012115416749c8241048cbb611f82ca59740530128b9284a80a5012c04a2e4a12a8a580520ca84960594053048804a00c832a059a2961178052076819390181921ef86f5048c04a00c825a4018fce0ca80520218b9284aa29604f99e250f99ce12c8eaa1d181f207f854218b98d26ed99d5012c04a00c825a401832a0598b9284a82ea01490063f3813e04882da57a41ff40180520218b9284a80ae0ad412304882da4bf412307684b21d1846a2de89fa09c885a6e2404b00c825a4018fce01481da2e4a12a07f8ade0128e5e0948cfe49781221ab86428de412307686c612c404b07f8032096832a0598052101825e1d1812297c84b237a8e1a51a8049101c05207c80862e4a12a28780f218b82da4bd425f02b805207c900602181da2e4a12a04f825e03c8146101425f3f389de0ad814609799ee51588921508f4287e98dd0add84212d82261a386ad07fc0ae0ad840e01480862e4a12a04f95ca57992f62c083ce07d84b212d81fe3d08a1e15087463a995da889953d103c32a0b681650adc25a3f3832a05982da014826204f811e02182aa4b984b214d84b63aa8746051a1ce4a681f246385e267995d1096c32a05982622e4813e93ea20a9058aaa61082b60518746096840e0aa85fa0b695d211299e6463929a874444b04f82aa57a95d21c499e6112957917ee4fa103a2960ca8166117c2da56b440f096832a059840e0988b928828aaa0ad8052076a29604f86c611782da569445f0988b928828aaa0ad87466108ad6905805202181da8a58fe23aa845e50f99d66ed81f215098d1117c01205e85f23e88f3e3969b026c9440f09682622e4a20a2aa82b61d180522f489de0ca8166076840e09c885a2de919e46a90b245e896a2c98fe26c9440f0988b928828aaa0ad874601481da9018fe20988b928828aaa0ad874661081462f489de9058052021813e0b695be4b695ce22485f23cfa1fa1b7952d096c13e8a58b9284a832a059a41693e8b928828aaa610814609680520768496101c25e0b695c9097c272467a1de67982da576425b0b695e5059cb9284aa2960599982097825a670425f04f9996401a31693e959e66985fa66c425b2e4a12a0598262096811e66c425b2e4a12a04f81666658b828a5998250980a201480860768a4e09c885a21f91aa45e919202b99a612d8a1e905816a1039bc20399d79059c0520768b9284a81663d9825a293a4061bd874619086ae12c425b01480868a5813e00c82aa505997a12c8746874929a463825a6678a1e03c811605a875d096c25a6798146086425b11c80ae12d814615099e662c416709881663aa825a04799b5096e296098813e401a2428c5a4fa2aa8ad61df95960aa999e65e98420ad80e62248942051874626a817a17c918a465918e3cf916a416929a23781b63f28cda70941672b88a3601481da8a58b9204f8012059997266194024ff8b7a401a2428c58bd22aa99762779842250814605e871217c8fa26518f3e39689168d4a21a4678862217a1de8cea35626b825a097889a369903e4878d59059ceaa0598052076a29604f8fce401859a666942e2de827221684b21d19715059c0520768b9204fa416059998a78d9789059c2622e4a20a2aa82b61d198420458bd22778052076813e101999a5028712652845e62d81661d744073aa8ae22de82722169b4645b971505fc17e532975e101959d1dfd95a65e477b83ea306525465f3a885c9158c7969c7865e15886c91cedf0e85346d31e5860d122d75e532817e12246cf51b86ce1b49db51b3cf7a3e19dad177c2aa27e9979166d99a27e9985122c406103437b3778bd10bbd986) (ReplayFast.packedGroup 6 0x20ec32a4b348370ca96b120bc32a665482b0ca9991209c32a66948230ca9591207c32a5ad481b0ca99a1205c32a565480b0ca99ad1f6c32a66c47b30ca99bd1ebc32a67047ab0ca958d1e9c32a567475b0ca95a11d0c32a566472f0ca95491c9c32a53447030ca956917ac32a65345d70ca902116dc32a1eb45a30ca87a5162c32a631455f0ca98b5156c32a5ce45570ca98bd141c32a54945030ca98c113fc32a5b0448b0ca96bd105c32a5ae43df0ca968d0dec32a59543670ca96c50b2c32a528421f0ca87a9068c32a66e41670ca990d03cc32a011809e28780f23898dba36c8dc205982fa04f81a22278b0e8a989264708c860fb9e2615787b21ef41a30ca87d603c8046287a26204f8106068821e339a62a0149995087c32a287813e17880160148759068ca1e1789cf271581a276340f30598a1e14a821e105832a03c826e179427f401a301087cb5a27382ca8fa41670598a1e1558dee2f44167011809e2878e26370813e6e4a1a61f58a1e03c810605b4047287a2626e4804631b8d162088cba2754047287837a2878046027813e022a58e864811638a804a1cba76e2d68b5e0ca804a0be8a1e8989b921f680462f2865a2a985e6168858a1eb850617880661229d21011c32a31b82fa2878baa14a8dc21cf808a175803a29280462d0851a695889e2c3a7c271385ea2d681666ae84fd011c73e370852a287a2620be80461f68501011c09e14a873e3708a1e0be808a1758e2a401a26205c83ce0ca8266011803a31b82fa3459aca1cd87261d7821e16d855a1ea409f1d0809d05bc32a1eb8506129409f287809e9e0412704989d1059c55e09f409f0ca880a70283de4018dd238187d628786f2027811605983662728b362d68b5e012865a1d780c605b92121c096021eb84a517ac15617a8ad1059c32a0bf92124db81664d3409f2878dd2027480b28780762028dd2205866e04f8a1e0f3a1f1202c66e202481703ea2de22b89d5204ceaa3978b7e3d09af68b6480b287928e04fa1f2041463b0ca805218e48073a79a610e7c32a0e747ff03a87d5178c32a17847fb24b87d5125cc0a0be84951facfce05e87b91f9e33e1f547db1fe9aca32f8c6e0fb47d71f580521f6422b1e882291f5c32a1f987d60b795891f9c32a01296ae0b195891afc79e1ed879e09b86be156813a02b85311f6c2e61f5c32a65f82da56c432304e8321097caae097468f0ca868d1c7c32a0d6868d134c26e6e1421b086871d0d5c8b20d58cd50ddc37613447d303a86cd0e0c32a0e044d310c9bc614041d709a81d5111c26e11140ff0ca80fe27f84d10dbca46304836e48447c70ca859a0288e5e177445b2ce8b621964127049a76d018c45a018410b1168109102c45a102429b11682991b3c45a1b34273116827109fc45a09f41231168121050c45a050402b116802901fc45a01f46bf11686bd07bc45a07b440311684011f0c45a89447bf116944d1a8c45a1a847bb1168b3d1edc45a90f479b1169bed1e5c45a1f4424311682411e4c45a936478f116a3c9111c45a111478b116a0291e1c45a75147831169d411dfc45a75347731169d491d5c45a78446cb11686c91d4c45a747474b1169fc51ced1a29cd803e12d424b1168249123e4a20bf8236123473322c8ad20338cd51cac18e77b471311b9021064e1a6470819248843ab2ac83a91c0cb4a17946f766e82de567463b6318fd263045fb11685f912ac45a875439f12f84aa66f425711682550ccc39e0cc9e550e4c3921bd43bb0ee86391bde52a1bd9b5271f46f70eb88c10a8c07604582a11b7c32a62546db6bc8fda3f995f11b4db4e1ca41932a9a341004c0122e381911b1cf5a0fb46c38d589422ca43730dc9ec1129c4a6759a08e233a095129c4a675888d282444a723284a51abcdf648446674708a2286743737cd83727f246630b782e6534465f07d93750eacaae291870103fc0fe664439394a83aa0e4464b77683ed18edd2e6cf9c7d183dbbe62f8762653457b18b84b514cc53615e421b14c8219182df7e73188ce7e0410b0be830204241630588a8a01545fb4018fa1178c0521ce45d70589399173caa62a89c9115fcdc205c89d5158cfee04d449f1198f29126c98231e44970c18c2a197446b2c5846911fc2da539446b3c9a1b2119445f2cd8d49115c49e3ce444b3aa8b6e3f7857d0e5ded279b8396725443b1b0a3d10e4c3920ef9c75103de7685b9edd102c24234f8d2a042429b0988ba612c8299101c0ae04e85cd0fec0ae12d42a302c80550a5c2960a8437f1168fad0ced35664887310cbca3e04f91c10c8c0ae01542eb0ef8fb90b8c45a04242cb37b89d10adc3ae6be41233e981223e842ab2c588750a8cba63fe817a3e88faa3a18e723d485d614942730f88561097caba18e419f3f7819d096cfd612642333f48231090e53a04242370bf86d907fc30639283ed070c2fe18241ab069837d065d1aa45e885a2dea2fd048cf4e14f40530488fe2014419311b8fa9048c2d2)) (q (ReplayFast.packedGroup 6 0xd9881e7908415054cbb604bc05205d40fb7fd9d0e2339ff903bd5f21b8957d031c8160b7880901fc07e069818e77a407f718819a73f402f0698729000c02e131800100bc0023f3802e2e986a900bc25600b40672508daa9ca81528ad402f0ca806600b406f14aa021019cfde20f402f00087ea2e9865a076832a3f3817a8c0813e00b8f4e3d4806614687d6201884a78d8339019cfce000817a69887ea2e980ae8c08f4e031807e14986de2e9865a164829a1688ec6196808614d806e1678065031c0023f385fd01bc2b219680c6045875d000c256211806e34487d613e80ea00080ee1ec8f7a3368fce03e86d20c783429bb835501bc38a04b800203b87b23df884603e86d23af806e11e8fce1b682aa1f583760398f2a3cd8b0a0e38456091a34a7609d7a382837273a438f3f388460dda2d604b80ee1408a12251a2be951849d0e2c0fa1b488461a0884603e86d23af8fce43d81050ddc84603e86821b4412f03e86d2211868201b847a03b881a21180fa1b48ebe3f390f61f5843a635919641684fa01b847a054851603a81b503ec4fa03b806e11e884600080fa0d086da2b9812e48f91061fd839e33f813e0dd8f8229588566f982450ddc0ee01b847a00087b22068f6a19c437314584f90d5c13e0e3412f03b84be00040fb29c884503bc2de1b6406f1b682de11f8fce14a806e03b843238840ef0ee806e10983ea140847e3f3884614a84da13984e236f849e119868213e9c0e0af8ede0dc838a2d9406f140847e3f3884614a84a615185ae1b680fa11984fa3c98b1601b8dc204f838e97b8a3204b406f3f3847e140852a21184a615180fa13e86da16b84663c98b161f580ee29c834238b8e2216089de0e3a33601b84ca1bc837673a83a272140fb14a84a63f3847e36f85820e3852a38b89de1408c121498d4e211854616b83561b6800229c834204e85b20c88a4a3c283e21f5806e03e89720398f7a73a87f21ec43e34828b1611a87de99243bb140847e3f3884614a83e219e84820e3840e1f58b1612985460ee85ae36f835685c84ba11a91a2187a649151cc1a19d8525129c32619b82e1120c3e214a858209e8db636f82e20c983b9103c4a62118a720d084820008f7e10345035208fda20f448311f8fce211852a2778e3238b867609e866e36f8dc20ee85460e3447f2118d121f5813e0e38cda29c834211f800212089fa132c7d6000863e12fcf7a129c2561ec448327d863e3de84bd11fc84613e8d121ff440f3de89710eec46616b86c5070c13a02b81c10e6c6760b842eb0ee82ea633839a72343330cc840d0d8c0ea02a428f0d886060a343b312987f9079c3b207943df4d887d50c4dfd22339fdd0bbc9321f5428328987d509fc5a61da426f2c48d6a05f42332aa84929a14217198847e21041af1df818e1d5402700980761cea1421b740ab02a8381018c92e01887d5064c3ce199418b0b183dd05bc68e170415b2e986b1052c89e1f541272c387d503ce2f21f540c304e86d5028cf0a0c8409f1208189011c0468a587d5011c8ba04180460278a1e04f8baa03c82161cf812636c815a1f58b92615804a03080a233987261f58cde33980e605289fa0da414b58b9d921dc831291290a63df912a76786e637b812b1a48241028c7d602887a614084fe039814a1dd9a527149d6604a9311030c0f2615815a1f59e9a0858a1e04f80c220b80a21e987da039885a7639cd675e40c303c873e012815a1f59e9a0278a1e04f81ae0309006844879a05b40c306b985605687d67a680f21cf8216287813e2ed804a030859a7c18759030c7d62bd81920399d8e17789fa20d80c215741af0498a1e377a781064cfd205d415b7a68a1e04f889e2c3a3128a341276158b927a680f21cf82160278a1e04f804a0498b5a09f815a2858e1e9d785e29ed86ce0bb415b0278b9228780f21cf804a0498b5a09f90aa2528b5e6159e9a085804604f8bb63f381768a58bca8cd865a1f58ad605681da0398e26336819219085761ef87460bb8f4288f82c613f4193336a7b60bb805a19381ae17787c6028817e3aaa26d03cca1e0f38a1e04f80f28cd808e22787cd03cc04602782e20a08e1237ba28e1f5804602782e214a8a1e02b804a983816e2d68b5e17940472e48045030c77608c40470be809e287813e2ea804603c86f610d8e260128db204a89c66889c020309c0a06487d605b826e0c984c91bdc52a84e40f301280f10cac32a1bd44570ca84550dac32a0da47130ca87111b4c32a1b4460f0ca860d198c32a198443b0ca843904cc32a04c433b0ca8339166c32a166417f0ca817d0bbc32a0bb45df0ca85dd1cdc32a1cd484f0ca9bfd0ecc32a0ec41e70ca81e512fc32a12f40a30ca80a10d4c32a0d443f30ca83f105dc32a05d406f0ca806d13ec32a13e40df0ca80dd00bc32a00b447b0ca8479091c32a091429f0ca829d0e3c32a0e343430ca83411b6c32a1b6484b0ca9b15211c32a4cb45e70ca85e5210c32a5e4483f0ca941d) (ReplayFast.packedGroup 6 0x10d8012001844274c40070349cbe004852a1d4801a74e9c7e3168f86348a0d6166920e4858612001a18285683da88b86921a69d2201a9c9e0e484863799d3501ac5c2185828e3048635006c01a0349cbd006c15e74c8d2206c9c7e314807200690d6437a15a49091e671a86ba412401b08e81b20579d320f2806a429801a0518112027a5fe02883da7279d224f98692185803a164863101ac15e74c81b271f91e6024401b06c9c460458e4a0c180720239c7e1d49a46690906600686921a685927489c6a01a824a2938a6207a81ba15a80560328619092c08e31f81e304f9155006c15e74c83da001801a44a90661d486e60b681e2024423b01c815e74c81b271f8c521d49d061a783da001a222429906644a86e60b6a66271a813e41240730579d3274980722579d2a004823a3869d3d08ec15e74c81b271f8c521d48d220f280120008f7e356852a37c8046483804a8608182028407306c9c7e74980720579d32348823906cc436004415f1108011034c41e00440931649c69004c7527378092336815e74a81b20429d3238380d274f80021fc8f7e09c85021e380123968d02011813e012824a093c8220b1881d092c89209287261ea87a60b2a19a884a25d092cafa0b1a1fe13fa13649a87c906cc15e74a8dfa024415f06c9cdd024c09273781b274a409309a86f209a82fa74b9cde1d49a3e74c824a145851e13380920dd813e0118ce60578c8216e82923df8f723e29d3e4048bc2209882e1968892066824e1b042930a4901240187ad0a4ce2233285be16287ae146849d057c75274e85023e187ae4048f29024dcde1479d321d4800274f8dea74d80926aa8c9274c8c3a1d48f663e19d3a0a48ece33a91fa860815e1639d05057c752057842672f429300085d674f409374c9cde0009d3e37a9d363478c921458c3a04fa5b62668dae48a91d23569d321d48f8674e80921638426741815e72f4273012884d092dd2e09a824a7379d3230e87520be800274f8dea74d8d1e09c842672f846204ea58a29d855a1488f864399d3a86085ba16382ce028427373787ee1d4426b0ba8216092c04a02a41cb1118189034ce0e0dd800274f40a37119cbe10f9d35022c2fe0d680a1018c0d22aa8aa62a8826a0bf808a1bc8e2633284f210980ae07285720188f9e0928d3639483260fb40631fe8292332806218583b2092869a2d68d3606289ce09c8dc9072c26a1bc8e2610980ae13c8cca02282fe0ae84ee0c9844612d85b5034c3261bc8e26332826a0bf84260348f9e0ae824a3948d3611b844e3d840d3389832e03480ce1fe8292482813e13c8cca01883120bf81c20d08ad26078b4e09289ce07286166a184461f8818a16d869e01286b10d0c62618882b90cbc2fe0c88f0a312426b0bf809a0cb8c86354920a1bc813e38991c210a8cca0809c1e3a083a20fb84da83f80d209a424b1fe829201883b209285e90aec6ca1a581890a4c3560d041431e088ce1e24043010814214b818a01180020a481428318aca098820212c82ba123810a3848c0a0c18e1a37ba51291a84c1123c4b207e848e09882ba00082920bea73608584421ab44c39cd86950a4c6a612c422313086a1050c142831822209882ba14aa4c1050c04204fa0c62ad82622ec84b20a482fa3088c2a1ed811a0508f61010e0c6088804297c405f01782ed130c6aa13046971fe83b2018869a1a583567d546b303f9b8d151c43a12f85451aac6aa1c146a70c183021ed818a1a886a61aac69a1a59f591a9c3060c087b606287061a842b30e68456876405f000a5b60ac89fa01745fb40485f90d4c17e1a38352087a01d19fc96e3e341232e3817a04885fe149467b1a9818919ccb362d6837d199c67e06245fb14a8b120dd843a38c8e2e34a8dbe1198f266a685fa16b466328082b1193caaa2b284c9190c9fa280882917ecc7613245eb1a68189166cc523e19a7e4f744c31b2818b13085ea166804a06240f30dd80f1130c59a0b784c117ac2da16645e710e8581166c70216680521c045e323382ed177c13e10a459b0b984c1160c4be05284c9157ccda9bb8439130c4c217a45470e5814a136453f2ec805620084b5019c9ea01940ef03b8741146cc2215142ab02382a9140c17a17e44fb22e8b19139c8ba21e44e322e887d136c9361f544cb24987d512fca1a1f544bb24087d5120c9061f5447f24287d511ec8f61f5446b23a87d5115c8e61f5443b34487d5106cd061f5440f34387d50fac91e1f543e323f87d50eec91a1f543a32c187d50e7c8a61f5439b22887d50e5cb161f5438f22a8dc50acc2b276743170e5841a0eb83150e2cfd2204437728b87d50dcc9ea355417711b853e0df41070b482c605d402704189062438025048cc1239f81210d5dcce23188d273243437e49f8e2329cd10c4c92e1f583420d5831273b435723188d273a434324b87d67f79cf22329fd50ced1c225d92790c7c97e93542b382a88ce82742ab2609155095c3ea0e642470b182da13f8836)))) (q (q (q (ReplayFast.packedGroup 6 0x1ea401b00481360b982d60b2401304f80022ed804a2e4801a898812e04f8b92006a2620128bb600081062e4801a898804a0b684fe2bf804600a8b92006a26201281262c08011011cb920068bc900ac04a011802a014881d00ac2c604f8b92006a26201280462ed800252b95be06195d9006c05204f804a0da804a011824e00a813e0dd801a45f804a26c837a14a82ca03980024048a7210581aa2169d025109fd900ac376006917e01282ca2be80122c080e689083662e0a2fa1ad401b462916a0dd8892012801a0b28afa039828a90da2fa105401b04f804a00082c68a48151004c13e20d84162de885a0658a5639685020a740033f380022e480f201280469e0a4fa2f680ca004801a3858e0a14a81824f3807e06b802a0338141006c01204e80022e480ae3f380f293e80ca882804a006809205e85f214087ba17fa11a0428592167846e16e81f21d780d20b840930008fce2f6a4fa2e480f2012804601fc13e4f380aa09180a603a87aa205885a1e1401b00480022e48fce03c804a01181824f38401004c0fa3f380022e480f29e0804a4f3801237e86f200682ea02a401b0068fce000a78200486f237e8b9203c93ce03e8bda012868e070818d006c13e0008b9202b80460048d2e10c8fce9e08dd605e80f24f380fa93ea20a2a68bda0128baa06080923de807e8308e460ab81a5004c0fa04e80022e480ae3f3a20a2a680f201280462ea810a0048cda00685f2140878e116846e164875e16e81f216a82e202780d34f38aaa2a8996209b80d605884de1e58381006c13e3f380029e089de2f6a4fa02a809209187f603a8f7a1ea863e205401303e810a3f380022e480f24f3a20a2f6804a38880d236d8dbe04881e60b8801202a87d202440134f38b9212981fe07285ba169801a12b801205f834e09b41e74f3804610985da063d21202a41233f3810a0488001034cfce38880022e480f24f3804a011823a06385f2034845a16e81e503ecfce0008b9203ca4fa032a78201280463858e0a107852a4f3818e08e85f2033802a034845a182869e16480f908ec13e00093ce0608fce2f6a4fa0248f7e0d89c5a0918779063c002011804a0608fce14080923df8f7a1b3818e78c41a73f380022e480f24f3804601281822f681a6044801a7108639029c562029423704f931d08bc48a04f800208b882908cc396179422f06181a1088d3ce03d839e132421f0b18489081c2620108659062c6920d4415b056818903bc69203b41ef1af818907ac69218341e71a48409078ddf606241cf1a4845106fc6920fc41bb159818906cc70e06241a78ed8189066c69244841931e4818905bc30e062415f4a28189045c54e06241131a485b5043c692168409b1e78189023c69208740731b8874901ac17e001401b03980ea01a400f14a808e00980a2044801a0038e26045807209582ea48482fe16c843229b8cd204383ee0818e761978235006c0a20038e2609e81124558e2e05e83ce175400f04580a20448072095800e000808e026813e94d915610a8a3e057801a0bf83ee05b81922b0860208c9ab60f98df60b8419328f920a0a9416f1548e4e390816d006c46a11f800201c82566a9833e37d810a0b883ee1c483e60648ad20068e42947837d064c49205f868e058c332001415f02380a2044813e10a8419026c13e02380a2044842a10e400f02380a204485de0038072028809a17e400f04f800e0288112106808e10a400f0288112003847e023815e2f2409b0c0810a0268df64a3415f2628b86455411702a8032028811202381e1044cc7631a8e25034e11206240cf84485b5028c096028837500ac74600a81e5025c096085409b16c82e1025c00202884ba1208072057809601c80a20f8848211584ba000852a045409702884ba1208072064807202883e2120845612e84be1ba82ea06f80961a38a720aa85b213d84a5025c07202883e2120845612e80961ba82ea06f80d21a38f0e3c085ca2b4836e073856a03386be08b4097058809600080a212e845612083e201c8282412811214a82ea07b809a080831d026c52a0bf82e213583d201f809a0a581c21a341130448e1a0ba86ea03481934fe9b6e6b083ae68d416302884ba01c8002120815f0c58e1a484413752d82d21d0411738681130bc84120349c2a0ad9a6d034c1be55340a30328b9a6e78112028813e96d807202b80d22ff8c0a19b82420238dc20478b5e0998161044c0ca04493ce2e681360628e1a02880020458df214a8072023849a02b80d20888c0230d82021a9831a19684d207985d21449ec68269f3a0d19d7504ddba203241170288e1a385852a00080720348bfa31f828e4f38316085411331f80d302385dd032c08e04f84e1028c98202384e210a8c7e6de409f1c687ba0f0402f00b8831026c80e026819a0698f86716409b0f58f86024c136213407304f8c86026842a01c8376064807304f91c2321809a1b782620808d52196406b53b86e21c9401b16b85d5001c012) (ReplayFast.packedGroup 6 0x3d38b526988ba606c8012131801a03993ce0038e1a96d810a04a80160118005005c13e00484c62e9868e09f81560c984fa192400f04f801a4f380e60048022190800a00a817a12a8f526988ba606c8f667648772005962e07485c204a8c5204386063848092912400b04f817a12a8f4e6988ba6008801214a810a00d8176002840e383864201b400b04f817a698802200680120038dc237a80fe009803a002402705e852a04284aa3d38ba600d8176009806901bc06e006400f05e852a04284aa3d38ba600d8176003806b0c98c8900dc01a004803a05e867214a8dbe69880723898082003810a00a84aa2d18b522e981b2131806a0ee807600d80f617284262a4403736f852a9a2803602e80b21cc8a921428ec6086808d01ac39a0bb85ce1a38069020c13e00484c6008801a96d838e05c802d01cc13e008801a004841a383864201bc0e64f38009017c13e004820e3894053155882a1958819012c2de006402b00a84c600680470b7803f008801a004884219a81a100ac012006802a00ec0e2085402b00a80060c184c604e80ae9cd8022006801212d802f0b7822d00ac17a1f0857684640230b6801b008804600b813e00e8ba605e802a2b58022011801a0008eaa01287aa2dc89fe93b91d642c8052141830a06c816e396817e077403b01180a604f803a3aa802a2b58aaa011801a01287aa27fa28a096403b008804600bc2e61e9402b04f8022011801a004802e00e814e2bc802a4768cfe00f81da0108746017817a2e9804a1ea88161e989fe297819e39681b1017c02a47791ce00480222bc8cda01180020b9808100fc03a04e802e336805e01b800200880122bc802a47791ce020849617591d642c801a098803e14a808657d94ea147807207b40873aa8ef26ca817e0788585020c75a20587a6397a38501be12e006405305e801a000852a199804a0428051017c13a0d7801900ec032006402f0068262047801a000802a47590b200e804a20e802e1418666014c0c206f402f04f804601287aa27f80221e9881600e8ba604e802a475a1de053802e000830a0dc81b22088e5a3a68c5e455858100ec04600e805203682e604f802a47a905a47590b200880461ea875a1e9850627f917287484a211d81b5014c03a00fc0460b9813e0088012175802a47791ce476888a33f91d642c8af2011814e00087aa1d6872620587a614189fe3d0995e3978eaa094a1d2040830a1cb844a3b982f604583be746402b04f80120088af2011814e0008bbe27f802900ec13e00880121758af2011814e00b801a000852a01b8e3238880863688bbe47590b200f803a0258722017403b0088012175852a3888da2042807600e403f1d187a2073809900ec01a098800214380f600d803a14c81ba1618746073402f04f8046008817a00b809e0008d4e05380122bc89de2ef91da22282e61d688161e98f42960402f00b8ea62b18ace05e804600f84ca2809b0a014403f04f8046008801205e85d600b8ac600f801a098808100fca6e028402f04e813e19b86760118022004817a175803e00b80a20a1801a0988bb293582363548d3a136814a04684420ac819a07b40a300086621fe402f00f8022004817a175800202785b2028802e07e81f200680ae14f804a20e402f0008022004817a175803e02785b200b80a32ab9a6e70685e270a402f05e809e00886f215b8496382803e00485d6000802e00680222ec88021cd8321027c2020289a4d00fc0760278dd60068bb219d866e03d803e02a40b702b85f6292832102ac0f662e83aa02d409f04f801a098809e020c11e020409f1108012008817a1758e2e3689b0a05e8d4e008804600482e60ca80c60e28759008c09e468809e00680220d2409f131804a20e801a02b813a02a872e6dd850602788223c2857902ac13e02b801a098804613180a6012883a04e8716051831a1d187aa27f80023aca31a096929a2a08aea46385468d58821029c2e61d6409f04f804600082e636a87aa0e98759024c0020c58e1a0f1408704f89fe27c95bd01fc43a1fe4053006a28a011804a1d688162b68259012c2e6011c0125398052000801201184c657c8742012955e40b92a2450874e006842203b81ed014c13e000801201184c657c8742571804a557902e4a5910a4bb801a54e804e57594e61d38336191926217b820a610827604e853a05a875e075404b00682629a7813e004804613195f20068f4257192ee00087461e8953a19595d60898f0a610813a18b404704f804600495ee57187424bb801a09880029ad9b7619e874654e8f4a19595d6101811e57c81c6578404700492ee006826201195f22e9804a19680ae0a680861bb810d012c13e004955e01195f257b8eae03795c60068002199815a54e8e5a01395d604f8ba600495c64bb801a098800219680ae076808615e9e0207d95e1011c01257b80de00682620118746592811e578404700495ee5578eae037874200080462e68a865784047081801900ac2e6)) (q (ReplayFast.packedGroup 5 0x37a8e020fb80560fd845d00dc01a0088012098821d00ac13e008801220a800a396880a005801a21080e21578e92482883e000813a455802a69b9d8a009885a83f83de0e6846500ac13e008801220a800a39680160068842038855e131883e04c800619481663c2802a00cc13e00680e20028e5a0088012190885a9bb9d7a0ed8e1a73a402b0f7839e0c8402704f8022004882a0028e5a005801a21080e21578e7a3a4883e0009d8a76c885a15183de206839a36a854a1498555005c0220048016202801f00c822d005c022004822e068800a396801a000801600781660378212722a3f2496866643485564988841007c13e008801208b81a2006882a0008eaa005813a293800a3a691562bf883e396816e03081ea3d29b2600b92924a58cfe473933e3b984be33687f9005c03e008801208b87b200381a26dc9649003c01200881a2006800208b800a3968166037a3f2592876e009400b0078036089826201280220048016202800a1ec802a4f3800e068803e59287469cd82c100ac01a012802200488420388016202800a1ec800200a81a2175939500ac13e00d801e006804a008801221080e2005880a20a86820038ebe190885a00a822a01685560258e1a0e14037006804a0088012087402b04f8022004804a005880a20a885a0068842038800a1ec80021b3866e1399d89009c1ee155401f0128022004801a20f82c604e848a0fe801a012802200488420388166194813a0b1848a0d78006007883e000802614a85421be83fe13a823d009c0120128022059801a210800a1ec80021d98555007c04a0088012210801a0598652038822e1a3800601e835d005c2022e68022004804a4dd86fe08b400f0e5843a3cc400b006817a2e987c206c84aa69886723cf802a002800e005801e37b803600987461f982de00b402700484c60088026006403705ea24d007c13e3d48f4e131817a042812a0ce803600e801e04380461fe804201d80be03d4047103841a0fb404304f8022004864e1fe807603d80b270882be03f8189007c25e007403b1c2a3a2018401f18a8d6a04484ca089840e007403705e8f5204a8ba6165402f04f802200480020144017002817a12a8f523d39a622e981b21318e1a3838dea042812a005868e1cd83260c883ee1c78ec6017401705e800a12a8f522e981b26988e1a37a8e0e00a8f4e00484c6008801a17180160438027010802d005c17a042868a0fb8ec6022805d003c13e002817a12a8f52) (ReplayFast.packedGroup 4 0xaf95aa057400f0088012006821e008801220680261ec826204e800620f8f420038f0a16182a2155802e1d8815d003c13e004802200c8006206802600e83ea0ee847a1ec8036202813a0058d4e20f882a0028002059800e0138e9239e855614a85263cb8ef604c80b602e8a92210842610b402704f8022004882a000802a07b816e009855500ec13e0028036187813a00c800600880121ec803a0e5843a088403b04f8262008801200d880a04e881a20f882a068800e11c8f0a161855500dc022004800a007ce9600740334f38005005c022004801a087813e008801220a881a25080fe0028e5a000801600a87b22e08f4619f402b04f8022004883e20a800a396801a00084c60688eaa8fc806605980c2155401704f8022004881a20a800207b855600587b205b80270138165005c13e0088012206882a25080fe0028e5a0008b823d0867d001c0160028e9604f8022004880a00584c61ec8f4220f882a0028e5a00680023a48e7a21080e2157803600a800604e915676280262168f2e15183de00b89b61d181ea064400704e813e0048022005884200680e200284c604c800619481663c2803600a882a396880a1578e7a3a4883e45580320f7807e0e6839e))) (q (ReplayFast.packedGroup 2 0x4f38231000c13e008801220a8b7a0068ae6003800a396800206880164cf868612f814a076857e155802649690b27d0813a02b800e008801220f81e215e40270048022068800a396800200fa379005c13a02b8022004883e14d800e0028e5a00680024678cfe42c925e72281663c2862e) (ReplayFast.packedGroup 1 0x1a0b7800a0088012000801e20240030088012001800208b400704f800a293861e0038006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1551:=zu 29 1 [28,25,13] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1555:=zu 29 1 [28,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1557:=zu 29 1 [31,25,13] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1561:=zu 29 1 [31,13,61] (by decide)
  have Z1562:=zu 29 1 [25,21,13] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1564:=zu 29 1 [25,13,61] (by decide)
  have Z1565:=zu 29 1 [21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2070:=zl 39 0 [38,37,35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2643:=zu 51 0 [49,59,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3163:=zu 61 0 [60,57,53] (by decide)
  have Z3167:=zu 61 0 [60,53,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3178:=zu 61 0 [53,45,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  intro h8 h16 h22 h63 h70 h76 h78 h84 h90 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34793 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 63 1 [61,59,31] (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1089,(zp true [31,35] [32] 0 0 (by decide)),Z1089,Z1089⟩,⟨(R u16 Z1644 16),(R (zp true [21,22,59] [] 0 0 (by decide)) u22 22),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.1.1.2.2.2,(zp false [30,39] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(zb 26 0 (by decide)),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1197,(R (R (zp true [11,21,35] [] 0 0 (by decide)) u22 22) u76 76),Z1197,Z1197⟩,⟨Z1875,(zp true [26,28,31] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u120 Z2659 120),(zp false [3,23,63] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zb 51 2 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1388,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1388,Z1388⟩,⟨(R u8 Z2067 8),(zp true [37,47,61] [] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u120 Z2880 120),(zp false [6,27,63] [] 0 0 (by decide)),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1549,(zp true [14,47,59] [] 0 0 (by decide)),Z1549,Z1549⟩,⟨bk107.2.1.2.1.2.2,(zp false [18,20] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3085,(zp false [18,24,29] [] 0 0 (by decide)),Z3085,Z3085⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(m.conC 4 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R u70 Z1137 70),(zp true [35,61] [32] 0 1 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1678,(R (zp true [21,31,38] [] 0 0 (by decide)) u22 22),Z1678,Z1678⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zb 31 5 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1276 u26 26),(R (zp true [11,22,61] [] 0 0 (by decide)) u76 76),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk45.1.1.2.2.1,(zp true [26,59,61] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,29,30] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z579,(zb 57 1 (by decide)),Z579,Z579⟩,⟨Z1413,(R (zp true [14,21,47] [] 0 0 (by decide)) u22 22),Z1413,Z1413⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,27] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.1.2.2,(zp false [9,27,29] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z959,(R (R (zp true [19,21] [16] 1 0 (by decide)) u22 22) u84 84),Z959,Z959⟩,⟨(R u78 Z1565 78),(R (zp true [19,22,37] [] 0 0 (by decide)) u84 84),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨bk109.2.1.1.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u63 bk45.2.2.2.2.1.1 63),(zp false [18,51,54] [] 0 0 (by decide)),(R u63 bk45.2.2.2.2.1.1 63),(R u63 bk45.2.2.2.2.1.1 63)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 11 4 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1160,(zp true [47,61] [16] 1 0 (by decide)),Z1160,Z1160⟩,⟨Z1780,(R (zp true [21,47,59] [] 0 0 (by decide)) u22 22),Z1780,Z1780⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z350 u72 72),(zb 38 0 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u90 Z1339 90),(R (zp true [11,28,59] [] 0 0 (by decide)) u76 76),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u70 Z1982 70),(zp true [31,35,59] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2772 120),(zp false [3,33,53] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zb 61 2 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u90 Z1443 90),(zp true [14,26,47] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,23] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u90 Z2982 90),(zp false [17,23,33] [] 0 0 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z994,(R (zp true [21,41] [32] 0 1 (by decide)) u22 22),Z994,Z994⟩,⟨Z1600,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z1600,Z1600⟩,⟨bk45.2.1.2.1.2.1,(zp false [23,63] [46] 0 1 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3174,(zp false [20,30,51] [] 0 0 (by decide)),Z3174,Z3174⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 18 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1181,(R (R (R (zp true [11,19,21] [] 0 0 (by decide)) u22 22) u76 76) u84 84),Z1181,Z1181⟩,⟨Z1843,(zp true [22,31,59] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 44 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1355 90),(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2038,(zp true [31,59,61] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u120 Z2823 120),(zp false [6,18,23] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z776,(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),Z776,Z776⟩,⟨Z1507,(zp true [14,31,59] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,30,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z1010,(zp true [22,47] [16] 1 0 (by decide)),Z1010,Z1010⟩,⟨Z1627,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1627,Z1627⟩,⟨Z2475,(zp false [27,63] [46] 0 1 (by decide)),Z2475,Z2475⟩,⟨(R u63 (R Z3235 u47 47) 63),(zp false [23,29,57] [] 0 0 (by decide)),(R u63 (R Z3235 u47 47) 63),(R u63 (R Z3235 u47 47) 63)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u120 (zu 63 1 [59,55,47] (by decide)) 120),(zp false [27,29,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1094,(zp true [31,38] [32] 0 1 (by decide)),Z1094,Z1094⟩,⟨Z1653,(R (zp true [21,26,41] [] 0 0 (by decide)) u22 22),Z1653,Z1653⟩,⟨bk113.1.1.2.2.1,(zp false [30,57] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 26 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1201,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u76 76),Z1201,Z1201⟩,⟨Z1879,(zp true [26,31,59] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u120 Z2671 120),(zp false [3,24,39] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 53 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1395,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1395,Z1395⟩,⟨(R u120 Z2078 120),(zp true [41,47,59] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2884 120),(zp false [6,29,51] [] 0 0 (by decide)),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(zp true [14,26] [16] 1 0 (by decide)),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u78 Z1553 78),(R (R (zp true [19,21,26] [] 0 0 (by decide)) u22 22) u84 84),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk107.2.1.2.2.2.2,(zp false [18,29] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3092,(zp false [18,29,30] [] 0 0 (by decide)),Z3092,Z3092⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 11 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1148,(zp true [37,47] [32] 0 1 (by decide)),Z1148,Z1148⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,31,61] [] 0 0 (by decide)) u22 22),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u8 Z310 8),(zb 33 2 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1283 90),(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1939,(zp true [28,31,59] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2742,(zp false [3,29,53] [] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨bk45.1.1.2.1.1,(zb 57 5 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1421,(zp true [14,22,28] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨Z2175,(zp false [3,39] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z980,(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),Z980,Z980⟩,⟨(R u63 Z1581 63),(R (zp true [19,22,59] [] 0 0 (by decide)) u84 84),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨bk109.1.2.2.1.1,(zp false [23,27] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk109.2.2.2.1.1,(zp false [20,23,63] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 14 3 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1164,(R (R (zp true [11,14,21] [] 0 0 (by decide)) u22 22) u76 76),Z1164,Z1164⟩,⟨bk43.1.1.2.1.2.2,(zp true [22,26,31] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z359 8),(zb 38 4 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1343 90),(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u70 Z1989 70),(zp true [31,37,47] [] 0 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u120 Z2776 120),(zp false [3,39,53] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zb 62 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1466,(zp true [14,28,35] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,29] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u90 Z2987 90),(zp false [17,23,63] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z998,(R (zp true [21,59] [32] 0 1 (by decide)) u22 22),Z998,Z998⟩,⟨Z1606,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Z1606,Z1606⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [24,51] [46] 0 1 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3181,(zp false [20,39,51] [] 0 0 (by decide)),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 20 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1185,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u76 76) u84 84),Z1185,Z1185⟩,⟨Z1856,(zp true [22,35,61] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(m.conC 4 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1360,(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),Z1360,Z1360⟩,⟨Z2046,(zp true [35,38,47] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u120 Z2868 120),(zp false [6,18,54] [] 0 0 (by decide)),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1515,(zp true [14,35,59] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨(R u107 Z2241 107),(zp false [17,29] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3054,(zp false [17,51,63] [] 0 0 (by decide)),Z3054,Z3054⟩⟩,⟨⟨(R Z1064 u22 22),(zp true [26,31] [32] 0 1 (by decide)),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u16 Z1631 16),(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2485 u80 80),(zp false [29,39] [46] 0 1 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R u63 Z3265 63),(zp false [23,33,39] [] 0 0 (by decide)),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zl 63 1 [62,61,59,47,31] (by decide)) u127 127),(zp false [27,30,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1125,(zp true [31,47] [32] 0 1 (by decide)),Z1125,Z1125⟩,⟨Z1666,(R (zp true [21,28,31] [] 0 0 (by decide)) u22 22),Z1666,Z1666⟩,⟨bk113.1.1.2.2.2.1,(zp false [51,54] [46] 0 1 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 29 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R (R Z1223 u22 22) u56 56),(R (zp true [11,22,28] [] 0 0 (by decide)) u76 76),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z1883,(zp true [26,37,41] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,27,30] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 53 5 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1401,(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),Z1401,Z1401⟩,⟨Z2086,(zp false [18] [40,46] 0 1 (by decide)),Z2086,Z2086⟩,⟨(R u120 Z2888 120),(zp false [6,29,63] [] 0 0 (by decide)),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u90 Z926 90),(zp true [14,35] [32] 0 1 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R (R (zp true [19,21,41] [] 0 0 (by decide)) u22 22) u84 84),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨bk45.1.2.2.1.1,(zp false [18,54] [46] 0 1 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3098,(zp false [18,29,53] [] 0 0 (by decide)),Z3098,Z3098⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 9 2 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1152,(zp true [38,41] [32] 0 1 (by decide)),Z1152,Z1152⟩,⟨Z1749,(R (zp true [21,35,61] [] 0 0 (by decide)) u22 22),Z1749,Z1749⟩,⟨bk113.1.2.2.1.1,(zp false [3,6,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z342,(zb 35 0 (by decide)),Z342,Z342⟩,⟨Z1292,(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),Z1292,Z1292⟩,⟨Z1960,(zp true [28,38,61] [] 0 0 (by decide)),Z1960,Z1960⟩,⟨(R (R Z2758 u22 22) u56 56),(zp false [3,30,33] [] 0 0 (by decide)),(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zb 59 2 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1431,(zp true [14,22,41] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨Z2195,(zp false [3,53] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨(R Z2968 u26 26),(zp false [17,18,39] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z984 u84 84),(R (zp true [19,41] [32] 0 1 (by decide)) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u63 Z1587 63),(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨bk109.2.1.2.1.1,(zp false [23,33] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3153 u127 127),(zp false [20,29,30] [] 0 0 (by decide)),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 17 2 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1168,(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),Z1168,Z1168⟩,⟨bk107.1.1.2.2.1.2,(zp true [22,28,31] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨(R u8 Z363 8),(zb 41 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u90 Z1347 90),(R (zp true [11,31,61] [] 0 0 (by decide)) u76 76),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2015,(zp true [31,38,47] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨Z2787,(zp false [3,51,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z729 16),(zb 62 5 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1477,(zp true [14,28,47] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,54] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2993,(zp false [17,29,30] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨Z1002,(zp true [22,35] [16] 1 0 (by decide)),Z1002,Z1002⟩,⟨Z1615,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1615,Z1615⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [27,29] [46] 0 1 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3206,(zp false [23,27,51] [] 0 0 (by decide)),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 22 3 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1189,(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),Z1189,Z1189⟩,⟨Z1863,(zp true [22,37,61] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2643,(zp false [3,23,29] [] 0 0 (by decide)),Z2643,Z2643⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 47 4 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1371,(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),Z1371,Z1371⟩,⟨Z2050,(zp true [35,59,61] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u120 Z2872 120),(zp false [6,23,30] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1523,(zp true [14,37,59] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk43.2.1.2.2.1.1,(zp false [17,39] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3070,(zp false [18,23,29] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨Z1070,(zp true [26,47] [32] 0 1 (by decide)),Z1070,Z1070⟩,⟨Z1636,(R (zp true [19,59,61] [] 0 0 (by decide)) u84 84),Z1636,Z1636⟩,⟨bk49.1.1.1.2.2.1,(zp false [29,53] [46] 0 1 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨(R u63 Z3271 63),(zp false [23,51,57] [] 0 0 (by decide)),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 1 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u70 Z1131 70),(zp true [31,61] [32] 0 1 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1674 u80 80),(R (zp true [21,28,59] [] 0 0 (by decide)) u22 22),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2521 113),(zp false [53,57] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 30 0 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u120 Z1242 120),(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1887,(zp true [26,41,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.1.1.1,(zp false [3,27,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u16 Z566 16),(zb 54 5 (by decide)),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1409,(R (zp true [14,21,35] [] 0 0 (by decide)) u22 22),Z1409,Z1409⟩,⟨(R Z2097 u72 72),(zp false [3,18] [46] 0 1 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u120 Z2892 120),(zp false [6,53,57] [] 0 0 (by decide)),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z936,(zp true [14,47] [16] 1 0 (by decide)),Z936,Z936⟩,⟨(R u78 Z1561 78),(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨bk109.1.2.2.2.2.1,(zp false [20,27] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3102,(zp false [18,30,39] [] 0 0 (by decide)),Z3102,Z3102⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 11 0 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1156,(zp true [38,61] [32] 0 1 (by decide)),Z1156,Z1156⟩,⟨Z1769,(R (zp true [21,38,59] [] 0 0 (by decide)) u22 22),Z1769,Z1769⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z346,(zb 37 0 (by decide)),Z346,Z346⟩,⟨(R u90 Z1335 90),(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z1969 u6 6),(zp true [31,35,37] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u120 Z2763 120),(zp false [3,30,57] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨bk109.1.1.1.2.1,(m.conC 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1435 u26 26),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2204,(zp false [3,63] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨Z2973,(zp false [17,20,29] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨Z990,(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),Z990,Z990⟩,⟨(R u63 Z1591 63),(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨bk45.2.2.1.1.1,(zp false [23,51] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3167,(zp false [20,29,53] [] 0 0 (by decide)),Z3167,Z3167⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 18 0 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1177,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z1177,Z1177⟩,⟨bk107.1.2.1.1.1,(zp true [22,31,35] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,18,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zb 42 0 (by decide)),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u90 Z1351 90),(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R Z2021 u47 47),(zp true [31,41,59] [] 0 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u120 Z2816 120),(zp false [3,54,63] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [11,21] [16] 1 0 (by decide)) u22 22) u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1503,(zp true [14,31,37] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,23] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u63 bk43.2.2.2.2.2.1 63),(zp false [17,29,53] [] 0 0 (by decide)),(R u63 bk43.2.2.2.2.2.1 63),(R u63 bk43.2.2.2.2.2.1 63)⟩⟩,⟨⟨Z1006,(zp true [22,38] [16] 1 0 (by decide)),Z1006,Z1006⟩,⟨(R Z1623 u127 127),(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [27,51] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3210,(zp false [23,29,39] [] 0 0 (by decide)),Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z165,(zb 24 0 (by decide)),Z165,Z165⟩,⟨Z1193,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u22 22) u76 76),Z1193,Z1193⟩,⟨Z1869,(zp true [22,41,59] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R Z2651 u56 56),(zp false [3,23,51] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zb 48 2 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1382,(R (zp true [11,47,61] [] 0 0 (by decide)) u76 76),Z1382,Z1382⟩,⟨(R u8 Z2058 8),(zp true [37,41,47] [] 0 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u120 Z2876 120),(zp false [6,24,29] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(zp true [14,38,61] [] 0 0 (by decide)),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨bk43.2.1.2.2.1.2,(zp false [17,54] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3077,(zp false [18,23,51] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z1077,(zp true [28,47] [16] 1 0 (by decide)),Z1077,Z1077⟩,⟨Z1640,(R (zp true [21,22,37] [] 0 0 (by decide)) u22 22),Z1640,Z1640⟩,⟨bk49.1.1.2.2.2.1,(zp false [29,63] [40] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3280,(zp false [24,29,63] [] 0 0 (by decide)),Z3280,Z3280⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R u120 (zu 63 1 [61,55,47] (by decide)) 120),(zp false [27,29,33] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1090,(zp true [31,35] [32] 0 1 (by decide)),Z1090,Z1090⟩,⟨(R u16 Z1645 16),(R (zp true [21,22,61] [] 0 0 (by decide)) u22 22),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.1.1.1.2.2,(zp false [30,51] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(zb 26 1 (by decide)),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1198,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u22 22) u76 76),Z1198,Z1198⟩,⟨Z1876,(zp true [26,28,47] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u120 Z2660 120),(zp false [3,24,27] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u90 Z505 90),(zb 51 4 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1391,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),Z1391,Z1391⟩,⟨(R Z2070 u56 56),(zp true [37,59,61] [] 0 0 (by decide)),(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨(R u120 Z2881 120),(zp false [6,29,30] [] 0 0 (by decide)),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u90 Z1550 90),(zp true [14,47,61] [] 0 0 (by decide)),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨bk107.2.1.2.1.2.1,(zp false [18,23] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3087,(zp false [18,24,51] [] 0 0 (by decide)),Z3087,Z3087⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 0 5 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R u70 Z1138 70),(zp true [37,38] [32] 0 1 (by decide)),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [21,31,41] [] 0 0 (by decide)) u22 22),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.1,(zp false [3,6,27] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z300,(m.conC 11 (by decide)),Z300,Z300⟩,⟨(R Z1278 u26 26),(R (zp true [11,26,28] [] 0 0 (by decide)) u76 76),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk109.1.1.2.1.1,(zp true [28,31,35] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z582 16),(zb 57 2 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1418,(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),Z1418,Z1418⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,27] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.2.1.1,(zp false [9,27,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z960,(R (zp true [19,26] [16] 1 0 (by decide)) u84 84),Z960,Z960⟩,⟨Z1572,(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),Z1572,Z1572⟩,⟨bk109.2.1.1.2.2.2,(zp false [20,63] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [18,51,63] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 11 5 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1161,(zp true [47,61] [32] 0 1 (by decide)),Z1161,Z1161⟩,⟨Z1781,(R (zp true [21,47,61] [] 0 0 (by decide)) u22 22),Z1781,Z1781⟩,⟨bk113.1.2.1.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z351 u72 72),(zb 38 1 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u90 Z1340 90),(R (zp true [11,28,61] [] 0 0 (by decide)) u76 76),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u70 Z1985 70),(zp true [31,35,61] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u120 Z2773 120),(zp false [3,33,57] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zb 61 4 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1446,(zp true [14,26,59] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk43.2.1.1.1.1,(zp false [6,27] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2983,(zp false [17,23,39] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨Z995,(R (zp true [21,47] [16] 1 0 (by decide)) u22 22),Z995,Z995⟩,⟨Z1601,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z1601,Z1601⟩,⟨bk109.2.2.1.1.1,(zp false [24,27] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3176,(zp false [20,30,63] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 18 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1182,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u76 76) u84 84),Z1182,Z1182⟩,⟨Z1849,(zp true [22,31,61] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.1.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 44 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 Z1356 90),(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2041,(zp true [35,37,41] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2832,(zp false [6,18,29] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [11,28] [16] 1 0 (by decide)) u76 76),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1510,(zp true [14,31,61] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,23] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,30,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z1014,(zp true [22,47] [32] 0 1 (by decide)),Z1014,Z1014⟩,⟨(R u16 Z1628 16),(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2482,(zp false [29,30] [46] 0 1 (by decide)),Z2482,Z2482⟩,⟨(R u63 (R Z3236 u47 47) 63),(zp false [23,29,63] [] 0 0 (by decide)),(R u63 (R Z3236 u47 47) 63),(R u63 (R Z3236 u47 47) 63)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u120 (zu 63 1 [59,55,31] (by decide)) 120),(zp false [27,29,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1122,(zp true [31,41] [16] 1 0 (by decide)),Z1122,Z1122⟩,⟨Z1656,(R (zp true [21,26,47] [] 0 0 (by decide)) u22 22),Z1656,Z1656⟩,⟨bk113.1.1.2.1.2.1,(zp false [30,63] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 26 5 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R u8 Z1207 8),(R (R (zp true [11,21,59] [] 0 0 (by decide)) u22 22) u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1880,(zp true [26,31,61] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R Z2678 u84 84),(zp false [3,24,57] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 53 2 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1397,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1397,Z1397⟩,⟨Z2080,(zp true [41,47,61] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R u120 Z2885 120),(zp false [6,29,53] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z906 u22 22),(zp true [14,26] [32] 0 1 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1554,(R (R (zp true [19,21,28] [] 0 0 (by decide)) u22 22) u84 84),Z1554,Z1554⟩,⟨bk107.2.1.1.2.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3093,(zp false [18,29,33] [] 0 0 (by decide)),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 3 4 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1149,(zp true [37,59] [16] 1 0 (by decide)),Z1149,Z1149⟩,⟨Z1731,(R (zp true [21,35,41] [] 0 0 (by decide)) u22 22),Z1731,Z1731⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,6,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z320,(zb 33 3 (by decide)),Z320,Z320⟩,⟨(R u90 Z1284 90),(R (zp true [11,26,38] [] 0 0 (by decide)) u76 76),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1943,(zp true [28,35,61] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2751,(zp false [3,29,54] [] 0 0 (by decide)),Z2751,Z2751⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(m.conC 2 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1422,(zp true [14,22,31] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨Z2176,(zp false [3,39] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2942,(zp false [17,18,27] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z981,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),Z981,Z981⟩,⟨(R u63 Z1582 63),(R (zp true [19,22,61] [] 0 0 (by decide)) u84 84),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨bk109.1.2.1.2.2.1,(zp false [23,29] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk109.2.2.1.2.2.2,(zp false [20,24,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 14 4 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1165,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z1165,Z1165⟩,⟨bk43.1.1.2.2.2.2,(zp true [22,26,41] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk49.2.1.2.1.2.2,(zp false [3,17,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨(R u8 Z360 8),(zb 38 5 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1344 90),(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z1990,(zp true [31,37,59] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2778,(zp false [3,39,54] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(zb 62 2 (by decide)),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1467,(zp true [14,28,37] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R (R u43 Z2225 43) u47 47),(zp false [6,30] [46] 0 1 (by decide)),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u90 Z2988 90),(zp false [17,27,29] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z999,(R (zp true [21,61] [16] 1 0 (by decide)) u22 22),Z999,Z999⟩,⟨Z1609,(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),Z1609,Z1609⟩,⟨bk109.2.1.2.2.2.1,(zp false [24,53] [46] 0 1 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3182,(zp false [23,24,29] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z139,(zb 20 2 (by decide)),Z139,Z139⟩,⟨Z1186,(R (R (zp true [11,19,35] [] 0 0 (by decide)) u76 76) u84 84),Z1186,Z1186⟩,⟨Z1858,(zp true [22,37,41] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2626,(zp false [3,20,54] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z455,(zb 47 0 (by decide)),Z455,Z455⟩,⟨Z1361,(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),Z1361,Z1361⟩,⟨Z2047,(zp true [35,38,61] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u120 Z2869 120),(zp false [6,20,29] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1516,(zp true [14,35,61] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨Z2242,(zp false [17,29] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨Z3063,(zp false [18,20,29] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨(R Z1065 u22 22),(zp true [26,37] [32] 0 1 (by decide)),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1632,(R (zp true [19,41,61] [] 0 0 (by decide)) u84 84),Z1632,Z1632⟩,⟨(R Z2486 u80 80),(zp false [29,51] [40] 1 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R u63 Z3267 63),(zp false [23,33,51] [] 0 0 (by decide)),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 0 0 (by decide)),(zp false [27,51,63] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R u70 Z1127 70),(zp true [31,59] [16] 1 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1669,(R (zp true [21,28,35] [] 0 0 (by decide)) u22 22),Z1669,Z1669⟩,⟨bk113.1.2.1.1.2.2,(zp false [51,57] [46] 0 1 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 29 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1229,(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),Z1229,Z1229⟩,⟨Z1884,(zp true [26,37,47] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk49.2.2.1.2.1,(zp false [3,27,33] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 54 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1404,(R (zp true [14,21,22] [] 0 0 (by decide)) u22 22),Z1404,Z1404⟩,⟨(R u120 Z2087 120),(zp false [3,6] [46] 0 1 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2889 120),(zp false [6,30,51] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u90 Z927 90),(zp true [14,37] [32] 0 1 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u90 Z1558 90),(R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u84 84),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨bk45.1.2.1.2.2.1,(zp false [18,57] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3099,(zp false [18,29,54] [] 0 0 (by decide)),Z3099,Z3099⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 9 3 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1153,(zp true [38,47] [16] 1 0 (by decide)),Z1153,Z1153⟩,⟨Z1754,(R (zp true [21,37,47] [] 0 0 (by decide)) u22 22),Z1754,Z1754⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,6,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z343,(zb 35 1 (by decide)),Z343,Z343⟩,⟨Z1293,(R (zp true [11,26,61] [] 0 0 (by decide)) u76 76),Z1293,Z1293⟩,⟨Z1964,(zp true [28,41,61] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R Z2759 u22 22),(zp false [3,30,39] [] 0 0 (by decide)),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(m.conC 8 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1432,(zp true [14,22,47] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨Z2201,(zp false [3,57] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨(R Z2970 u26 26),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z985 u84 84),(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u63 Z1588 63),(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 Z2328 109),(zp false [23,33] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,(zp false [20,29,33] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 17 3 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1173,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z1173,Z1173⟩,⟨bk107.1.1.2.2.1.1,(zp true [22,28,38] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,18,30] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zb 41 2 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u90 Z1348 90),(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2017 u47 47),(zp true [31,38,59] [] 0 0 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u63 Z2801 63),(zp false [3,51,63] [] 0 0 (by decide)),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [47] [16,32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1493,(zp true [14,28,59] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk107.2.1.1.1.1,(zp false [6,57] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2999,(zp false [17,29,33] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z1003,(zp true [22,35] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨(R Z1620 u127 127),(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [27,30] [46] 0 1 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3207,(zp false [23,27,63] [] 0 0 (by decide)),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 23 0 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1190,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u84 84),Z1190,Z1190⟩,⟨Z1864,(zp true [22,38,41] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨Z2648,(zp false [3,23,30] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R Z483 u26 26),(m.conC 10 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1374,(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),Z1374,Z1374⟩,⟨Z2051,(zp true [37,38,41] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u120 Z2873 120),(zp false [6,23,53] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (zp true [11,41] [16] 1 0 (by decide)) u76 76),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(zp true [14,37,61] [] 0 0 (by decide)),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨bk43.2.1.2.1.1,(zp false [17,51] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3073,(zp false [18,23,30] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z1071,(zp true [26,61] [32] 0 1 (by decide)),Z1071,Z1071⟩,⟨(R u16 Z1637 16),(R (zp true [21,22,26] [] 0 0 (by decide)) u22 22),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.1.2.1.2.1,(zp false [29,54] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R u63 Z3274 63),(zp false [23,54,63] [] 0 0 (by decide)),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 2 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u70 Z1133 70),(zp true [35,38] [32] 0 1 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1675 u80 80),(R (zp true [21,28,61] [] 0 0 (by decide)) u22 22),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨Z2522,(zp false [53,63] [46] 0 1 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 30 1 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1888,(zp true [26,41,61] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.2.1.1,(zp false [3,27,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z568,(m.conC 9 (by decide)),Z568,Z568⟩,⟨Z1410,(R (zp true [14,21,37] [] 0 0 (by decide)) u22 22),Z1410,Z1410⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,23] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2893,(zp false [6,57,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z941,(zp true [14,47] [32] 0 1 (by decide)),Z941,Z941⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (zp true [19,22,28] [] 0 0 (by decide)) u84 84),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨bk109.1.2.2.2.1,(zp false [20,29] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3103,(zp false [18,30,51] [] 0 0 (by decide)),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 11 1 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1157,(zp true [41,47] [32] 0 1 (by decide)),Z1157,Z1157⟩,⟨Z1772,(R (zp true [21,38,61] [] 0 0 (by decide)) u22 22),Z1772,Z1772⟩,⟨bk113.1.2.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R Z347 u72 72),(zb 37 1 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u90 Z1336 90),(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u70 Z1973 70),(zp true [31,35,38] [] 0 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u120 Z2764 120),(zp false [3,30,63] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨bk109.1.1.1.1.2,(m.conC 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1436 u26 26),(zp true [14,26,31] [] 0 0 (by decide)),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨Z2205,(zp false [6,17] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨Z2975,(zp false [17,23,27] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z991,(R (zp true [21,35] [16] 1 0 (by decide)) u22 22),Z991,Z991⟩,⟨(R u63 Z1592 63),(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨bk45.2.2.1.1.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3169,(zp false [20,29,54] [] 0 0 (by decide)),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 18 1 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1178,(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),Z1178,Z1178⟩,⟨Z1833,(zp true [22,31,37] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.2.2.1,(zp false [3,18,57] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(zb 42 2 (by decide)),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R u90 Z1352 90),(R (zp true [11,35,59] [] 0 0 (by decide)) u76 76),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R Z2022 u47 47),(zp true [31,41,61] [] 0 0 (by decide)),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u120 Z2817 120),(zp false [3,57,63] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [11,21] [32] 0 1 (by decide)) u22 22) u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1504,(zp true [14,31,38] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk107.1.2.2.1.1,(zp false [9,30] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [17,29,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z1007,(zp true [22,38] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨(R Z1624 u127 127),(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2435,(zp false [27,53] [46] 0 1 (by decide)),Z2435,Z2435⟩,⟨(R u63 Z3220 63),(zp false [23,29,51] [] 0 0 (by decide)),(R u63 Z3220 63),(R u63 Z3220 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(zb 24 1 (by decide)),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1194,(R (R (zp true [11,21,26] [] 0 0 (by decide)) u22 22) u76 76),Z1194,Z1194⟩,⟨Z1870,(zp true [22,47,59] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2652,(zp false [3,23,53] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u78 Z492 78),(zb 48 5 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1383,(R (zp true [11,59,61] [] 0 0 (by decide)) u76 76),Z1383,Z1383⟩,⟨Z2060,(zp true [37,41,59] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R u120 Z2877 120),(zp false [6,24,54] [] 0 0 (by decide)),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,59] [16] 1 0 (by decide)) u76 76),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u90 Z1546 90),(zp true [14,41,47] [] 0 0 (by decide)),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨bk43.2.1.1.2.2.2,(zp false [17,57] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3079,(zp false [18,23,53] [] 0 0 (by decide)),Z3079,Z3079⟩⟩,⟨⟨Z1078,(zp true [28,47] [32] 0 1 (by decide)),Z1078,Z1078⟩,⟨(R u16 Z1641 16),(R (zp true [21,22,38] [] 0 0 (by decide)) u22 22),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2505 49),(zp false [29,63] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3283,(zp false [24,30,33] [] 0 0 (by decide)),Z3283,Z3283⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R u120 (zu 63 1 [61,55,31] (by decide)) 120),(zp false [27,29,39] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z1091,(zp true [31,37] [16] 1 0 (by decide)),Z1091,Z1091⟩,⟨Z1647,(R (zp true [21,26,31] [] 0 0 (by decide)) u22 22),Z1647,Z1647⟩,⟨bk113.1.1.1.1.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(zb 26 2 (by decide)),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1199,(R (R (zp true [11,21,38] [] 0 0 (by decide)) u22 22) u76 76),Z1199,Z1199⟩,⟨Z1877,(zp true [26,28,61] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u120 Z2665 120),(zp false [3,24,29] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z512,(zb 51 5 (by decide)),Z512,Z512⟩,⟨Z1393,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1393,Z1393⟩,⟨Z2076,(zp true [38,47,59] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R u120 Z2882 120),(zp false [6,29,33] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z883,(R (zp true [14,21] [32] 0 1 (by decide)) u22 22),Z883,Z883⟩,⟨(R u90 (R u78 Z1551 78) 90),(zp true [14,59,61] [] 0 0 (by decide)),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨bk107.2.1.2.2.1.1,(zp false [18,27] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3089,(zp false [18,27,29] [] 0 0 (by decide)),Z3089,Z3089⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 5 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R u70 Z1140 70),(zp true [37,41] [16] 1 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [21,31,47] [] 0 0 (by decide)) u22 22),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u8 Z308 8),(zb 33 0 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1279 u26 26),(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk109.1.1.2.2.2.2,(zp true [28,31,37] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2731,(zp false [3,29,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z589,(zb 57 3 (by decide)),Z589,Z589⟩,⟨Z1419,(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),Z1419,Z1419⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,29] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk113.2.2.2.1.2.1,(zp false [9,29,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z962,(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),Z962,Z962⟩,⟨(R u63 Z1576 63),(R (zp true [19,22,41] [] 0 0 (by decide)) u84 84),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨bk109.2.1.1.1.2,(zp false [23,24] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u63 bk45.2.2.2.2.1.2 63),(zp false [20,23,29] [] 0 0 (by decide)),(R u63 bk45.2.2.2.2.1.2 63),(R u63 bk45.2.2.2.2.1.2 63)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 14 0 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1162,(zp true [59,61] [32] 0 1 (by decide)),Z1162,Z1162⟩,⟨Z1782,(R (zp true [21,59,61] [] 0 0 (by decide)) u22 22),Z1782,Z1782⟩,⟨Z2574,(zp false [3,17,39] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z352,(zb 38 2 (by decide)),Z352,Z352⟩,⟨(R u90 Z1341 90),(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u70 Z1987 70),(zp true [31,37,38] [] 0 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u120 Z2774 120),(zp false [3,33,63] [] 0 0 (by decide)),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(zb 62 0 (by decide)),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u90 Z1452 90),(zp true [14,26,61] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,27] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2984,(zp false [17,23,51] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨Z996,(R (zp true [21,47] [32] 0 1 (by decide)) u22 22),Z996,Z996⟩,⟨Z1603,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1603,Z1603⟩,⟨bk109.2.1.2.2.2.2,(zp false [24,30] [46] 0 1 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3178,(zp false [20,33,39] [] 0 0 (by decide)),Z3178,Z3178⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 19 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1183,(R (R (zp true [11,19,26] [] 0 0 (by decide)) u76 76) u84 84),Z1183,Z1183⟩,⟨Z1850,(zp true [22,35,41] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 44 3 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u90 Z1358 90),(R (zp true [11,37,59] [] 0 0 (by decide)) u76 76),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2043,(zp true [35,37,47] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R Z2839 u127 127),(zp false [6,18,30] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1513,(zp true [14,35,41] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,24] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z3047 u127 127),(zp false [17,39,51] [] 0 0 (by decide)),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z1042,(zp true [22,59] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1629,(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),Z1629,Z1629⟩,⟨(R Z2483 u80 80),(zp false [29,33] [40] 1 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R u63 (R Z3237 u47 47) 63),(zp false [23,30,51] [] 0 0 (by decide)),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zu 63 1 [59,47,31] (by decide)),(zp false [27,29,63] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z1123,(zp true [31,41] [32] 0 1 (by decide)),Z1123,Z1123⟩,⟨Z1658,(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),Z1658,Z1658⟩,⟨bk113.1.2.1.1.1,(zp false [33,63] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 27 1 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R u8 Z1209 8),(R (R (zp true [11,21,61] [] 0 0 (by decide)) u22 22) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1881,(zp true [26,35,41] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2681,(zp false [3,24,63] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 53 3 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1398,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1398,Z1398⟩,⟨(R u120 Z2081 120),(zp true [41,59,61] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2886 120),(zp false [6,29,54] [] 0 0 (by decide)),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z907 u26 26),(zp true [14,28] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u78 Z1555 78),(R (R (zp true [19,21,31] [] 0 0 (by decide)) u22 22) u84 84),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R Z2294 u76 76),(zp false [18,51] [46] 0 1 (by decide)),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3094,(zp false [18,29,39] [] 0 0 (by decide)),Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z35,(zb 7 5 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z35⟩,⟨Z1150,(zp true [37,59] [32] 0 1 (by decide)),Z1150,Z1150⟩,⟨Z1742,(R (zp true [21,35,47] [] 0 0 (by decide)) u22 22),Z1742,Z1742⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,6,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z340,(zb 33 4 (by decide)),Z340,Z340⟩,⟨(R u90 Z1286 90),(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z1949,(zp true [28,37,41] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R (R Z2756 u22 22) u56 56),(zp false [3,29,57] [] 0 0 (by decide)),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zb 59 0 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1423,(zp true [14,22,35] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨Z2177,(zp false [3,51] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2946,(zp false [17,18,29] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z982,(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),Z982,Z982⟩,⟨Z1584,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),Z1584,Z1584⟩,⟨bk109.1.2.1.2.1,(zp false [23,29] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [20,24,63] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 17 0 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1166,(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),Z1166,Z1166⟩,⟨bk43.1.1.2.2.2.1,(zp true [22,26,47] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.2.1.2.1.1,(zp false [3,18,23] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zb 39 1 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u90 Z1345 90),(R (zp true [11,31,47] [] 0 0 (by decide)) u76 76),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z1996,(zp true [31,37,61] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2780,(zp false [3,39,57] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zb 62 3 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1468,(zp true [14,28,38] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,51] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u90 Z2990 90),(zp false [17,27,51] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z1000,(R (zp true [21,61] [32] 0 1 (by decide)) u22 22),Z1000,Z1000⟩,⟨Z1610,(R (zp true [19,31,61] [] 0 0 (by decide)) u84 84),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [24,54] [46] 0 1 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3189,(zp false [23,27,29] [] 0 0 (by decide)),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z141,(zb 20 3 (by decide)),Z141,Z141⟩,⟨Z1187,(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),Z1187,Z1187⟩,⟨Z1859,(zp true [22,37,47] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2628,(zp false [3,20,63] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z459,(zb 47 1 (by decide)),Z459,Z459⟩,⟨Z1362,(R (zp true [11,38,59] [] 0 0 (by decide)) u76 76),Z1362,Z1362⟩,⟨Z2048,(zp true [35,47,59] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u120 Z2870 120),(zp false [6,20,57] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (zp true [11,37] [16] 1 0 (by decide)) u76 76),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1517,(zp true [14,37,41] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk43.2.1.2.1.2.2,(zp false [17,30] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3065,(zp false [18,20,51] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨(R Z1067 u22 22),(zp true [26,38] [32] 0 1 (by decide)),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u16 Z1633 16),(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.1.1.1.1.2.2,(zp false [29,51] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R u63 Z3268 63),(zp false [23,33,63] [] 0 0 (by decide)),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 0 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1128,(zp true [31,59] [32] 0 1 (by decide)),Z1128,Z1128⟩,⟨(R Z1672 u80 80),(R (zp true [21,28,41] [] 0 0 (by decide)) u22 22),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨bk113.1.2.1.1.2.1,(zp false [51,63] [40] 1 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 29 3 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u120 Z1231 120),(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1885,(zp true [26,37,61] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 54 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1407,(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),Z1407,Z1407⟩,⟨(R u120 Z2089 120),(zp false [3,17] [40] 1 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2890 120),(zp false [6,39,57] [] 0 0 (by decide)),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u90 Z929 90),(zp true [14,38] [32] 0 1 (by decide)),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u78 Z1559 78),(R (R (zp true [19,21,59] [] 0 0 (by decide)) u22 22) u84 84),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R u45 Z2312 45) u47 47),(zp false [18,63] [46] 0 1 (by decide)),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3100,(zp false [18,29,57] [] 0 0 (by decide)),Z3100,Z3100⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 9 4 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1154,(zp true [38,47] [32] 0 1 (by decide)),Z1154,Z1154⟩,⟨Z1755,(R (zp true [21,37,59] [] 0 0 (by decide)) u22 22),Z1755,Z1755⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,9,27] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z344,(zb 35 2 (by decide)),Z344,Z344⟩,⟨Z1306,(R (zp true [11,28,31] [] 0 0 (by decide)) u76 76),Z1306,Z1306⟩,⟨(R Z1965 u6 6),(zp true [28,47,59] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R (R Z2760 u22 22) u56 56),(zp false [3,30,51] [] 0 0 (by decide)),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zb 59 3 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1433,(zp true [14,22,59] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨Z2202,(zp false [3,63] [40] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R Z2971 u26 26),(zp false [17,18,54] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z986 u84 84),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1589,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1589,Z1589⟩,⟨Z2329,(zp false [23,39] [46] 0 1 (by decide)),Z2329,Z2329⟩,⟨Z3162,(zp false [20,29,39] [] 0 0 (by decide)),Z3162,Z3162⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 17 4 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1175,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z1175,Z1175⟩,⟨bk107.1.1.2.2.2.2,(zp true [22,28,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zb 41 3 (by decide)),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u90 Z1349 90),(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2018 u47 47),(zp true [31,38,61] [] 0 0 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u63 Z2807 63),(zp false [3,53,57] [] 0 0 (by decide)),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z750 u47 47),(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1497,(zp true [14,28,61] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,63] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u63 bk43.2.2.2.2.1.2 63),(zp false [17,29,39] [] 0 0 (by decide)),(R u63 bk43.2.2.2.2.1.2 63),(R u63 bk43.2.2.2.2.1.2 63)⟩⟩,⟨⟨Z1004,(zp true [22,37] [16] 1 0 (by decide)),Z1004,Z1004⟩,⟨(R Z1621 u127 127),(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [27,33] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3208,(zp false [23,29,30] [] 0 0 (by decide)),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 23 1 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1191,(R (R (zp true [11,19,59] [] 0 0 (by decide)) u76 76) u84 84),Z1191,Z1191⟩,⟨Z1866,(zp true [22,38,59] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R Z2649 u56 56),(zp false [3,23,33] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 47 5 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1377,(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),Z1377,Z1377⟩,⟨(R u8 Z2053 8),(zp true [37,38,47] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u120 Z2874 120),(zp false [6,23,57] [] 0 0 (by decide)),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1541 u22 22) u26 26),(zp true [14,38,47] [] 0 0 (by decide)),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨bk43.2.1.2.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3075,(zp false [18,23,33] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z1072,(zp true [28,31] [32] 0 1 (by decide)),Z1072,Z1072⟩,⟨Z1638,(R (zp true [21,22,28] [] 0 0 (by decide)) u22 22),Z1638,Z1638⟩,⟨bk49.1.1.2.1.2.2,(zp false [29,57] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3276,(zp false [23,57,63] [] 0 0 (by decide)),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 3 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u70 Z1135 70),(zp true [35,47] [32] 0 1 (by decide)),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R Z1676 u80 80),(R (zp true [21,31,35] [] 0 0 (by decide)) u22 22),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨bk49.1.2.1.2.2.2,(zp false [54,63] [46] 0 1 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(m.conC 5 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1254,(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),Z1254,Z1254⟩,⟨Z1889,(zp true [26,47,59] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,27,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z576 16),(zb 56 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1411,(R (zp true [14,21,38] [] 0 0 (by decide)) u22 22),Z1411,Z1411⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [3,23] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk49.2.2.2.1.1,(zp false [9,18,29] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z957,(zp true [14,59] [32] 0 1 (by decide)),Z957,Z957⟩,⟨(R u90 Z1563 90),(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨bk109.2.1.1.1.1,(zp false [20,30] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3104,(zp false [18,30,63] [] 0 0 (by decide)),Z3104,Z3104⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 11 2 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1158,(zp true [41,61] [32] 0 1 (by decide)),Z1158,Z1158⟩,⟨Z1778,(R (zp true [21,41,47] [] 0 0 (by decide)) u22 22),Z1778,Z1778⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R Z348 u72 72),(zb 37 3 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1337 90),(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u70 Z1979 70),(zp true [31,35,41] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2769,(zp false [3,33,39] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨bk109.1.1.1.1.1,(zb 61 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1439 u26 26),(zp true [14,26,37] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2206,(zp false [6,18] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨(R u90 Z2976 90),(zp false [17,23,29] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z992,(R (zp true [21,35] [32] 0 1 (by decide)) u22 22),Z992,Z992⟩,⟨Z1593,(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),Z1593,Z1593⟩,⟨bk45.2.1.2.2.1,(zp false [23,54] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3171,(zp false [20,29,63] [] 0 0 (by decide)),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 18 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1179,(R (zp true [11,14,59] [] 0 0 (by decide)) u76 76),Z1179,Z1179⟩,⟨Z1837,(zp true [22,31,38] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,18,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z406,(zb 42 3 (by decide)),Z406,Z406⟩,⟨(R u90 Z1353 90),(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2025,(zp true [31,47,59] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R u120 Z2819 120),(zp false [6,9,29] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [11,22] [16] 1 0 (by decide)) u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1505,(zp true [14,31,41] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z1008,(zp true [22,41] [16] 1 0 (by decide)),Z1008,Z1008⟩,⟨Z1625,(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),Z1625,Z1625⟩,⟨(R u16 Z2455 16),(zp false [27,54] [46] 0 1 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u63 (R Z3232 u47 47) 63),(zp false [23,29,53] [] 0 0 (by decide)),(R u63 (R Z3232 u47 47) 63),(R u63 (R Z3232 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(zb 24 2 (by decide)),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1195,(R (R (zp true [11,21,28] [] 0 0 (by decide)) u22 22) u76 76),Z1195,Z1195⟩,⟨Z1873,(zp true [22,47,61] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R Z2653 u56 56),(zp false [3,23,54] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zb 51 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1385,(R (R (zp true [14,19,21] [] 0 0 (by decide)) u22 22) u84 84),Z1385,Z1385⟩,⟨(R u8 Z2062 8),(zp true [37,41,61] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u120 Z2878 120),(zp false [6,27,29] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,59] [32] 0 1 (by decide)) u76 76),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1547,(zp true [14,41,59] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨bk43.2.1.1.2.2.1,(zp false [17,63] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3080,(zp false [18,23,57] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨Z1082,(zp true [28,59] [32] 0 1 (by decide)),Z1082,Z1082⟩,⟨(R u16 Z1642 16),(R (zp true [21,22,41] [] 0 0 (by decide)) u22 22),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.1.2.1,(zp false [29,63] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R u120 Z3301 120),(zp false [24,30,51] [] 0 0 (by decide)),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zu 63 1 [61,47,31] (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z1093,(zp true [31,37] [32] 0 1 (by decide)),Z1093,Z1093⟩,⟨Z1652,(R (zp true [21,26,35] [] 0 0 (by decide)) u22 22),Z1652,Z1652⟩,⟨bk113.1.1.2.1.2.2,(zp false [30,54] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z194,(zb 26 3 (by decide)),Z194,Z194⟩,⟨Z1200,(R (R (zp true [11,21,41] [] 0 0 (by decide)) u22 22) u76 76),Z1200,Z1200⟩,⟨Z1878,(zp true [26,31,47] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨(R u120 Z2666 120),(zp false [3,24,30] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 53 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1394,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z1394,Z1394⟩,⟨Z2077,(zp true [38,59,61] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R u120 Z2883 120),(zp false [6,29,39] [] 0 0 (by decide)),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(zp true [14,22] [32] 0 1 (by decide)),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u90 Z1552 90),(R (R (zp true [19,21,22] [] 0 0 (by decide)) u22 22) u84 84),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨bk107.2.1.2.2.2.1,(zp false [18,29] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3091,(zp false [18,27,51] [] 0 0 (by decide)),Z3091,Z3091⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 10 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1143,(zp true [37,41] [32] 0 1 (by decide)),Z1143,Z1143⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [21,31,59] [] 0 0 (by decide)) u22 22),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,6,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R u8 Z309 8),(zb 33 1 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1281 90),(R (zp true [11,26,35] [] 0 0 (by decide)) u76 76),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk109.1.1.2.2.2.1,(zp true [28,31,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2734,(zp false [3,29,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z618,(zb 57 4 (by decide)),Z618,Z618⟩,⟨Z1420,(zp true [14,22,26] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨Z2155,(zp false [3,30] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨bk113.2.2.2.2.1.2,(zp false [9,29,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z979,(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),Z979,Z979⟩,⟨(R u63 Z1579 63),(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨bk109.1.2.1.2.2.2,(zp false [23,27] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk109.2.2.2.1.2.1,(zp false [20,23,30] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 14 2 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1163,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u84 84),Z1163,Z1163⟩,⟨Z1784,(zp true [22,26,28] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2575,(zp false [3,17,51] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zb 38 3 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u90 Z1342 90),(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u70 Z1988 70),(zp true [31,37,41] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u120 Z2775 120),(zp false [3,39,51] [] 0 0 (by decide)),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(m.conC 6 (by decide)),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R (R Z1464 u76 76) u84 84),(zp true [14,28,31] [] 0 0 (by decide)),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,29] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u90 Z2985 90),(zp false [17,23,53] [] 0 0 (by decide)),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z997,(R (zp true [21,59] [16] 1 0 (by decide)) u22 22),Z997,Z997⟩,⟨Z1604,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1604,Z1604⟩,⟨bk109.2.2.1.1.2,(zp false [24,39] [40] 1 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨Z3179,(zp false [20,33,51] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 20 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1184,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u84 84),Z1184,Z1184⟩,⟨Z1853,(zp true [22,35,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 44 4 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u90 Z1359 90),(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2044,(zp true [35,37,61] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u120 Z2867 120),(zp false [6,18,51] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [11,31] [16] 1 0 (by decide)) u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1514,(zp true [14,35,47] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,27] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3052,(zp false [17,51,54] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R Z1063 u22 22),(zp true [22,61] [32] 0 1 (by decide)),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1630,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),Z1630,Z1630⟩,⟨(R Z2484 u80 80),(zp false [29,39] [40] 1 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3264,(zp false [23,30,54] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u120 (zu 63 1 [55,47,31] (by decide)) 120),(zp false [27,30,39] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u70 Z1124 70),(zp true [31,47] [16] 1 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1660,(R (zp true [21,26,61] [] 0 0 (by decide)) u22 22),Z1660,Z1660⟩,⟨bk113.1.1.2.2.2.2,(zp false [51,53] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 27 2 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R u8 Z1218 8),(R (zp true [11,22,26] [] 0 0 (by decide)) u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1882,(zp true [26,35,61] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,27,29] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 53 4 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1399,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Z1399,Z1399⟩,⟨(R u120 Z2083 120),(zp true [47,59,61] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2887 120),(zp false [6,29,57] [] 0 0 (by decide)),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(zp true [14,31] [32] 0 1 (by decide)),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u90 Z1556 90),(R (R (zp true [19,21,35] [] 0 0 (by decide)) u22 22) u84 84),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨bk45.2.1.1.1.1,(zp false [18,53] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3096,(zp false [18,29,51] [] 0 0 (by decide)),Z3096,Z3096⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 9 0 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1151,(zp true [37,61] [32] 0 1 (by decide)),Z1151,Z1151⟩,⟨Z1748,(R (zp true [21,35,59] [] 0 0 (by decide)) u22 22),Z1748,Z1748⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,6,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z341,(zb 33 5 (by decide)),Z341,Z341⟩,⟨(R u90 Z1287 90),(R (zp true [11,26,47] [] 0 0 (by decide)) u76 76),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z1955,(zp true [28,37,61] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R (R Z2757 u22 22) u56 56),(zp false [3,29,63] [] 0 0 (by decide)),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(zb 59 1 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1430,(zp true [14,22,37] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨Z2178,(zp false [3,51] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z2958,(zp false [17,18,30] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R Z983 u84 84),(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u63 Z1585 63),(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨bk109.1.2.1.1.2,(zp false [23,30] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk109.2.2.1.2.1,(zp false [20,27,29] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z88,(zb 17 1 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),Z88⟩,⟨Z1167,(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),Z1167,Z1167⟩,⟨bk107.1.1.2.1.2.2,(zp true [22,26,61] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,18,27] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zb 41 0 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u90 Z1346 90),(R (zp true [11,31,59] [] 0 0 (by decide)) u76 76),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2006,(zp true [31,38,41] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2785,(zp false [3,39,63] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨Z724,(zb 62 4 (by decide)),Z724,Z724⟩,⟨Z1471,(zp true [14,28,41] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.1.2.2.2.2.2,(zp false [6,53] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u90 Z2991 90),(zp false [17,27,63] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z1001,(zp true [22,31] [16] 1 0 (by decide)),Z1001,Z1001⟩,⟨Z1612,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1612,Z1612⟩,⟨bk109.2.1.2.1.2,(zp false [24,63] [46] 0 1 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3205,(zp false [23,27,30] [] 0 0 (by decide)),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(zb 20 5 (by decide)),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1188,(R (R (zp true [11,19,38] [] 0 0 (by decide)) u76 76) u84 84),Z1188,Z1188⟩,⟨Z1862,(zp true [22,37,59] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2642,(zp false [3,23,27] [] 0 0 (by decide)),Z2642,Z2642⟩⟩,⟨⟨Z474,(zb 47 2 (by decide)),Z474,Z474⟩,⟨Z1365,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),Z1365,Z1365⟩,⟨Z2049,(zp true [35,47,61] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u120 Z2871 120),(zp false [6,23,29] [] 0 0 (by decide)),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1519,(zp true [14,37,47] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk43.2.1.2.1.2.1,(zp false [17,33] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3067,(zp false [18,23,27] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z1068,(zp true [26,41] [32] 0 1 (by decide)),Z1068,Z1068⟩,⟨Z1634,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),Z1634,Z1634⟩,⟨bk49.1.1.1.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R u63 Z3270 63),(zp false [23,39,51] [] 0 0 (by decide)),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 0 1 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R u70 Z1129 70),(zp true [31,61] [16] 1 0 (by decide)),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1673,(R (zp true [21,28,47] [] 0 0 (by decide)) u22 22),Z1673,Z1673⟩,⟨bk113.1.1.1.1.1,(zp false [51,63] [46] 0 1 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 29 5 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u120 Z1236 120),(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1886,(zp true [26,38,61] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z559 u76 76),(m.conC 3 (by decide)),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1408,(R (zp true [14,21,31] [] 0 0 (by decide)) u22 22),Z1408,Z1408⟩,⟨(R u120 Z2092 120),(zp false [3,17] [46] 0 1 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2891 120),(zp false [6,51,57] [] 0 0 (by decide)),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z932 u84 84),(zp true [14,41] [32] 0 1 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1560,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u22 22) u84 84),Z1560,Z1560⟩,⟨bk109.1.2.2.2.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3101,(zp false [18,29,63] [] 0 0 (by decide)),Z3101,Z3101⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 9 5 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1155,(zp true [38,59] [32] 0 1 (by decide)),Z1155,Z1155⟩,⟨Z1756,(R (zp true [21,38,47] [] 0 0 (by decide)) u22 22),Z1756,Z1756⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,9,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z345,(zb 35 3 (by decide)),Z345,Z345⟩,⟨(R u90 Z1334 90),(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z1967 u6 6),(zp true [28,47,61] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u120 Z2762 120),(zp false [3,30,54] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zb 59 4 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1434 u26 26),(zp true [14,22,61] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2203,(zp false [3,63] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨(R Z2972 u26 26),(zp false [17,18,63] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z988,(R (zp true [19,61] [16] 1 0 (by decide)) u84 84),Z988,Z988⟩,⟨(R u63 Z1590 63),(R (zp true [19,26,61] [] 0 0 (by decide)) u84 84),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨bk45.2.2.1.1.2.1,(zp false [23,51] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3163,(zp false [20,29,51] [] 0 0 (by decide)),Z3163,Z3163⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 17 5 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z1176,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),Z1176,Z1176⟩,⟨bk107.1.1.2.2.2.1,(zp true [22,28,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.1.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R u8 Z372 8),(zb 41 4 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u90 Z1350 90),(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R Z2020 u47 47),(zp true [31,41,47] [] 0 0 (by decide)),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2810 u56 56),(zp false [3,53,63] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z767,(R (R (zp true [11,19] [32] 0 1 (by decide)) u76 76) u84 84),Z767,Z767⟩,⟨Z1499,(zp true [14,31,35] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,18] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z1005,(zp true [22,37] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨(R Z1622 u127 127),(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [27,39] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3209,(zp false [23,29,33] [] 0 0 (by decide)),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z161,(zb 23 2 (by decide)),Z161,Z161⟩,⟨Z1192,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u84 84),Z1192,Z1192⟩,⟨Z1867,(zp true [22,41,47] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R Z2650 u56 56),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zb 48 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1381,(R (zp true [11,47,59] [] 0 0 (by decide)) u76 76),Z1381,Z1381⟩,⟨(R u8 Z2056 8),(zp true [37,38,59] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u120 Z2875 120),(zp false [6,23,63] [] 0 0 (by decide)),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,47] [16] 1 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(zp true [14,38,59] [] 0 0 (by decide)),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨bk43.2.1.2.2.2.2,(zp false [17,53] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3076,(zp false [18,23,39] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z1076,(zp true [28,38] [32] 0 1 (by decide)),Z1076,Z1076⟩,⟨(R u16 Z1639 16),(R (zp true [21,22,35] [] 0 0 (by decide)) u22 22),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.1.2.2.2.2,(zp false [29,57] [46] 0 1 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3277,(zp false [24,29,51] [] 0 0 (by decide)),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 0 4 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1136,(zp true [35,61] [16] 1 0 (by decide)),Z1136,Z1136⟩,⟨(R Z1677 u80 80),(R (zp true [21,31,37] [] 0 0 (by decide)) u22 22),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨bk49.1.2.2.1.1,(zp false [57,63] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 31 0 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1275 u26 26),(R (zp true [11,22,59] [] 0 0 (by decide)) u76 76),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1890,(zp true [26,47,61] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,27,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z577 16),(zb 57 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1412,(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),Z1412,Z1412⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,27] [40] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2916,(zp false [9,23,29] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨Z958,(zp true [14,61] [32] 0 1 (by decide)),Z958,Z958⟩,⟨(R u90 (R u78 Z1564 78) 90),(R (zp true [19,22,35] [] 0 0 (by decide)) u84 84),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨bk109.1.2.2.1.2,(zp false [20,53] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3105,(zp false [18,39,51] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 11 3 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1159,(zp true [47,59] [32] 0 1 (by decide)),Z1159,Z1159⟩,⟨Z1779,(R (zp true [21,41,59] [] 0 0 (by decide)) u22 22),Z1779,Z1779⟩,⟨bk113.2.1.1.1.1,(zp false [3,17,27] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z349 u72 72),(zb 37 4 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1338 90),(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z1981,(zp true [31,35,47] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R u120 Z2771 120),(zp false [3,33,51] [] 0 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(m.conC 7 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u90 Z1440 90),(zp true [14,26,41] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk43.1.2.2.2.2.1,(zp false [6,20] [46] 0 1 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R u90 Z2979 90),(zp false [17,23,30] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z993,(R (zp true [21,41] [16] 1 0 (by decide)) u22 22),Z993,Z993⟩,⟨Z1599,(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),Z1599,Z1599⟩,⟨bk45.2.1.2.2.2.1,(zp false [23,57] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3173,(zp false [20,30,33] [] 0 0 (by decide)),Z3173,Z3173⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 18 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1180,(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),Z1180,Z1180⟩,⟨Z1841,(zp true [22,31,47] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.2.1.1,(zp false [3,20,27] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zb 42 4 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨(R u90 Z1354 90),(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2032,(zp true [31,47,61] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u120 Z2820 120),(zp false [6,17,29] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1506,(zp true [14,31,47] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,20] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,29,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z1009,(zp true [22,41] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨Z1626,(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),Z1626,Z1626⟩,⟨(R Z2456 u47 47),(zp false [27,57] [46] 0 1 (by decide)),(R Z2456 u47 47),(R Z2456 u47 47)⟩,⟨(R u63 (R Z3234 u47 47) 63),(zp false [23,29,54] [] 0 0 (by decide)),(R u63 (R Z3234 u47 47) 63),(R u63 (R Z3234 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(zb 24 3 (by decide)),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1196,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u22 22) u76 76),Z1196,Z1196⟩,⟨Z1874,(zp true [22,59,61] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨(R Z2654 u56 56),(zp false [3,23,57] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u78 Z503 78),(zb 51 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1387,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1387,Z1387⟩,⟨(R u8 Z2064 8),(zp true [37,47,59] [] 0 0 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u120 Z2879 120),(zp false [6,27,54] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,61] [16] 1 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u78 Z1548 78),(zp true [14,41,61] [] 0 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk43.2.2.1.1.1,(zp false [17,63] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3082,(zp false [18,23,63] [] 0 0 (by decide)),Z3082,Z3082⟩⟩,⟨⟨Z1083,(zp true [31,35] [16] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1643,(R (zp true [21,22,47] [] 0 0 (by decide)) u22 22),Z1643,Z1643⟩,⟨bk113.1.1.1.2.2.1,(zp false [30,33] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3302,(zp false [24,30,63] [] 0 0 (by decide)),Z3302,Z3302⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
