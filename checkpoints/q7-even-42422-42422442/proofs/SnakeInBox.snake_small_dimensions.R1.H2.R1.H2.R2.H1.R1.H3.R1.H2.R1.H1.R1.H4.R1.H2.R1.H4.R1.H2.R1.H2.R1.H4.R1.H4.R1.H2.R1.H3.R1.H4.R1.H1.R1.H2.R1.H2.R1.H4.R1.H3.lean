import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s26182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087522846) (lf 57349) (lf 57349)) (node (lf 61026049810471) (lf 131953073193006) (lf 61026049810471) (lf 61026049810471)) (node (lf 1459205866317692932) (lf 6493992585651732906004) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 140203907735759) (lf 8707908152260916215888) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11879440521) (lf 837753097467297816) (lf 11879440521) (lf 11879440521)) (node (lf 1089971177395601554) (lf 9371954905720602493000) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192781) (lf 6936768495413189017636) (lf 62128917192781) (lf 62128917192781)) (lf 17114783987)) (node (node (lf 4228112399) (lf 100066161770526) (lf 4228112399) (lf 4228112399)) (node (lf 105565532897448) (lf 950360687853895722) (lf 105565532897448) (lf 105565532897448)) (node (lf 104576584825608356753915930) (lf 8560136018197622521894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227913)) (node (node (lf 57727112224777) (lf 1008901980485435436) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691405487) (lf 7674611221371986198536) (lf 106115691405487) (lf 106115691405487)) (node (lf 16040927463) (lf 8707746005082144538672) (lf 16040927463) (lf 16040927463)) (lf 3391821))) (node (node (node (lf 9597689991) (lf 10939367468) (lf 9597689991) (lf 9597689991)) (node (lf 105015105904807) (lf 139650191573046) (lf 105015105904807) (lf 105015105904807)) (node (lf 57729259970569) (lf 9445498659048394145812) (lf 57729259970569) (lf 57729259970569)) (lf 62129856946225)) (node (node (lf 116558434312338) (lf 7379535382582227583000) (lf 116558434312338) (lf 116558434312338)) (node (lf 3825508373) (lf 139651802185806) (lf 3825508373) (lf 3825508373)) (node (lf 1745107) (lf 7231952429390097743908) (lf 1745107) (lf 1745107)) (lf 1056829)) (node (node (lf 303139) (lf 10603823134) (lf 303139) (lf 303139)) (node (lf 138001528627387) (lf 1004406082808283184) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101305045) (lf 8707655929791062081578) (lf 15101305045) (lf 15101305045)) (lf 3244321)) (node (node (lf 97318121808009) (lf 1008919572671741996) (lf 97318121808009) (lf 97318121808009)) (node (lf 140200551833775) (lf 7010609499510527197192) (lf 140200551833775) (lf 140200551833775)) (node (lf 132506789388457) (lf 8781496953679609561138) (lf 132506789388457) (lf 132506789388457)) (lf 3318163))) (node (node (node (lf 9740205152083657170948) (lf 1008913531800387648) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26941189365801) (lf 109964048269376) (lf 26941189365801) (lf 26941189365801)) (node (lf 8560262138234951729288) (lf 9445561709443177447444) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 111225898279995991999184976)) (node (node (lf 1677893641) (lf 8855364980474223640600) (lf 1677893641) (lf 1677893641)) (node (lf 93696104730989123407757334) (lf 1004392886789505044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827033) (lf 7674728330355460833316) (lf 1827033) (lf 1827033)) (lf 9445881521099734106334)) (node (node (lf 30239724216359) (lf 8264925063722461151272) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575931) (lf 1153024867290570812) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564942040) (lf 8781496949281563050026) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309867)) (node (node (lf 90068884532267570048622626) (lf 9371765740242601426990) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8657575999) (lf 9445777875628221857800) (lf 8657575999) (lf 8657575999)) (node (lf 15906726059) (lf 9445777902016500924472) (lf 15906726059) (lf 15906726059)) (lf 3285391))) (node (node (node (lf 9961593105863866925062) (lf 6715326495137909162008) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12953460911) (lf 123158187999296) (lf 12953460911) (lf 12953460911)) (node (lf 131405666967755) (lf 6936723459416915230756) (lf 131405666967755) (lf 131405666967755)) (lf 141303419347121)) (node (node (lf 1269907) (lf 9371702681051725103134) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 1004403882979688484) (lf 1515577) (lf 1515577)) (node (lf 6510288921) (lf 6789194543922755797030) (lf 6510288921) (lf 6510288921)) (lf 141304358904033)) (node (node (lf 1384489) (lf 7600959370658021179432) (lf 1384489) (lf 1384489)) (node (lf 35738356146207) (lf 6936714436824497684488) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925283) (lf 7010591507102250238000) (lf 1925283) (lf 1925283)) (lf 3522875)) (node (node (lf 59926672416805) (lf 8855337970971087274030) (lf 59926672416805) (lf 59926672416805)) (node (lf 106115557171377) (lf 6936804512115580141582) (lf 106115557171377) (lf 106115557171377)) (node (lf 16108069092) (lf 9445669817824467091516) (lf 16108069092) (lf 16108069092)) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 864783498371137576) (lf 1335443) (lf 1335443)) (node (lf 34637770711055) (lf 7600923349557583544374) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302198343) (lf 7010501419716539875348) (lf 5302198343) (lf 5302198343)) (node (lf 140203773452463) (lf 9445804936808404729936) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1712305) (lf 6862972505321892069400) (lf 1712305) (lf 1712305)) (node (lf 3825623077) (lf 1080977167783411788) (lf 3825623077) (lf 3825623077)) (node (lf 12396716473473078755400) (lf 8560081973902582349860) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16577781943)) (node (node (lf 999903581552459926) (lf 9371783745845017919518) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105565532782744) (lf 950363986388828202) (lf 105565532782744) (lf 105565532782744)) (node (lf 1810587) (lf 9445588740936546369574) (lf 1810587) (lf 1810587)) (lf 3162383)) (node (node (lf 57728185999369) (lf 12482723884) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691372703) (lf 6936768480020026228744) (lf 106115691372703) (lf 106115691372703)) (node (lf 16577847527) (lf 8707908134668730171440) (lf 16577847527) (lf 16577847527)) (lf 3490127))) (node (node (node (lf 11208351879) (lf 1597484) (lf 11208351879) (lf 11208351879)) (node (lf 131404458746027) (lf 109963645616186) (lf 131404458746027) (lf 131404458746027)) (node (lf 128106595147973) (lf 8707655917696434176020) (lf 128106595147973) (lf 128106595147973)) (lf 70926084202545)) (node (node (lf 10268893331) (lf 8265006119719660945432) (lf 10268893331) (lf 10268893331)) (node (lf 499749) (lf 17047388286) (lf 499749) (lf 499749)) (node (lf 990910679573217476) (lf 8781478931584518651940) (lf 990910679573217476) (lf 990910679573217476)) (lf 70927023726655)) (node (node (lf 1351843) (lf 14228373534) (lf 1351843) (lf 1351843)) (node (lf 138001394393259) (lf 1153044111965552688) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 7010564482205951082538) (lf 778319) (lf 778319)) (lf 3195173)) (node (node (lf 128104447385737) (lf 1736748) (lf 128104447385737) (lf 128104447385737)) (node (lf 9371810785588751548590) (lf 8707709954294892953608) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1080992019110461608) (lf 7010609525898806263864) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490145))) (node (node (node (lf 92919001325703) (lf 13423370312) (lf 92919001325703) (lf 92919001325703)) (node (lf 62126769446959) (lf 1080969471202000960) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302231115) (lf 9445579723841686962196) (lf 5302231115) (lf 5302231115)) (lf 132507192107217)) (node (node (lf 84122774184073) (lf 131951596797976) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669491) (lf 1062965520469164052) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728711) (lf 8781587017975575740452) (lf 1728711) (lf 1728711)) (lf 9408965512754617893054)) (node (node (lf 88859811120682653817520134) (lf 8264961092519480180776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575917) (lf 6051171642093026263048) (lf 4362575917) (lf 4362575917)) (node (lf 1594332549051072546) (lf 8707746001783609655338) (lf 1594332549051072546) (lf 1594332549051072546)) (lf 3244337)) (node (node (lf 102266259726498) (lf 954865387261345838) (lf 102266259726498) (lf 102266259726498)) (node (lf 8657575997) (lf 6493992582353198022670) (lf 8657575997) (lf 8657575997)) (node (lf 16846250155) (lf 8560145037491505184828) (lf 16846250155) (lf 16846250155)) (lf 3408241))) (node (node (node (lf 11745222791) (lf 8264852997332330070040) (lf 11745222791) (lf 11745222791)) (node (lf 132504104607913) (lf 139650862661696) (lf 132504104607913) (lf 132504104607913)) (node (lf 8781650092566125297806) (lf 9445480653445977653284) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132506789224625)) (node (node (lf 12550627475) (lf 1080950779504066590) (lf 12550627475) (lf 12550627475)) (node (lf 35737953558569) (lf 1062965521542905892) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368537) (lf 8707655927592038826022) (lf 14564368537) (lf 14564368537)) (lf 141304291786976)) (node (node (lf 57727112241189) (lf 9371846801737359360040) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576148511) (lf 8707601867903835865096) (lf 34638576148511) (lf 34638576148511)) (node (lf 15906709733) (lf 9445561724836340236336) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 1433647) (lf 1080959575597350958) (lf 1433647) (lf 1433647)) (node (lf 869299194305118384) (lf 7674692289463813898254) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 62129856700463) (lf 8781713131959281877052) (lf 62129856700463) (lf 62129856700463)) (lf 3441023)))) (node (node (node (node (lf 4630585349) (lf 13087604776) (lf 4630585349) (lf 4630585349)) (node (lf 97318524510375) (lf 109963377180726) (lf 97318524510375) (lf 97318524510375)) (node (lf 15503843527) (lf 6567788569145960087572) (lf 15503843527) (lf 15503843527)) (lf 8855513644349823500462)) (node (node (lf 12013707411) (lf 7600842268271616311320) (lf 12013707411) (lf 12013707411)) (node (lf 4094058517) (lf 15033172044) (lf 4094058517) (lf 4094058517)) (node (lf 132506252353743) (lf 6789203550022498926628) (lf 132506252353743) (lf 132506252353743)) (lf 8523833403)) (node (node (lf 4362330137) (lf 954868684722536478) (lf 4362330137) (lf 4362330137)) (node (lf 33539064487979) (lf 1062965521945559082) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728667) (lf 9445804913718660546598) (lf 1728667) (lf 1728667)) (lf 3326223)) (node (node (lf 128104447402149) (lf 927851479636181036) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200686117023) (lf 9445525674049088651272) (lf 140200686117023) (lf 140200686117023)) (node (lf 1908841) (lf 6936804531906789441586) (lf 1908841) (lf 1908841)) (lf 3342673))) (node (node (node (lf 7305658333200028598407) (lf 837765199141748782) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 14228602938) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906181) (lf 7010564470111323176980) (lf 128107668906181) (lf 128107668906181)) (lf 62129722695729)) (node (node (lf 10671546515) (lf 8265042148516679974936) (lf 10671546515) (lf 10671546515)) (node (lf 1499191) (lf 1004392885984198664) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 7674692301558441803812) (lf 729159) (lf 729159)) (lf 115457138711701987074490430)) (node (node (lf 1351717) (lf 131951999451166) (lf 1351717) (lf 1351717)) (node (lf 138001260109995) (lf 1153044112502423608) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 8560118005998136262698) (lf 1827023) (lf 1827023)) (lf 3162407)) (node (node (lf 128105521160329) (lf 16107044908) (lf 128105521160329) (lf 128105521160329)) (node (lf 1581121) (lf 7674701293364533772296) (lf 1581121) (lf 1581121)) (node (lf 1080992018976014504) (lf 8707709980683172020280) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3178857))) (node (node (node (lf 13490135177) (lf 1736867) (lf 13490135177) (lf 13490135177)) (node (lf 62126769446953) (lf 8265069192104676802624) (lf 62126769446953) (lf 62126769446953)) (node (lf 12249124504285802504266) (lf 8707800032884510294036) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 132507192074417)) (node (node (lf 119309428007049) (lf 6862945487022662680606) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015642841255) (lf 1004393987374891044) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023647) (lf 9445777891021384646692) (lf 2023647) (lf 2023647)) (lf 8658083905)) (node (node (lf 100617059360903) (lf 102265856147496) (lf 100617059360903) (lf 100617059360903)) (node (lf 12886450362) (lf 6051198663690790535176) (lf 12886450362) (lf 12886450362)) (node (lf 1876163) (lf 8781713122063677227050) (lf 1876163) (lf 1876163)) (lf 3375413)) (node (node (lf 1053944579064422562) (lf 864786791067549742) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8657575985) (lf 8707601871202370748430) (lf 8657575985) (lf 8657575985)) (node (lf 62129722466349) (lf 7674728343549600366652) (lf 62129722466349) (lf 62129722466349)) (lf 3252619))) (node (node (node (lf 13892968591) (lf 6862945483724127797272) (lf 13892968591) (lf 13892968591)) (node (lf 1466419) (lf 13422395464) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 6936741473815424745508) (lf 44535523156041) (lf 44535523156041)) (lf 8892402629997261095088)) (node (node (lf 1548437) (lf 7084333437505344225310) (lf 1548437) (lf 1548437)) (node (lf 4362543129) (lf 950352991003951142) (lf 4362543129) (lf 4362543129)) (node (lf 1008925627771322520) (lf 6936804525309719674918) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 141303352131776)) (node (node (lf 31338833174537) (lf 113260972589096) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823216705567) (lf 6936723444023752441864) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906676901) (lf 8560136023695180660784) (lf 15906676901) (lf 15906676901)) (lf 3195205)) (node (node (lf 61026184060971) (lf 8855364992568851546158) (lf 61026184060971) (lf 61026184060971)) (node (lf 1153027620231119024) (lf 9445579720543152078862) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 110621361578709332567638062) (lf 8560172060188781084734) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 756694357796782104)))) (node (node (node (node (lf 1006706695) (lf 102265520603180) (lf 1006706695) (lf 1006706695)) (node (lf 105015240155303) (lf 14228570166) (lf 105015240155303) (lf 105015240155303)) (node (lf 40136939708425) (lf 6789167512429386874900) (lf 40136939708425) (lf 40136939708425)) (lf 1974385)) (node (node (lf 10268876947) (lf 7379517368183718068248) (lf 10268876947) (lf 10268876947)) (node (lf 417813) (lf 14228766798) (lf 417813) (lf 417813)) (node (lf 15101206729) (lf 8707664933691781955620) (lf 15101206729) (lf 15101206729)) (lf 16846315707)) (node (node (lf 158333969612824) (lf 9371810767442782191646) (lf 158333969612824) (lf 158333969612824)) (node (lf 94905178124558541550665754) (lf 950357389721616432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956932425629850) (lf 7010555475006696325162) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408159)) (node (node (lf 101716168335497) (lf 113254932774956) (lf 101716168335497) (lf 101716168335497)) (node (lf 105015911243935) (lf 7674674271766769500168) (lf 105015911243935) (lf 105015911243935)) (node (lf 1621353597059530792) (lf 7010609522600271380530) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3490135))) (node (node (node (lf 9740205143286557491204) (lf 864791194952532022) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781505959783715651726) (lf 139650460008506) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107668906121) (lf 6936804515414115024916) (lf 128107668906121) (lf 128107668906121)) (lf 70926084153425)) (node (node (lf 12282159239) (lf 1008889885857775640) (lf 12282159239) (lf 12282159239)) (node (lf 34638307680295) (lf 1044957718224109576) (lf 34638307680295) (lf 34638307680295)) (node (lf 974919) (lf 9445579732637779984420) (lf 974919) (lf 974919)) (lf 141304358953151)) (node (node (lf 125355601207458) (lf 6862972514117985091624) (lf 125355601207458) (lf 125355601207458)) (node (lf 9224227824150619963546) (lf 1062965523153518652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8657838161) (lf 7231970447087142141994) (lf 8657838161) (lf 8657838161)) (lf 3309863)) (node (node (lf 8560118009301034123400) (lf 819750794793762862) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 4362592313) (lf 8707745983091911983112) (lf 4362592313) (lf 4362592313)) (node (lf 7449960491) (lf 9445588750832151019576) (lf 7449960491) (lf 7449960491)) (lf 3342697))) (node (node (node (lf 2885804043) (lf 16107724912) (lf 2885804043) (lf 2885804043)) (node (lf 11216124835161333678120) (lf 1008922877649223744) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 100948774286038799349235726) (lf 6272640672762163413028) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 141303419347177)) (node (node (lf 972878684850667656) (lf 954855490582806558) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925142) (lf 1004399484933111844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023575) (lf 6567806593440074252326) (lf 2023575) (lf 2023575)) (lf 8657969249)) (node (node (lf 8486322024707362447522) (lf 8855301938875533361192) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738356244511) (lf 6125057697579801018376) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 7010564485504485965872) (lf 1892547) (lf 1892547)) (lf 3359035)) (node (node (lf 33538124898341) (lf 105564793733166) (lf 33538124898341) (lf 33538124898341)) (node (lf 141300197744829) (lf 6936741461720796839950) (lf 141300197744829) (lf 141300197744829)) (node (lf 131957302051044) (lf 9445615774628938547260) (lf 131957302051044) (lf 131957302051044)) (lf 3375485))) (node (node (node (lf 927837191354310790) (lf 8264898033328603856920) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 133602945163411) (lf 1080980472224153672) (lf 133602945163411) (lf 133602945163411)) (node (lf 62127843434569) (lf 8781415881189735350308) (lf 62127843434569) (lf 62127843434569)) (lf 16577880243)) (node (node (lf 120958896783508) (lf 7084369466302363254814) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115288719513) (lf 1044957720237375526) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007699) (lf 9445561719338782097446) (lf 1007699) (lf 1007699)) (lf 3350935)) (node (node (lf 26940786647049) (lf 131952670539816) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216607263) (lf 9445480638052814864392) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047274535) (lf 8560145030894435418160) (lf 7047274535) (lf 7047274535)) (lf 3375433)) (node (node (lf 34637904994319) (lf 1144030865262624814) (lf 34637904994319) (lf 34637904994319)) (node (lf 1630403) (lf 8781695092272004923406) (lf 1630403) (lf 1630403)) (node (lf 132507192090799) (lf 8781713133058793504830) (lf 132507192090799) (lf 132507192090799)) (lf 10939990040))))) (node (node (node (node (node (lf 90119) (lf 783718705078321192) (lf 90119) (lf 90119)) (node (lf 34637770743823) (lf 139649654702126) (lf 34637770743823) (lf 34637770743823)) (node (lf 116561655931074) (lf 6567779561946705330196) (lf 116561655931074) (lf 116561655931074)) (node (lf 140203907735727) (lf 8781695128555888640080) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14026924169) (lf 10200907800) (lf 14026924169) (lf 14026924169)) (node (lf 1089973376418857106) (lf 131954818023496) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62128917192777) (lf 7010555471708161441828) (lf 62128917192777) (lf 62128917192777)) (lf 16577880247)) (node (node (lf 86441664369572064459407374) (lf 7084387480700872769566) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105565532897432) (lf 1004403883382341674) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810643) (lf 8707709970787567370278) (lf 1810643) (lf 1810643)) (lf 3260681)) (node (node (lf 31339370061833) (lf 11677319212) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691405471) (lf 8560054936911655288840) (lf 106115691405471) (lf 106115691405471)) (node (lf 16577798375) (lf 8560226095687728234544) (lf 16577798375) (lf 16577798375)) (lf 3359055))) (node (node (node (lf 10134560903) (lf 113260637044780) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 8265006138411358617658) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729796874249) (lf 6567833605142233874452) (lf 57729796874249) (lf 57729796874249)) (lf 62129856913489)) (node (node (lf 2080579607) (lf 102264782405656) (lf 2080579607) (lf 2080579607)) (node (lf 466981) (lf 15034122336) (lf 466981) (lf 466981)) (node (lf 1728707) (lf 7674674287159932289060) (lf 1728707) (lf 1728707)) (lf 892989)) (node (node (lf 319523) (lf 8855364983772758523934) (lf 319523) (lf 319523)) (node (lf 103916399648939) (lf 1044957720908464176) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843421) (lf 9445525692740786323498) (lf 1843421) (lf 1843421)) (lf 3277089)) (node (node (lf 128104984289445) (lf 1080977167783411756) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200551833759) (lf 7231970428395444469768) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108474212521) (lf 9445579740334361378866) (lf 128108474212521) (lf 128108474212521)) (lf 3375457))) (node (node (node (lf 10268778631) (lf 12886237248) (lf 10268778631) (lf 10268778631)) (node (lf 35737416622125) (lf 9371846814931498893376) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262142083443769480) (lf 7010609506107596963860) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 111225898279995991998988336)) (node (node (lf 3825410069) (lf 113259898847256) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091763) (lf 950352989795991572) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777863) (lf 8560172045895129923620) (lf 1777863) (lf 1777863)) (lf 9445881521099733975230)) (node (node (lf 88858040197222780681601030) (lf 8855220874082240544808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4094124077) (lf 1153044112770859068) (lf 4094124077) (lf 4094124077)) (node (lf 1153045214564942032) (lf 9445579735936314867754) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457325)) (node (node (lf 90068884478223274941366282) (lf 7084387489496965791790) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35738222010417) (lf 9445795890026731372552) (lf 35738222010417) (lf 35738222010417)) (node (lf 16846282987) (lf 8781713129760258621496) (lf 16846282987) (lf 16846282987)) (lf 3309935))) (node (node (node (lf 9961593105864873598986) (lf 7379409281792660979736) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 132504104607919) (lf 9371954901322555981888) (lf 132504104607919) (lf 132504104607919)) (node (lf 131405532717199) (lf 7674593222366639472676) (lf 131405532717199) (lf 131405532717199)) (lf 132507057660081)) (node (node (lf 1532059) (lf 900806791724892190) (lf 1532059) (lf 1532059)) (node (lf 4362543159) (lf 950362886474530852) (lf 4362543159) (lf 4362543159)) (node (lf 5973286937) (lf 6936768496512700645414) (lf 5973286937) (lf 5973286937)) (lf 141304358904001)) (node (node (lf 26940786663461) (lf 8265042157312772997160) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956079) (lf 7231862342004387381256) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990851) (lf 7674674293757002055728) (lf 1990851) (lf 1990851)) (lf 3162431)) (node (node (lf 59927477755949) (lf 109962840309806) (lf 59927477755949) (lf 59927477755949)) (node (lf 141300197728441) (lf 8707691943194918322190) (lf 141300197728441) (lf 141300197728441)) (node (lf 1957999) (lf 8707908141265799938108) (lf 1957999) (lf 1957999)) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 878307491728326696) (lf 1597587) (lf 1597587)) (node (lf 61027123585063) (lf 954868686333149238) (lf 61027123585063) (lf 61027123585063)) (node (lf 13893181639) (lf 7674584206371291693076) (lf 13893181639) (lf 13893181639)) (node (lf 140203773255855) (lf 8781713156148537688168) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14027202697) (lf 7084333434206809341976) (lf 14027202697) (lf 14027202697)) (node (lf 3825623061) (lf 13825065036) (lf 3825623061) (lf 3825623061)) (node (lf 123709085573321) (lf 8707655926492527198244) (lf 123709085573321) (lf 123709085573321)) (lf 1144050111280365750)) (node (node (lf 999903581552459918) (lf 7379562407478526738462) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1531963) (lf 950367284923760682) (lf 1531963) (lf 1531963)) (node (lf 1827019) (lf 8560226090190170095654) (lf 1827019) (lf 1827019)) (lf 3244303)) (node (node (lf 97318121824421) (lf 1144016568389681196) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200686117047) (lf 7674638242969750470664) (lf 140200686117047) (lf 140200686117047)) (node (lf 16040911015) (lf 8781695110963702595632) (lf 16040911015) (lf 16040911015)) (lf 3211601))) (node (node (node (lf 13355835527) (lf 139651063988268) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 1080966172667117626) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035271) (lf 9445525680646158417940) (lf 128107132035271) (lf 128107132035271)) (lf 62129856716849)) (node (node (lf 10671562903) (lf 105563317338136) (lf 10671562903) (lf 10671562903)) (node (lf 499733) (lf 131956428636256) (lf 499733) (lf 499733)) (node (lf 8117540287063797563540) (lf 9445561718239270469668) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 115457138711704186634747998)) (node (node (lf 1368227) (lf 1144030864188882974) (lf 1368227) (lf 1368227)) (node (lf 105015911276715) (lf 950360688390766642) (lf 105015911276715) (lf 105015911276715)) (node (lf 1040479) (lf 8707664936990316838954) (lf 1040479) (lf 1040479)) (lf 3227941)) (node (node (lf 101716705222793) (lf 139652204838956) (lf 101716705222793) (lf 101716705222793)) (node (lf 9371810785588751483038) (lf 8781496930589865377800) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8855486620552901755048) (lf 7231970454783723536440) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3514795))) (node (node (node (lf 110511187370119) (lf 1597516) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416605737) (lf 12885524544) (lf 35737416605737) (lf 35737416605737)) (node (lf 128656686538946) (lf 8707718968091217477652) (lf 128656686538946) (lf 128656686538946)) (lf 132507192107185)) (node (node (lf 101715094462601) (lf 9372026936926361485336) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091751) (lf 1062972117538930708) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023635) (lf 9445669804630327558180) (lf 2023635) (lf 2023635)) (lf 2105473)) (node (node (lf 100617059377319) (lf 100066832859176) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575917) (lf 6936615357632695353352) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 8707800044979138199594) (lf 1892581) (lf 1892581)) (lf 3260721)) (node (node (lf 1053944579064422562) (lf 8264979110216524578862) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 4362543153) (lf 6789140487533087719438) (lf 4362543153) (lf 4362543153)) (node (lf 15772246187) (lf 8707718990081450033212) (lf 15772246187) (lf 15772246187)) (lf 3457393))) (node (node (node (lf 13892706439) (lf 86871619387416) (lf 13892706439) (lf 13892706439)) (node (lf 16174686377) (lf 927851479636213832) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 6494019616045590200356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419117745)) (node (node (lf 1269909) (lf 10603560990) (lf 1269909) (lf 1269909)) (node (lf 35737953558553) (lf 1062972118612672548) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272265) (lf 9445525690541763067942) (lf 15101272265) (lf 15101272265)) (lf 141304291786944)) (node (node (lf 31339370061863) (lf 1080956277062467624) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216705591) (lf 9445471630853560107016) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638241477) (lf 7010609521500759752752) (lf 15638241477) (lf 15638241477)) (lf 3473729)) (node (node (lf 26941189349415) (lf 11677564974) (lf 26941189349415) (lf 26941189349415)) (node (lf 9445602264933595545776) (lf 8560136005003482988558) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69826438094895) (lf 9445795918614033694780) (lf 69826438094895) (lf 69826438094895)) (lf 3473791)))) (node (node (node (node (lf 4630683653) (lf 95668450738220) (lf 4630683653) (lf 4630683653)) (node (lf 105015240155307) (lf 1008906378532192310) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893165191) (lf 6936723450620822208532) (lf 13893165191) (lf 13893165191)) (lf 9372026984762365821102)) (node (node (lf 12013756563) (lf 95667712540696) (lf 12013756563) (lf 12013756563)) (node (lf 499763) (lf 1144037459110920268) (lf 499763) (lf 499763)) (node (lf 15101206735) (lf 6936777502612443775012) (lf 15101206735) (lf 15101206735)) (lf 17114816755)) (node (node (lf 6509813785) (lf 8265006123018195828766) (lf 6509813785) (lf 6509813785)) (node (lf 34638576115755) (lf 1062942977796333610) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056395) (lf 6567833617236861780010) (lf 2056395) (lf 2056395)) (lf 3375385)) (node (node (lf 101716705222823) (lf 1008916274136809516) (lf 101716705222823) (lf 101716705222823)) (node (lf 105015911309487) (lf 6936777487219280986120) (lf 105015911309487) (lf 105015911309487)) (node (lf 62129453998121) (lf 7674674294856513683506) (lf 62129453998121) (lf 62129453998121)) (lf 3359063))) (node (node (node (lf 1122313) (lf 878304193596047406) (lf 1122313) (lf 1122313)) (node (lf 7010555477762724118670) (lf 123157785346106) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595131529) (lf 7674647256766074994708) (lf 128106595131529) (lf 128106595131529)) (lf 70926084186193)) (node (node (lf 12282159251) (lf 109961363914776) (lf 12282159251) (lf 12282159251)) (node (lf 34638441930803) (lf 950352988990685192) (lf 34638441930803) (lf 34638441930803)) (node (lf 974937) (lf 8560136017098110894116) (lf 974937) (lf 974937)) (lf 141304358985975)) (node (node (lf 3020234789) (lf 9372026940224896368670) (lf 3020234789) (lf 3020234789)) (node (lf 7010609527555859234970) (lf 1044938474622967868) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2089183) (lf 8707691958588081111082) (lf 2089183) (lf 2089183)) (lf 3211559)) (node (node (lf 6789194545579406164104) (lf 1144046255204073516) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 35738356260913) (lf 8560145008904202862600) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925227) (lf 8781496956978144444472) (lf 1925227) (lf 1925227)) (lf 3211625))) (node (node (node (lf 13490266249) (lf 1736899) (lf 13490266249) (lf 13490266249)) (node (lf 11215908654132681343016) (lf 8855365002464456196160) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1695823) (lf 9445669795834234535956) (lf 1695823) (lf 1695823)) (lf 141303419363537)) (node (node (lf 828746454143238280) (lf 7084306415907579953182) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968418983) (lf 950352990869733412) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826967) (lf 8781713118765142343716) (lf 1826967) (lf 1826967)) (lf 70927023743073)) (node (node (lf 127005875364007) (lf 9371783751342576058408) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564735) (lf 6272559592575707807752) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 9445795908718429044778) (lf 1876131) (lf 1876131)) (lf 3408183)) (node (node (lf 26941055131685) (lf 7600923345159537033262) (lf 26941055131685) (lf 26941055131685)) (node (lf 96718788228421268288241712) (lf 9445471634152094990350) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315497005) (lf 8560172059089269456956) (lf 7315497005) (lf 7315497005)) (lf 3449251))) (node (node (node (lf 96217938911367) (lf 7084306412609045069848) (lf 96217938911367) (lf 96217938911367)) (node (lf 3959873587) (lf 8265069196502723313736) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412365) (lf 7010528450110397169700) (lf 53331750412365) (lf 53331750412365)) (lf 9445818464107209818288)) (node (node (lf 1810581) (lf 7379481342685233922078) (lf 1810581) (lf 1810581)) (node (lf 3825541145) (lf 1004399485067329574) (lf 3825541145) (lf 3825541145)) (node (lf 761931) (lf 7010591501604692099110) (lf 761931) (lf 761931)) (lf 3187075)) (node (node (lf 57728185999399) (lf 14228455464) (lf 57728185999399) (lf 57728185999399)) (node (lf 34638307647519) (lf 7674593206973476683784) (lf 34638307647519) (lf 34638307647519)) (node (lf 15369543845) (lf 8707709976285125509168) (lf 15369543845) (lf 15369543845)) (lf 3227973)) (node (node (lf 34637904994343) (lf 113261375242286) (lf 34637904994343) (lf 34637904994343)) (node (lf 1153027620096901296) (lf 7674728318260832927758) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 110621361578709332299202606) (lf 8560226103384309628990) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 89620398571544)))) (node (node (node (node (lf 2617319431) (lf 107214866432044) (lf 2617319431) (lf 2617319431)) (node (lf 97318524477583) (lf 123157516910646) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729796874309) (lf 6936741465019331723284) (lf 57729796874309) (lf 57729796874309)) (lf 62129856946281)) (node (node (lf 117108257235091) (lf 954863186761662488) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094107685) (lf 8855446074954330406990) (lf 4094107685) (lf 4094107685)) (node (lf 16174948553) (lf 9445534696641506197540) (lf 16174948553) (lf 16174948553)) (lf 16846250171)) (node (node (lf 158336117096472) (lf 109961766567966) (lf 158336117096472) (lf 158336117096472)) (node (lf 94905178124558541550600218) (lf 950360688256548912) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321741) (lf 7231916403891613597738) (lf 6510321741) (lf 6510321741)) (lf 3440927)) (node (node (lf 128105521160359) (lf 123151745384492) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551866543) (lf 8560117987306438590472) (lf 140200551866543) (lf 140200551866543)) (node (lf 1621357445551554600) (lf 7231970451485188653106) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3359067))) (node (node (node (lf 9740205152082650513412) (lf 13087719478) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8781505959783715618958) (lf 7600959383852160712768) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262142083443769540) (lf 7010591491709087449108) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 70926084153393)) (node (node (lf 6715326495144419672198) (lf 1080947480969445400) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93694038668630720082395158) (lf 950352989393338382) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974871) (lf 8560145024297365651492) (lf 974871) (lf 974871)) (lf 141304358887615)) (node (node (lf 125355601207458) (lf 7084333443002902364200) (lf 125355601207458) (lf 125355601207458)) (node (lf 9224218816401005428890) (lf 1062972120223285308) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 106390194929471084095537232) (lf 7674692304856976687146) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3326247)) (node (node (lf 8560118009301034107016) (lf 7600878309163263246382) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 70922862583865) (lf 8560226073697495678984) (lf 70922862583865) (lf 70922862583865)) (node (lf 16040960235) (lf 8560226100085774745656) (lf 16040960235) (lf 16040960235)) (lf 3309933))) (node (node (node (lf 1171471) (lf 17047249022) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333661736) (lf 14228652096) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 100949364644900102929465358) (lf 6494001601647080685604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057856721)) (node (node (lf 972878684850651272) (lf 8264898036627138740254) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076626847213796245654) (lf 950357388916310052) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002143725928598) (lf 6936741474914936373286) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8657969217)) (node (node (lf 8486285992611741450374) (lf 105564391079976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823350956091) (lf 6272631650169745866760) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892515) (lf 8707664940288851722288) (lf 1892515) (lf 1892515)) (lf 3391803)) (node (node (lf 59926403964965) (lf 9371810776238875213870) (lf 59926403964965) (lf 59926403964965)) (node (lf 106115691389105) (lf 8707628892800135020558) (lf 106115691389105) (lf 106115691389105)) (node (lf 131957302051044) (lf 8560226102284798001212) (lf 131957302051044) (lf 131957302051044)) (lf 3391869))) (node (node (node (lf 1171593) (lf 8855193843688383250456) (lf 1171593) (lf 1171593)) (node (lf 133603213598867) (lf 14228717640) (lf 133603213598867) (lf 133603213598867)) (node (lf 62128917192783) (lf 9445498667844487168036) (lf 62128917192783) (lf 62128917192783)) (lf 16846315699)) (node (node (lf 1302559) (lf 7379517371482252951582) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 950356289807319082) (lf 101717107875993) (lf 101717107875993)) (node (lf 679963) (lf 7010609516003201613862) (lf 679963) (lf 679963)) (lf 3514795)) (node (node (lf 57727649128485) (lf 139649252048936) (lf 57727649128485) (lf 57727649128485)) (node (lf 96111964126363120197550110) (lf 6494019600652427411464) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7449927719) (lf 8707718983484380266544) (lf 7449927719) (lf 7449927719)) (lf 3424585)) (node (node (lf 61026184060943) (lf 8855446057362144362542) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663171) (lf 8781713106670514438158) (lf 1663171) (lf 1663171)) (node (lf 140203907735783) (lf 9445795919713545322558) (lf 140203907735783) (lf 140203907735783)) (lf 13087473688))))) (node (node (node (node (node (lf 1204359) (lf 878297596123529256) (lf 1204359) (lf 1204359)) (node (lf 61027123585067) (lf 8264979114614571089974) (lf 61027123585067) (lf 61027123585067)) (node (lf 125357748953282) (lf 6789140490831622602772) (lf 125357748953282) (lf 125357748953282)) (node (lf 132507191861423) (lf 8781713142954398154832) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1450121) (lf 1143997876691894296) (lf 1450121) (lf 1450121)) (node (lf 8929061901273685835922) (lf 139651399532616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12396716465226540220488) (lf 7231916400593078714404) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 17114783975)) (node (node (lf 105014032031887) (lf 8264979101420431556638) (lf 105014032031887) (lf 105014032031887)) (node (lf 101717040758936) (lf 950362886877184042) (lf 101717040758936) (lf 101717040758936)) (node (lf 1810635) (lf 8781496947082539794470) (lf 1810635) (lf 1810635)) (lf 3293449)) (node (node (lf 57728186064937) (lf 1144009971319816236) (lf 57728186064937) (lf 57728186064937)) (node (lf 140200686117051) (lf 8707628889501600137224) (lf 140200686117051) (lf 140200686117051)) (node (lf 15638257863) (lf 8707800048277673082928) (lf 15638257863) (lf 15638257863)) (lf 3408207))) (node (node (node (lf 11208302727) (lf 123156241842220) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 9371810782835944980538) (lf 131403384971431) (lf 131403384971431)) (node (lf 99135754527527676485877768) (lf 6789194534027151147028) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129856913457)) (node (node (lf 3691192343) (lf 864774696439644184) (lf 3691192343) (lf 3691192343)) (node (lf 466965) (lf 1144037464882528352) (lf 466965) (lf 466965)) (node (lf 1990867) (lf 8560118002699601379364) (lf 1990867) (lf 1990867)) (lf 14020102023849020457020)) (node (node (lf 352291) (lf 113260301500446) (lf 352291) (lf 352291)) (node (lf 138001394393267) (lf 1062965522348212272) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810645) (lf 6789203553321033809962) (lf 1810645) (lf 1810645)) (lf 3293473)) (node (node (lf 101716168319113) (lf 13825065004) (lf 101716168319113) (lf 101716168319113)) (node (lf 140200551768223) (lf 7674692286165279014920) (lf 140200551768223) (lf 140200551768223)) (node (lf 132506789159081) (lf 8707718984583891894322) (lf 132506789159081) (lf 132506789159081)) (lf 3408225))) (node (node (node (lf 11342520455) (lf 13087801408) (lf 11342520455) (lf 11342520455)) (node (lf 62125695688749) (lf 927847081589702720) (lf 62125695688749) (lf 62125695688749)) (node (lf 8560262142083443753096) (lf 8560136008302017871892) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507192107241)) (node (node (lf 3825410057) (lf 14228324376) (lf 3825410057) (lf 3825410057)) (node (lf 101717107957927) (lf 1004399483859370004) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023641) (lf 8560226089090658467876) (lf 2023641) (lf 2023641)) (lf 9445881521099197104318)) (node (node (lf 88859811120685952419553314) (lf 95668786282536) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 499771) (lf 1153051261139943532) (lf 499771) (lf 499771)) (node (lf 1153045214564909264) (lf 8707718980185845383210) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3178801)) (node (node (lf 90068884532267569981440010) (lf 837765193303277614) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4362575929) (lf 8707529813608332689422) (lf 4362575929) (lf 4362575929)) (node (lf 16040943819) (lf 9445795916415010439224) (lf 16040943819) (lf 16040943819)) (lf 3342703))) (node (node (node (lf 9961593105864873598982) (lf 711652309108768792) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16174686383) (lf 131954281152576) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297862) (lf 8560036937906308562980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303419314385)) (node (node (lf 10671579283) (lf 86866519228446) (lf 10671579283) (lf 10671579283)) (node (lf 3825655849) (lf 1004406082002976804) (lf 3825655849) (lf 3825655849)) (node (lf 15101272277) (lf 7674638259462424887334) (lf 15101272277) (lf 15101272277)) (lf 141304358772929)) (node (node (lf 31338833174565) (lf 8855337967672552390696) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823350956063) (lf 7674584199774221926408) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990819) (lf 8560118009296671146032) (lf 1990819) (lf 1990819)) (lf 3277119)) (node (node (lf 59927477723173) (lf 927837185985052718) (lf 59927477723173) (lf 59927477723173)) (node (lf 141300197728433) (lf 7010609502809062080526) (lf 141300197728433) (lf 141300197728433)) (node (lf 69826572574799) (lf 8781695117560772362300) (lf 69826572574799) (lf 69826572574799)) (lf 3383707)))) (node (node (node (node (lf 106663500726406) (lf 927833893154439208) (lf 106663500726406) (lf 106663500726406)) (node (lf 61026049777679) (lf 8265006136212335362102) (lf 61026049777679) (lf 61026049777679)) (node (lf 15503794375) (lf 8707601874500905631764) (lf 15503794375) (lf 15503794375)) (node (lf 9372026984762366017742) (lf 9445795942803289505896) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114361021612168) (lf 7379481339386699038744) (lf 114361021612168) (lf 114361021612168)) (node (lf 466995) (lf 1736780) (lf 466995) (lf 466995)) (node (lf 132505178595529) (lf 8781442902787499622436) (lf 132505178595529) (lf 132505178595529)) (lf 1040507)) (node (node (lf 999903581552427150) (lf 864777994974527518) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638710399027) (lf 1044951123436044330) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728715) (lf 8707908129171172032550) (lf 1728715) (lf 1728715)) (lf 3260687)) (node (node (lf 101716168335525) (lf 12885426220) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691307167) (lf 8560081958509419560968) (lf 106115691307167) (lf 106115691307167)) (node (lf 16577781927) (lf 8781713125362212110384) (lf 16577781927) (lf 16577781927)) (lf 3244369))) (node (node (node (lf 11208417415) (lf 819750800632234030) (lf 11208417415) (lf 11208417415)) (node (lf 105015105872015) (lf 12482871354) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595147913) (lf 6789203541226405904404) (lf 128106595147913) (lf 128106595147913)) (lf 70926084186217)) (node (node (lf 10268893319) (lf 900803493458673688) (lf 10268893319) (lf 10268893319)) (node (lf 303125) (lf 139653010145376) (lf 303125) (lf 303125)) (node (lf 990910679573217428) (lf 7010609514903689986084) (lf 990910679573217428) (lf 990910679573217428)) (lf 115457138711704186634616894)) (node (node (lf 1400995) (lf 123155906297886) (lf 1400995) (lf 1400995)) (node (lf 105015911211163) (lf 1004403883919212594) (lf 105015911211163) (lf 105015911211163)) (node (lf 778271) (lf 9445534699940041080874) (lf 778271) (lf 778271)) (lf 3309861)) (node (node (lf 128105521225897) (lf 1080987063388209196) (lf 128105521225897) (lf 128105521225897)) (node (lf 9371810785588483047582) (lf 9445579717244617195528) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1049465172316979368) (lf 7674692312553558081592) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3195235))) (node (node (node (lf 110512261111943) (lf 13826023502) (lf 110512261111943) (lf 110512261111943)) (node (lf 62125695672361) (lf 1144019866924712000) (lf 62125695672361) (lf 62125695672361)) (node (lf 59928820162629) (lf 9445588731040941719572) (lf 59928820162629) (lf 59928820162629)) (lf 141303419363561)) (node (node (lf 101715094446217) (lf 139648178307096) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107859607) (lf 1153037513016737812) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728663) (lf 8707908128071660404772) (lf 1728663) (lf 1728663)) (lf 8658083953)) (node (node (lf 96218610196615) (lf 7084387486198430908456) (lf 96218610196615) (lf 96218610196615)) (node (lf 499757) (lf 7674485120582419595272) (lf 499757) (lf 499757)) (node (lf 1925349) (lf 8707908131370195288106) (lf 1925349) (lf 1925349)) (lf 3309873)) (node (node (lf 128654538793122) (lf 102266258800686) (lf 128654538793122) (lf 128654538793122)) (node (lf 70922862534705) (lf 6936714440123032567822) (lf 70922862534705) (lf 70922862534705)) (node (lf 7584194637) (lf 8781505966376422457404) (lf 7584194637) (lf 7584194637)) (lf 3482023))) (node (node (node (lf 11745353871) (lf 6420223625954293252120) (lf 11745353871) (lf 11745353871)) (node (lf 16174817457) (lf 1008916274136842312) (lf 16174817457) (lf 16174817457)) (node (lf 8781650092016033906830) (lf 6567806592340562624548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9445818464107210014928)) (node (node (lf 12684845205) (lf 6715398556030482104350) (lf 12684845205) (lf 12684845205)) (node (lf 31339772715033) (lf 1153037514090479652) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272217) (lf 6936777503711955402790) (lf 15101272217) (lf 15101272217)) (lf 141304291655872)) (node (node (lf 26940786663433) (lf 11274911784) (lf 26940786663433) (lf 26940786663433)) (node (lf 34638576082975) (lf 6494001586253917896712) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638241445) (lf 7231970450385677025328) (lf 15638241445) (lf 15638241445)) (lf 3547567)) (node (node (lf 34637904994347) (lf 1144009971320061998) (lf 34637904994347) (lf 34637904994347)) (node (lf 1153027620231151800) (lf 8707709957593427836942) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 110621361578709332567834670) (lf 9445804925813288452156) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3506559)))) (node (node (node (node (lf 4630814725) (lf 107214061027372) (lf 4630814725) (lf 4630814725)) (node (lf 97318524510351) (lf 12214435894) (lf 97318524510351) (lf 97318524510351)) (node (lf 8486430125394151096454) (lf 6494019607249497178132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9372026984762097385646)) (node (node (lf 7748434236364146507923) (lf 9371729699350954491928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3422855189) (lf 16107044940) (lf 3422855189) (lf 3422855189)) (node (lf 16174948559) (lf 7010564478907416199204) (lf 16174948559) (lf 16174948559)) (lf 17114816747)) (node (node (lf 6510092319) (lf 8855301933377975222302) (lf 6510092319) (lf 6510092319)) (node (lf 94902964506261946789871642) (lf 1071972721200316458) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1663131) (lf 6789194546121779052586) (lf 1663131) (lf 1663131)) (lf 3473689)) (node (node (lf 97318121824393) (lf 1080973869248479276) (lf 97318121824393) (lf 97318121824393)) (node (lf 105015911309471) (lf 7674647250169005228040) (lf 105015911309471) (lf 105015911309471)) (node (lf 1621357445551800360) (lf 8707691962986127622194) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3424599))) (node (node (node (lf 40134926082057) (lf 13087653934) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959783715651750) (lf 9371954898024021098554) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668971721) (lf 8707664924895688933396) (lf 128107668971721) (lf 128107668971721)) (lf 70926084186161)) (node (node (lf 10671546503) (lf 9371846792941266337816) (lf 10671546503) (lf 10671546503)) (node (lf 34638441930791) (lf 1004399483054063624) (lf 34638441930791) (lf 34638441930791)) (node (lf 680007) (lf 8707709969688055742500) (lf 680007) (lf 680007)) (lf 141304358985967)) (node (node (lf 10773096719422698307588) (lf 139648580960286) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9224227824150620029098) (lf 1044938474623066172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826975) (lf 9445561721537805353002) (lf 1826975) (lf 1826975)) (lf 3227943)) (node (node (lf 8560118009301034123428) (lf 17046683692) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4362592317) (lf 9445588724443871952904) (lf 4362592317) (lf 4362592317)) (node (lf 7449976939) (lf 9445579743632896262200) (lf 7449976939) (lf 7449976939)) (lf 3228009))) (node (node (node (lf 110512261243017) (lf 15033720928) (lf 110512261243017) (lf 110512261243017)) (node (lf 91882494649641645491191848) (lf 113262583201856) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 61028331806735) (lf 8707908119275567382548) (lf 61028331806735) (lf 61028331806735)) (lf 141303419363505)) (node (node (lf 972861642219094152) (lf 756691603917439006) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7010591510958326464662) (lf 1004396186398179364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023623) (lf 9445795905419894161444) (lf 2023623) (lf 2023623)) (lf 70927023743041)) (node (node (lf 127005875298439) (lf 7379562412976084877352) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356244535) (lf 7674512142180183867400) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925351) (lf 6789203556619568693296) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 33538393350187) (lf 8265006131814288850990) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115691421881) (lf 6936723447322287325198) (lf 106115691421881) (lf 106115691421881)) (node (lf 13429734148749316948012) (lf 8707746011679214305340) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3187075))) (node (node (node (lf 113811198697607) (lf 756688305382555672) (lf 113811198697607) (lf 113811198697607)) (node (lf 102816619585683) (lf 8855365006862502707272) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434573) (lf 7674611236765148987428) (lf 62127843434573) (lf 62127843434573)) (lf 9445818464106941382832)) (node (node (lf 14832607381) (lf 8264925058224903012382) (lf 14832607381) (lf 14832607381)) (node (lf 35737953443865) (lf 1004403883113906214) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007709) (lf 8560118003799113007142) (lf 1007709) (lf 1007709)) (lf 3219847)) (node (node (lf 57727112241161) (lf 8855446054063609479208) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216672815) (lf 8560036922513145774088) (lf 69823216672815) (lf 69823216672815)) (node (lf 1062977070777794724) (lf 8781496952580097933360) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3293509)) (node (node (lf 26941189316623) (lf 1008922876441264174) (lf 26941189316623) (lf 26941189316623)) (node (lf 565315) (lf 8781532962685419290638) (lf 565315) (lf 565315)) (node (lf 140203907735787) (lf 8707800055974254477374) (lf 140203907735787) (lf 140203907735787)) (lf 107212584615960)))) (node (node (node (node (lf 2617368583) (lf 109962102112300) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221927) (lf 9371954895824997842998) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535120437257) (lf 7010528441314304147476) (lf 44535120437257) (lf 44535120437257)) (lf 70926084202605)) (node (node (lf 14295408787) (lf 8264961083723387158552) (lf 14295408787) (lf 14295408787)) (node (lf 4094107669) (lf 123159127523406) (lf 4094107669) (lf 4094107669)) (node (lf 16175079633) (lf 6936804524210208047140) (lf 16175079633) (lf 16175079633)) (lf 1144052310303654074)) (node (node (lf 158336117375006) (lf 1008893184392658974) (lf 158336117375006) (lf 158336117375006)) (node (lf 105016045559987) (lf 1004403883784994864) (lf 105016045559987) (lf 105016045559987)) (node (lf 794717) (lf 7674638261661448142890) (lf 794717) (lf 794717)) (lf 3473695)) (node (node (lf 128104447402121) (lf 131948912148524) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200551866527) (lf 8707691939896383438856) (lf 140200551866527) (lf 140200551866527)) (node (lf 132506789404873) (lf 8560136024794692288562) (lf 132506789404873) (lf 132506789404873)) (lf 3391835))) (node (node (node (lf 79791760605869319544422404) (lf 13087752250) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8781505959233624260750) (lf 8265042170506912530496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7969930299079227113608) (lf 7674674278363839266836) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129454063665)) (node (node (lf 1253401) (lf 10201169944) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 950362884998135822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038938879508502) (lf 8707718976887310499876) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 140204578824383)) (node (node (lf 15302172834) (lf 7379481348182792060968) (lf 15302172834) (lf 15302172834)) (node (lf 9224227823600260169882) (lf 1153024867290472508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397716005191888) (lf 8560136020396645777450) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162411)) (node (node (lf 1400875) (lf 8264961095818015064110) (lf 1400875) (lf 1400875)) (node (lf 4362592305) (lf 8707800026287440527368) (lf 4362592305) (lf 4362592305)) (node (lf 16846266603) (lf 8707800052675719594040) (lf 16846266603) (lf 16846266603)) (lf 3162479))) (node (node (node (lf 43433863667727) (lf 6198817661073102192664) (lf 43433863667727) (lf 43433863667727)) (node (lf 106114751783081) (lf 1144030866470584384) (lf 106114751783081) (lf 106114751783081)) (node (lf 100949364644900102929432590) (lf 6567788577942053109796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507057856689)) (node (node (lf 3959676955) (lf 8855193846986918133790) (lf 3959676955) (lf 3959676955)) (node (lf 9076653869361651826838) (lf 1004400584444756004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 8707628905994274553894) (lf 1777753) (lf 1777753)) (lf 8657838145)) (node (node (lf 8486322021408760414342) (lf 9371810772940340330536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356211759) (lf 6493992579054663139336) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990891) (lf 9445534703238575964208) (lf 1990891) (lf 1990891)) (lf 3440955)) (node (node (lf 59927477723179) (lf 7600959373956556062766) (lf 59927477723179) (lf 59927477723179)) (node (lf 141300197744825) (lf 6936768483318561112078) (lf 141300197744825) (lf 141300197744825)) (node (lf 16108069098) (lf 8707800054874742849596) (lf 16108069098) (lf 16108069098)) (lf 3416479))) (node (node (node (lf 1450127) (lf 92369177608216) (lf 1450127) (lf 1450127)) (node (lf 837769598262853778) (lf 8855446071655795523656) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750395977) (lf 6567833613938326896676) (lf 53331750395977) (lf 53331750395977)) (lf 1126035163082014898)) (node (node (lf 2080595983) (lf 954863187164315678) (lf 2080595983) (lf 2080595983)) (node (lf 106115288604825) (lf 1004399485335765034) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007691) (lf 7231970444888118886438) (lf 1007691) (lf 1007691)) (lf 3178761)) (node (node (lf 31338833158153) (lf 819750793317302316) (lf 31338833158153) (lf 31338833158153)) (node (lf 96114251527134608856825886) (lf 6789167505832317108232) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7986798631) (lf 8781505959779352690736) (lf 7986798631) (lf 7986798631)) (lf 3457353)) (node (node (lf 34637770743847) (lf 123156980039726) (lf 34637770743847) (lf 34637770743847)) (node (lf 1613893) (lf 6125057704176870785044) (lf 1613893) (lf 1613893)) (node (lf 132507192058063) (lf 8707800059272789360708) (lf 132507192058063) (lf 132507192058063)) (lf 819744752982736926))))) (node (node (node (node (node (lf 1335431) (lf 837761900606865448) (lf 1335431) (lf 1335431)) (node (lf 61026049810447) (lf 7379562420672666271798) (lf 61026049810447) (lf 61026049810447)) (node (lf 125358554259650) (lf 6936714443421567451156) (lf 125358554259650) (lf 125358554259650)) (node (lf 140203773485231) (lf 9445795929609149972560) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1712265) (lf 6715398552731947221016) (lf 1712265) (lf 1712265)) (node (lf 4094107699) (lf 1008919572671742028) (lf 4094107699) (lf 4094107699)) (node (lf 12396716473473078771784) (lf 7674638258362913259556) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 17114783927)) (node (node (lf 999886538786652302) (lf 102265185058846) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864792845495894168) (lf 1004406082405629994) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056413) (lf 9445579733737291612198) (lf 2056413) (lf 2056413)) (lf 3326217)) (node (node (lf 57727649128457) (lf 12214255660) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691372719) (lf 6789194527430081380360) (lf 106115691372719) (lf 106115691372719)) (node (lf 15638257831) (lf 8781587024572645507120) (lf 15638257831) (lf 15638257831)) (lf 3457359))) (node (node (node (lf 13355786375) (lf 1335340) (lf 13355786375) (lf 13355786375)) (node (lf 105015105904783) (lf 8265042167208377647162) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912455614661) (lf 6936768486617095995412) (lf 114912455614661) (lf 114912455614661)) (lf 70926084202577)) (node (node (lf 3691241495) (lf 954868684319883288) (lf 3691241495) (lf 3691241495)) (node (lf 4093943829) (lf 16107864176) (lf 4093943829) (lf 4093943829)) (node (lf 1728659) (lf 8707691955289546227748) (lf 1728659) (lf 1728659)) (lf 2089087)) (node (node (lf 417827) (lf 1008922875367522334) (lf 417827) (lf 417827)) (node (lf 103916399583387) (lf 1062972119417978928) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 6936777505910978658346) (lf 794719) (lf 794719)) (lf 3178789)) (node (node (lf 128105521160357) (lf 1144027563506122796) (lf 128105521160357) (lf 128105521160357)) (node (lf 7084410014100092207262) (lf 8560136001704948105224) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1080992019110461640) (lf 9445795913116475555890) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473761))) (node (node (node (lf 13490004103) (lf 13423108168) (lf 13490004103) (lf 13490004103)) (node (lf 35737416622121) (lf 1008911876090331200) (lf 35737416622121) (lf 35737416622121)) (node (lf 1663051) (lf 8707709960891962720276) (lf 1663051) (lf 1663051)) (lf 141303419363565)) (node (node (lf 84628054252196339615170568) (lf 123155503644696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717107957911) (lf 1004403881905946644) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777815) (lf 8707800041680603316260) (lf 1777815) (lf 1777815)) (lf 9445881518900173848766)) (node (node (lf 88859811084653856798556166) (lf 9371729708147047514152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4094124077) (lf 1153051261945249900) (lf 4094124077) (lf 4094124077)) (node (lf 876647) (lf 8560172049193664806954) (lf 876647) (lf 876647)) (lf 3211569)) (node (node (lf 129205167055019) (lf 7600896323561772761134) (lf 129205167055019) (lf 129205167055019)) (node (lf 4362575921) (lf 6272631653468280750094) (lf 4362575921) (lf 4362575921)) (node (lf 16040943787) (lf 7231979464182001549372) (lf 16040943787) (lf 16040943787)) (lf 3375473))) (node (node (node (lf 10671480967) (lf 954849992621932568) (lf 10671480967) (lf 10671480967)) (node (lf 12953460905) (lf 9372026958916594040896) (lf 12953460905) (lf 12953460905)) (node (lf 8191291231262545068174) (lf 8707610890496253411364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141303419314353)) (node (node (lf 12550660251) (lf 1008893184392396830) (lf 12550660251) (lf 12550660251)) (node (lf 3825655833) (lf 1044957720103157796) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 8560081975002093977638) (lf 14564368585) (lf 14564368585)) (lf 141303419248833)) (node (node (lf 22542605918217) (lf 109962437656616) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638576148527) (lf 8560027915313891016712) (lf 34638576148527) (lf 34638576148527)) (node (lf 8929278100447367282850) (lf 8707691961886615994416) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309887)) (node (node (lf 11068532865974057410596) (lf 1008901980485681198) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 141300197695665) (lf 7231970431693979353102) (lf 141300197695665) (lf 141300197695665)) (node (lf 69826572574767) (lf 9445777904215524180028) (lf 69826572574767) (lf 69826572574767)) (lf 3408255)))) (node (node (node (node (lf 2483101701) (lf 11275624488) (lf 2483101701) (lf 2483101701)) (node (lf 61027123585039) (lf 105565330604086) (lf 61027123585039) (lf 61027123585039)) (node (lf 13490512007) (lf 9445471637450629873684) (lf 13490512007) (lf 13490512007)) (node (lf 9372026984762366017710) (lf 9445804952201567518828) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 783709903146827800) (lf 10134659219) (lf 10134659219)) (node (lf 4094058533) (lf 1080987063388209228) (lf 4094058533) (lf 4094058533)) (node (lf 14027448521) (lf 9445525689442251440164) (lf 14027448521) (lf 14027448521)) (lf 1007675)) (node (node (lf 8191210140077751713934) (lf 7600923336363444011038) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638710399019) (lf 1062942977796235306) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056403) (lf 8781713119864653971494) (lf 2056403) (lf 2056403)) (lf 3293455)) (node (node (lf 92919941079177) (lf 109956263641132) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200686117039) (lf 8707655911099364409352) (lf 140200686117039) (lf 140200686117039)) (node (lf 15503777959) (lf 9445795912016963928112) (lf 15503777959) (lf 15503777959)) (lf 3293521))) (node (node (node (lf 13356032135) (lf 878301994572759086) (lf 13356032135) (lf 13356032135)) (node (lf 131404458746023) (lf 113262180548666) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107132035269) (lf 6936777493816350752788) (lf 128107132035269) (lf 128107132035269)) (lf 62129722695761)) (node (node (lf 12282175639) (lf 7600959361861928157208) (lf 12282175639) (lf 12282175639)) (node (lf 11363464596172407341076) (lf 139654083887216) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 990909030104334484) (lf 7231970443788607258660) (lf 990909030104334484) (lf 990909030104334484)) (lf 115457138711704186097745982)) (node (node (lf 1466531) (lf 9371954882630858309662) (lf 1466531) (lf 1466531)) (node (lf 138001528610987) (lf 1044957721445335096) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843423) (lf 6936804527508742930474) (lf 1843423) (lf 1843423)) (lf 3326245)) (node (node (lf 128104984289417) (lf 15033172012) (lf 128104984289417) (lf 128104984289417)) (node (lf 9371806279240076607646) (lf 7231979435594699227144) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1080992019110232232) (lf 8560136028093227171896) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3342691))) (node (node (node (lf 11342651529) (lf 123159530725472) (lf 11342651529) (lf 11342651529)) (node (lf 62126769446957) (lf 954876383585747008) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939109294114947140) (lf 8707745989688981749780) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507192074449)) (node (node (lf 119307280490633) (lf 6420223629252828135454) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802102669479) (lf 1153044110086504468) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827015) (lf 8781695104366632828964) (lf 1827015) (lf 1827015)) (lf 8658083937)) (node (node (lf 100616656707719) (lf 8264979106917989695528) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559227) (lf 8781289765007005958152) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 9445777894319919530026) (lf 1990885) (lf 1990885)) (lf 3326257)) (node (node (lf 128655344099490) (lf 9371783754641110941742) (lf 128655344099490) (lf 128655344099490)) (node (lf 8657575993) (lf 8560027918612425900046) (lf 8657575993) (lf 8657575993)) (node (lf 7584194605) (lf 9445588753031174275132) (lf 7584194605) (lf 7584194605)) (lf 3506545))) (node (node (node (lf 13892837519) (lf 6715371531134182948888) (lf 13892837519) (lf 13892837519)) (node (lf 1080969475564880040) (lf 1080973869248512072) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1712209) (lf 6789167521225479897124) (lf 1712209) (lf 1712209)) (lf 9445818464107210014896)) (node (node (lf 1548443) (lf 6862972508620426952734) (lf 1548443) (lf 1548443)) (node (lf 4362543145) (lf 1153044111160246308) (lf 4362543145) (lf 4362543145)) (node (lf 14564270233) (lf 7010564480006927826982) (lf 14564270233) (lf 14564270233)) (lf 1157564758318907584)) (node (node (lf 57727649128487) (lf 8855364989270316662824) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705583) (lf 6789149491433807593480) (lf 69823216705583) (lf 69823216705583)) (node (lf 15906676933) (lf 7674692308155511570480) (lf 15906676933) (lf 15906676933)) (lf 3178821)) (node (node (lf 26941189349391) (lf 8265069182209072152622) (lf 26941189349391) (lf 26941189349391)) (node (lf 1153027620231151792) (lf 8781496933888400261134) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 110620845065368920025317422) (lf 7674728344649111994430) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539327)))) (node (node (node (node (lf 1105927) (lf 100066497314860) (lf 1105927) (lf 1105927)) (node (lf 131403519221931) (lf 113261912113206) (lf 131403519221931) (lf 131403519221931)) (node (lf 1646665) (lf 6567806583544469602324) (lf 1646665) (lf 1646665)) (lf 9372022478413690945710)) (node (node (lf 1220629) (lf 7084369463003828371480) (lf 1220629) (lf 1220629)) (node (lf 417829) (lf 17046683724) (lf 417829) (lf 417829)) (node (lf 132506252353737) (lf 7674647265562168016932) (lf 132506252353737) (lf 132506252353737)) (lf 17114816699)) (node (node (lf 6510092313) (lf 105563719991326) (lf 6510092313) (lf 6510092313)) (node (lf 94905178124558541550665770) (lf 1153037514493132842) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056347) (lf 6936768498711723900970) (lf 2056347) (lf 2056347)) (lf 3490073)) (node (node (lf 128104984289447) (lf 13422362668) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200551866551) (lf 6936804508817045258248) (lf 140200551866551) (lf 140200551866551)) (node (lf 13282160193960348811304) (lf 9445561725935851864114) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3473751))) (node (node (node (lf 9740061028098481635332) (lf 837769597188259894) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8781442908838841073806) (lf 131953878499386) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035209) (lf 9445534687845413175316) (lf 128107132035209) (lf 128107132035209)) (lf 62129722499121)) (node (node (lf 12282224791) (lf 927825091357147160) (lf 12282224791) (lf 12282224791)) (node (lf 65424767508519) (lf 1004403881100640264) (lf 65424767508519) (lf 65424767508519)) (node (lf 974931) (lf 8781496945983028166692) (lf 974931) (lf 974931)) (lf 141304358985919)) (node (node (lf 11275640994) (lf 11274649640) (lf 11275640994) (lf 11275640994)) (node (lf 9224227824150620029082) (lf 1062952873400885308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 7010609518202224869418) (lf 1843297) (lf 1843297)) (lf 3260711)) (node (node (lf 8560081976655523119240) (lf 6863008546213539004462) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 35738356228145) (lf 7674728314962298044424) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315742763) (lf 8707718987882426777656) (lf 7315742763) (lf 7315742763)) (lf 3309929))) (node (node (node (lf 900812294652502150) (lf 15033983072) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11216124826914795126824) (lf 9371873836529263165504) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 100949364644900102929465414) (lf 9445795896623801139220) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507191877809)) (node (node (lf 972878684850667668) (lf 7600815249972386922526) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651925158) (lf 950356289404665892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1630359) (lf 6494019617145101828134) (lf 1630359) (lf 1630359)) (lf 70927023611969)) (node (node (lf 6715398561535624495238) (lf 8265006128515753967656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356244527) (lf 8707529810309797806088) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990887) (lf 6936777509209513541680) (lf 1990887) (lf 1990887)) (lf 3522871)) (node (node (lf 59926672416811) (lf 8855301942174068244526) (lf 59926672416811) (lf 59926672416811)) (node (lf 106115691421873) (lf 8707610878401625505806) (lf 106115691421873) (lf 106115691421873)) (node (lf 131957302051044) (lf 8781532987974186729532) (lf 131957302051044) (lf 131957302051044)) (lf 3219847))) (node (node (node (lf 113811198828687) (lf 954855490180153368) (lf 113811198828687) (lf 113811198828687)) (node (lf 133603213631667) (lf 113263120072776) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412361) (lf 8560054952304818077732) (lf 53331750412361) (lf 53331750412361)) (lf 9445818463007429755056)) (node (node (lf 1810621) (lf 6863008537417445982238) (lf 1810621) (lf 1810621)) (node (lf 106115288719529) (lf 950362886608748582) (lf 106115288719529) (lf 106115288719529)) (node (lf 680011) (lf 8707691956389057855526) (lf 680011) (lf 680011)) (lf 3252619)) (node (node (lf 31339370061861) (lf 123156577386536) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823216672799) (lf 8707610875103090622472) (lf 69823216672799) (lf 69823216672799)) (node (lf 7449944167) (lf 9445579739234849751088) (lf 7449944167) (lf 7449944167)) (lf 3342661)) (node (node (lf 61026184060967) (lf 14228504622) (lf 61026184060967) (lf 61026184060967)) (node (lf 1614019) (lf 8560226076996030562318) (lf 1614019) (lf 1614019)) (node (lf 132507192090831) (lf 9445777905315035807806) (lf 132507192090831) (lf 132507192090831)) (lf 819744752580083736)))) (node (node (node (node (lf 4765048839) (lf 109964249595948) (lf 4765048839) (lf 4765048839)) (node (lf 131404458762415) (lf 131953610063926) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933166948361) (lf 8707628896098669903892) (lf 48933166948361) (lf 48933166948361)) (lf 62129856946257)) (node (node (lf 14295441557) (lf 100065759117336) (lf 14295441557) (lf 14295441557)) (node (lf 499769) (lf 131955220676686) (lf 499769) (lf 499769)) (node (lf 1080987069898670280) (lf 7010591500505180471332) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1056877)) (node (node (lf 158336117375000) (lf 1080950779504328734) (lf 158336117375000) (lf 158336117375000)) (node (lf 105016045559979) (lf 950362887279837232) (lf 105016045559979) (lf 105016045559979)) (node (lf 761933) (lf 8560081977201117233194) (lf 761933) (lf 761933)) (lf 3490079)) (node (node (lf 101716705222821) (lf 622636) (lf 101716705222821) (lf 101716705222821)) (node (lf 105015642808479) (lf 9445561702846107680776) (lf 105015642808479) (lf 105015642808479)) (node (lf 132506789388489) (lf 8707709977384637136946) (lf 132506789388489) (lf 132506789388489)) (lf 3490139))) (node (node (node (lf 9740205152083657170950) (lf 1008911880586788928) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1450033) (lf 8855337980866691924032) (lf 1450033) (lf 1450033)) (node (lf 8560226109437932765320) (lf 8707691946493453205524) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 70926083956785)) (node (node (lf 1677910025) (lf 1143997876692156440) (lf 1677910025) (lf 1677910025)) (node (lf 93696104730989123407855638) (lf 950349691261059092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777875) (lf 9445588739837034741796) (lf 1777875) (lf 1777875)) (lf 140204310388927)) (node (node (lf 1368103) (lf 783718699239850024) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 1153037515701092412) (lf 1548349) (lf 1548349)) (node (lf 1013431976714764496) (lf 8707709972986590625834) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195179)) (node (node (lf 32438747504683) (lf 100067235512366) (lf 32438747504683) (lf 32438747504683)) (node (lf 70922862583857) (lf 8707908112678497615880) (lf 70922862583857) (lf 70922862583857)) (node (lf 15906726091) (lf 8707908139066776682552) (lf 15906726091) (lf 15906726091)) (lf 3244399))) (node (node (node (lf 9961448981879698046982) (lf 6420178589958019465240) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11879702697) (lf 8855446067257749012544) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300615) (lf 6789149506826970382372) (lf 114912858300615) (lf 114912858300615)) (lf 141303419347153)) (node (node (lf 1302683) (lf 92369580261406) (lf 1302683) (lf 1302683)) (node (lf 9076653868811560468630) (lf 950360687451242532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 6567833615037838524454) (lf 6510288969) (lf 6510288969)) (lf 70926084087873)) (node (node (lf 8486322024707295297670) (lf 900812289551695912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356211743) (lf 6789140484234552836104) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925315) (lf 6936804530807277813808) (lf 1925315) (lf 1925315)) (lf 3506491)) (node (node (lf 33538393350181) (lf 8265042160611307880494) (lf 33538393350181) (lf 33538393350181)) (node (lf 141300197744817) (lf 8707655914397899292686) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906717924) (lf 8781587031169715273788) (lf 15906717924) (lf 15906717924)) (lf 3506557))) (node (node (node (lf 1712271) (lf 783709901133545496) (lf 1712271) (lf 1712271)) (node (lf 1089973376620322978) (lf 123158724870216) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62127843418185) (lf 6789194542823244169252) (lf 62127843418185) (lf 62127843418185)) (lf 8523800631)) (node (node (lf 4228112411) (lf 8264961087021922041886) (lf 4228112411) (lf 4228112411)) (node (lf 864792845495894168) (lf 950357389318963242) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1007643) (lf 7674692302657953431590) (lf 1007643) (lf 1007643)) (lf 3211529)) (node (node (lf 57728185999397) (lf 837765192095219756) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691405495) (lf 6936741458422261956616) (lf 106115691405495) (lf 106115691405495)) (node (lf 6912794663) (lf 9445588746434104508464) (lf 6912794663) (lf 6912794663)) (lf 3375437)) (node (node (lf 25841409253391) (lf 9371954891426951331886) (lf 25841409253391) (lf 25841409253391)) (node (lf 11953832472922519257092) (lf 6272631656766815633428) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132507192058031) (lf 8707908145663846449220) (lf 132507192058031) (lf 132507192058031)) (lf 10940039198))))))
set_option maxRecDepth 524288 in
private def p26182 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe7470f4eeb86fe0d3c1f44ee981be3b2a773c49508d53b8e29a8ee29dcb14d41c48ee500420432772cecb01ca0032268c4d109b23b8e1c18e1e895b12842564ee18552326a76fc2bf0eab1f4c3aa4edd8a660e44361851702113b6e29983911c353b6634a86930acd19f625286930cf93b5e1038d749dab14cc34b839d0d9112a625084a88f531eac3d44ed38b76191474746098c0e18242b34ed18bea17ec2b34ecf85ce0afa766c0d900423b02765c535071202dc0844067816a019a3abc76d0ead3b2605480ad00193b1e3f287e29d8b027c07c4ec38a5619fc1bb86ac82a7054c16f4ec18132003275fc40b08851f6e3ee87da9d7b0e5405b8e1e9d7702ac06b47898f121f6a38fc7ab0e3d3ae6057868705b13ade0558e1e8bc314bc2f04135802a04d275ac2251ca53ace01d87318e621f5437e4eb18b1e163426d4eaf8d2e3ab634386c29ccf04ac2c78e66812715742b0809305053aae2e08ea98ad2177a38bc7ab0e2d3a9e2b485a89d4b08ec3dfc5c7039f04b40e745d98c96176239ac7350d521f443df85ec838307043944e9d8b0e3a72751c6190bb9074610981d09d4317040e64e858cba1772169c12f0cf20b4c742815c9d3f15742ec4e9d8052057a74dc65d0ad2161c0cb85a89d331aec3754e978b72081c02c81c29d2b086c2c381970a913a4e048827d825e09f2256c52109593a46097867b05011dd63d08774842b08540e64e8f8ad2175a746c3db032608641374e8b8a9e15742ef4e8984ca177273fc40f001910061fa84008df3049c5b28e7f174a0ab437c4e87825e15542ae815f1d0b00141424e83825e09fc2ae81ce9cff049c1548b649cf7139c26d4e67805e0572731c34f1715396e3a487b58fa21ed272bc5bb0bb103a6074800c9ca315c47384e438ada39c209ec137025204f40dc4bbb844600a40e6855502bd04f62b6813c976f18942ca4b998b9214625cace7d04b12e060778b739d02177a5aac57102711ebe2c385a8880f0fdc20347ad805e136a2d5c5810b551526014815a83831f5c3a34139825204e2093c137024e070418581290a922e641468b95054a2d522a4c127038204a42a48b951ca22e943d78e57170115260d38bbb031a2dcc2bc8161024e070472d812904e604f42b88573177a2edc1fa8e571702390c2db81450a921ccc3eb87ac9caf385409381c1061604a40e74e51824e07041858e5117152d565aa8091027a153c1414e51824e070418582f706a12e2e0948e508f5f0c2c1878bb1058609f404882ab16a91cf63ea8730824f048c5b98137031a2e640938b95024a2e040948e7b16aa024409e854f05060c8c14f8ba48383070409b47238b0216a20e0c1c1172a0a4c14c8ba50df303c45aa46f78dee1cd237ac5490df21eba379c7c10e45070672d8b8b0252399c5aa80911c2a04f42a7856d0ae2384c1418bbb177a18c437a86f3038207a40e68e7e8de7075c0f18e57170107060b082550e8a1bcc39e81c117020c8c73141c18b6e070237ace6716aa04a409e854f1c260ac404882831cb62e2c7418ba506460c745c08bb10dea0edc5cc4e83853e0ecc5cc82c317613a062de85bf0a3139fe5c08b8b1c8607b41688bb081eb03d428c4e7d8e621f543a241558ace00340aa8567001a1a2405c82dc9ccf399c5c08e7b825239c42a682ab174a0c8c0e74e679cb62e2c0948e7b03ae399a73dc2a51732069c5dd81bd1cb606347218161171639c42b88bbd0b6e18c40e08e658e7a1bcc39fc74504ad1bd60de81611cb62e2c094818d034e2dcc7218bbb0af2051439986f50e7e04f42b88bbd0b6e075c0e04e5b9cb62e6473282a516a939e63eb873e9cef062c09b4e758cc21762739c0e3066d39c6094813c9cdf0fdc2b984049cdb17040e74e6b825215b409c4e698faa1cf2732c1291cca399e5de8571027939960788e638d462e92730c4e71cbf149425647738fa21dca72ec2130391396e0cf8137825204da09dc1290ae604ea395c7d10e5539662e581ce9caf0c8c5d24e558b82177a729c5c70399394613f854f0279178629084e50a7d17762ee854d0bc1393e092801d03fe051a726c5810b4d1c6e25e871b0fa61e52725c12f01c2038c1414e49803615e40a34e47926e164c4cb4e45837206cc2b685a683a317040e845b18b62246a3bec7cd0ef9390e5b98b8b03d62e02720c52f09d6126429f406780ce38f22d8c8df0b2624c22d7c5b10a9616ba71fc16f02c62d9a71ec0df020d38ae2988e2a9c7710c421484da9c73171c3084e378b92073271ace350c7a18dc6df4e359aca18bc6b34e2586761a6e34d86990acd1116712800c887f1114261843e9c6704a42b9813c9c6317142e185189c5f03840064e2d89de03623c4c7dd0f491ace29984db0d66146237dc6fb0f1138ae205846a9c531a5c362478b8d2e19ec141461596da2e1c0b98b8c8c27171c0e844898c2a155430940db8392073407185c90b961462069c0db098e034a19ac41d07fe12243b887d70f150cce19a85170665389e2bb85b90bdd389605880e5021d388e118815e9c4315542a585da9c3f039c0844e1d8c46187c6f14e1781aa035c0278300922f385c48b8a61022622aa70bce17125a04444634e1b81be042270cce1905e20b9c5074e1991560b8c44f4e17822e04544354e158ac2153409e4e1381220a02708c1210269) (q (ReplayFast.packedGroup 6 0x3ec621a842b09b53ebe2c2858309b53eb630682369f57044c4984fa98226227a7d1c8eb0226220a092c12503a604d27cfc1d903be348a770cf9f1dc2368a7cfc293052e32e23f1c7e30a4d3e5e7cb82fd069e03cc7cf83dd07b60e047d1853713ee26a47c7834d048a35da7cfc2fd0142023c77180f31f3e0d3c17b8aa9125223140898aa3151a3e3c50c89a91df617341bb834d0bba372a7d3c0f301b53e9628f8a8c9f470e0c7d0c8c51546044c4944f9f85fa0d3c1c28f871f3b02440504f9b8cf2384a7cbcf970d960bf41a780e307de097405080911f330cdc71483329f2f03cc1c28f909f2b12442a147ef8b96072a3abc7570fdd3e4e05880a09f232aa436686cf1f1f2a9c77d8aa29f1b3c3c1ea84c702113b7e51888c514322aa4788836b014a09cc33f8edf0fd13e2e73c87469f13015417d80af1c593e1e0718f789f0b180c36347e38fc61e8a38ec71d08b93e0e1fd85189f031b3c4da4f7f8c062d9279dc36f1e753df612e8f7b829606d27bcc697066d3dde1c58ed90d853dd60bc8d689ee71ddc3974f7189da1f827b7c56f08093db620a84da8fc3148c78747618ec21f827b5c09f09d2397a7b4c6970d913d9e26a84429ecb102c2324f63815e03627b0c049015a03527afc05101a53d7626284d901a93d6e20487d480e701cc006453b805214ea7acc04f01a53d5e0338ec09eab19fc7244f538ae6101a7a8c0ab1c6d3d3e26c80d88f4f1e1c3d34f4d860203627a5c4fd08a13d260568f369e8f132c28c4f45874604227a1c7870fd61ac27a0c67b1c251e6629580a50cfe1e643f686aa9de3115c77886aa9e7f13640844f3d8d2e1b0a772c0e30d2e3b9238ec7870e393cee2f386ae9e3713f435547d189ca1f42231ce3108c6112a773c40b08cd39062918e408f9b02e43e64ee58d82118428c4e5388ba3bc435747cf80ce394a37dc4570c821bec3e74e5380fe3c9c71b4e498d1a1ab271fc4c71c6d388e291853e838338440e0825a977702c404a47e58d0e1b0a3eec56b08091f5e0a5823a8fab112422b47d38bca115a013c02709b51f46290853c8f9b02cc006409b89d2026a19ac3f506691f1605b8ee4888b14d422240db825a036a160c67f05811f061558f1a8f7b14c477347b9825a2eea0e8c12d03a11eae0968e528f4305b471f476d82ea39220a1c123028514ee0958e22828f048c0a34145824605120e1c1250385071609281c487ff0fd41ff44598a521162293c5270a751ab629586ac820714b408146af8a561aba355c52b0d551176294845c88af14a422b445b8a52116a3b0c76d0ec114063d585008f331eac3cc47018fa21c023b8c7d70ee11ca63eb87288e871f343a147958fa61e523cbc7dd0f2d1e063ee87808f371f943cd47598fca1d623b4c7690f891e7e3b487b88f231da43c847778ed21dda3c7c7a10f1d1c963d087248e1f1e8438747058f421c123b2c7c10ec91e763ea87bc8ec71f543b147098faa1c22280c79f0a011e6e3cd85008f2f1e7428044bd8f2e12f23cac79509791e663cc84bc8293048c0a44f398656072278ac0df1d6b02ac08446b18a561ac22c6c4ef1e290b4e2c682d29d3b04ac74e4e97824a3a5a10ac12d0429152609585489c7b04b475a40678a6a019a71bc5351c7938a60968e3696cb14cc714478b825e1e2a309c12d0c250256253809482bb04ac0ae415f8256057a0e4c12d0391150e29785428a7f14bc29f453d8a5e14f20adc12b02b50566095815882af04ac0ab44af894212ba255c4a10955112e1fd844a88070fdc201440587ee1012233c53108cd15162978544882b0fe420a41cb825a072a0e6c12d039911a6298846888cb14c4232446b8a6211aa236c53108d91b2629986c88d8314cc36046c58a661b12093c12716c90a0e0978282850b04bc1424281825e0a0213fc12f04fd384e0978e12821b14d408641078a6a041a084c53502111b0e29986c28d8f14cc363467d8d0219f2736c12d1cd93a560958e949cb304b472c4f37801a3b0405480d49ddf148c7774f358a46150629784eb0a813cce291852f09d6125c29f4f3181be02dc1cf810f8a6a043a70dc5351c353cbe29a806700f600340588e3c9e5b12042e68e069e57102c24784429e530014050439980da039c1cc810b8a6a042a793c0b100193c962ab85a89e47149407c8f21813a003278fc4d901ad3c76298840b09b53c6e15282ad1939026e06b80d901363be278cc42d09b53c5e26b84428ef71f4c3bd4f158156014406a4f1388e2266a3f1c7e50a561f8c3564f118d2214ac1b5867f0d593bbe2978eee9d5b14d41d18eac9e1f14bc2a0442588121092786c05109360232757c5331d5d3c2e0c48b6a9e13034c783c0d5015e0c023bec4d701a91c563be87148f071f943c14ea1825a3a82160c37505813c1676387c68f971f343e54eb7873a14cc75b4e1f8a6a387a30acce703121852160c14105810b5e30186f085ab0b5426c82d69e07027c05784e901ad3c062838509066d3af629a8ebc9dff01a40464eaf872e3aba77ec0511c593bee29786e71ddd3be6021800c9def09b41f94e61894239823adc7dd0eb53b3629180df0a6a02ac2768e1b1c7a15041ec83dd1d9a03e2762c5251d893bd63038ef28f271f943c984bc9de71a0434285669cbf128472f4ef18fd61e1e3e687869ddf12742a14eed8a6a) (ReplayFast.packedGroup 6 0x6a409c4ab7833a41ea558cab115c22adc0c08b2ea1031c14396507f8b16057283ec6591d4d3a5e26984c101ad2c761c383e895eb161c0ae4af38e4e39a474b4ad195a22c7456c816515e52b4683e8ad102ee2bd283ec16b02c62b8283dc58720f300940ae45b78b6e070a839c58b02b12b9e0148156944b0de451245d58b6a175255cc4551c4d2ac6558818902fa2b9a558cab902fe2ac255ac2bd20e641e458e816502fa2ad2839c2bd02c22b64570816b03062b448398ab0a0f305840b1817702f22bd48398ab6956b058415e8af320e62ad283bc02502b541d60128156a0e70094591c58702b52be6591907315a205ec57c507382de058c5734b2395b22c8c0b48af2a0e3233c4a0811310d941be4bb86cf12f541b600d905ca0d7162c0ad50698e8e095a833c62520cb15dc2cb5063803a083482e50619272251c1b888ce929b2534468836512a5417e0628036a0bb15ec0a34f8b80b23e2a82dc653091141663808748a0af051c82ac59720a71e7c39d50518a5e14d44a788d1022621c2827c58b0a910af615e8b2f163a05ec57042bd857a2c8c0bf8ad8857b05dc0c28ae685770c74168827e81930af425d82ba8177032405d504d84460732825c1d32093003c70842158b8208527c5c5b903e2095c7c581c2a08b0074822504784560732822c579208707d412b8e7d028d409601d8f438eee1c1a616cf43185a0a9c6484f4385220a3c6024f3b871a3e4a6c9c5eb0d5d1166204847708b1229e0898115114d30f613083e895133cec61e8ca3052a364a53aca7514de11dc5444f3b9e7630cc1508c969e770a241458c0a9e5b3cb4150828b19313cb665382951b2929ae2408a6a94db11d423c8a6c94d711ec2418a6a94eb11cc23e8a749b7b1b647964dbb98a2331c1508dbc9ac7101c21e452789be14742934d298d223cea3d3c0b70712043222bc47b0bca12c435584b30972149c3d3845689631fac3f687870f52115c25885269a2717943e9867f1e8510ce2b584330809337e6de8d630c6236ea10bc217039912ae04f84aa99b304b4095812f19be34a466c81f31a252db620d8a6e96b32db40bd816f030e2d625b6d025030205a45b65025a04a2d72820d0411a7a32cc0e98d70a08341040ea81df18ed410664481d91a3d391e72389b0a07f119c308503d81220a1281dc1010b6140e613683ee9a9f353c0ec8cd0a06f05a40b78c8091bb21ec08988dca06b346464181d91ad540ce8199035197a078c656503583be07846e55033990635ec0f28d6aa06305a40b78c82a05f205c1398818a05b14b4182502b84e62622814cd5d051a35a2813cd551ac20c4c68a5023837e408a812c17518b5408e1208c6a8343068409b502184e628da483c907120133be5198273143531b66368cef1ab6074c64c4cef83ae076c63e4c6d9a56344c0f08c6c99bf33bc0f681fd19bd33be6ac81eb19dd407e1728c90a03b407415182a51805407661682ad192114ee2c5853aa03714842728f0e8b07160c34550198d8a1b1c3428ed8a02f019c7e883d51fed405628d8526a027019c7fb5011825604a40db500f8a9a1842806c5250951402e292875e89fb13f422b500989261782803c27f0cf619e436150058a0e142419c50038b7e112a800c4e708853ffe0e685c70b8219ca7fec5550b4d3fee5bd80c118293d0619c8f4106653fe67288569036d3fde7178f229f973f5c7e5810c9de73bcc3634ff580d200327f9cb99039d3fc6022800c9fdf073c34a85189deb1b0c77a86c49e4f019c7934fed869e0fba7f5c54f04fd3cbe0378f2f01193fa6029808c9fcf1e7c3974fe587060fba7f1c0451c5d3f861c180e7066d3f7e046849b08053f76073810a9fb7104c03584669fb307846394fbd80a63ef27e8cfd71dbf019c006452d85ee0bf442888531fa20b842968fd900ce3c9c55486cf1dbd3f6642888531f9914b617e852d1f413f5e07280b102113f5608988ea9fa71b3c46642bf85260afa483c273120d3f462968aa29e4f3c9c76d4fcf9ee60ffa7e6cee31f8e3f2e05a800c977703945dd4fc983a6355a7e3c0b11dc53f1606f80f89f87165c7e0c03b1f7f1c143db4fb38d2e13443614f97816a3c9a3e9c47f089210243e94f9380da042a7c8c4930a853b763728edc9e7f0e34036810c9dbb3cfc78784c5098e3b7279fc5090a0e0e4479f8f8f87221b0a7c6c68f0b9a1a9224bc4eb092e15123a9c0e10a83112c28c452d85c20bf429685231f1a3e443af8a310ea62aa417b8f931e1e13142a08a7b0a8611bc494836904e63ecc29b82671df6124c7c78a8d153210247cb83d50d86177434985cd04fe36927cbc75f1462037407c83ef0a2e0e3c36089f70bc6017438e475392520da406e82731f661a4433f82bf0ea61d6c18c834313513e4e36586e51dbd1c7638e81029f230bdc50c4f8d8a46037c07c83e31f191d7e071834f01f1140628087de8a5b0bdc50c8f97146209cc296475d8ba61a92296c68f1f220bf41708f931f660d14462892901ba0da4089831915461d743af86e50eaa0afc25b8523125214b42a184931f4a2a3454c84490a013e4e7c882fd1f263b6a7c8cf9705fa0bdc7c84fbd8b4a126c21f4f9185c22aa476f8f910d9e148c5514fbb9c6606da7dcc1d303c2077c69f4fb783b2076c6b940bb811e02ea7dac07101193ece05380a510d5))) (q (q (ReplayFast.packedGroup 6 0x16ba8ccc49b0ced465e1cd823a895b13b404f84aca32b13b4291849d0a7d464e8c986010c0627ba8c9ca9b0c1627ea8c8c687072e3da28c7c03f0e021c82245c4eb091614f28c6c3390ed7172c22547438e861daa7bfc39b1efd462e275840b091610f273fc3f91cfd10ee2b78569087546260d68308a30f1a1c1d086c8a30b1a1c1d08f849f2b1b847ca51578f9a1a1c8ab43fd87fa429a8c1c1d3197146063708eeea213147c884517f9282090c49b517d829a06da16bc6c305ae1b223b0c68f0a3e1d828bdc14b04be08ca3cdc48f1c5512d622487830f3612d43ea5179898e42ea616cc2d193a364414a8c38a27f3ac40ae4dbf999a44fc6df4d2b825634aa84cc5630abe0fec84c517787f63b0274ec1b31d3a06ea236c55907f2157c1fd846ca2eb154c2ad812b0252169c0da468385ba0b543418282a2e702242a1517186ee40ca8b7c54d0aaa16a221bc4370b5d45b62478fb4a2d715a40dd5169852635aa8b3c0f11cbd45962a6854f0d39458e0488282a2c314948afc4af1cc244d4202515d9cde429a8adc15702b200b4758515981e244c28abc40f1cf545560ef8cd4a2a7454c1b883691439454e51a8377140944ce5ab9132a2a30fcc1f483850dd110be21787dca29f099c1f9514d81c61a5c19c514b81d6146287dc5191c6243ea8a4c4c5098e0b628a3c035018d4516249844aa2870e2c3f251419b7e329c0c08b9c96af030c0628b56a27f05dc6c4513d85aa0b7405982829b87359c6df86251b8544ee1448c34a2731a1c3635137898214627f7c5331cb23fba89ac56f095d3a7e2a78e9ea26730fc0608b9ca2631394256512f8a463bea896c5310a3144ae22484730bd612c43585129881e110a893c5c103954496019808ca24711cc80a512184da1b8c1f8511f82a208ea88ed11d06e20de44e5511d946a0db44ff511b869e1b8c1c29038a233149487cce6121f1445e6a18d2303be31ea88ac5250a31444e13683e8a22318140388468a21f0e141f7510da01640b2885c38516c91d868848347037e1d82884c68f0eb9441e30187aa8ec31d8418d475d868e1d72882c3851e79440e2e984508b1b3d5c2c6510180ce3c82047c08f1c3543fe0378e369f130e44037810a9e0f3e2478350fd8d1a1f8a87dc60b089543e673784aea19f014427790cf1e6d43de1c38c3ca1eb103c86950f3837e0c6a878c047088543be17b82671dd53d2e1e283cb1ae602246ee47c989d6122c75f425184a2093c49b44f58f8e1f2476387810d5a13d47a550ed814203e27d6cbed17a207645ed4d2b8ab604b42b08fac862334ac6a28da50622372a695d0ed1a7e0c3469550ed86260c3c6cf50eb9c2a073a3a9c4a70ea543a62a9855b0b4e4042873c6650cbe36227a4c4c71e91385e26284d90d0e385a872c4bf099a0352871c54d0aaa16b2870c0a9012932166b68c8503ca360286fc4bf099a035a78fc4c51e3d437605680309e0f13bc0288f071ebd436e72881ba9bef099424a8fb4976b2ed46fb8181197d1df6261877ca1b343641e283cb1aed43666b483c71b69435e86b83c507720f2c6b550d7a1ae35841e38da8a1af0ef41da8d5ea1ab103c01850d3888610f42b5840680831f9c3ad8318807f00fc0008040a1a302bc02782fb01b1433e056804b01a943362768523010e14fa865c09f1cbd23a62e685d311d143260e78238a18f02dc1cf8e1a9fd3126c7f4504b892614fc26184c708ce411628a8106811f02d4047800c9f7716940298fbb1f7938d60b7904488af1b4c22b4cdf9c6a337a7c6c51f1f19118e282846294eb29ac53a4a6d88f629b27dbc0b1020d3ece0bc904a9f230e747d94f4583a63eda72ec5231f2102ee01180ba842f171c10b4135816e3d12090c121026919e60968e5c8c2319e42ae85570c2219ec36450c581563b8a27ec5e509fa1aba76cc46b08260032342c6850d023b6476886c49cf7128473d50c389421494860c4630a3142fe0738106a17b02ac77c80d8a1770fdc80644598892116285cc6dd10893e4e06f8f92a16f037c79d50b59a9636140ea8ddca16742cc14f82a9194d42ce6d882a3196942c61468db0a15f0fdc856c4ab10a53de61a780e3070a3de2255c525095542ae1fb90a710a52d661fd855f07f215642498b5908cd42a61fb90a789ca148425450998d3a1462701ce011b0618847014b5980e2183c232446d8c1e11b23d0cb5921321e84632817916e9429632d808716b24102196c32d0a31428e8508d3303c23452850c1d303b6359a84fc305070e0fba7e4cfc9192542766b68be703de34e2255c4e90955426e1fb83f900a213bc21e509996b22e34644816719cd411e0d18e6aa03f044c3fd4b0784e6407a57ec38107dd0c5e1cd8f3c862b0c5c27f831495cb171c8234ad9a1120fa256acad915ca2c1c0ef8ad495cb07545724ad996422b640ec8afca1133a841c08e6c964f422484c81df03ca2c9a84ccad903c62baa594c56f080d2bbe5778b4303be2ca22fcc5ff0bf2159a439c0c510e5425e55590958d9e2aba5a3cb47168607945775093825e04b419d5043803a410a3b6c1230ed9134e26784d3029a00c2848c4d309820352847c555039942360888878a11704b40e7855f00192b960e98ae4a1132cec59081e115c9421e2a68138a10b045444e41d1863e0742841c2cb20f7161c0ac4b2f8ada) (ReplayFast.packedGroup 6 0x146422f844b0ed615342aa85610aba0034140802f0056389411b83a686ab0d641aa88f706ae23b21aac35506ba23ba6bec5330d6a38c428c4d799af235f430d8d7a9f07355c1da8d589e1313347c18ec90a3215848a24e478ac2112a1afc7770e0e00e2154c1371ee21b9427690cd1e1203c47b88e4109da43343728f09013e1b842d786e514b60aa46448c810692391a154c2a91ae22e240c080fe86b30d641af4b1b8a66435c35c84db16360f1458f5225825604b411b4f4d829a00947a643a7a44a38dc1d35225815e02ac1d350fb8a661ad487d4e319c62118422552238bce17ac4d14e1da44638746ed861b1bb9488e6ef8de50c5e37a27dcc07d020d3d169118fb91e8a345a911cc81196a075c638522180de1e9a142c38307120a1261cc17d02e231823e0c7c11871487e1548c90a43b487414682a31925487664e82971b21486e0488e1306fe0a0a90cc38b0d0e3ae43c586c2a42f066c57a521586460a0a909c1f70bdd484605590be89731e0c76387d509721aaa907c38307d948360cb8b22a1e713147874db98eb636e280ac7892029010613980411e2136e6347834721e535fe9068d7f07ae0f546b44d7fa41a36e41f08d7ea41b0f8c1ec83e51ac112c62f584490962364a905cead0a2e04d2904c02f02b5481e2768e22872b0e5478a404b815a012c71652059bd632e40ed8d42a40702dc08452018d2e0d428fec1cd0702073a890c2230b0e152285cc44d083a0ffa840c4ed0a89121630f845509093c6626382cd12cd3a9e21c8f1892cf399c0ae802d09b5254632e8ea691bf42e442b481193fa1b744ec480f8c5218fc31a8e048ebb203c154875c901f203c15582991925203e6018293180d1d761568297185d175630f85d48e830b3c55b4435886a16ba27ec011210200ea25dc0610e1e1d02087c517021d0c562b585ac81ff47f443e80ff12b6044446f8811101e1f3c18a89770bc225ca07fc31512ee25b427e80ff12961d7425d88de8ebb148c77d89791c82259c2848edd216e25c44bd894506ea344a25dc31512ee148c77d897901fe252c720896712e640248f3897112f612de1bb8d1281ff0c544bb8e4112ce148c77d897908fe3ba446f8973203640248f3897112f61a342f287d3096e1e1c07e80ff0fd612ea27ec31512ee1b2c80d8972862b147427e91fd10fa044c46f811712b642dc4a28ee91296448419f834f126e2544347827306ce06fc18a87590fb21d744b65121a3fa21f408988df00ce20444078ff712e513f68fe887d022e256c08988df1dd247dc367897b07220c14890445b9d8e1e0c2f2845b020213f28ffc49d0dce151285ec6050ce51e1605580d9217a020c072c0e5020d12de2f284090a561b2c22487d31de21e1425b851f0f2d47f67b589728a13124c28451fb813e402a675c3d50605312662482a1052a365a624cc41051230da153c16702f233aa148cc49054e303c1488c9a854f0a9c1478c36989332e462482951b4547e65d684211bb11b4e36986d5a3f21b5436f8aaca3f32aac36b8aae8da71b4c53051f78db225e28fac6cf126942068408120a2ff1b6451b4981837606d4012815e848f45fc123824b130147ce210803f1e860ffa081c0dd014e0da408151f18af2108c3178596a3df1db41ff87710e6547b62e481cea3d714d406f8f82960f04cc58351e9868609cc0998c9288b71e0c763845aa3cf1b9480d4f0385f23c0a75dcf151f8a0f5475d51e5803a07d40a3504b804a063c02b4f1b98fe32940b78c5e8f2b0a64602471f81be042a38dceb11ed91ab61c08393060511762e481ca88b7117422d84b91e351426037904b0a0a142423384ff89ae041a27dc2f91df913e627c86ad0fd21fb43ca871f09f6040a27cc4ff09f21c6c08151e38d2e1b028f0c55d0505477e21083fe987330e41548c04a1cf172c0e64a5d8dba1b3c52e4a438d9e1b7452148cb8dba232a816d02d0605429633590e688c714542314fb781ca3eda743c2d104420cac74381ca9dcb022485245318a623b927bbc6871eed0cd60088334a3bb0e6c7b451d5869a47528edc29f0d49476634686a4a3af129c252828089771abc35884ff097612e438e44fd8d6212e427e4a698db22992369ca690da62992465c6cf14d10bb636786d911950b0617682c0a12b1b6484a51d58b9e1a92345d0e30ce116262c4868aa3a7052c72245678b3e159a8e8c4c705bd167634b80e30a660ce406d87ab09963da22b3c59d0acd3e0e2518f82a39f06a433b51cd829a43728e5c7710f6547261cd8ef4a38f1a1c1c586c6882310443de51c5881646da8e1c59d087d3bfe12f8efea257146c8954f4f826632aa3ebc4c51e9d054e1c981528d0b1a14361444f80b61f5a1afc35f089d47062618466a37f1da439d51bd82da41b28ddcf211cc13fa61358fe8a37304bc0968332a36f01c430287bca36b00a40ae51b38ade12a238ac0c70e2a10928d4c479081201748d449db86da276a8d8c687072e3b447b451af822622928d6c38b224146ae1c583f0a3530db42f4871ca34f199c37850f1a2261ba41f64e7f9cfe43c2010c0210019469610381c4a10f421c0e642d78d0e0e8416b444f86c226da1fec3fd089d3e567ca860109221414283846509aa1b027adc4711eb5468e0a5868707420b728d0c4990bc1467e0d28136a33b180c8c3519b835a)) (q (ReplayFast.packedGroup 6 0xe0c1c880c909a202ac7b58f570b1a3b3487f81c9026e0034870827f0a9e155c2ae85df0c2e16b43088fb9102b0d347a2461186a60f641eb866f154e280c4f189f313d627f484a8d1289a30e0c1c6839106a6032415885350c220f641ea8137102a27342688895128e27e41738273026612842928c9113da09fc2e9854f1702329a268c6cd0d9e13444fe4815902a206c43682e51e9d206e1738757195604cc49c4815912a251c09982e71955184603380df07060e341c8835301923c8c30889f913921eb633f8e490fce1f6c8848757111d184636589f90d9a1b3c4fa84d19dde2802064c13513560324268835307220e341c1898510fe1d5c4bf45599f2e43fa268c0c9104e0ac407388151fa10b067cc81cd0aba0a02073c53500da0e6479d8f3f04c2039c28884c709b2259c2aa858b2191039e036839904c23a9411940c9904e26ac49b82b103d20504064855905ca039c1828cf281cf0b04064882703d20d9c1ba80e710563f42073cfd705621b8c38f806f1312039c2688ed50d2e2b9419e861105010b0649b80c90562209c0f48559028204d4684836706ea0b044c58fdd00de269c1a78fe504da1eb42448d1085833e4440d8fd0819324dc4d5835307220e0c16082e501910b0609a88811316029416087550fd23d52064c391136a0d4c49b8141026a3c443f4875504e603224d5c0ab1e7e24dc4c182e50282431409a898920560d9c06487550fd23c444d54e4582be39127adc5e509711fae1b587578cfe1d5c78847878fd61e1c7ad4ecf82ca35923abc7571d9d3e563708f94a1970e747e85099893a1782767c0a504e63b3a82bc2f91ec53f5627691fe9f27481c24e878a935702ac4a98edb13553e062f284b90fb1265e72089968a0314047c649b380da0ea21d2c3a51f251eb622992230bd226ca09ad0cb02691c6e3d6871a826b04d47c04f778aae1a24789c28305b13bf677e804b01520032473c01123bd04d6789898d20ae26c41368fd51e26263409a86cb1eee239c1c883f09eef43a407d90988bf70e2c89c85fb1eed3f5687488831e26415c4d88fd5131a04d4365839104da0fc2913ccf502f63382912cc3916e147be6718bdd03fe345a8bac4a7094214448765169859641ca866c34f15f920a61c68fd0826b04d44148301219a26bc09a90cd10523e048b49145a28a23aa8b4c0df07223ad41825145822644ae44190e99ed626a27c7c54b0aaa177c3374517821a042c26c85171f1d15660ac8ae70ab23f2a57ec26315f912362468f64a1af155c2d650cd8d9604d44148f7106093aa68718ea8826b04d4865c6cb202f406c4d44135a02e26347c089af0d961a1c1c586c30a2e04d417c8fa2a02f3c4c86590d6905320a417b90cd131920a680b86b71051435e36d89b0a19b1b6c4d8882921971b2c777501790521b2c80d902c905326bc36e898d05fa14b44148827202e42627c0cf81135d42667d189aea0af1b644d750558a46150a789c6dd135d264e4c984771e25264e4c98473131d414e08888829f07406c2964f73822223aa7b0c019084200ec7df859a9e9b0c7413f4f0983fe0074727805f1d931c3c39c45d98b76176275dc93b0dba250275bd1390d0e087489e44bb8c5e108c0c4859a838b0164103845509760712729c21d20d538962bc8e249c6315e40ba8e258b2e414c72747118c3e15ec22a80610bde1da4388435f8032004420e835f217135e60ba8d789afb1e7c2cc4d798af2108400891ef0eda174482a401380261002660c1690af2007482b4bf9843a056a5fbc4051cc2101a5fac579074d2fce8e5859a969f3dac2014b4d88023dcc0904b1b85f21a1c16e4b198bd6394a4f8ceb706a1278613f855d0cf61d4a4a9c525013e13a475d48f7815643fa476c0df0a6a128c8f58321213123863c18f5a8daf1b5c1b1912a91a31714225478b9ee2038437546c9a3ce1b9481683f08963146c23984b08d733d2406c46b78d963dc235ac6b506da0dbc47046b591a20de44a946b389b610b406c44ad825e04ac16a445f88be11fc23889f088bf278423a89dc874f051c829859486b30d645fb435d97f22fd42108b4e86b32d342108bf286ab108466042a9a3ae384c33d851884a30d041a589888493129414140e181c2022490340e181c23dc437284ad14b503861aa882706aa3dc437089b109da148c7b886e10dca0aa41aa9207049220a412890d1009e3cdc00280ad00d23d847a680e101e200c42648d7d06b208ea124c983049226c21aac2a9049e3dc437084ed21962a9a070c0e1001a02b477c80eb01a90aa690384ad10a60d741d3845f00fe0aa422585611d810aa622f835d01e203ac2768533095a214c7b886e514b60aa43708523240e0d5428c8f0909922c6c0668e4121d23cda1aac0f10132214c52d86b70d2e1ad43c58f1521ae3e0c17d8355244a3b021aac35514b5117e1d3835d01e203ac04c84ed0a6612b44298f710dca296c3708aa70552148c90380ad0092036417d845f00fe38dc35c86b30a320d6401786970d6a1e2c11d8f8306ab0d548b446b9a3ae2c7c1498b1888bf012405680d905f614cc28685131c62112c3b583590b7e0ce478a86c909aa01fc018823903360d546bc43a78926481a1aec4ed05520d7402780d486bb0aa425688531ee21b847648e4122ea032c87443598a661aec35c86b709b6) (ReplayFast.packedGroup 6 0x5bc58b42938aee06145db4255859605261168ae6828b162c117815e807b063c83b40218af60512009c3b315a6004c010813701e2069456182a51601004e1d98ad302922c040d18b0d007a2bec559818707662b4c010814916021a8409b8e5101e238cc0c68b1115862c2c5788631002615e48e5859682930b840a482a51585008658285110a1e1294253829306720cec14082b105a20b0c578803d15f62c041e1816b07662b4c0948e511622078c57f8b2f00422c3455d86310af207d412a4aff960212842538aff01420a745614aff899a12fc06c4599832239aa149c4a5094e0a0c57f82931609068e0d38e6a8293128425384cd097e0364050403d96360ecc5698b5902c2062c0cf81a315e22c047198b0d0af22acc00d8b0b002210842cc87b10f6e1cf4382814905ce00f25acc3b3026e2b4a58dc3b303422b4a2ebc65f0bad2c5e2bc91e4962b05a42bc85969613188c2cb48cb84b6045c01f44a383ee46f21d9c4a30766140c25f80890a7d1a862508b7489471a845848b1b09462c12350c3b30d42232c33086f091971a8458b8b1516b20cbe19788cb14c12d6658b8b590d3e17745884b598766143c26586c1162e192c34f8b10962b140c25f8f0e8d430ecc5ac8b0107ce0f8458b86a116090ece57d83b309470ab42514b09894226a21d9c3b3161a05ec58281df09422d6458089370a5a0f1c4c643b3960a077c09a8b1716b22c042508b8715e2058c49b81b10a5a2acc4c6800f07662c245c68b1503ee46f439987291c212e363268e98970f2c140ef8b591602066c49b817915662adc162828f15fd2e0626684bf010a03625bac4170842100c5854b6f803200ea5acc29b05422c14251c0f11585008625184a700412d3658d8ae903ba2b4a58dc1e503b22c42583c4bf226d27e60b389cc93db03c400680ef01291e36226878c939b15ec83189c9a37e17ba4e3c731006d271622a90630e721c3c03049c19cde12a24dfc54b0a9a183a4ddc4a1222926e614f831d0f1121fe36886db155d1f0636e8a7e8c23135435f8464865f1b44308429f8f820a7c15282a3180d03d690e829301e90a7e14f87c0865b0cbc1964195832a21fa3c6d0b9083a1dcc3c68484936f10845de44018842100226cc4d91e3126ce34b91c8935700448f94881802a22024d3c3831fd9145e1c88516809301248e6498b802a2d324c2c0af163525fe1a7920e8b6f075c2db497d845e45a24a9c2c31e991c560cd908288db11b422b450d96b2115a231c50d08c512b611185490aaa41320aac4ad02a914a62718714896b14a425a493984d63eea476c51f22051a260228efe82a71a240a9489385f20fa2443c525080d22067e7812090ff0094729485b9c1a33540c08bc280170ea400583ae90b32ca48008f6e909b08c482745b783de01642db484b90962134643816f198921360b481631b05212e6858ce502f6318a424c06d03911856424884b0c2a06140c18b74909721245b78ce1030e33d2424c849109605b40b78b9a909721245c381751ac921260b5817302e22e3241ec849107a3c6c0b5817319112126424922702ee05fc673484998be316c0c28c64907b058c0b48ece821314d428c84cd021120ee871866e8c27184c68781fb17ad184e0fb81f517f508ae1158612906b02dc341425584aa39f40a248338a9e3c92417c38300de3f721dcc82f07720f2c6bd482f9ace0ef46db482d9daa1364776480180ba17a45fd47a387020d3c61e44b18bca19fc35544258b26109222bd0af2156215c3fd8457107a044c08b8801108a0e0c4168e1a88b3044c400445788b22134855885708ae20bc40090af1dd220ec34790b7109620d41b387a310b61b3c25847a384da1e8a417d0ab10ae42bc80f4457a156215c1fb8457022642b43fd445790b21a3c8558857109a1474425844908ae216c22c88011db620b626390bb10a51f8e17c91ac8f5b0be490c47a39dd23b6c1c886e3098e0fc485d902c8a0334ec68e81df18e9116622c87ad10a51166855845889bf1a3c29484490a01116642488571096213446f84df22461e8c3c1845900b621143f18f511037045c3fd48059a8635dc0eb8dea900701b47a847ed956e08ea3f1c11510011eb627390ba8f5306fc4c643a381ba46a2087c3a31d5a02dc08747959dd2287a3c4d01d051a0a5c3ca47579c3626cc71b40f581ea487c90e40f5853e4872076c0ed01e91c4634885e50d5d17ce2e0904c8be327fc1ab8a348a8f17c42a385f28c23232c55645598b6a1c42009c4210025138671684ef1e2d002e1c6800b13fa0e342708a010dce406c4fb44e187120e344df84e107060e341c88353139a280c366875689c30e343088892801718441c1838d07220d4c2ac800b1112225436787ad10fd002e1c8838d1406156436783531eaa1fb43d4867f0d1a138428e87e308de0e341c18757106620c40058f2f138a448c4e3400b84ce002a37ac6cf140515661c4838d07222704367861107120e3444384e1070626dc4dc897d0ab21e248844559905e20b48918559137518461c6895313ed048e091857b0de9163623889e689a32d840b68c6080170e0c1c680c9001613440978129100620c48f48129025e0f54583400b871a0e440648551100a04e400580f711d90a167968c3e80170e341c188330016158c14291e889a30ac41c6806701be)))) (q (q (ReplayFast.packedGroup 6 0x17941fe8a71081209c450a867f09623bc43f384f30fb647544cf42719e0606f634685e108de406c36591a1097209c41fe8a71117a102427b8a2d068a06f449090c70f4e27ac02d836f163106f620485e501460dc406e83a30e221c744f587e70fd2016c1c3875b0ef60c6c21281bd22f625b227bc2712342406c36585e108de0ff4538840909721a343c285211df6479c28688091d7a248402e89eb04c243bc1a785af12da3fdc04381510f4101761bc805d163109c625c868d0a423bec8d085f70bc2124c80d86cb23ce2a2c2e682710bce28bc1bf8ebd09ee249424489f306f237e22f3c68d068a3e343ec8ec70d5e34a41b889f3218e2492138c5e109262a2c2e684b90d1a14848d085f720361b2c2f389f304c2431c1c3892509ee28bc1a2837101ba3e346e587d907c61d6413889a489ef178424988c3218e24940518a8b0a3e468453b84e320361b2c4d291d522621f7c87787a3012e1c5c4b882e1228d12e629091a10bee1784249846f20361b2c25c88c3142e2a2c17387eb0b9a28bc40484f70bce27cc1308399070224941bb8db707c640cc4d244f78bc2124c8d0901b0d9611bc25c8a171516147c33f868d0d561f9c3ed91d5134912e634685e507fa285453888bd0cfe10242718ef109ee1e621fec5e50d1a147c2e6844909721dfc1fe471186e21c42212c4e3006a109247bc329064e1dac28c4809a34245723c2c553177917f67e883dd0f0917de27291b3177913fe7e6834f070646e2208c5fd082112a609781290eb9042e5d68cb90302379a003c4ff0bee181430088f7000e01bc47a84951d4a154c094812d21fe131c26b80b719e6141428985150216424c1d4826d01f2028425485df080a20547f480c9102d001e037849511ea20240038ea490fb297452c484f984a0a646aa482f85e20bbc43e48098c0213fa003c129025e20bc0378495000e02341358e37016e02ac17f87f181e21e22003c4ff105e01bc28490ff098e135c05b80ab19e61454085800722ce213a003c085025204ac0038fe905fe202441e87f090130cbc67547f19012045c3f84ceb825204bc3268f18800f0214094812b025e001c02b8ceb036a19341978f18905f01bc47a8495105e3a9227fc06f092a11a43de851509fd3a96037800d1f2e41147ed482f81e204a4910882f04fa01bc38f83d50f110aae0998c5b206e05bc1558c008a03140475681d91d493ab67568cb09e333c646cb82a319352b6e55f829915b53d1656e829915813c9613f854f21ad3c8e17e8f589e3701442778f371ed643d278cc28d052e32aa78bc16f162f07d45ca8b169e27003c782c01b0af23f0a77fcb8903b22dea779cc2703a6306a76acd4103f62f62768c0111ec123d61fd88f49d9f396c12c4eb99d7232ac647818316d53ae675c8b9f02ee2e4275cc17d1ee93ab628081d5190d3a9669d81d31add3a6688b8e99230635da74ccf9f03aa323a748c3f907f6119422b492fa2a623fc482836b125d26862328ae50c0a439c23349999332327469781d31abd26664cc8d1503be31ba4ccc1d903aa31fa4c9c6730b0219da4c8c9931342266423e899098b7316462d81d518c139f673e8cdb03a6338a73ec1df03b2335a732c01d038b16e40e248f587f233cc22b4021972a00822fcc60508ae17e2341c683223a23d41b7892e9ca719dc337854b0a9a125430b4c4998923002716c1f519b5368669181e11aa5359663d8d13191d342e099902299e7125423343199aca0c62341d11d12090c666798c7e85bb1a0c16e80911e3d09c618d831904e23682641cd0b19052df6337849b21c52d4e5a980c101862df25a9cb53018a3062708c18f026d36966d28c19053234926d2c2a5051a305a6d1ce710a9e458a6d0cd0903ae36941468db69a27074c0eb8cd49907344c6414d65a14631bc0eb8ca6989330540eb8c0c850b44ec1424b0598922c146074d6183c2315a6accfaf0b59344e6bd81db1a3134461468ada9883310415182a5181d310662082ad1955343e2a681ce987730ec1568c9e9a1334246b04d0b9a1632f40e98d449a17075c7ec4d09851a356267ac1db185133ce8508d14982b307c60a81e117fd339e0eb8e5118ad26161c5898499cb406c7b880a099c30ccc748833896eb36a41518cac8fcb2dd43f24c919fae02dc08688351eee152235ac6b520c131968fb897698c71bac2a14bfb9e0a19025ebc69706792ede127824b12850ba65db82f505d2227a5e1cbc305460a3463e4bc398fe0a5c6aa4bbd880a429a5dbc87d12b60bac4a54731806e1cc48364b9b830238424ecc6db13b12e360eb81ef1cca16da580c6d916011a567a281348c131a4c34a86091de52e1e8588d9e96eb1a4c34b8687227a471c2c5815b000a02e47894b5986ce23d258dc29f22c603d2588cd4303fa341a585cdcf1616368a586c6930d2a3b447794b0b8626350a582ccab0516326a580c481202a3e32474c8e916e11eb61c587ad238d2bfe17b8f7c95f70bdc8d14abb9b42355c0f88aba95e315ac25447ad85f226143d68eb907e202440ca80d289f702bc27d43a7803a15e40fa83a691d323a46804ad38a76341a294c5930a512b0e0ff82071a092aee0e58d2695672e240ba8d7091d306046304249894e0922472c8e911c91a862498fb4894b089c0e443c384460722010c1f70041095e0fd82568767) (q (ReplayFast.packedGroup 6 0x2c4cd903906fe09b46bb83f315fa2cfc5a180b70a5a149406d8d43113a27f205bca8b01fd002e3cb8eef0015015639e873e80170d1406f879700ce002c1d28265216e01b41cf875711ea02c4006908b02522092005c3450f2e002c02a80b721fe386c71b811b1aee43641658247127201fc0e48de113223a647288804823702dc0a24055868a1e5c00583b100aa046c18190d882370ec413582e880ab0d143cb800b01be03ec05e8ec502361c84395822b1aee4364123816100aa013c2018bad1bb20ea44fa84210486379c09081a7197108ae055814581be3ee2005c00b016e3ba490590ff1c6e27545318a2314a217ac6f6822b0ec2350a005c37506ce09b481c8d77001622740a288491a850dd60338375072240e20a2cbf1028a38da02ac41702c202f402a83a91759051605a81fb03ea37b40a28d068f5347e46f34797868a037c4cd86918fc24154263807f020d17c65368a7308fe2a1a1d4d18f02350dd641f88411fee29621b3c3a91b9e17c41b3837513a906ae0b081ad0356067c0c98de7175a32e468390491fce2c521b3ca35143a0d9c4ff434593d60d1434842e985d20c1c6da46919dde1a423b0c7a913a91a465178916888f126c78d434593d63bbc3b089eb124a24b45198263167a2d041f78387088e2a4c1a28a12888f03745568a1b0d223c4428f87e70f2e111c22484e3153924963418dcf075e09b46bb83f305960bdc683892512ed2a2e6bb89251a0e25f438a90750cde2d54085492582de058c0b68de7124a32e23b0c9eb1dde1d8252ec38f07dd1d864f5892d1466037481c8353071e27f45488761135d28be7b58aa2904b3a644124a17860636d244ec1eb03de07c444e414f9466053c4fe49eb93d63dc44cd49eb93d6285c48b901b1251285e5178111142e245a517ca1514c128b60888a17a036231250ad01b14b527ce28f91d893d7266c4e6c9ad1aee0fcc045852d1e6a148c3f08543086a379c07f818702f605bc5d68cb92096341a4d6c52322e5266e2ee899a8fdf1fbc5cc499b9bd625c64b889ad0b9a266a4e0c5c90d3925ee6248c1503a633d24b8c5cf0ba62a3a4b6c16d18d124d62e785d311751c5e2e785d314910dd61b78375140912ce25987170fb124965978bac91c30f741ef8d5e913b37b45698bf090032e246b7841d1ad911b622b806f11ea11b23f4c1bf140a05044a747df9f62169a091c1230e75156610685588fb715ec90940418d2201023c6ce911db117f613585fc85d30ec4174478780221e32073c38d01cd140e311878689b3140c8ba44cd899a13623e2c17523e11e9e0078b9a8a17004485c44638a16118a3ccceaf1d6d1ace27786b28ab300742ac436b87ee3bf2020c36b00811bee27d8f0681cf431c07345f18df617c23cac0591e111e1e1038ab88bf71b8c2fd46c981c21b223c2c455041a27323bdc5ad1079182675790fb23210b6e3048ef4829f06fc4d740b98172053c16d475b88ae125474847558da21d523acc5eb0f0e364a3aaca5d15491c760e586948e37119c22b47179d8e3922389c4571fe9039607280068e23166c7df803e8df70d8c1ad89ca8d5f01bc90846ab844206ca06cc0ad00860362352c4db0d0b3ac4904439f873e480a2fec5a5233117de2c0900f0e4517a65ee8ed71a2d179e00280a91ed90b8e171889c8a57364467882b91b51109623c84248a43182c8ee45078a0e43ca286c73d0ed913e60b18cb089ef120423e8a7889e70e0461e44e3892a444225cc0711cb208e2258c5130a2a0cda227cb0d0d0910de0ed8d8e87fb090c5db434586e20374348834500810c6e1ce869701be14d42918e1b105a1c7c26690c0857f08b42a442718ba6173c54a40c78ed60cb2052c0870bc1022e2908efb0116479c5578f6b0a423bec04588c9014a0bcc0638978837b3af464840a58a423bec0458a95234217dc80d84e5018e27044bc89b1069a174c09980a5194d031e2908efb0bc2124c0458a9f23422a0c204868d04e211bc80d86cb04ce031c33f8a1f0f2a0bdc498805d140245747bd40c784ce022c2908efb23422a0c46484e30bc2124c54f8409152a1124346852b0f0a479c286846f20361b2c77885e30bd6280441489310146031c51b87eb06e2287c27c8387089d031e04585211df646843c291e70a1a20a449882670bee2024877834f070226c48b88a1e814b0f8c65a408b811620248d084e50a42479c2f085f704e2124c5508a970b9a06f451082bf04ce2a1418d81bb006644c40278097119a138c17380a5018e370c38985e311c10c6e13391e72342148477d82710f0a17dc286901b094214bc1f18ff7136a011440a81b7029a036a15fca970b9a2a144bd89c10b26333409989b4837b479c2f0849315422a5c22491a1150a102429082710bee11bc80d86cb09ca128429781bd12f627042c986fb199a178c2f48a0304c236240b181771a1a370c16782cd0e3506f68d085211df609c43c285f723ce14342f0849322ba0bdc13381bd03761f1449a42718a4213945788bbc837b099c5508aff0376122450180831001022e8d087850a423bec2fb91e70a1a1784249901b0d9613940de85fd04e229dc54589250a3e173415f8a1705f2415c86889c1011610dc4b885931b7d0afe346867f014e0ddc76187e70fd21f6c3aa86a523b60afa138d01b0bc24684346846f0d96) (ReplayFast.packedGroup 6 0x1c541a244db801604d434a84ad06ce161c59383ff099a136c1109033077e0fbc086810111a5136e714907b0e2a07241628e72890b002c09a86190d2a066c03f836707fe10b66af83cf8032003c06283cf006e1c0c3798119051204046ab8e871ad50ffe00c800f026a07846d88de907530f340fd82cf859e09621b3cbdd03c22fb2174cce303c2340a171c3eb1abe35d46b586a90776202c16d895c859f1d24380905e835f03145f0412583162d5205bc01900c1005e0d78587042241da000c7b10f661cf43b8814700020ffa005c00b002e049404280b682ef18f458b41259ca235dc05b8cb9010e378403d8bf1024a105c02981771da6379c31e817b05d23a6449b417780a601ec5f88de1197235dc6f68e2b0c5611540bb8de70cea05ec4b741779d22011c65c8d77167e2d0c2168439059e05dc0b18db51a0e1d0490b812b0f9a136a092c0b700f62fc40438de1197235dc7b78dd905c63b4c6f3863d02f6106c1748d431d3207bc09242e99d4238f40f48cc11a0d0b8e17186750bb90b8e7488cb91aee0b3c0b0817702c636d4683812b004a2adc00680571c5e0b1406690e0859f37846bb8ded0c5601ec5f88eab1aee350c74c8f8a824b04943949068816f394405b8bad1972003c1678de105c6379c085842300fa2fc400c803b0dfe1c1c3b8879f080237642b785d91bda15dc58442e39d0a02da167c0b70cc6177205bce51016d0a4600881c196de3efc83340b79aee2eb465c800f02f20b3c6f081c11bce18f42118f051a0e04ac05b822b887e0fdc5948859081e46ea05bc1c11bce2eb465c800f059e37842118d7702f218f47828d071ede376417180b717e217cc74c41c1859e32e46bb8bad0ad2070411585691bc20a442ed8e570b7e37b47b2862b075107062b482cf19722eb43ee8dd9045602de6f080b71aee05e40078537103e220440e899109023cbc0e0811511c50b3e5d68d77197205e4007807f17e20b3c6f382e30ade3dbc20b849b16de395c174870685c732e45d680191aee05e40078dd923f22dbc27e86fd0e0e3a6439e879f0766419c6838e3d1bd90b3e65c8d770ad2196c2ed8e570b8237b46a18e9915e63eca148c1790b4a24da115ce551d31005e00b80850455095e16784da8457005c11583a51aee37ac0438de10c6e2cbc6f3867704ae014c09d82e312d5095e7378dd9089a2db2115cd77002e2cfc5a18cb9045605840bb817b02c636d46f38d07004a2adc3a082c5059a3a9c02b80cd052108ae6f58d771972078400b800b010e24dc6f080530c6e08ac33b899508fa2672115cd77086606c46ec801506cd005e00b822b04ae0e960b0813684af411c0948bad1bd6095c044843f07ee3d4c27391291fed095e044807d1bc22fc400c83a48457005c5d6800b1aee08ac0b081871cd6379a115cd77175a37ac12b88051c86379c3188485082e466411584bb9c6610fa115cd7700fe2fc425d8ded0f5608a46e783ef077a08aa25dd06703f61edc3cf87050e9e00fc08b8258890b37ac6f38d770c6220145d68e6f1bb247e40088f051a0e38f433785d314dd0e9673780b71bb20044812850a84af35dc5d68deb1c86379c31882571bc219dc1d2843f1ea6139c75f83a9933a11cc4d142579bd6379c6bb86310752105c03f8bf11c6a2e346838d431c7a37b48338e5b04ad0ea66bb8deb1bce18c473791f900fe2fc471a8b8d1a0e350c71e866f13290e9673780b71bb211344c7439f80363acc25142f1894646fc3ed4017975a37ac0058cb9002e35dc178800f03c205e4824872d0e0a105c1cf8de10c6e00fc08b81c0873f003c0f0817920921cb43828417073d0bc65d6801705e10e7e5b7839e86eb031401f42f1801632e46bb81791bd60784824872d0e0a1ca43a382f10e4e39a41ba8d430b6e0e7e03f8bf086eb35dc0f0817920921ca43a3872d0e0a003c005807f17e2006401b81170382094c31081e90f5637b21b3d0d903810bc66bb8deb1bc218dc05b88ca802f32e45d68deb167e2d0c00b81db1a860bc40b0810b02ce05f46838db50b0e084438a81c901b605641a2c2c51e010bc66f58cb9002e076c6a18bad068a0bc420b81db1a86085c6f6800f00fa2fc400c803b0e0e1e442e98484868b0bc410b8ded025a37ac237861f016e3a441a28dd9080a100c3ee854d0cda07344b286891fed0d1605b8ded1bd6187c226895f04d629ba00bc01705e302246f041ab8c36419200bccb9175a2cfc5a1846f05e2376400b81610216059c0be87dd0ad610c42148d071b6a434c2c384cd1cf60b3c2d4826522b5005e5d6800f20921cb439787050f3e0d142a5856b1bce108c31787c50b2e12ec01d8d070aee36d400b8ded03562fe21a2cbad080a105c01d801900fa2fc2178ccb9175a1074226850b11021dd40b0810b02ce05f43dd8d071b6a17546f6821d20f60b1477042e98f3e419c6f640b7884610746f387dd1bb1002e0058b3f168602dc2918f711dde1f8472e8543098e022403f8e370bba35dc4e68a151bd60ef45168dcf018e201447242e3889a3762115c98d0bba1c5c6f541459f060fca08dc6970d8a3cf423084c50a7902de05b800b1d7a266c05b800b023625fc4d382690289046e530800b01c6046c1158a16828b431418240b7801602dc0a2422b85e20b8a00fc57f003e051a0a2c0e3122e046e7628aa2816f))) (q (q (ReplayFast.packedGroup 6 0x46e34b853302363d1c79e44fd94ba1a542e3910f0e3913662e3812d090a237c31a863f1bba1eac0e7860b1366168c24f448b80d2043400585b70baa122c2f7824309fa136484b45ef8ada1c8a245c6950b8e089411485ef0a46122c12183ef09f9122e2c085af091618322f7d0970c6a319465a81631a0517562db85ef0baa051427e82430b0215b472085a68bab425c36985d5048517be34a85c7045217bc0a284fd0486160472e860c8bdf0fbc36945b7937e16dc09c81350bde051427e824513b117be84b8245078516de3d58694848718d431d8de2827f3e5c71b4069821a17bc03485330c0204fc81c86bd07e6043446881370a5a14944dd80eb21f104fe08680690c0617bc005813f1dde204409a8241066d04fe09f8087239d04fe3018eef102204d412187ab0bfa39bc0b086190b6e134c84e86dd032204fc2108a408b6f01fc721867680d317bc034813689b33dc484f83f289a71bd45ec81eb17a901a636a85ef025204342db8677093612541f98e6f08ae0bf429681a51fee136429288d10e2a01a457e84d31ce245948a584ae8e2b39c470a854b0c2d1bd60f78e2c8dbb2d2c0f78b7e8dab002c777832e8bdf043400586950b8e17bc8fe90388d5306d42c589808c2710845b745ef9dde1a54883832e890b121436e8aaa8bdb3cd42d745db84020f3a2eace6b0b6f069c1f9410d821a0fae1f5800a866f0cdc4ad44cb8996143c360457fa3ee25d22bdc3a1227113f643f8a648753290c51e410d821a04dc27e857f0cde002c1d4810d034a15ea2bfc4fd165e043227ec10d001613f409b857f037219bc1d485b7028a14b417b83ef212e39c488c8a1f22160e3c2a68e931402408455d45b78cde0ea429e457f8cde0ea40c6857b87e614f61e88a6489fb390c08644cd8b6a1e12242ca6914bd10b60c3816d1a010f0e37a89fc866f1b744bb42e99fa6231a171c2e3174e060c6d742e3830e06145cb41f19daa07c40f78bee827f34f46f18b8d17d5043608682e30786002a086c00b05c61a54640813f1712059c67181811ae205f46af84d102c22c842c384cd224212145ee8d6b1ae6002c08683ef078213f2171c13f0016121419b824b05c60ea40b08695010e19cc82a842d02c615ec29e82e8885b32d42168cb08af705ec2a3c1e11bc514f60438673156e161c83b822120660fbc89c86a914cd0cde00584850d2a04fc1b384db066e05e40c18c9d09a205845938587099a12b41259033179a32d408683ef09fb04042e9890c89b7136c5b081871965136e0bd8179174d1346110871486cf13440bc816316e104fe005813f06ce2e241e1cd73010e19cc26d8d6e86cf0f0c339800b075204fc24282e3066e01ec1b38cb51962136e29c905512e10d9e005869503c20d9c6ee81fb08aa14e41e882590e921d143a5874d0dee1e74379878f20c6151c08f848705d21aa405e8417004a40cc02b822103320fcc4eb4485826a002a1ffc1f720b90f0e005813f010e1a7c5d4433796c207845d442f18aee15ec680413f8066002c34a813f026a0bc47488e1d078635bc6408d731aea35c4211800f03561edc3828f0500760ba400c833717b90f0e70e8e9100660b8c1ff8cb5196632c42da85770846419c3d8873d0f3a128c1748337179a07ec22a85ee866f04b425683c3209a1ee401481bb01d2172416282cb066d0ffe019800f03c237746f1842320ce3c143db82e90e0a2dbc1b384ad0f7206ec16282971b3d0bc617883eb8d3e35ca178c1350cde1a541d482e305e232d4659807f179a07ec1488caf07a21c5c12c83ef0e9247f43da854d0356105c20242f1826a07846f1857700fe2fb40fd83d104b21d243da859485231084148413f80161a5409f867307fe04d459382f11ade35cc58f8d750c3e16d43c28bdd07d6036c291842d8a7225c2178c00b027e0ffc09a801b0ce60ea417184a30e721c1424281e10b6a0bc4658878508a610b45e644859bba32d4007803b08bf105c20e87dd1ba910b6251873d0e8a1cec3b481f70af6002c09a869503c216d465885ed07d61a9c4f4845f04b2390436a43ff801604fc3398695026a0ba489287b907863abc0148223095a43bc75e86d31cba01e2171cde903c232da09fc2e30036002c34a8135164e04fc6408d73163e35d4007861d0b6a15ec03f8bdd20c608344fc87390e76114c38287690ed617b43548d6b006e030461380eb01e60cb47f943eb8af607a4113906d0e6a40ca1e7c57b139241b21ddc12d0d3647b209fc3a900fe04fc1e78bed0c2637a41dd9062879f04d40f08cb7094607dc1ddc73d0e8a0d161e8825885e3078465b85b505e10b8e00582e3026a0d141dd8d731aea18742e9896a8777002c1d48345001604d417482e312d6136c2e98cb4868b002c09a82e9085e1a540cd807f068a32042168bdc868b0ea41dd8caf196e2f3464e801106890eee09a83ff06cd0ba61748c60875318d43148de885c7002c34a812d026a0b8c6408cb5196e31841d484ad179a07ec1dd822120660efc3ad83ef02021f3c46943bb8ba624fa1d4c42f195e004465b8c810c3201fc0cd8bcd193a0d1600c83a885c7002c09a8b270c321a5417484850b0e12b41b384db068a088481982e3099a0fbc08681010782234a171cd750d5204b46af83eb05c60eec4ae854d16ca073a1a2cb1f20f607241e78d5f01b6) (ReplayFast.packedGroup 6 0x376a2a8ca6b0be113f627e84d883d707ac0f98d36824332cc0908dd289fb01a4728810300d21914325811b09fa0cbc2dd85df0aa2154c83781b50a5a14948af809d1fe113f60348e51020601a4322864b036e10b483743fb83a634e21fcc3f907f61c6a081c069020613f4308910b1cd918460a28069020613f47508f7f1cd915fe11d8ea089fb1364081806909fa15c472a44fd8c2215fc03481030b8213f42ef457f8afe184408d906e8c2309b4197457f89b20cbc034865d00d2040c84483ee885b15fc671857f085a2dc21b3ce5100d1040e0348e51020608162ee806882070814034810309fa0d9c1f984850a5913f67fc856909f3021c33a4485826a177c56a85bf0b7a26ec075916086cf0514102810300d20cbc1b3807f00f63fe41e8c6750b4a1d6c0348f6f026a177c1e885610b7e16f480c86110d810f462808539152211741e888010f81117651e847114a10d9e269823710210816081820184d61212050c0090141040e22e836709f213f44a2906f09a6081410086f52216471c1c8807f06a61cb429c894911b6253c08180dd0e3236e409a44fd846a0e3c837445d86ce13e4136826108ba01f427e445d88ba250a1b3c6bf0db60c5c043807b06ce134c11b871d0a7235d431f89fa8e3b189c29c89fa8db71afc03486db1d1e15544a846bf80d21afc18b811b0cb60d9c03d84d3046e14e44fe46bf84da13e619b84f90d7e0c5c408807b09a508066718d17040235d227cc3370d7e08dc03d831686cf35bc27c8cfe8237046c67190371ae10c5e18b836719c51afe03e86be8db702142d146bf89fa204474480688d7b009406582f901a244fa2f4c56d0f5d07c60f885e885c70b8c6b88d5f03122e2226dc4db19022e240c08d708c5b15340e6461d83ee2e5425145c38b862d82307c32f0c0620422fbc42117e6239a2e2c7090df9170e0908ba2804f008c01344d389a647ba2d5ca5d066d15fe559816f02da2e9a298d0e11df10c5e1b383171901136626c90968a2f250436789468a2b0e2c3f240bb842e442c33c80ba89b342543668aac8177442c298406980d2136400580bb090b099c0a240bb826e01a4044848501761364005806904c215fc13385150a2e425a28ac00b00d2136405d848504c215fc13380850a2915fe30e862d1d2a065c21c85178b162134839815b07161a1c01786c30a26170c81f451589b2002c03490970afe471c105907b07b61af222ec6d9128110e62c084890c1e26fc2e28ee70b5508266978db103b6327205dc069011212140348267001610e436d845d00d2187410b862d090a13642d787230bee26fc03e80bb041204d48fb838b070a0fac4b887e91a7d117636c89fc8873136424280690db6002c500909700fa0214133857f0c660f6c104821708b902ee205871d0a2e082423383db07161afc28285150c6603e421c80bb1e391b6e242826100d1121626c800b028b12140a286db14c11cb667f8d3b0402377a319c633244a33c2319c63302ce30e464e463396c205945cb462d8c6637743168dda8c6718cc31c8de28c3b1cb46ef861d1bb91cb631386331bd1175616586bc875317541d44729996e076c6a046d5840e24f22f7c5ef1ba6108c5d1420984121b522f7c41b083a2e9a26cc06904d604dc034826d001601a426c826b0bdd17f62fe8de28e43108c78945ef866e1c84197860320e621340878195042e194432b86bd12fa1c9c09a85ef0c6a0f04080853912251c9e6ed8cb103022e92390c0850ca2168c19b471d80262af40ff8af6841308245ea81fd17b10826104820319b51c565b08ba903b62dfa36fc6dd19260a2c60346dd85120a8461746d597ca33ec0ff8d368917122c6ee46bd8d7a32cc5b0818919391af635e817d02fe2e9a369c82f05e622aa35ecdaf03022e5a34acde51a7a081c5f546359a6e32b40ed8dca89b3136403490470c69168e2d188e88cd3423c0ac445d96ca117436244d9801601a426c8635811219b21f5c3eb1a0517f665981db1a79168e2d1816902ea2d822f7c5b717d9175652186d1150116de5e681db17b1169e5bf8bab040e2d2a2d1ccb3174e059c68042058b46081468281fd1a81168e69b8dcd040233ea105c4cb0a6644e436384c522b50816105820519b514f63aa887c8a6347b436244d9826a0994136826b0cd201f429884d91bd234fc5f6820710211366748848b0a720cbc4088a910a66132c27e844d025641ec26c87cd0d0e38ec3ee4531810a0994136826b0cd2073487381c91c5215342aa80e3065e16b429991e31376131426a8d6289fb13f46828cdb040e2f5227ec4fd158608045f744fd9a8208345ec44d9995e076c69c448b9a76076c65843eb98c2076c66d43bf9da22e2218bc167171101a603483ea8487075c697411b8236058c0b78cb2823731840bd8d00821b34ec0f58cfe80d3122c034810d0016046c09b86950b8e0c5c34a811b026a1eac1149033077e0fbc5348957049a12120a2c6df14d1046e08d824309b2051429e4317862e1eaa26cc11b0486121427e81290a660fcc0d2818d0a5a0fbc7198e710d7a4464806855101d63c8426184c7218600c208dc581023615b40d385a71e6a0fcc24286351b620f345348a6082371a542e384fd09b2046c18bc7e1098a0c5c0e7411b8a461a542e385811c721c74071811b0d7e415478784bf0a61)) (q (ReplayFast.packedGroup 6 0x24a4518868f118a479c79a8a7b1cba2a6406e905508de1f8426384c501460e8c4fb838f04c21b1c36485e315f612d44b98779084913e60f881c523ce2a32242c4bf01b5093e8c081c483e3456452d80831ee245644629159049e07c219fc7e1098e415403f8e368643030c4bd42db8d9a0b6a0e2c1c50106406c5548eef0d9a2a9a0e2c083067e4154237901b1cba3bbc5548a8d154e2a643468f810389093e06f80830d21071628f91d90ba626a2041c083038a456452d420b8bc2296a041c083038a082c3c58320810745640888929049e020c10581c50dd60e741a844638b9e174c48f43d1893a481c2f0822c877f009402b4371a0fe08e20e2c1c50dce09560458aa6838b0714372808b1551071612783d90106022c720834f0dce1b2c19f89a90b9e17747d291d90fb21e0c12a40838e3e020c0e242558b9e2a3453d8a31125211fc3e983711532124c6fa424f877e0f4412782550f1622ac4c682e10e2e17740789132877f0f4412a86cb069e1b9404585dd154e0b841df8463090a23121dfc2e104b60efa242c9a90b9e03c45ab446389da3d8a1e8d159049e0f4452d436f86e20dbc478445d8a9a3ff2216c54d22ca1d4a1fdc0891a550f4604586cb04aa0f641f283e30dca2a9c045836704b639041a783d1077d095e12b886a87a324a44d48a311552173c1b88d7f1b6e09141268e2113ee474c07f43bf943228c446287eb15510d9e0e2807f0e3d096e07880d284af23341b888a2849f0ec412a824f0dd60ec4291825a849f0ec412a878b04ae09541278321a2b22312127c5dd022223ac12785e11251093e2e7824f011203c45c780c11851095e1d882550f160ec412a83510642148c1d882570dd50c8612a82cd859a232216dc5cd13e50b36088893084b70d4412bc0df0d2e0e74416810908c61c7a12ac20b0dce426452d420ba32a148c373825501be082a12ad099045b07c4462420b893a14240338e23038a115c2638351063a0c844f68e47160d07c60888928838b148c70d84c70a7d04962918e3f0a7d046e23584690986141429f410d9bfe330c0ed8d4682071784201408189ae1a12034c0190389002e005802b82060434040802b0206043410d8e9500d2046c09281f10c9608b4573833704160cba116c10d04d607c2105c5d5041507c60a28125821a09b40158103021a086c092884d15ce471c26c412584ce043208dc02b021a0494034410d821a01ec081410d8056040c086884d005207c45918ae7023608b410582cb05c60cda116c11b065d07c608d802b0206043442681f100d204345aa802b020600a457a84db01fd046e0158103021a0fcc12a83ee821b040c03d810d06ce08b4081802b00d2046c2f9807f065e095c33a856907a1095e01482570a75046e03f83f303360bdc29d8674821b0514081807f045a01a4750836702c200ac01483b107e6066c17b85f102be163c42c843f02361404086853914f9046e08d874904b63204400898b1ad9095e905860100f1091e2f7863884630cbc46f844e845b00ac0818231048e08b40cd807f0cea0512116c02b020601ec0388457045a04ac034825705b615c48b542578056040c1978247845a0fba090c54b024108161668256840315c42ef410d821a4104210824683e315ec197410d87f62e22081c02b00d2040c5aa81f1010a08047508e9b040a192c1368811021a1a542d38181066d0d1608b8954840307c41328261028907c6034810316aa081410083bf1d4207c41a28675010e136c4a2434582060efc015820500d2196c2c38344877f0804102806902062d541df8675010e136c2d5906e877f081401580690cb610b48c283be885b0cbc0348569040210b41c38e55047110b610280690056196c1dfcab7011908061028069020600ac2c5864904020d1683b808c8403081401581e9045e0fbc30741218aaa177a086ccb7179a081c6384103840200ac0958069040a186447a8103085a066c33a849b02423dbc0868ea11cda05347bf8ff70a79043609a8199031a066c0b081f12082091c086879f0e9e0d141df8bdc824304d41028103005610b40cd8675093606640c688f5025601a42968f6f07de42240f89041048e12142a78ff722c2053490d81210842278a216c103040a00ac216819d09f110b603490db040a01a432d808c8803117423e847314750fee5bf81d316c1091e65783fb1ad904362cd8595084215dc5d54103840a00ac034864902060432090cb61052e2e4a08dc72b0ee6170c09087a7195e043e0088400821b01a410286450236180c1f9810d0d5206ec087804f122d046e1f9832e821b0814034802b0c92063c046410383320232015c4fd0206081430180690c8a192c2c6802b16aa3a8403d811b09a62512015c58d09fa040c102860300d21924322864b0c3210b45aa8ea100563aec0868135208214e44ab824719c632043908b88805718fc27e8103040a180c0348ea10b1a2d543258645085a180432483ef072201e40158859087e04d428085ef0a72258a31fc103040a01a432586490119163627e8103040a180c03486490c961864750863f00f6014c2698367026a140429c91930b1a277a31fc6450c9618fa360ca7514fa2a3c2388a9a821b04346b746bf8b763a3a31fce51036d18e66ed8ba508423742308c8dd12e917c62f8863f0c7235c22f8cd6f0c76) (ReplayFast.packedGroup 6 0xa8479681db1a490a1614281db18320a2460b41fd8dbe1c741f281fc8e3b0a2c04f46df813e0f841f18c6d1aca03c414a8d611855175604184d885db175408982ec8bc72afc0aa44a9895203c47a28adb02a912a604f87f1026603c407b81cf0a9a2fdc257852d01fd055672c80ef01ee3fca004c1550012210a050c1d3181d002600481170ff23dac428400990aa002404180e10142154c8d08bbc8013055442184a910aa00243ff811110aa178c90387f88bc7022425440098012178c67286df0bc219ac0aa86ea8dbf00242f18ce501be148c04181550dbe43b22ebc0df1f72131c2eb46dfa40e19ac37545d78112388a254c4a910a9139614c8297181d12a609681290106159429180830bae13b427280a1814212a22ebc5610aa614fc2eb8f0e85370a6c36f42ef85de04cc1258c7e8acb205404f428b863231b4078828b12f507f60788b0482ab07f42b085530bbe055404f812d025204bc159cc6d053203c44bd41fd825205541f0812f0fe105560948009025e05540fe8ce50eb907f638d8129025e0f9c07a4155813e04b40978723069a1584094855309721c6c0aa871d0e422c2c64981db1cea0c420aac3f7025a04bc19985650ac204a4004812b0aa607f413088310e560f9c5ba8155106e0acc295472b897204b40958b110abd1c9e2a985610bbd1c8e094812f0e360f6c07a471b813e09762b0812d0252154c38941fd825a04bc199809f025204ac6cc8d2719da324c0fe871b026620c412e88068e431c7404f8343025200241898b75195a0f9c14a855f19ca310a38ec09f068604b40948009025e349c6388289052a34bc60d83e71616339425c471b825204bc7e4471987be1b4a389c5df10291b661fb815f005204fa2f1c52301063f122e6c54b201d158e6b48d3503ae371227fc3f704c23c8c0278ec1029a13fa255c3f7008638bc255455f8972373a27fc1b91c8606ca255d0e1001911660788f2287ef214c854885707ee12ac3fd84ff108a116442990bb098e14942af85630bc63b6c34e91ea89ff214c1fb90a910ae12ac40d43c789fe0f1c1e58db089ff35cc1e28d6688db25ec14c8c6c88af106c5d9439183ca323a1b1cc7d053230021b0c6d9100a348c0ee8d8e84a30f2425c413582021e52064c0c911de273c1b289c2819303241b08a24819324241b18902813f26a47b5846d026a027c4c682c1136a094477480df1e760e447938817205e204c0648cd884a3037c09a84571f1220aa04fc9a9026a09441d88117013e22143fa87f321960d4223cc53322ad11b67d1825086371a5c07185331f0e0cec1cd80da813f037c292809f01f21fd43f99100826b44ac18d898d026a11e406f8ecb08da0d3c4c487eb130d11e68a2825088db26a418d898d22561494353813501be3b2c03390b701f211b479084ff10321fac40b431b84a2045c8954251935e09444c6808b135109464d78251063612749039052863709441d889af0f16414a128c8eb135e265c18d868d04a2020c23c898306c611b428485cd202626a22e6c13510421d644114479935e09441fd40739fae01cc38f43fb8a1201b422b8125027e12741fd431b936a09464d78713131a1c64370825101c23dcc4414251863609444d888270106265c28485dd08ae267c4d287cf08f217346ee4719a02e26ba389c9af23ce26a237ad14d0dd11b764c286e88bdf020c2f7451d8a3a43f2160c383069e3f1c77480df07320b0236dc38b069e45348c8860b0f551b0611f86c10d911b6640281d503c6354a369d2050da633540ee8c7a8da707640f28d52813f027c7e246cf9d7a0a0a072c0e51b06362430f8d8a81cb039431786231b1903960728d848d93380c31586371c151b06312863d1c091af608584db0cd61c9a354c1dd178d1a560e490408d230a7411c468f83922052303d0e71c5214622f2c8150392073c8f68607230d163e2b68e4c85bb13ec47942d5815e0b7416a44b388ea163c2f287c70c810a760388712853730b414d829d050e300a16dc2db09662c02342ccf916f205f463442e585ca240231fc7ef039517a63178d70809b013489445a78b4e286a1b9c5e9120a17a44e58373140918e60b28b6a8c3733446e0817d1781183e08988a28be712e46f345e98bd223fc1b689bc8bd30da45ac45e785da231a153c5e90bce0a9c4b645f189d6434a2f7c3850dca0fba2f4c5e716d6058c5bc45e797220a9c64745e39dc645e427f4075850203d2024c0750091175636c86cf1265170e04280d28b5713bc2d74049882601222d3c6d9143d137e3678a3888f71b3c51040e58c36361a058c0b10902137a058c8bb08f622da003c0e50162001a072c06f01c90b061608ce08b2b41cc83d866e874709941d14485898212122c7c4751eb5163617e86bc8af706442f4455182c21b4a29ec5510d810a6e14d86dc8523061c148453b87b223821fcc08700f60fe409f451f894e179a27ec1751e0913e684d8f1a89c70e843cc43a79cfa316a03bc16f074d01ce03b845700e5137e23988c08193099c064402b805635da25cc6cb005512d66fb84e3236e01c4302804f1cb2399c11b4425a36e37dc209805686df0d6c1b743a38c0a12e4271421b84363cc2127c245049a24ea0f8c1bf0482408c68a816519ad071628f84de810707c412781c523ce020c1a784f91f4a3b748f38f71154e))))) (q (q (q (ReplayFast.packedGroup 6 0x6141688c81050e31f2025c6cb0096014406785530ab604ac3bd404b87b21b2c0a4821523fa15540258665107a08840ac404ba3fa172c2e3808d0ce2129411390e3218a123402580788293196432f883d02920232067c05100860f640438315094e02a4067821523fa171c34540cf8cb220f415e815d02ae44fc2ab8381019e0ea613f8788862b0fdc77c431386560fa210cc6cb028a441426c42158aca1c6404f41d186de276c48c4195905e256a0a7c14f15be0a5c595414f8546344205bc083154502060788c4080b70fdc7e8401784ca2b8456f8085011201f45af8ca31796020410b8017039a32a465380db0a9a1e1c4438ca0802f198c3308215194632ac5e585390d96020410b8ca908b2083c64f845508de016c13290e708d209b400b866d03a232741e48eef14a1005e0408217195211641068c5f04d6005c5af814f0629020604f826b04ca09b463780b71956086410381bf03fe32a462f86510c9641cc0ca8ca5194e2d7c0ee8081084632740418539144e3abc1d44219816e32ac02d8539062632a422a8218862731bc04f826b04ca1864328864b194a329c0ee8085193a2d7c0418423062602044ef4219816e32ac29c8c6f0c3232a410c865d194a389c3e1878f090e105c20d8f6f1941086665480b718de0164135846f194e19b42ac808518be2d7c0a78218816f31bc02c8655087232a43e18455040e021438780b716bd116602d809f04ca11bc8738217195211a422a84591956198465385d313c9116610b8ca908aa0994873846f00b611a43658eef0a7227ba21cc6670caa32942818ca8862b09ac74a8bcb0433161c32e8651194e32a43c383151941053e0448ca30102197421c8ca681030224042843f0276328c0a7807d011202146528adf15c2328c5e5845908863cac0408e67043208748638c9f1952040422a86231245116665280891946021421f84c310b2329c317807d179611643cd8ca908aa2a7a22cc09f043a085c1378c6f03ba024c64e414f80fa0224042843f02762f2c5708adf16be3294270826d04ca020426384eb09ce116465482170caa31bc6558539122e42fc0a7445982761154203862d18de016428182070f861c3c05b40818102110a21cce6b087215ac3d786670d3e32aa21cc3f700fa39ac5e5808516be02240958ca106be1e1c05e80c119523014328821d20e641ac21c826f081e0e2c23c843d1f3a4522189cc6f18be32945af8e3117950b9e7eb831d17750a2e342828b02e218e2145cb9f02ce32aa0f6c0b303da1ba41c58267112507b6296914f0167027c04181ed12e202cc774846305ce0a2609b80928167024c09b81ed013e02cc1ea808312e2024c719852d05fa403449a84c70226386c2d340b3813e07b41a7809317160a24041897101660fc4145813703920e3423182e78226116449a428b813e03c46d281d70d3e40a2144c0f103da027c14583d907c60d3c144808312e202cc04982e717163ba42318113126a034c70886dc85cf36940eb8d09204e0c4c1528c228517024c70a834f039d02ce1a7828b07c20f9404981ed0106027c4b882890226169c7748b8b016609cc173869f1b2d169e0f68463013d0a2e0f6809f07c2024c0d0825b126907b62ee809303da03c41a7828b0bc60f84041809f0c162e2c15985a7223209cc2968d5b18ca0934553460b85ee04da2f1c6cb01060fc414281a11716034c89985e722861a1c3498e7722790a2e1a780f103da024c2ee808307aa0a145c5838b09b107b604985dd069e07b41458dc5026e14b4078911883db0d3c04990eb03d90a1614285e3053236520f6c09301e244641ec83e307ca0d3c2ee86111ace36dc61f8d3303da39c409b82990a9e15b46ca828317163f5c79186df00fe021c5f1917b2266182a36fccdf154d184607883d907c60f941a780931c6617741d885e317163ba41528c291896313c60f81ed1ce204dc2b6816118aa3c8c3088c51083618f412c8e5b0b351846625807f010e2f148bd8b570c17040442f45e3854a0a12254c60b0dd10a2e152828d18ae368c6d34285986a0a3461f41fd869e0552049c34f012502ce2e78a1e812707f413381fd07c203c404f80b30266024c2e1808507ca0f842ee8083013e0a140ed8b5312690a16899887910ea21ec0448dbc83fb03c404f80b301261774156897a8167024c0fe85dd0106027c07880b309520c641ea83e31906359430885e319160a1477482c505ee0a2c63285af049a39845534285810609f48038fd70509178e04185e312e118461f183d501060be480384d88bc70fdc004809f126a044c7e88462895302cc2ee808307c20f946538cab12e214e40448ca2816703c404985dd05da02cc1528c0c85db0b8404f80d3010a030e152897a8167024c04f80f10bba24d406280c316a202144bd409383fa09242ee809f1cb23a0c0e481cf01e215742e48093242a02cc79f80f702aa098458384a905da2bac2f180d715c2030c49a45e38bba2bac04182f9054112a604f82ad158a078456542ed9582178a159d17f146507f625485dd013e07f41f082b28543027c14ac971126a044c231428b99163334633863b02de1842142c2ed125d07f625485dd013e0a2c2ee84a903fa020c04f83d701e20a1414a8f2d12e214e40448a88852b2ffc6018c09181a0c4c144c5d30b9e28aa142c285052a) (q (ReplayFast.packedGroup 6 0x58404f8133068604fc10185b102920f6c1f38bb502022f4a0a4c0e70112481c0a080af04c2012c069814901e60f7c2ce86e8840728a42c98a3682ff012c0b085af01ce002404484f882af039c1308161013e055c0bf813719a105fe09881e51a9e3a8470641578282039c1308161013e0f9c09b815703b207940bf817d22823a84698417f977e3a845c1415787ee002407383df02820f9c0698fd102c204dc558808909c22e0403e826116ce329465d8bcf198a04041728f6309d2100c07980db198631dc20e820305b9052630d814902fe06045cf41499e1632aa0a0c08501cf02bc1fb816100960524073916f0b5e014472088331cd609ec00482f9039e433c7098f7909b21ba41f784d1054d039e0b0813707ee09ec0a4800905f2012c04f8141164e039c0218051019a021c03d8ef9094e163442592071c5e14f40ab80f91d061414195846907de12a43d54287850e32cc2a38d7081cf050404f84db01ce0a1e14381df03ca3622143cccd03c63222073c09f028209ec3d0814905f2058433482212066039c256804b050e16c409981011792061c5a4428787ee05240048f6b04f61e8417c81610cd208841f78e67013e0504593804b09de390479590cf08821dac07980eb080e0aa46878f790dd109ee0258161026e17742b2423983aa2d6a0a4c161026e05220f8cd671b1205cc6744149815e0fa40258161028215948fe854d0aaa16a441e822102b20dfc0e5414180961772067c38f0dd102be02581610511012e0b0826d019e13ec17c8eeb026e012c05782d507e205042c390e30c9a03c40e780d300f608e483b4141819e0be41368161026e02bc02582bd01ab0fdc17c826d07e23bac16a8f0309f60024201813701e2034c86f804300f63be404384ab03fa09e406a8647024208e40ad40d58aea19c42fc906a819f033c88d80d5019e09b40b0809f074a0bb40258565028209ec74c83dd0c8e07c40a4427b84da1b2c57e831482830bb41d280d5019e0c2c7ea826d013e0e9c13d8afd1d320f0c0a0847b143509ee2b28ee50a020e9c32c864720821e840b7816900f631ac5e48e65191903560b0813705da09b4067804b01aa0fbc3658161013e09ec33482231c7a0ddc2378665050d0dde0469079156e0484338427b85da09b4067804b01aa0fbc3718009013e0e0413d86592066033c8628f6b125228641bb8aa884f70fdc3d08af901a2010c028807b1df203a40ab827b079215fc33843c98f56162430285ff0a3d0e0633280870f410356136816107ba0e0484487ab01aa47f2025c26d02c204dc02542ed869e033a0abc3f7019a14c206acb7d1ffd033e0048fd5013e033c0ab83d507c63c541d280d51d060f2417681c907c609b40b08415054e03342554415844638f47868d0f082a161c7c744158b5a39b433743c987ee343c22742ed861e04cc1768a1b125e09cc64a42eda3ea11ec1398369192903561fb82ed074a033c0ab83d507c600247ea826d02c2027c07b80f101de0dc47ae90e51e9203541e483150f42105422790070ad211b220ac30f1a160f0a1e4c4c11ed63c547ea826d013e12d47c2830f0792320c05b892906d211ea176c3a5019e055c1f183d504da05840788371054e3d7418a8f8505d90dc61fb8009219e021c255827f0a9e155c2ae85ad0bbe19da18ac15902421652176c3f70012055c1d2826d013e033c1f180ef01e203dc1ea8161096a0bb418a90e51e920354260837107933a042ef844b22ca2c1a1b8c97b055a359218ad079010e04844c942ed846601ec153415782c204dc1fb80cf00123f541368161013e055c1f782ed062a0e3c0e5912706e20f2409081591dca023406680431c5e00348708e8b04fd0f260b0807b15ce3aa43d0437180120dae24d84f885db09b41f7809f1d320bb42528f0c862b12e41a1830f89be28ca176c09f1d32072484481cf045220ea0abc3f7001209b40b0809f0d96055c2b281cf0b8e111c871867108de0a1e043834d0d79055e7368647019e0f740ab826d02c208d40f8c239024246d20abc26d02c2027c0a481570396196432f91270c8e212c34a83a702de01ec8188169206e31ac5e48c8d061e39920e5c68f013d055e13687a1039219642b2414995ce41d4334808d0cbe1592067c26d02c204dc067804b9dee012c1f440cf82c204dc13680cf02c2055c0e5826d026e0af4136814901e2034c86f804300f607f41b841cb82c204dc55b907b01a603c40f8415782c204dc1368ad1107a072c25f84ef02ae07c40a481fd07e2193411a41f184da058461e804b1ded072e0b0813703e209b441e80090396055c871828700f6073c1368237046619140a48564850f0fdc35c41cb893601441b5843c82af058409b90e303963aa4136815683e309b441e8ad102c2130c26b84d50992161406c86b31ab2438c20a8569096a072c0abc0cf0ac905261fb8009070212d407b80f101a63be425580a904fe035c2ae867b09821d4a067c3f700120584078844701a641d42558f25107902be0258fd51e06033c0578eb8819f0e1c1c5837f013e0f0c1208bc31e720b440f88a30815f0fdc02583f30012010c1bf84fb070e2ad4057838b013e072400680f701e227b403d827901ae0aec261883d21c61a743a987bd1da601e617683188097027c1ec804b06fe43dc0e4856513321964820883d02fe) (ReplayFast.packedGroup 6 0x4c59c81db15c5183e28291c08bc7178c23244c98a5e1244038852321ce036c26489a08c17124408d407189221814038811a8bff17fc6c245fb8c16183c2fd8b5c8c1f07840f18b608c172e3c5b481df175117fe0f28c868bf707945c445f98922196482a45e38986388a2d8ce7108b3394422c45a9927621b408b81111282049446745a78b7201648d2459581d20cea1cbc3970dd9164e26291d08aa319943ef446188c223420cac55103290d7e062835e8b1b0ca48f6458985460a3456e45858fe203d22bfc29715c1159e2b3862b0c6e383a2b3ce070c4238222adcc1d055a31ca2acc301060603340db4557836e151e3d080fe89f711f423988ae86c70d8c1568297184513ce27d84f28a6331ec1568c208a3f254c7eb86cf0501147664782ad185511fe23f8a3c8a1f0814180450381060cba11ac2c5058608d227fc083028913ae34382de89cb13942758c9a89f70ab414c8c9489e730c414b8c0889df32fc1568c4c89d313a464b8299181513b666582ad18a513ae1568c3689d30a5c1568c32867b143c8eb833c89c3020c48e84ab148d137e1918e82896b099c13584df096a027a26fc00900fa04fa26ecbfd0532317226acaab02262322268d1af148d12de4338117124d12d638b84ab08c512ce47f811710c112b6740856f0bbd12ae08a8083076203ec48b8f6b016d12a60788c2a894b03c462b448da1aa127a23dcf6b12510f2623d83c91af607546a243c983c60f2223dcdcb1a6e075c6b54479813e09cc1f940e581ca1b0431886c888b315b4338444f89722cfa225c42109f9111e61582991ab9001e0038ee9069e002429a80f101ee0b744f08bba888b03c400482dd05ce0d42220c0830dd910f685e8ffe859b0454555407980f22aac3758a650f160cfc166407980f22aaa21cc4b91a8503860eb81d31b96394465640ab81c202ac056c78b0de102ae0558edb001202b437440e181c2012c48a40e188720ec407086f088730ec43c586ee884b004c21281d503a62b8a212cb1f03b22b5a17eccfb1742371c6e48d791b9509ce0cf81a7034a063409482fd0a5a0bdc7198b8b084a0f741a6843900b6202467782731f52241a139c2730c1e241a21ccd571b32366c5c98ced1b3a043c0f9850d0edd10964048415869a002a204c34711450fde89785dc8793077468c421b8792086c6c443c983aa078c6a643bb83ba2dea13ec8c91f562aaa10dc1dd1a3d06f67eb827d106a086c0de43af98520ebc6238acb1592027c09b81fd12f50ebe04f81df026e30321c1ce710a9a47f21c0c4b91bd50dde079914a86e3377465881e11add0d9e8e2842485db38f40cd866e85cb0fdc86742dd87ee3b7a16cc3f710510b561fb83ba827f0fdc09f42b387ee27b2154c3f7089d0a9e1fb8ff085130fdc2fd427b87ee3e5a12ac3f7237508661fb8566842b0fdc7f1420387ee46c2047c3f7011d07b61fb8f4882ff0fdc790416587ee1f32074c3f701d1055e1fb8ff681b30fdc7e540d787ee1f3a06ac3f71ead026e1fb809a81730fdc76040ad87ee3b32054c3f71c5d02661fb869a812b0fdc222400d87ee0032045c26d016501760458a8d00f2026423f809f0ba20254897808b01062aa449486cd0bba1a3402e8a9909260d346ee405d88fe027c2e884b3081212dc02e8593143227dc4b982f721ed0266720808b14f502561b383830bae019c85b8ee91c8244bc04580830096177438d81cb07f204dc738902d0a96391203cd12f04a9012e02582fd00f1012e02580fe80f30fdc03c80990012003404a807902fe036425f84c101d603cc0548e511d02177c2a78b1a8153025405483f30d960fa406c84c3008602b403c8009013205fc05c81cb042a0a7411080308173002406a817f1ce202e409b40d5812a02a41f483f301b213b40bf809f0dd20e3c0e485dd02ca2052054c095013e099c13681370bba07b204ac0f100f3034c042807901061c6c0ab407987ee034c02180091c5e3c8c09b8f5f21be05fc00680a9012a035c26082030166055407b821918820f6403c8e811d52177c06a8fea80f301e404f42199e46012c365906f0fc60dc20bfc34f02fe080e7918137053d07b613890b282ff0fdc004815702fe09b42ee8267026e02641a784f3013e03cc0068085170203643eb84c10432036c36982150de905fe1fb834f07d20e141a983f30d963bac004809923f64544223817f09ba0364006417f82fe2a8c546847d14f505fe5518aa90a3a19fc50c40b987ee153c02787d71eb202648b1817f017200320bfc3f71eb23d5c07884ff1dee444c37183ae82cb39c42b8854f02523dac0ab809f01660594069813704ce07b48a8903d02fe2a9c2e78b8682ff02cc8a8809f068e28c20b2c04f026d055e1fb84ed1c4603640438f368283099c09b40e796b631640b88c6e815f07940578b9d02ca2dda057c17d02ce33da025c15701ce1b2c0258141015e002c04f84d90f5a0d0c15991051ef23e6c7ae41578d6e039a0a4c149199a07646a6414983ca077463b40e787ee055c0048141015e039c130804b02c202f404f807d011204dc0bf83e707be1f5c06984f9169e3d2476086b90b5e130c0a4803104060b648b18e9f026642cc5b08cb1179a0d7c657420382b2155c58d417fa102002a0abc161026e039c044800909f20fdc073807d02fe055c00481410096))) (q (q (ReplayFast.packedGroup 6 0x63c83c437186e217fc0f181df198d0f6e5fd86b087b31a2c19081dd03ca31e211ec2c3058a08f21e8c71503b31a540f281d917090f060b98bf480eb0c04070807486e7113c57681e516890da625c83c085770dcc15d83690d290f066f585f31bb2341c6bc8bac874732fc2af81e51bf50dce0f281d9026217f40c08b8486d305d431c43218e521a2a14ccda70532315a18acd2d0532308217cd2010d890b863019201230e0c0215dcc67199a05d45b442ab833e06b42ba42558782296a0e5c717126a044423140bb84aa0aac0e58255203614b41ed83fb00463b7404f8083017616dc1708f3500fa16bc15d42e18cae41520e5d18103950aee283903b0bf90aae404829b8a5a04da12ac9ad0d1d08e614d8c2c846b171c2dd856481eb0fb40a083e881c30a7c04880f48047008c13685dc80d710fc5948859081e055a013c0270019008e04f802301e2394403583ef21123a641fb809f019b0d3425c406b8046038411a80cd07ba08e4035812d1d4239b4319807b0bba191c11d8199077e009412a8fa080d703841ee802301e2394404f806b0ac2023a11ace51046a0fdc11cc6e70bb908d601180f1013e1054004802301c239441ee808f00d63a8403585dd0cb2197c04682230aad048631081df0469008e0118e6d069e394474582ab024203840118e6d069e458429685dd21123a840968f0107de197c025808d053a09d4182412181c2008c736834f22c214b42ee812121123a8403d875f20723c04323823b058a41e2011c04b01c2008c292852d01ee39443ae82390609008e0708e5122be1d7c74585dd0556001c01181b984fe024e17c81ea8047038472881b922be14b474585dd05560f8c27283d509e60024041875f05c2012c03d8087012619d427485bb0a72177c01182b300ae131c26b843a8047008c01282330d0613ac1b942ab81f2392c3ae42399dd20b0c03583ee83730384728823901ee06e48af852c8373038472881b904723a2c1a782ab04fe02cc00383d507c6012c00482e101260c543d082bb09e50c56090815d236a0c54002808d0c921a4215dc87110de0da442e42ab81c239440dc823901660f541f180f70106012c00482e105ee0594049915f05560b143d088768557012c27282e9238e13ac324884d011908e604f8009047217748978414847301ac1ee805a837303840dc80f722be02f40f5d02d1dd202da0dcc0e1013e45842968b55021307ac0dc8109018208d611c8b5c83d707ac11a80c11de508d677f81d316fd07ae60380c116c106e60ef81d91ff5042660081d517fd03862ee80e10212050456c81091d16048432c81410012038488981eb216e0e241fc806702be06e45aa8235053d07ae0848e5100d504267288e8b01c20a7c11a83ec81c30d3c7458e5101ee03c43c4915f04fe3ba402580b6812715a42ef8ed301de03c407b80930a66132c74040938ad2177c74580930ad2177c2df85bd07aa04245838e5f016d024e1a7809f01060fc43c48249057609fc740838715a22cc48288b03037e145a035c09301c20aac2ee809f02fa05040498659208203ac079842515aa3a2c090865f0c8e1b8c1ee8e810d1a01ac1998f4105ee0b141d380ff069a40da035c09f0ac203ac079804b084a2b5434e85190ace0e8c035807b0f361e34002809d0a5a015a035c04b013e023403581570a5a15241d387a10d6a41c481a862303d50aae0a0817d01c2024c1f48e8b046b486c07a4027808e13c401340e182fa0a7c0be8141012645841ee85dd0dc6191c32c8e8b0eba392c07c9005013e4104296804b205a08d416282ab0d6a40d4070855a82fb024c02580f701e2457c05bc929016e044c4624093828215940be86e3012505f60258141013e15941f1831907b2320c1a780f10642095a0a0c14107be0f9c1f283d08283050413083df07ce0f940be81c90b3a03cc14f417d81120f7c346826704da05041f383e5010a01f404f85dd229a1c7c10485b70916141c08084631262248424088db14660d1c0be463384f6387a30dccc503ca3802018c4c3098e00c22dbc61b0c69141e7d685b703ca141a073c2090c6602bc34a80e702e20774633448b89161a6c0ee81e518e91a6e6a581d9198d05f638a817d19691a565ad81dd16d1141e3548fac87f71b1c28386c48397020c02e83fb07de0e3c2ee81ca87ef020c1f7805d07f60e3c1fb81ca8d1f020c02e86e507e51a36372805c8d1735446f481d919a51a160628ba88c8b439c19681c88bfb05242fe463983ba31622f7c5ef1d31188e07081df18e5186e30d81dd03b232f230dcc7303ca3512303d127039517be72883608baf1e0447645678ed6400c2b240e183aa03820bbc16f02ed12160258e1688b3203c2b3444b8022112a139c273013d10b633d861a87f717bc02e40b985923e6a021c043015202e407c43d180ba43c2116c0290119037e06f849d0bc246541d886a7045a038c29180830a5e14241cc8ebd013e12748ca85d71c4612fc3038e190606188c4cc854b0a9a185c22c40df8a461a9c041852f07a2037c284809f093a175c1fd8e23090a12fc2b082dd085a188e041852f1ce22dcc40a45618aa604a42b087128c433bfc5ae42098412188463781e51a6518860ec81dd194d186e19889c08c23184456b8ae903c62b8a308c61103be079459246119672078458f4013969a) (ReplayFast.packedGroup 6 0x1c240a1876d003e018415b83db0faa22fa020c1e9040e363435d8488807305cc0a080070046012c13983e906a61a342b2809f0d9639bc0ee8041014e0b246908b8f1b02232400880dd115a22c424090b500fe127c5ef845300b2006401c86fd0e12018410381bf1b1a190c45086bb1dd622d444c867f09e903762b28e6f1b0200446908421083a362485a8e6b032201fc24f816119d22f7c229801b00b207fc14d40a78282001c2b28e6f0096027c36582e303aa2c4c6998b0f170a0c4c0c180111192091406e8421083a106420f8d4d216a39ac0c8807f093e33745ed8453003600dc37e873d0e12050c1ff8065014e0adc32087cb09790376025809f111a1e8c1a188a080830504003804b013e1b2c1218d73175203140c188c9048a0dbc431888d071e1e8c1c388b51142226406e804086df15947378dd5002234fc210841d1bc642d4735819100fe127c6818bed08a6006c02c829b806e171403041dd82e6001c0a0827307d21a34011809f03ba0a6c18981d50d0a090a189cd33018a2e12171cdd503aa3522150c09d15450a6e0b98141000e008c025868d013e1b2c463829b054211bc24a88b31186149c22485d70f490a8685a847d1165077630c8141000e1594737804b013e0b246b38d21171e3604463829b03ba36248528e6b0c9a064485a81611b1a33a423985b90bb507760c484210e2105ce0a080070046012c13983e90d1a027c18982a102e6077417185d30537012c45e41fd893612ec2d28e6a83bb05040038023009609cc1f4856507da027c0f181d704862dfc062818303ba105c24d803f1a761bfc3b8850b1a723d4c09d815709ce169402641dd800e39bc69c81dd1a7a199469d841d089a22b20eec5d3135505ce0258141000e159404f83b1165e01ec0ee904b02e6078c0eb8bd91a7a3c5c66d41738282001c0b9829a83bb05040038565165e014c09c80ff0a9607f20b9c09f010e0dbc03d8565165e012c737904b075e05cc0ee8d1b089a29c20b9cd1719c62f746b881731c490ebe1d78d6d083635c21d7c1dd0436106c68d436f9a3a07746b74313813e1a34025861905290b8e0a0809f000e0a6c06283bb17110a6e0a0809f0486077468a4243813e001c6d882430a7509ce0a080070046159414d80e304e604da14dc0070282008c2b283dd05c603e4292829a85c703ac09b852d05ee09cc04e8ce085932e3c0628d66857b0a1410d81e303ba18bc68e4285850a18dc2f442859bb618c46b742579ae6378c5f681771a05080e6b98de30c4a37a20fec141013e001c0fe820303ba14ec6b882e302e6338c83c83870079080e3518d1683fb078c0eb8d3d030a34ba0aac01d078104be88c829a81f718bc31e8d72804f008c01340b99c9603e404890ec816b1a5c8f64027800e027c05a81410c222c9c2b2812f0d1a012c05c80fb05ee0b240aa900b04ea009c2fd81fd075e030446241fd8406027a0aac1550dc602d40a080070aca012c05c80fb058a0bdc09783dd00b6027c81986070f7e135411d815700f617ec0fe82038ba62a320fec3af0182095a0aac0b50282001c2b2804b017203ec16282c90d1a027c3088b2702aa17943744155825e0594025868d0282402c13a86e9001a009c8c886db15ca123404640fba21a3a0a05cc00702821a3405a83dd0aca027c3088b27025e024405c80eb01e6003406d84d506620f9c2908413236e1ba205ac141000e15941898141000e159430381cf0aba2c7413f400781e202d40258155000e03ec88c80b682fb0dbc142415581e202d400380fb02fa0f8c3c48323049213a40fe400781e202d405980b5000e055488c892882ab02d41f18141040605f43c484df064609240aa81c909820af457f8e5f11b112ae078911905c3020c25584c701060b82255c08309560b82265c08309a1131e4538a5881db0c8c26580ec8653020c27540b5898e02d40a7c083122d03b6194832321ce1e240a780ec89c304dc0cf84b5050913460e884e10956045c43240b581061bb41a8839d00123bb47eb80b500190cf6288833c898f020c37689f108f512de2e9891c890b2b94338447f890211fa220cbbb05b90dbe1b781d71b490f4e1e58f1683cf079c3a183d28877006c2108011089600ec122850d0df90b9684881a51d2d0b8625b891081771b9405d4203813e110400480f11c861e24101856905c211b421d82e5098d0b86101854d1c8611040788789090a020c0e686ed05c21bc2101ce43088203c43c484850012020c1a886ed0de219f43268203105a0c0c23dcf6b08f50b862d082e0890b390c1f187f1088311041f1834f0492121487580f109d20552242c44109a205041f1809f1c86030a220c0830882027c1a88323063a469c37886650c9a19648c88f690d02384c2d880c3090a0c0a23dc47b0956296a275c8a9095621a2274c4e905460ab456344e995820a9457044d5800a47840e740c381e2030c18c436f86de213a268c6590165132e2c4857f16590ea64dc83a8898f05048c4443b8cce466a212cd8f1aee323c0f2809e87ef0fdc0f081e3196d0fee11487aa87ef37a40ef8cd286370c6c7f7436f854a0a34611435791922aac26a811712290b7e0b282de83a3134448640178266005a064c0c903a20d5c1b78a0287db04a4096856487cf463428c43e58a46020c297856501d61dac216851887bf)) (q (ReplayFast.packedGroup 6 0xb1c16282c3020e05942774169800e03c48cf84e501de0124298804f06020b1416184ef1d6a021428e81d300f6059602480070466024c5e94139834a04e2067c049000e35946898436812707e408083bd11e1012606783510392012413280b28093024c02483508127001c1a78e5901e2073c0e480f701de16342a6855d160e39c472f816507e2024c025902c8127001c078834f0392073c2ae854d1ce205941f880f701de39642c68b071cbe024a0b2c3d5070e0ea20afd1f51259033e1a78049819e0124078815f1eb204da0afc0cf063e002431984aa809303c4067919f063e002407b805b0956424487283270646438400480db11ee04dc024800c819f001c0af80cf01db3abc28140cf819e13fc0038083065e3dfc07641538012001c04182310289033e0b2815306460c7c0038083028a0cbc17c8f7f1c7a20442ac80ce82cb0c7c0038083028a0cbc13287ab05f1054e0a9815f8646001c07884e482a70c7c004800701060c040a2832f0b420aa2067c4f306c607cc067413d8a46402405c4127898a3d9a08fcddf03ca332202ec0bb00b903ae24c840481bb0d5409340cf89ba0ab414b8c108163001c14c40a7814e2ec46f784211be5029e0538baf084637c2053c41d08ad02668cf80270606001c0428611039e038c0e68087004e0e4c04c80b50c12148c16b4099804e001c37686eb1c82388c291807101f20f942c98199077d018e03185cb0b92001c0428611164e021c03d80270131018e03181c70b8e001c0428611164e464406d85230071018e2e3808500f6009c0e480630476066418440638392172c2e48007010a1844593808700f6009c03183a101330ddc18385c70b9604b410a81b101f219c404c40638b8e172c2e48085010e04b401c85371c82388c2918b07042a438c072867100f100e601386ec8063040448a4027808200e400381410046027c01383dd23fa15342e485cb0272029a013c141004600e4018800707da016c02083e9026e001c04f81412066009c043837100f6012c18282b1016210cc0678063191635cc1478d5a80c7012c346809f0762001c03181df17da04040fc892101ba000c23a845504fa19341fb40dd8e1a1c243798745023a1204099825880c7009c1d88007196a2f4464c810103f20c341bd87670e1e1c9408e892108e6000e031800300c9033e003809f028240cc06781e103c632bc5e6844d01b9033e003809f028240cc642844d019e2f2406ec1011241033e0f28bdd020204cc46a40b1800e027c0a0837100961a341d88287016219c471e80cf01ba03ac09980fe81d7001c1a68c8081bb027c1d881e103c631840bb8bcc819f0d3412b40b181fe09f4126862f01ca322c71e816919d1010601880070282008c1f680410a5a01140ab40418072010401c800702820fa401191fd0b961724053809e8133148c043805306e211a429e403180720504003803101320374058811f01ba1a3404c8007013e008c0a080310c22009c01c83ed0a5a1d740ab80f301d61a2418d80ce823f037404c80070046050401883ed22fa06ec0ab852c81bb026401c8007028200c401386071c5203740dd83dd1ce5037601c8007028200c47148607004e39cc04f8039000e008c0a08031039a15742aa854d0c0e02643088b2707ba0e141bf81b30b06057c74e802d0aa20232067c6650dd102c635583e8813300e40038023028200c401383ed01320b643038e291fc1026604f80070062008c0a0804b0072009c05883dd01ba033c8f68699016a38a42e483ed060a1a34374875d1bee05940a98099023e15d43328219011a0dc414e809d054224a4546811309f5047e0038023028200e41f6856b01fa01fc329823b1fbe05440ab40fd890a023206ec4b11cb1033e01180310282001c04f8611164e009c1bb875c8163001c0a08023006200e41f491fd0b92172c003809f0282029e3088b27004e0ddc11c4031826e029c01c80070282008c1f6852d031a38cc738854d039a4464806817f013a0a7401840a780720106003814107060fa201cc041000e050413983e900720e241c680230aca04f42b283ed0db2152c73840418072008c0a0800707da0fe201cc2730d1a050400380230aca027c1d8804b02e600e403d8087216a01040298136808315945978e6f2096095c10d80a71a422f7c6748d8103e2106c0208a6d1c49029e0ea863d17b63c5c66e40419a422f7c674805903fe00742bc80611d92393a01cc1730282001c011804b04e60fa42b2809f076200e420b81fd0082090c6b98b371a7e2ea40628183119200fc12286fd0e061c24379811f0232029c05890b500fe2fb402c801901fa018402588c90282001c13983e90d1a1b2c8a886e9071e223c0e288888083001c04f814100461594139803903fa105c0b9804b07d21a341d8804103aa34cc5c283130306232401f82450e061bcc08f8119014e02c4067809f0d96223c448851b089211443bf845b112a0e1420440a7a2da123c447848121690106003814100461594139803903fa105c0b9804b07d20ec41648d67171e232406e803f0e061bcc08f8041090222f2020c417013e0504003856501ba00fc37e8e690096232469090b500fe123c5ef80590082029c1a385a681bb05840c48e6b1b11029e00c83530d96363432186bb0f8e416c3c1822f19d205c401f86fd0e7a) (ReplayFast.packedGroup 6 0x1e4c17e875105720aba031c3cb059d00060028e710a9e15347198e43026e394409480011bc6075c69e90eb039a1a24058800d233e36bc14682a51b3a018c6224001800a38cc72181371ca2000405b80771bba18f420d80cf175201ec8cf8e11078e095a067c0051c6602dc0b0843b1a0606346d880c50e2101de0028e511c6602dc09b81611c860af40eb8d3b089a01dc2fb8b7e80ef001403d8e1117b201dc66d40b7800a37540eb8d3880030014738854d1c66390c09b8e51025243ac0e681e90d120034058807b233e38440008dd11b562f9c67e863d02a902c600281e9011a03f421f824715ca413411380e505fa0ef451f804180820fba000c0051ce2153c09b81611c86394403d919f1c2200041e382571bb900060028285016202dc20d844d000102de0028be907a636b2058c00519e20a341528ced1826018e13a8e12800315e40008596802f0014042809f010e2cbc1b88b270aca018c7778fff002e264c339876b0f7e180c1148afd20660cbc21283bd0162167c2008a4a81631efc07182d51376296a031c005016219340138085165e15941f6807b00c60dac02790e3019d018e002809f165e02142b280ed00c6001404f8b2f010a18442b285c9164e172c05b40ed800a009c5978085016219342b2807b019f07340e786ed016a46741cd87ec81630014326809f165e021459385650c22021c03d8523232a390408d80db01621dac06181cf018e08ec0ce83be818700142e480b786ee0a7a058c1b121c60262050c005013e2cbc04283ed07f2159404380b1004e02dc7c98e410142072c22e8099078d02de0028085010e2cbc1f683f9016202ce01386f08163001404f83710aca0fb482a8aab12e20e0405887ab04520fbc81983b5148e11fc27c89168163001422c8d8d0c4e1092050c0270de2009c043820a813b00140ab809d1cfd022e0028b468107001415d85fc8103001407c4049800a094200bc4950879001e1de802a800b02040838017000a01240038083013e0d3c0508e7101e2153c045817d07e20e2c13f40a19ca20012041c0b701030014728809f0162020c050830306a2020400380ec816303c407b80ef000a39c42a68083026e06340038017034619dc8cf800905ca439417d877d092a01fc0f6854121ba0acc1928b8a814303c4041808b825e0012041c017000a0124003808b010603c40be8e431ce219dc337854b0a9a0d3c07780f704922e2c8b283f1070e118489686168107020c040832f0117005c0028049000e14cc045920101e205f47218e7101de19bc2a6860101ee0d44757831d067a1502045c0f1002e0124003817d2356398c0024017811600140408083028a09ac09b40058142027c02480cf01e225ec00b80b3000a0ab405880c301822d745b481d716b5033e0418081000a008c197401781e2001400b800908820b7402d827b0a3e0b9c13c83d50ead028605080168187012c040808305d102861f080a0816703c400280810106028426c804b002e0f84003808701ee008c33b81eb086612ba050c0a1000b001404f405794b2293c2398a8c800b00141a88007002e3abc1818057073a11ea02bc005000e0d4475780830102051407192010a66012417c815317ae18042fa854f050203dc3a9400581e2005c024800707c20f541a78023000a1a1c803846c800b005c1f0804900460d3c1ea80f1000e1b0c3498005037211b2002c01707aa001c36186930092005c1f0802301ee03c472f84e700123dac1a7846d095e09fc14182f7058a001402b80b3051215ac2a34017813e033c00b80490186008c1a841078baa0202067c0cf0102001c041834f065e03c478f89b91e79033e1a780170092041c0678318820f03c407b8081019e457c4dc82551875033e040800701060cbc7578e18802f03c406785c3002d033e0678444802f005c06780f10102022404284cb0ba644cc6dd85390651033e3f8834f04ce0f5c0de80cf020e0204024808320de0f0c187815f026606fc1b68c72820f0204041826309b1033e1eb8007200e450c28a867b09c5005e00b81070102020c0a2864b06a202040038083065e2d9418e87f0802f033c01180810106051400b8336819f008c042825b032902de0418145010102862818081829e027c0508081019e03c488c81371ca214b40b4825b016e3ba45c58164819f053c04f8049000e03c4620853107c2008c0674169814201240038d35054a0a8c1468c2118f6368c696414f86a2028607880a08163020c23d8916814302840a7809f01c601240038c21159a2b3c60781db18ae03dc74085df000e053c04f80491842028460780f703b6315c058834f0a9e44d42728c410a3e0b82050c0a1029e001c07881371ca212d462b40a181e202840a7809f0092001c6108ce7185502860a7809f0092001c0788c21014230aa0a7c0970012053c17382dc829f025c058834f029d02c61a7847b013e0d3c0408049000e3c541ca831d01a60c0418a84e5033e3944058416589c202c6003844703ae02c2083c2690165020604081070092001c04f81a11ca2158c152816902ca068400384a882d3394415280070949059604f82a50092001c0eb80f11841020608380070101041e8cf8107013e0f840118049000e35940678da0820f027c00380f1233e012429880ef02d201ec042851d03a60c0c003851d09ca)))) (q (q (ReplayFast.packedGroup 6 0x378c3358653084235cc6f4818712c6419c3db8705004e0d1401f4029800a00546ea8099175201d40148bed005a127408583811bc619ac32980ed1ae500b603a8029013202340028099175200546ea8ddd083a01d40148bed005e000411f826d04ca027c01686cb0cce19546f1843f1bd21ef422a896113ba28ec0c08189041e079a016c00501e1005600280991752000430c80151bc600b409d807d011232d45f68ddd001e060400c842300761c1c3cf85970aee37a432a8056805b001400a8de301322ea403a812b000235cc0c3809b005a033433b8671004e2134835907f12fa089430182c51b960254199831112990336002802d00ea04ac24d8157080500b6002809b0132005403a8001005e00b4066849d09360e0473780270aca0386202854d039a2d3c0a882fe819b00145d48b3b0199026e0028099175200546f18d73030e01d40008b3b01c200bc016809b019b04c465a80cd0ac904c67378f53024e39ea04dc0051b6202645d4807502560004237849d0936100c1c0802701363d2c43940e1800a04ac09d80e1001900560028099175201d40008b391676161c08587dd0ad610c42148407002a199c6b9813115ea08146d88183028e0afc01383b912b5051e04c810b0ad6101c00a8667011904c6085856b080e00543338099045a01d2061c005030605e46d881a31969026604280870132005c3384099800a01d4012800120d6089409b856480eb001400086191a0601d45d480c31baa10cc6f180991ae6021c338807b17da3c5c09d83bd0aca04be1fd8dca8133001404c8d028187001468180751752030c04280051bc601d45d48d73025e01ec5f6412f800a05bc2bc8075175218641d9873b0f3e165c20d8123810e3772061c0051a0601d400b8ba8813301d40428ba880eb001403a816d02ce05d46b98cb5208e378a03ac005000218640618099082e048c6ea8e6f0fba378c2118ddd093a0e0433586531ae615946f484050c3a15342a78027077a372c0e7839700e9048e0028619089610746f1810b1bb9030e0028011001e030a04cc0050036000430c803b0e0e1e7c04c8de308962c54061cdd5027632d204cc00501e2001432686671bd20e7c6b94015800a1f441c04001800a09ac00080991bc616942d084051baa042c6ee81231752107465a80150aca35cc0b08b39167602345728de9073e340c0cd8223209a439c0614123800a026400b8de2813309ac00085910246021c02786770ce2027c00282350aca38f404c81b4824700142c8812317da09ac0008565196a35cc1f68ba9036e033471e849b1bd20a446ea84051fbe15340ab814d0399048e002826b0002159403d807f01f9042e002849d0cca0e02000c001013d03de00281a5078d0006002826b1ae6186407b8de300022ea403d818f034a2fb468183c71e2d0006002810b00023752085c00501ee09ac1f68f531cde126c273804d02ad000600280f71bc609ac6b98001093a01fc1c08bed0ca603b2000c00504d600046b940cf83de033a083c0051bc6112c07cce331ba903de002826b1ae605842d28b2f0322069c3ee8ba91a0636c46ea801b002203dc1e68deb0c9a19946f48ddd0946107475940f7800a06446818b2f175209ac6b981610c3218746f4864d01e33bbc1c040ef800a105c21084051ba903b61488de8819f096482c8b6e819b00140078ddd0c32378c338842309fa38f4681402182d60ad401040bf804e00141f940b98222248a05bc3fd049e275c120895880d7001404f85d9010a01f404480090bba3a142ef82650cc201ac2e085bf1dde1014234834d097210e45f88ded048e3784103845513b9015e002808904d609b4132809f000e39c4777804306e61b4c0458077039a439c714866d0aba0ddc14f807506121bec8714043800a0332003c0051dde027c004854d000e09940e6826b026e010c06686d280870014042807d011209ac132854d039a3bbc04f864b0cba15bc035834d097210e45f88ded048e042c36a4007816e153c2a681cd039e001c86680ce800f00142a6809f039e038c0e68f7f017e3bbc0118043092a400c1978aef1dc210b419589bb14b60d240038dce8087008c2a681cf039a3dfc777832f000a002405f854d013e073c0e68f7f01c615a42a7867515ca1814046900315de3b8421689bb00ae03cc02180b880af00142a6809f039e038c0e685690cea181480180bf15de3dfc770842d13763bbc011822909de147427683bd00ad033e06786770ce6005c072cae50119033e00280bf0a9a073c0e68f7f1dde0024043807f019e03943278075065e3b8413a8393223e0032072c66f1c7a155a067c5a103760bb40db40bf800a027c2a681cd03d23bbc2b8856d0ae619dc33780871c7a0d341b440b7800a3bbc04f80cd0bdd01de00287ab0da5007e0028e51026e390c7198de31ba6007c0cf81a1000a36bc03b8ba6816300442858f4320bd01de002807d01122fac1af8dda803f00147218d7100020014721801f1ae101060028040803f0014738854d1c8639446f181d71a7a073409b807f010e2fac2e780051c66374c5d38011003207a46f181d71a7a0fd40b0813100c636bc0c68d01003e1d2412c83bd1b9208a46f285b50246418a00fc0051a02374c5d3801103d22cd459986f70e0241b40a18147003e00ec01b8de50afa107c05f80c10452) (q (ReplayFast.packedGroup 6 0x340c0298ba900f2058c0324079800a014c5d48031005a2fb46b980331bd207ec000894300eb18ac0914053800a00b45f680311ae600cc6f481fb000205b44a186291bd6009c05b809e807f001401880010f5e15ec2a681cd0ac900c600280331bd235cc1f6802d17da00fc65a8565006218ac3148ddd1bd6021c0138ba902f2014c03a8d030442372c1de810101b2234a03ac00500a600fc65a80331bd235cc018862b1bba021c5d4800f02f2080c000839f082e16ba029c005007e32d40198031040637a46b9862b1bba021c5d4800f02f200b42b2800100a6340c11d81b3073e025420b80bd08ba1ab40e74053800a066c8594031807e00b40298029006201060468005196a00a45d4800f005a2fb400c81610aca35cc0198de903f6000459c8b3b00c636c40cd8d030c3a025408b80c1155601e462384930ace026a018c005007e014c01485651ae60fb40168bed000206dc8be82211b9600347db8041006100a600280331bd20fb40168bed0002013c04382a7119237740148fb708aa009c1ab811b0172294a029c005007e014c6f18005196a35cc0bd800112f1014e002803f196a00b45f68d73006637a40fd800116722cec029809317520064007809900c636c421a85af082e126421580750702340c013850e813300146f4802d17da00046ee845512de1e6c04c8964812700040438029004e256401780a080a7001401f8565196a35cc0168bed0002058c0bc8d031752088455b80871b96431c0148027006100fe0028d73007e340c00e816d02de2ea45978de2803b00140168bed003a35cc0198de920c61ce438280530c56080c73580051bba069c0d48db1175210bc6ea801120bd014e002802d17da00cc6f490630e7a1d146b981fb04b204dc00280f700a6068c1e34053800a041c5d4403f800a00cc6f48d73005a2fb400085991bc6080c01f8161030e06145d48db1010e37740148455004e014c825879b14a60186125809e80a70014012802d17da000459c8b3b015603440658101227e0b2c6e5403f800a00cc2cc82031bc600b45f68d731bd200fc0298ba9052239bc6ea4053800a0004043818f1bba259409d841b1ba900fe00280330b32080c6f18de91ae600b45f680010f3600fc09d896f1baa11541488ddd010e2ea201fc005082e00cc1018de3005a2fb46b98de903f60004029818d02962ea46d88a1f0e22166c1758ece8067001400080331a0600fc2bd80051bc6001401f80331a06162c6b9802d17da0004030808707be00f46ee8029218e08bc31e80271b9600c61de803080c3001401f80331a0638f40168bed1a7e01646b981ef07da2ea400c818700c208bc6e580d9077a040402f870d0e121bcc3a282590c7637ac01388d3031a36c4062811880c300146b9803f000200cc6818e3d1a7e2ea4016808d00c20fb45f684890b9a02d46ea80eb0702009c35d8dcb01b2024a05ac0051ae62ea4016818717da0064008842100761bfc3b8810e80c300140c3802d17da006402c81ef08a6123c0308e6f0e16375438080110c2500fe00280331a0638f42b24033800a00fc6b9803302da058c5d48065965e32d2019c005007e35cc0168bed000200cc5d48b2f0aca08d40e787ab010e0e641148ddd0052372c01383bd0202245446980531216120c0504033800a00fc2c0802d17da00740008b39167600cc046842f1baa00440328037018a03046d88c470346159411a87ab08c2026c30686a101660e0204dc0b506ed0196002803f005a16045f68d7303ea007400086fd0e121d8c7218565046a073c3d5830b0452372c1de810106fa019435384530c190266002845e807f00140168bed1ae607d400e8de307661ce438780991a7e0164030845302de15e43ca85650e7a1d1438287331cf2000409a8dcb0136021c5d481070c7637ac35d80c304a6070c08885b3007e18342a580ee818700140438ba91ae6378c0b7843b01f1026e0028d73005a2fb40008ddd005205dc31e802f0d7601e204cc0051bc600146b98099077a04ba04cc0050b8e00b45f683b30e6e1d9437981f500023c5c31d87ab039e37ac114830b004e372c080837d0d4e047429b86ee805b01fc016409582da006c0fb873080eb05b41cf402d805a01d47208102805b00b403ac029000202ca016c0051bba01f401680fb1bc635cc3158de9000239042c78ae50ac900b60148001005a39040138aab14ca00be08a811701562322016c0051baa00a40138ddd000200b4555853d00de0d5c055811514923dac27b402d800a377400085e114f2001420e807b175100a60029055070100560028de902c237746f18e1d084615dc27e85971a061edc0c9870506ea36c2000c005005e35cc03e800500ea0004014802f1ae609948358de902b6155400a8099005a483421f8ba91baa377420e8bed082211544ee8207039a34fa017c00501322ea400a8dd5005a377420e8029002201d4000823f012a2fb40618b23013619cc112802e818700145d48019047e37546ee841d002218646f1843f0ce2061c8358b6f03d208bc11286030dfa372c69f89690e120164067836500bd026e00280190c3219345918de903d211540618b6f0dfa1c1c38287090f221d340328487022a096204ac005047e00b403a8001109a19c4890802f9cd61592016c005002a375404c8ba90002127424d810b0702) (ReplayFast.packedGroup 6 0x482045c02300f2252c02d809f07f2110409f806d15ce01f430a8e6b005a3ce40bf8109078a225a03cc0791ea2022c00480d500f6034a045c023060101e60118f9314363dac47e8023022a283a03ac111113d017e089889680a702dc06780010ce204c424d807f1cde01d40a58019002210841d2805280bb02dc06780ef01da00040e180f10196062c00780fd092a126c03f865300ea04c400c804b02d61084029cfc10355012e0118403080a055c292854d01b6073c8be80e3018e06f411d833101c2161201fc16d035211540da402b89ce0272013c023005603cc4d68085004e064c0df808b01b6097c1098211001606ec14583b512b5009e4d68057004d00ae04280d300ae008c4d68145032604b403e813f122d009e0a2802380a6099c09b805304c2099c02f805d0056063c013803f0046012c04f816f00f225fc05d837f0bce03fc04280e70cd202bc1798295194d05be0298267004e017401f804b02de3abc182416f80be017426c802a80a7017c02e802b00a602ec26c405f804e017401f8023013e09b40b790cd00be03c40e0816921ce38a4195837702e9017e013805d007e433488d81c504da008c73881a31ca500ae015826d00be00ae02e8023004e027c01580530706065202fc02700ba00fc011804b013e099c13081370582064c14a8085039a45bc42d80fe80a7009c0294041806600ae015804100be042a020c04122a900ae01580411b1d039e0d980e703b241ec0c48148817702ec1c2803e800b0014123413d800a04f208fc005023d074e002825c8397001419041c7800a17ca0e2c0051ded070e00283ec8243001409041c1800a18420dfc00506e504260028108837b00141f341bb800a0e8a009c005002506e600283d0836b00141ec41b3800a08220d8c0050acd039e00280e6835f00142fd41a9800a122a0d3c0050b29069600285b683430014227419f800a1ea20cec00506e1066e00283c8833300141434195800a0d820c9c0050da500ae002802a831f001425c418b800a136a0c3c005035d060e00282f083030014295417f800a26620bec005074d05e6002850082ef00142694175800a1d720b9c005053d05be002903882db0014283416b800a32120b4c005164d059e002904082af00140ab4165800a31820b1c0051a01057e0028cb282ab00145f34153800a36aa0a8c0051b8d053e0028dd8829b001469c414b800a35b20a3c00519f9050e0028dd0828300145f44139800a375a09ac0051bbd04c60028d74825f00145d54123800a379208ec0051bd904660028bee821f00146d9410b800a32e2083c005196d04160028c7081f7001465740f9800a32b207bc00516c103d60028c9c81e300142b240ef800a2c7a076c005164103ae0028b4281b3001419c40d1800a2e9a067c0051ae103360028ce28197001464040c3800a35ba060c00519fd02fe0028cb0817b00145b840b9800a36b205bc005171102d60028bcc8157001419d40a1800a34ea04dc00517b102660028d3c812b00145bf4093800a2d2a041c005172d01e600280f480eb00145ee4073800a3782034c0051a0d01960028bac80b300145f8403f800a027c1a684b900b200fc0138cb91d3200ac736805f83c2000201fc00500b200fc09b4059800a050420a809e80a700141f7404183c60e4201fc02708f100f600280830b45002e002800a8067001474c85c1006500de0028eab1d3100ce00385de8063001481b8d7102c632ca016c005062d00a600283ea804307dc1db8020803b03cc5dd4015820a0cb431f4001800a00740168bed010a02245d48ddd0032000400290471bc6108c7198e71026e37541558161031600446d8905f1a061c1c2bc8d7c8003001465a8001054636c2000c005003a32d40448ddd005a2fb400a803103d200cc0008d03005234fc10b82131bd2372c22a906302021ce438780028053001400e80851752005401980011a0607a4014802d17da00640448ddd00b200dc6e5821f138a37a201bc059001e0064080805f0e161bdc3808143006e0ac405e82fe8003001400e802d17da02145d480891bba000409582111d1a087469f8dcb1bd2040422a8069062208f4733846b00e6235a019c005003a005401480891bba02145d4802d17da000459c8b3b02ce06046818de304223a3410e85871a7e37a4034830b062208f416989670b560c1a018c005196a0054014801d000209ba014c005003a05044d68380802b001400e80851752003c0168bed003202246ee816104be06b400a81930f56378c6818d3f0af2108c7598e4e803b00140008d73006637a4018803d02c200fc681801d196a15940148ba9036e003c1cf841708ba0732014c005007a00cc6f48d7300ea00a200ec005007a058401f801d1a0500fe01e803f031a02fc002803d007e06340298031005a2fb46b980331bd207ec00083c713ad00fe002803f175200f40b08031005a2fb46b980331bd232d42b2800f0082378c1488dd50382105c31684048083014c01f803d005a0102029c005005a2fb401f8ba9007a00c46b980331bd207ec59c8b3b0c52080c6f58191033615946d88027078e03144458fa71eb100fe002803d006606741018028807b0014018802d17da35cc0198de903f6000401f8de30406250c0bd816f030e061465a8d03175236c401e854b027100fe0028d73007e))) (q (q (ReplayFast.packedGroup 6 0xf2c12c87490f6a0a4a019c619006619ac329807f0936000c04e81b71cde016c02f8183007200dc05b9043012500e6335807f0ca6126c00181b71cde027424e865f0072000402981d70092025201cc1b721d639c401c854d232e0732006c0b7001a033a024c0990842053201bc01b006e033c225814a806f07dc02a83fe806700cc00181b7000a39bc7a984e7009a40440ab400f801e0274777818f038e01942118072801f105c002861904d63bbc09d818f038e042c0328069001e13f2019c26b000500b605e812f0df213340494017822a4232004c14d0f0e026a001c047005a000c042866b0cce00145a7800909f1000e00181c3005a011c000836b013e008c7b5809d080600dc00b80870ce200cc0eb80710f56180c01c4037805a000c0e18f6b008e0dac201809d006e199409b809f000201740f08045835e066421080fa806f0184002402d808e000c000809f009200dc29791811e66148c0228e230bc2027420184bf098a01840028085077e070c338803303ae01c43d587bf0452038c0de842d05be00b40be80d50301018604f80470006000433380171cd601e40d78051833a078420e80fa806f005404f8003006e0002024c015013e011c0018001093a00de01b8066808f000c0008271013d00c646485d101e5009649a8463022205e2006c4210295000e2ee86cb0cb2197c001807b001a3dbc004822a801b01b405d40038cb2197c330800d000603fa006c00d16aa0094065400d811a03f404f8b55001a011c5a780330139000e00180258266027a001c23f0cb22d540c580310c8e041c0af8165030a009407a807b016a07ec030864716aa041c32f80bf016a115432c815f000601240824003816a186471387c30e1e000c08080f905960574208813080932d5405a812b1d4239b4110839901d203e4080811301460d9a023ce41002a014407640338186033c20d814a801b021c0428033001a011a019d055009200ca023c3bf0bba021403d80870c8e01bc7508e6d04760cac1c980d50b09003639385dd010a01ec043834b1e66011c0248041001a191c03a809101de161203acb5502ea05cc06a8275058a39b4037c23702ee059c03a817e80db022c0574037806e044408b84b6806f174c01b88b880cf174c0c4405f825e04e4210812280b702f40a3842102c5001621f8005013900de432811501e5007604f807b00fe38cc00e401580ce002402d813f00da0b7403e806f07f2035c0ab809f002a39447508b2900be02ac0638036802b00547a9801d9c8610fc04e834d000900562538535036203c400a81c906560072063c33f008502ae04f80f10bba1964594805e80e30534050841d0836025404c8b2f0cb20322022c491018e011405580c900e2388c3d584c321ce1192064c08501e102ae26484910bc212440558403081617c2055c09f2316027402280c70372011406380f1092206a403e8423083a046c328810c808b148c04f80451c86124403d85e11e66100c04e800506920422022c1371c86031c24880cd0ce218140648f9502521eac0468509009e0114074853f0986119c28981a7015604f2011c0231f25062601181d082ff008c2d440ad804602b20bec0231c3105ee011840082f3008c38b4171804609ba0b7c023149905ae0118a44829f008c48641458046291a098c02314a904960118a568243008c4e941138046243a084c02314b503f6011895a81e7008c45240ef80460c22076c023122d039e01189d081c3008c48a40d9804623c206ac023060d034e0118a64819b124477786550235032606484910c1619542a140c99c86031c24886710c0a3e540e4809f0046049406483ab0335031e2fc80c68157008c05580d904ee0eb2063c49120aa191c33080c70f9212447b7809f019a017c10085bf0bc503360388ea0818f1244063864700f6046a063c49100f61514307854280bf017c05dc43f013902be0cf865f000902960c7814e813b029404e80af230202ea057c0af1505027604e8a84811f17741a5808e815f027c30c80a50696173c2ee8000813b008c04e86a7018e02bc2918c63014a044442380d7123502be0118f931165027606680af014a027453f40cd8da20292057c0230d4e031c06686eb067e008c0668f93116602bc48d40cd819a02941a08a28819b031c0528a7f150628a41ad82db14e1031e05280df017729fc08b88b31ed629ea057c111014b008c520409d822a027448d40a3892a1ef423484130a0a45dc040409d822e3af44598a1110061abc33f8a7113c61b5c53b409780461bc4005408f8ba60002045c6590cb600d203cc0c3016e10740a54075806203340bd816480bf05e40b384230242001201ac14f00ca1074039402d804601e417f8023006a00b403c807511f2017c506407580f200b401a84b300f200d40889084806b00b403c8035014a023c03a88fc806b008c720802d00f2252c04588f9140e225c0518035011e1784898900908de127404b8a09143e3864294408f8046282a045ce41011644c404f802d00f2023a045c08b00f2252c7208f290bc2457404f808905dd022e0118e4100f200b40458157013e282c047c89b12960bd40478035022223ea047c34b0105022e01188390fee04443fe402d80120fe4045894b00ce14d4079809f011e003409f84a700da2b9c03e81370c8a00b40bf817d02e2) (ReplayFast.packedGroup 5 0x2c002821d0ca2065c0b8400b801a002410b80250ca21afc01a800d0012085c01286510d7e06e4007800100320044014801b083a142c3bb870700760584005401981f6076c0a64009801e0084004800f001a022403e801904ca0074333826b039a00042a685550b5a125c0c780a500ca01cc02c878702390066006807d01120024005816104be065c7508001003200b4097861f0df10066004800d0112002c12f81cd0b663a84000819702c201f4096800f0032007c0a18155028e187c3c2401f8022000403e8089035a065c013801f0182050400d820d0065007e20e844d0c3e1e1c04e8335030e00bc27c80308033003403e8089001e04e409a81190032002c0b0825f035a3a8408780b10001002600f80088067030405c905d018a271a005c0470bda002a004c033001a072c044800103b6003400781b9014201f4004403780462322019c00f001a03dc07d8107003e00cc01ac089035100ce000878700fa02d2012c00f00430034002c0890009007e2ee801d801e0034331865d0009003e007800d003a0994135813b003e063c0448003034203ac03b81930cda15ac44380da803f003400e849d04d6000c24b8102803b00740128402803b003404485e1012d003e006800f0bba198c32e8858801f3dbc006840f081a10a421385dd04ca1984007826b02b50036006801f165212847b785dd03a6008401988590cb216947208e6b003900ce006801f09363dba010c56f110e133c20780a90959007e00685dd001a007c24e8eef0cb2001200fc00d031e01b404e849b238600847de800520fa010200ec18f00810036006801f003a39bc7218004801b0034012c0251c8202ca012ce410015003600f800d004a19cc33885a50005009601280f1003e0392012c00d003e38cc010c0051f7a39aa006c01f013a0074737800d006a3bbc0c7401d813a06bc0ce801d08461f740cc401f838601fc00f849b093a12540c78021038205a407880410cca194c025800c8043007c24d8e6f1c86007c24e818f09360274006819e803f070c06b801f004a000200fc0ad0046002a00ec1af0002014403c400d813a000c0008619001a127400280790c9a078400f803301f60074046401f82c2000407b8191003a00b2006c619013a000c0b08001001a1994326807903c2075c038801f0066050c09c80fb0b6a068c0c88153028e07dc1e780210f0a11c423b815102aa089c4f3403382c210740088135033a068c0c880b90182006c0fb8062803f078472180f6801b186404e800302c20004002800d006601fc32981e100be01140c6801f01a2024c01b8082803f02740b0801f084205540a9803783f6)) (q (ReplayFast.packedGroup 4 0x9ac0428003001a04ec007809d0f36049c01f80130022101c273844309ae133c20786a5007a20340ab4011800e198404f826b04ca1954333866b00fa000c006813b007e0214007809d0f36002400a854b0aa6004401e80fd11ae390427c80168023056416582d10b09003e20b84050a9a07340dc81a908460522006c085087e027400781370019003e0428137087e027430d800f03ca0372007c9b71bf90036006842308362d8c0f28bb8801b00340f28cc3199e2d9c3c38bce801b2efc20e8dfe8013001c135800300fa027c32a8661002a0994004800d026e003a006c009000e09ac001809f0cc21954333866b010a01f40068265210e0ed48738469087e027400a801100320404107814f022611c408f8e048033099400a80070cce19ac135808500fa000c006865521ce11a400883b5087e02741ac835d0032044c0b5837902f6460409240198bd611c423b816f23020512008c3b5087e027400880e7024211c41ac4011876a040406c400d800e09ac001807d0cd6199c32a8661002a099404f813b001a003e0b681b50202083c1da80d8801309ac04f8085000e19ac333866104ca002409d81a5001b04b40e4800b839a15340718405080e221c01580808013029c05d400780ae001c0354005801a0024007904700090026007800d0012) (ReplayFast.packedGroup 3 0xa027c0018000800b001404f40039d46000a002c5cf0007005400680030026008c82a85e10022003c46681111255000e04f800d0696001400a80ed009e000c0038009010e002a000c34d00010036006801501da3dac084400d80261784084400b801a002a009c49d00150026004800a8023037c005400f8dc2002a006c04f165e19dc5aa8008800f001c005c01501a6003400582cd001b038448f808f013d00161a580048017044401b40098082010c04f4007800e19ac33386550cc2099404f826b00fa000c004800d001e04b40058678801f01f40038655013e099433086670cd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26182 : (runProg 6 (evenMask 217) (s26182,get4 s26182 0) p26182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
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
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 53] [40] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6583 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h58 h62 h70 h72 h78 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u58 Z2946 58)
  have u57 := (R u62 (R u58 (R u26 Z2953 26) 58) 62)
  have u60 := (R u62 (R u58 (R u26 Z2959 26) 58) 62)
  have u50 := (R u62 (R u58 (R u26 Z2964 26) 58) 62)
  have u42 := (R u62 (R u58 (R u26 Z2965 26) 58) 62)
  have good : Claims4 f s26182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4244 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1161,(R (R Z5581 u60 60) u124 124),Z1161,Z1161⟩,⟨(R (R Z1755 u42 42) u50 50),Z7190,(R (R Z1755 u42 42) u50 50),(R (R Z1755 u42 42) u50 50)⟩,⟨Z2821,Z7833,Z2821,Z2821⟩⟩,⟨⟨(R u72 Z385 72),(R Z4955 u86 86),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1304 u90 90),Z5810,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2063,Z7425,Z2063,Z2063⟩,(R u107 Z3037 107)⟩,⟨⟨(R u16 Z732 16),(R (R Z5255 u60 60) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1461 u90 90) u124 124),Z6410,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2312 45),Z7534,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3353⟩,⟨⟨Z1005,(R Z5426 u86 86),Z1005,Z1005⟩,⟨Z1600,Z6812,Z1600,Z1600⟩,⟨(R u113 Z2602 113),Z7669,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4338 u86 86) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1185,(R (R Z5706 u60 60) u124 124),Z1185,Z1185⟩,⟨Z1853,Z7226,Z1853,Z1853⟩,Z2844⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z5003,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨(R u26 Z1321 26),(R (R Z5851 u60 60) u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7446,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u62 (R u58 Z3171 58) 62)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5289 u60 60) u102 102) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1496,Z6460,Z1496,Z1496⟩,⟨(R u109 Z2356 109),Z7574,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3471⟩,⟨⟨Z1027,(R Z5489 u86 86),Z1027,Z1027⟩,⟨Z1616,Z6848,Z1616,Z1616⟩,⟨Z2667,Z7702,Z2667,Z2667⟩,Z3756⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4572,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1202,(R (R Z5758 u60 60) u124 124),Z1202,Z1202⟩,⟨Z1887,Z7256,Z1887,Z1887⟩,Z2861⟩,⟨⟨(R u16 Z576 16),Z5038,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1385,Z6176,Z1385,Z1385⟩,⟨(R u107 Z2227 107),Z7468,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3258⟩,⟨⟨Z941,Z5335,Z941,Z941⟩,⟨(R u62 Z1523 62),Z6599,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R Z2484 u80 80),Z7602,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3524⟩,⟨⟨Z1064,Z5531,Z1064,Z1064⟩,⟨(R u16 Z1635 16),Z6877,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2714 113),Z7762,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3823⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4925,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u72 Z1235 72),(R (R Z5780 u60 60) u124 124),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2025,Z7402,Z2025,Z2025⟩,Z2881⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5207,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1413,Z6312,Z1413,Z1413⟩,⟨(R u43 Z2249 43),Z7502,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3298⟩,⟨⟨Z989,Z5383,Z989,Z989⟩,⟨Z1580,Z6784,Z1580,Z1580⟩,⟨(R u113 Z2517 113),Z7644,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3596⟩,⟨⟨Z1108,Z5555,Z1108,Z1108⟩,⟨Z1662,Z7128,Z1662,Z1662⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),Z7786,(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4274,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1165,Z5665,Z1165,Z1165⟩,⟨(R u43 Z1789 43),Z7194,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2831,Z7841,Z2831,Z2831⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z4968,(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R u26 Z1309 26),(R Z5819 u102 102),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2075 u8 8),Z7429,(R Z2075 u8 8),(R Z2075 u8 8)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z773 u80 80),Z5267,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1465 u90 90) u124 124),Z6418,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2317 109),Z7545,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3382⟩,⟨⟨Z1009,(R (R (R Z5461 u60 60) u86 86) u124 124),Z1009,Z1009⟩,⟨Z1604,Z6820,Z1604,Z1604⟩,⟨(R u113 Z2612 113),Z7678,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4360 u60 60) u86 86) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1189,(R (R Z5722 u60 60) u124 124),Z1189,Z1189⟩,⟨Z1866,Z7234,Z1866,Z1866⟩,Z2849⟩,⟨⟨(R u107 Z542 107),Z5016,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u58 (R u26 Z1325 26) 58),(R (R (R Z5861 u42 42) u60 60) u124 124),(R u58 (R u26 Z1325 26) 58),(R u58 (R u26 Z1325 26) 58)⟩,⟨(R Z2202 u122 122),Z7450,(R Z2202 u122 122),(R Z2202 u122 122)⟩,Z3220⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5300 u42 42) u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1501,Z6492,Z1501,Z1501⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7580,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3489⟩,⟨⟨Z1031,(R (R (R (R Z5496 u42 42) u60 60) u86 86) u124 124),Z1031,Z1031⟩,⟨Z1620,Z6852,Z1620,Z1620⟩,⟨(R Z2676 u124 124),Z7733,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3762⟩⟩,⟨⟨⟨Z175,(R (R Z4612 u60 60) u124 124),Z175,Z175⟩,⟨Z1210,(R Z5764 u102 102),Z1210,Z1210⟩,⟨(R u45 Z1892 45),Z7264,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2869⟩,⟨⟨Z593,(R (R Z5051 u60 60) u124 124),Z593,Z593⟩,⟨Z1390,Z6218,Z1390,Z1390⟩,⟨(R u107 Z2232 107),Z7476,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3263⟩,⟨⟨Z960,Z5358,Z960,Z960⟩,⟨(R u26 Z1530 26),Z6733,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R (R (R u49 Z2505 49) u50 50) u57 57),Z7614,(R (R (R u49 Z2505 49) u50 50) u57 57),(R (R (R u49 Z2505 49) u50 50) u57 57)⟩,Z3547⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(R Z5536 u42 42),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨(R u16 Z1641 16),Z7070,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2725 113),Z7771,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4932,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1245,(R (R Z5787 u60 60) u124 124),Z1245,Z1245⟩,⟨Z2046,Z7410,Z2046,Z2046⟩,Z2885⟩,⟨⟨(R u109 Z663 109),(R Z5218 u86 86),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1418,Z6334,Z1418,Z1418⟩,⟨(R u107 Z2272 107),Z7508,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z993,Z5389,Z993,Z993⟩,⟨Z1584,Z6789,Z1584,Z1584⟩,⟨(R u113 Z2549 113),Z7651,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3613⟩,⟨⟨Z1148,(R Z5562 u102 102),Z1148,Z1148⟩,⟨(R Z1672 u80 80),Z7139,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2797,Z7791,Z2797,Z2797⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4304 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1175,(R (R Z5677 u60 60) u124 124),Z1175,Z1175⟩,⟨(R u107 Z1827 107),Z7204,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2836⟩,⟨⟨(R u65 Z440 65),Z4972,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1313 26),(R (R (R Z5829 u60 60) u102 102) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2083,Z7434,Z2083,Z2083⟩,(R u45 Z3121 45)⟩,⟨⟨(R u16 Z783 16),(R Z5271 u42 42),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1471,Z6434,Z1471,Z1471⟩,⟨(R u109 Z2324 109),Z7565,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3390⟩,⟨⟨Z1019,(R Z5474 u86 86),Z1019,Z1019⟩,⟨Z1608,Z6828,Z1608,Z1608⟩,⟨Z2628,Z7688,Z2628,Z2628⟩,Z3696⟩⟩,⟨⟨⟨Z139,Z4378,Z139,Z139⟩,⟨Z1193,(R (R (R Z5740 u42 42) u60 60) u124 124),Z1193,Z1193⟩,⟨Z1877,Z7240,Z1877,Z1877⟩,Z2853⟩,⟨⟨(R u107 Z551 107),Z5024,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1360,Z5972,Z1360,Z1360⟩,⟨(R u43 Z2212 43),Z7455,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3236⟩,⟨⟨Z883,(R (R Z5307 u60 60) u124 124),Z883,Z883⟩,⟨Z1510,Z6568,Z1510,Z1510⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7592,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3498⟩,⟨⟨Z1035,(R (R (R Z5503 u60 60) u86 86) u124 124),Z1035,Z1035⟩,⟨Z1625,Z6857,Z1625,Z1625⟩,⟨(R Z2680 u124 124),Z7737,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3793⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R (R Z4682 u42 42) u60 60) u124 124),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1219,Z5769,Z1219,Z1219⟩,⟨(R Z1967 u6 6),Z7279,(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2873⟩,⟨⟨Z611,Z5197,Z611,Z611⟩,⟨Z1397,Z6296,Z1397,Z1397⟩,⟨(R u107 Z2236 107),Z7482,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u62 Z3268 62)⟩,⟨⟨Z979,(R (R Z5370 u60 60) u124 124),Z979,Z979⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),Z6749,(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2509 113),Z7627,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3563⟩,⟨⟨(R Z1094 u69 69),(R Z5543 u102 102),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u16 Z1645 16),Z7078,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2750,Z7776,Z2750,Z2750⟩,Z3854⟩⟩,⟨⟨⟨(R u72 Z336 72),Z4941,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1254,(R (R (R Z5793 u60 60) u102 102) u124 124),Z1254,Z1254⟩,⟨Z2050,Z7414,Z2050,Z2050⟩,Z2889⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z5225,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u26 Z1425 26),Z6350,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R Z2294 u124 124),Z7522,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z997,(R (R Z5400 u60 60) u124 124),Z997,Z997⟩,⟨Z1588,Z6797,Z1588,Z1588⟩,⟨(R u113 Z2555 113),Z7655,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3633⟩,⟨⟨Z1152,Z5568,Z1152,Z1152⟩,⟨(R Z1676 u80 80),Z7144,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2811,Z7798,Z2811,Z2811⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4326 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1179,(R (R (R Z5695 u42 42) u60 60) u124 124),Z1179,Z1179⟩,⟨Z1841,Z7217,Z1841,Z1841⟩,Z2840⟩,⟨⟨(R u78 Z486 78),Z4993,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u58 (R u26 Z1317 26) 58),(R (R (R Z5840 u42 42) u60 60) u124 124),(R u58 (R u26 Z1317 26) 58),(R u58 (R u26 Z1317 26) 58)⟩,⟨(R u72 Z2093 72),Z7440,(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z5276,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1489,Z6450,Z1489,Z1489⟩,⟨(R u109 Z2328 109),Z7570,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3462⟩,⟨⟨Z1023,(R (R Z5481 u86 86) u102 102),Z1023,Z1023⟩,⟨Z1612,Z6842,Z1612,Z1612⟩,⟨(R (R Z2652 u50 50) u60 60),Z7697,(R (R Z2652 u50 50) u60 60),(R (R Z2652 u50 50) u60 60)⟩,Z3722⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4474,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1198,(R (R Z5751 u60 60) u124 124),Z1198,Z1198⟩,⟨Z1883,Z7248,Z1883,Z1883⟩,Z2857⟩,⟨⟨(R u107 Z558 107),(R Z5031 u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1371,Z6012,Z1371,Z1371⟩,⟨(R u43 Z2222 43),Z7460,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3244⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z5329,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1516,Z6586,Z1516,Z1516⟩,⟨(R u16 Z2455 16),Z7598,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3505⟩,⟨⟨Z1040,(R Z5524 u102 102),Z1040,Z1040⟩,⟨(R u16 Z1631 16),Z6865,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2694 49),Z7747,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4712 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1226 u8 8),(R Z5774 u42 42),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2018,Z7398,Z2018,Z2018⟩,Z2877⟩,⟨⟨(R Z616 u80 80),(R Z5202 u42 42),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1409,Z6304,Z1409,Z1409⟩,⟨(R u107 Z2240 107),Z7490,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u62 Z3278 62)⟩,⟨⟨Z984,Z5378,Z984,Z984⟩,⟨Z1575,Z6779,Z1575,Z1575⟩,⟨(R u113 Z2513 113),Z7635,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3589⟩,⟨⟨Z1100,(R (R Z5548 u60 60) u124 124),Z1100,Z1100⟩,⟨Z1655,Z7098,Z1655,Z1655⟩,⟨(R (R Z2782 u86 86) u126 126),Z7781,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z3873⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4947,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1296,(R Z5803 u42 42),Z1296,Z1296⟩,⟨Z2055,Z7420,Z2055,Z2055⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z5248,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1445,Z6384,Z1445,Z1445⟩,⟨(R u45 Z2307 45),Z7530,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3328⟩,⟨⟨Z1001,(R (R Z5412 u60 60) u124 124),Z1001,Z1001⟩,⟨Z1592,Z6805,Z1592,Z1592⟩,⟨(R u49 Z2579 49),Z7662,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3652⟩,⟨⟨Z1156,(R Z5576 u42 42),Z1156,Z1156⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7164,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2817,Z7812,Z2817,Z2817⟩,(R (R Z4110 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4258,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1162,(R (R Z5585 u60 60) u124 124),Z1162,Z1162⟩,⟨(R (R Z1779 u66 66) u102 102),Z7191,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨Z2822,Z7834,Z2822,Z2822⟩⟩,⟨⟨(R u72 Z386 72),(R (R (R Z4963 u60 60) u86 86) u124 124),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1305 u90 90),(R (R Z5811 u60 60) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2066,Z7426,Z2066,Z2066⟩,(R u107 Z3041 107)⟩,⟨⟨Z750,Z5258,Z750,Z750⟩,⟨(R (R Z1462 u90 90) u124 124),Z6412,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u109 Z2314 109),Z7535,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3355⟩,⟨⟨Z1006,(R (R (R Z5428 u60 60) u86 86) u124 124),Z1006,Z1006⟩,⟨Z1601,Z6813,Z1601,Z1601⟩,⟨(R u113 Z2603 113),Z7673,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4342 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1186,Z5712,Z1186,Z1186⟩,⟨Z1856,Z7227,Z1856,Z1856⟩,Z2846⟩,⟨⟨(R u43 Z519 43),(R (R Z5009 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u58 (R u26 Z1322 26) 58),(R (R (R Z5854 u42 42) u60 60) u124 124),(R u58 (R u26 Z1322 26) 58),(R u58 (R u26 Z1322 26) 58)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7447,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u62 (R u58 Z3176 58) 62)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5294,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1497,Z6476,Z1497,Z1497⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7577,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3472⟩,⟨⟨Z1028,(R Z5490 u86 86),Z1028,Z1028⟩,⟨Z1617,Z6849,Z1617,Z1617⟩,⟨Z2670,Z7704,Z2670,Z2670⟩,Z3758⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4578 u60 60) u124 124),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1203,Z5760,Z1203,Z1203⟩,⟨Z1888,Z7257,Z1888,Z1888⟩,Z2864⟩,⟨⟨(R u16 Z577 16),(R (R Z5039 u60 60) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1387,Z6182,Z1387,Z1387⟩,⟨(R u107 Z2228 107),Z7469,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3260⟩,⟨⟨Z957,Z5336,Z957,Z957⟩,⟨(R u26 Z1524 26),Z6600,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R Z2485 u80 80),Z7604,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3531⟩,⟨⟨Z1065,Z5532,Z1065,Z1065⟩,⟨Z1636,Z6880,Z1636,Z1636⟩,⟨(R u113 Z2718 113),Z7763,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3824⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4928,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1236,Z5782,Z1236,Z1236⟩,⟨Z2038,Z7405,Z2038,Z2038⟩,Z2882⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5213 u86 86),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1414 26),Z6314,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2251 43),Z7503,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3299⟩,⟨⟨Z990,Z5385,Z990,Z990⟩,⟨Z1581,Z6786,Z1581,Z1581⟩,⟨(R u113 Z2518 113),Z7646,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3606⟩,⟨⟨Z1110,(R (R Z5556 u60 60) u124 124),Z1110,Z1110⟩,⟨Z1664,Z7133,Z1664,Z1664⟩,⟨Z2787,Z7787,Z2787,Z2787⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4276,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1166,(R Z5666 u42 42),Z1166,Z1166⟩,⟨(R u107 Z1815 107),Z7196,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2833,Z7843,Z2833,Z2833⟩⟩,⟨⟨(R u72 Z398 72),Z4969,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u26 Z1310 26),(R (R (R Z5820 u60 60) u102 102) u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2080,Z7430,Z2080,Z2080⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z774 u80 80),Z5268,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1466,Z6422,Z1466,Z1466⟩,⟨(R u109 Z2319 109),Z7552,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3385⟩,⟨⟨Z1016,(R Z5463 u86 86),Z1016,Z1016⟩,⟨Z1605,Z6823,Z1605,Z1605⟩,⟨(R u113 Z2614 113),Z7679,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4368 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1190,(R Z5728 u102 102),Z1190,Z1190⟩,⟨Z1869,Z7237,Z1869,Z1869⟩,Z2850⟩,⟨⟨(R u107 Z545 107),(R (R Z5018 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u58 (R u26 Z1326 26) 58),(R (R Z5863 u60 60) u124 124),(R u58 (R u26 Z1326 26) 58),(R u58 (R u26 Z1326 26) 58)⟩,⟨Z2203,Z7452,Z2203,Z2203⟩,Z3232⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5302 u42 42),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1503,Z6494,Z1503,Z1503⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7584,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3491⟩,⟨⟨Z1032,(R (R Z5498 u42 42) u86 86),Z1032,Z1032⟩,⟨Z1622,Z6853,Z1622,Z1622⟩,⟨Z2677,Z7734,Z2677,Z2677⟩,Z3763⟩⟩,⟨⟨⟨Z176,(R (R (R Z4640 u60 60) u102 102) u124 124),Z176,Z176⟩,⟨Z1212,(R (R (R Z5765 u60 60) u102 102) u124 124),Z1212,Z1212⟩,⟨(R (R Z1939 u69 69) u102 102),Z7268,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,Z2870⟩,⟨⟨Z599,Z5053,Z599,Z599⟩,⟨Z1391,Z6220,Z1391,Z1391⟩,⟨(R u107 Z2233 107),Z7478,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3264⟩,⟨⟨Z967,(R (R Z5360 u60 60) u124 124),Z967,Z967⟩,⟨(R u62 Z1534 62),Z6739,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2506 113),Z7619,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3548⟩,⟨⟨(R Z1090 u86 86),Z5537,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u16 Z1642 16),Z7072,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2726 113),Z7772,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u72 Z333 72),(R (R Z4934 u60 60) u124 124),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u72 Z1246 72),(R Z5789 u102 102),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2047,Z7411,Z2047,Z2047⟩,Z2886⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R Z5219 u60 60) u86 86) u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1419,Z6336,Z1419,Z1419⟩,⟨(R u107 Z2273 107),Z7511,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z994,(R Z5393 u102 102),Z994,Z994⟩,⟨Z1585,Z6792,Z1585,Z1585⟩,⟨(R u113 Z2551 113),Z7652,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3617⟩,⟨⟨Z1149,(R (R (R Z5563 u60 60) u102 102) u124 124),Z1149,Z1149⟩,⟨Z1673,Z7140,Z1673,Z1673⟩,⟨Z2807,Z7793,Z2807,Z2807⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4314 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1176,(R Z5682 u102 102),Z1176,Z1176⟩,⟨(R u107 Z1828 107),Z7206,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2837⟩,⟨⟨(R u65 Z449 65),(R (R Z4976 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u58 (R u26 Z1314 26) 58),(R Z5831 u102 102),(R u58 (R u26 Z1314 26) 58),(R u58 (R u26 Z1314 26) 58)⟩,⟨(R u72 Z2084 72),Z7435,(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u16 Z784 16),Z5272,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1477,Z6435,Z1477,Z1477⟩,⟨(R u109 Z2325 109),Z7567,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3432⟩,⟨⟨Z1020,(R Z5476 u86 86),Z1020,Z1020⟩,⟨Z1609,Z6830,Z1609,Z1609⟩,⟨Z2647,Z7691,Z2647,Z2647⟩,Z3716⟩⟩,⟨⟨⟨Z141,Z4380,Z141,Z141⟩,⟨Z1195,(R (R Z5744 u60 60) u124 124),Z1195,Z1195⟩,⟨Z1879,Z7242,Z1879,Z1879⟩,Z2854⟩,⟨⟨(R u107 Z554 107),(R (R Z5026 u60 60) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1361,Z5978,Z1361,Z1361⟩,⟨(R u43 Z2213 43),Z7456,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3238⟩,⟨⟨(R u26 Z894 26),Z5309,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1513,Z6581,Z1513,Z1513⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7593,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3500⟩,⟨⟨Z1036,(R Z5505 u86 86),Z1036,Z1036⟩,⟨Z1627,Z6858,Z1627,Z1627⟩,⟨Z2681,Z7738,Z2681,Z2681⟩,Z3794⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R (R Z4684 u42 42) u60 60) u124 124),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1222 u8 8),Z5770,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1996,Z7282,Z1996,Z1996⟩,Z2874⟩,⟨⟨(R Z612 u80 80),Z5198,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1401,Z6298,Z1401,Z1401⟩,⟨(R u107 Z2237 107),Z7483,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3272⟩,⟨⟨Z980,Z5372,Z980,Z980⟩,⟨Z1572,Z6751,Z1572,Z1572⟩,⟨(R u113 Z2510 113),Z7629,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3574⟩,⟨⟨Z1096,Z5544,Z1096,Z1096⟩,⟨Z1647,Z7081,Z1647,Z1647⟩,⟨(R u62 Z2754 62),Z7777,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3861⟩⟩,⟨⟨⟨Z343,Z4942,Z343,Z343⟩,⟨(R u26 Z1255 26),Z5797,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2051,Z7415,Z2051,Z2051⟩,Z2890⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z5226,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u26 Z1427 26),Z6356,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2299 45),Z7523,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3318⟩,⟨⟨Z998,(R (R (R Z5405 u42 42) u60 60) u124 124),Z998,Z998⟩,⟨Z1589,Z6800,Z1589,Z1589⟩,⟨(R u113 Z2558 113),Z7656,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3635⟩,⟨⟨Z1153,(R (R Z5569 u60 60) u124 124),Z1153,Z1153⟩,⟨(R Z1677 u80 80),Z7152,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2812,Z7803,Z2812,Z2812⟩,(R Z4062 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4328 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1180,(R (R Z5699 u60 60) u124 124),Z1180,Z1180⟩,⟨Z1849,Z7218,Z1849,Z1849⟩,Z2841⟩,⟨⟨Z489,(R Z4996 u42 42),Z489,Z489⟩,⟨(R u26 Z1318 26),Z5843,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u72 Z2094 72),Z7443,(R u72 Z2094 72),(R u72 Z2094 72)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (R Z5282 u60 60) u124 124),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1490,Z6454,Z1490,Z1490⟩,⟨(R u45 Z2331 45),Z7571,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3463⟩,⟨⟨Z1024,(R (R Z5483 u86 86) u102 102),Z1024,Z1024⟩,⟨Z1613,Z6843,Z1613,Z1613⟩,⟨(R (R Z2654 u50 50) u60 60),Z7698,(R (R Z2654 u50 50) u60 60),(R (R Z2654 u50 50) u60 60)⟩,Z3733⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4504 u60 60) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1199,Z5754,Z1199,Z1199⟩,⟨Z1884,Z7249,Z1884,Z1884⟩,Z2858⟩,⟨⟨Z559,(R Z5032 u102 102),Z559,Z559⟩,⟨Z1381,Z6118,Z1381,Z1381⟩,⟨(R u43 Z2224 43),Z7463,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3246⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z5330,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1517,Z6588,Z1517,Z1517⟩,⟨Z2456,Z7599,Z2456,Z2456⟩,Z3506⟩,⟨⟨Z1041,Z5525,Z1041,Z1041⟩,⟨Z1632,Z6869,Z1632,Z1632⟩,⟨(R u113 Z2708 113),Z7754,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3816⟩⟩,⟨⟨⟨Z300,(R (R Z4728 u60 60) u124 124),Z300,Z300⟩,⟨(R Z1227 u8 8),(R (R (R Z5776 u42 42) u60 60) u124 124),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2020,Z7399,Z2020,Z2020⟩,Z2878⟩,⟨⟨(R Z617 u80 80),Z5203,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1410,Z6306,Z1410,Z1410⟩,⟨(R u107 Z2241 107),Z7492,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u62 Z3279 62)⟩,⟨⟨Z985,(R (R Z5379 u60 60) u124 124),Z985,Z985⟩,⟨Z1576,Z6780,Z1576,Z1576⟩,⟨(R u113 Z2514 113),Z7639,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3591⟩,⟨⟨Z1102,Z5550,Z1102,Z1102⟩,⟨Z1656,Z7103,Z1656,Z1656⟩,⟨(R (R Z2783 u86 86) u102 102),Z7782,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,Z3874⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),Z4948,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1299,(R (R (R Z5804 u42 42) u60 60) u124 124),Z1299,Z1299⟩,⟨Z2057,Z7422,Z2057,Z2057⟩,(R u113 Z2937 113)⟩,⟨⟨Z724,Z5249,Z724,Z724⟩,⟨Z1447,Z6402,Z1447,Z1447⟩,⟨(R u45 Z2308 45),Z7531,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3337⟩,⟨⟨Z1002,(R (R Z5416 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1593,Z6806,Z1593,Z1593⟩,⟨(R u49 Z2588 49),Z7663,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3654⟩,⟨⟨Z1158,Z5577,Z1158,Z1158⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7167,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2818,Z7814,Z2818,Z2818⟩,(R (R Z4112 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4260,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1163,Z5658,Z1163,Z1163⟩,⟨(R (R Z1780 u66 66) u102 102),Z7192,(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2823,Z7837,Z2823,Z2823⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),(R Z4965 u86 86),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1306,(R (R Z5815 u60 60) u124 124),Z1306,Z1306⟩,⟨(R Z2072 u8 8),Z7427,(R Z2072 u8 8),(R Z2072 u8 8)⟩,(R u107 Z3042 107)⟩,⟨⟨Z764,Z5263,Z764,Z764⟩,⟨(R (R Z1463 u90 90) u124 124),Z6414,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 Z2315 109),Z7536,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3357⟩,⟨⟨Z1007,(R Z5430 u86 86),Z1007,Z1007⟩,⟨Z1602,Z6814,Z1602,Z1602⟩,⟨(R u113 Z2604 113),Z7674,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4350 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1187,Z5716,Z1187,Z1187⟩,⟨Z1862,Z7228,Z1862,Z1862⟩,Z2847⟩,⟨⟨(R u43 Z522 43),(R Z5013 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u58 (R u26 Z1323 26) 58),(R Z5856 u42 42),(R u58 (R u26 Z1323 26) 58),(R u58 (R u26 Z1323 26) 58)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7448,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5295 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1499,Z6478,Z1499,Z1499⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7578,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3473⟩,⟨⟨Z1029,(R (R (R Z5491 u60 60) u86 86) u124 124),Z1029,Z1029⟩,⟨Z1618,Z6850,Z1618,Z1618⟩,⟨Z2673,Z7708,Z2673,Z2673⟩,Z3759⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4580 u60 60) u124 124),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1205,(R Z5761 u102 102),Z1205,Z1205⟩,⟨Z1889,Z7260,Z1889,Z1889⟩,Z2867⟩,⟨⟨(R u16 Z582 16),(R (R (R Z5044 u42 42) u60 60) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1388,Z6188,Z1388,Z1388⟩,⟨(R u107 Z2229 107),Z7474,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3261⟩,⟨⟨Z958,(R (R Z5337 u60 60) u124 124),Z958,Z958⟩,⟨(R u62 (R u26 Z1526 26) 62),Z6698,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R Z2486 u80 80),Z7608,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3545⟩,⟨⟨Z1068,(R Z5534 u102 102),Z1068,Z1068⟩,⟨(R u16 Z1637 16),Z7049,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2719 113),Z7765,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3825⟩⟩,⟨⟨⟨(R Z325 u8 8),(R Z4929 u102 102),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u72 Z1237 72),(R (R Z5783 u60 60) u124 124),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2043,Z7406,Z2043,Z2043⟩,Z2883⟩,⟨⟨(R u109 Z657 109),(R (R Z5214 u86 86) u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1415 26),Z6316,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2269 107),Z7506,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3300⟩,⟨⟨Z991,Z5386,Z991,Z991⟩,⟨Z1582,Z6787,Z1582,Z1582⟩,⟨(R u113 Z2519 113),Z7647,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3610⟩,⟨⟨Z1113,(R Z5559 u102 102),Z1113,Z1113⟩,⟨Z1666,Z7137,Z1666,Z1666⟩,⟨Z2795,Z7788,Z2795,Z2795⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4286,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1167,Z5667,Z1167,Z1167⟩,⟨(R u107 Z1818 107),Z7198,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2834,Z7845,Z2834,Z2834⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4970,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u58 (R u26 Z1311 26) 58),(R (R (R (R Z5825 u42 42) u60 60) u102 102) u124 124),(R u58 (R u26 Z1311 26) 58),(R u58 (R u26 Z1311 26) 58)⟩,⟨Z2081,Z7431,Z2081,Z2081⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R Z775 u80 80),(R Z5269 u102 102),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1467,Z6430,Z1467,Z1467⟩,⟨(R u109 Z2322 109),Z7557,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3386⟩,⟨⟨Z1017,(R (R (R Z5470 u60 60) u86 86) u124 124),Z1017,Z1017⟩,⟨Z1606,Z6824,Z1606,Z1606⟩,⟨(R u113 Z2616 113),Z7682,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4374,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1191,(R (R (R Z5729 u60 60) u102 102) u124 124),Z1191,Z1191⟩,⟨Z1873,Z7238,Z1873,Z1873⟩,Z2851⟩,⟨⟨(R u107 Z547 107),(R Z5021 u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u58 (R u26 Z1327 26) 58),(R (R Z5867 u60 60) u124 124),(R u58 (R u26 Z1327 26) 58),(R u58 (R u26 Z1327 26) 58)⟩,⟨(R Z2204 u122 122),Z7453,(R Z2204 u122 122),(R Z2204 u122 122)⟩,Z3234⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5304 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1506,Z6496,Z1506,Z1506⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7587,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3495⟩,⟨⟨Z1033,(R Z5499 u86 86),Z1033,Z1033⟩,⟨Z1623,Z6855,Z1623,Z1623⟩,⟨(R Z2678 u124 124),Z7735,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3767⟩⟩,⟨⟨⟨Z177,(R (R Z4664 u60 60) u124 124),Z177,Z177⟩,⟨Z1214,(R Z5767 u102 102),Z1214,Z1214⟩,⟨Z1955,Z7271,Z1955,Z1955⟩,Z2871⟩,⟨⟨Z605,(R (R Z5055 u60 60) u124 124),Z605,Z605⟩,⟨Z1394,Z6230,Z1394,Z1394⟩,⟨(R u107 Z2234 107),Z7479,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u62 Z3266 62)⟩,⟨⟨Z968,Z5363,Z968,Z968⟩,⟨(R u62 (R u26 Z1537 26) 62),Z6742,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u113 Z2507 113),Z7623,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3550⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R (R Z5539 u60 60) u124 124),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1643,Z7073,Z1643,Z1643⟩,⟨(R u62 Z2748 62),Z7773,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4938,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u72 Z1247 72),(R Z5791 u102 102),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2048,Z7412,Z2048,Z2048⟩,Z2887⟩,⟨⟨(R u78 Z703 78),Z5223,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1421,Z6346,Z1421,Z1421⟩,⟨(R u107 Z2275 107),Z7513,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z995,(R (R (R Z5394 u60 60) u102 102) u124 124),Z995,Z995⟩,⟨Z1586,Z6794,Z1586,Z1586⟩,⟨(R u113 Z2552 113),Z7653,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩,⟨⟨Z1150,(R Z5565 u102 102),Z1150,Z1150⟩,⟨(R Z1674 u80 80),Z7141,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨Z2809,Z7795,Z2809,Z2809⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4316 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1177,(R (R (R Z5684 u60 60) u102 102) u124 124),Z1177,Z1177⟩,⟨Z1833,Z7215,Z1833,Z1833⟩,Z2838⟩,⟨⟨Z455,Z4978,Z455,Z455⟩,⟨(R u26 Z1315 26),(R (R (R Z5832 u60 60) u102 102) u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u72 Z2085 72),Z7436,(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 Z787 16),Z5273,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1487,Z6438,Z1487,Z1487⟩,⟨(R u109 Z2326 109),Z7568,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3436⟩,⟨⟨Z1021,(R Z5477 u86 86),Z1021,Z1021⟩,⟨Z1610,Z6833,Z1610,Z1610⟩,⟨(R (R Z2650 u50 50) u60 60),Z7693,(R (R Z2650 u50 50) u60 60),(R (R Z2650 u50 50) u60 60)⟩,Z3719⟩⟩,⟨⟨⟨Z161,(R (R Z4412 u60 60) u124 124),Z161,Z161⟩,⟨Z1196,Z5746,Z1196,Z1196⟩,⟨Z1880,Z7244,Z1880,Z1880⟩,Z2855⟩,⟨⟨(R u107 Z556 107),Z5028,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1365,Z5984,Z1365,Z1365⟩,⟨(R u43 Z2216 43),Z7457,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3239⟩,⟨⟨(R Z906 u50 50),(R (R Z5311 u60 60) u124 124),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1514,Z6583,Z1514,Z1514⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7596,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3501⟩,⟨⟨Z1037,(R (R (R Z5507 u60 60) u86 86) u124 124),Z1037,Z1037⟩,⟨(R u16 Z1628 16),Z6862,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2682 49),Z7740,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3795⟩⟩,⟨⟨⟨Z187,(R (R Z4698 u60 60) u124 124),Z187,Z187⟩,⟨Z1223,(R (R Z5771 u60 60) u124 124),Z1223,Z1223⟩,⟨Z2006,Z7283,Z2006,Z2006⟩,Z2875⟩,⟨⟨(R Z613 u80 80),(R Z5200 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1407,Z6300,Z1407,Z1407⟩,⟨(R u107 Z2238 107),Z7485,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3273⟩,⟨⟨Z982,Z5373,Z982,Z982⟩,⟨Z1573,Z6758,Z1573,Z1573⟩,⟨(R u113 Z2511 113),Z7633,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩,⟨⟨Z1097,Z5546,Z1097,Z1097⟩,⟨Z1652,Z7086,Z1652,Z1652⟩,⟨(R Z2757 u50 50),Z7778,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3866⟩⟩,⟨⟨⟨Z345,(R Z4944 u102 102),Z345,Z345⟩,⟨Z1292,Z5798,Z1292,Z1292⟩,⟨Z2052,Z7417,Z2052,Z2052⟩,Z2891⟩,⟨⟨(R u78 Z716 78),Z5230,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1430,Z6364,Z1430,Z1430⟩,⟨(R u45 Z2300 45),Z7526,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3320⟩,⟨⟨Z999,Z5408,Z999,Z999⟩,⟨Z1590,Z6801,Z1590,Z1590⟩,⟨(R Z2574 u122 122),Z7657,(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3639⟩,⟨⟨Z1154,(R Z5572 u42 42),Z1154,Z1154⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7155,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2815,Z7804,Z2815,Z2815⟩,(R Z4064 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4334 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,Z5701,Z1181,Z1181⟩,⟨Z1850,Z7219,Z1850,Z1850⟩,Z2842⟩,⟨⟨(R u78 Z492 78),Z4997,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1319 26),(R (R Z5844 u60 60) u124 124),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u72 Z2095 72),Z7444,(R u72 Z2095 72),(R u72 Z2095 72)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z5287 u102 102),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1493,Z6456,Z1493,Z1493⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7572,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3464⟩,⟨⟨Z1025,(R (R Z5484 u86 86) u102 102),Z1025,Z1025⟩,⟨Z1614,Z6844,Z1614,Z1614⟩,⟨Z2660,Z7700,Z2660,Z2660⟩,Z3735⟩⟩,⟨⟨⟨Z165,(R (R Z4544 u60 60) u124 124),Z165,Z165⟩,⟨Z1200,Z5756,Z1200,Z1200⟩,⟨Z1885,Z7251,Z1885,Z1885⟩,Z2859⟩,⟨⟨Z565,(R (R (R Z5033 u60 60) u102 102) u124 124),Z565,Z565⟩,⟨Z1382,Z6134,Z1382,Z1382⟩,⟨(R u43 Z2225 43),Z7464,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3252⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),Z5331,(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1518,Z6597,Z1518,Z1518⟩,⟨Z2482,Z7600,Z2482,Z2482⟩,Z3517⟩,⟨⟨Z1042,Z5527,Z1042,Z1042⟩,⟨(R u16 Z1633 16),Z6870,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2712 113),Z7755,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3818⟩⟩,⟨⟨⟨Z320,Z4921,Z320,Z320⟩,⟨Z1232,(R Z5778 u42 42),Z1232,Z1232⟩,⟨Z2021,Z7400,Z2021,Z2021⟩,Z2879⟩,⟨⟨(R u45 Z634 45),Z5204,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1411,Z6308,Z1411,Z1411⟩,⟨Z2242,Z7497,Z2242,Z2242⟩,(R u62 Z3280 62)⟩,⟨⟨Z986,Z5381,Z986,Z986⟩,⟨Z1577,Z6781,Z1577,Z1577⟩,⟨(R u113 Z2515 113),Z7642,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3593⟩,⟨⟨Z1104,Z5552,Z1104,Z1104⟩,⟨Z1658,Z7109,Z1658,Z1658⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),Z7783,(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),(R (R Z4949 u60 60) u124 124),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨(R Z1301 u90 90),Z5807,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2060,Z7423,Z2060,Z2060⟩,(R Z2942 u122 122)⟩,⟨⟨(R u16 Z726 16),(R Z5252 u42 42),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1456,Z6404,Z1456,Z1456⟩,⟨(R u45 Z2309 45),Z7532,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3351⟩,⟨⟨Z1003,(R Z5419 u86 86),Z1003,Z1003⟩,⟨Z1596,Z6808,Z1596,Z1596⟩,⟨(R u49 Z2590 49),Z7664,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3656⟩,⟨⟨Z1159,(R (R Z5578 u60 60) u124 124),Z1159,Z1159⟩,⟨Z1731,Z7188,Z1731,Z1731⟩,⟨Z2819,Z7819,Z2819,Z2819⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4270,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1164,Z5663,Z1164,Z1164⟩,⟨(R (R Z1782 u66 66) u102 102),Z7193,(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨Z2828,Z7839,Z2828,Z2828⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z4967,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R u26 Z1308 26),(R Z5818 u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2074 u8 8),Z7428,(R Z2074 u8 8),(R Z2074 u8 8)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z772 u80 80),(R (R Z5265 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1464 u124 124),Z6416,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2316 109),Z7538,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3359⟩,⟨⟨Z1008,(R (R (R Z5451 u60 60) u86 86) u124 124),Z1008,Z1008⟩,⟨Z1603,Z6819,Z1603,Z1603⟩,⟨(R u113 Z2605 113),Z7675,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4358 u60 60) u86 86) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1188,Z5720,Z1188,Z1188⟩,⟨Z1864,Z7229,Z1864,Z1864⟩,Z2848⟩,⟨⟨(R u43 Z531 43),(R Z5015 u42 42),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1324 26),(R (R (R Z5857 u42 42) u60 60) u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7449,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3211⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5298 u42 42),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,Z6480,Z1500,Z1500⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7579,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3488⟩,⟨⟨Z1030,(R Z5493 u86 86),Z1030,Z1030⟩,⟨Z1619,Z6851,Z1619,Z1619⟩,⟨(R Z2675 u124 124),Z7729,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3761⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4610 u60 60) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1206,(R Z5763 u102 102),Z1206,Z1206⟩,⟨Z1890,Z7261,Z1890,Z1890⟩,Z2868⟩,⟨⟨Z589,(R (R Z5048 u60 60) u124 124),Z589,Z589⟩,⟨Z1389,Z6196,Z1389,Z1389⟩,⟨(R u107 Z2230 107),Z7475,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3262⟩,⟨⟨Z959,Z5339,Z959,Z959⟩,⟨(R u62 Z1528 62),Z6700,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u49 Z2495 49),Z7613,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3546⟩,⟨⟨Z1083,Z5535,Z1083,Z1083⟩,⟨(R u16 Z1639 16),Z7069,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2720 113),Z7769,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u72 Z331 72),(R Z4931 u42 42),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u72 Z1244 72),Z5785,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2044,Z7407,Z2044,Z2044⟩,Z2884⟩,⟨⟨(R u109 Z660 109),(R Z5217 u86 86),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u26 Z1416 26),Z6332,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2270 107),Z7507,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3310⟩,⟨⟨Z992,(R (R Z5387 u60 60) u124 124),Z992,Z992⟩,⟨Z1583,Z6788,Z1583,Z1583⟩,⟨(R u113 Z2521 113),Z7648,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3611⟩,⟨⟨(R Z1121 u6 6),(R Z5561 u102 102),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1669,Z7138,Z1669,Z1669⟩,⟨Z2796,Z7790,Z2796,Z2796⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4302 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1168,(R (R Z5669 u60 60) u124 124),Z1168,Z1168⟩,⟨(R u107 Z1819 107),Z7201,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2835,Z7850,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z434 65),(R Z4971 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1312 26),(R Z5828 u102 102),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u72 Z2082 72),Z7433,(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z776,Z5270,Z776,Z776⟩,⟨Z1468,Z6433,Z1468,Z1468⟩,⟨(R u109 Z2323 109),Z7561,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3388⟩,⟨⟨Z1018,(R (R Z5473 u86 86) u102 102),Z1018,Z1018⟩,⟨Z1607,Z6825,Z1607,Z1607⟩,⟨(R u113 Z2617 113),Z7684,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4376,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1192,(R (R Z5735 u60 60) u124 124),Z1192,Z1192⟩,⟨Z1875,Z7239,Z1875,Z1875⟩,Z2852⟩,⟨⟨(R u107 Z548 107),Z5022,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1328 26),(R (R Z5870 u60 60) u124 124),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R Z2206 u122 122),Z7454,(R Z2206 u122 122),(R Z2206 u122 122)⟩,Z3235⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5306,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1507,Z6552,Z1507,Z1507⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7588,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3496⟩,⟨⟨Z1034,(R (R (R Z5500 u60 60) u86 86) u124 124),Z1034,Z1034⟩,⟨Z1624,Z6856,Z1624,Z1624⟩,⟨(R Z2679 u124 124),Z7736,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3774⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4674 u42 42),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1216,(R Z5768 u42 42),Z1216,Z1216⟩,⟨Z1964,Z7274,Z1964,Z1964⟩,Z2872⟩,⟨⟨Z606,Z5194,Z606,Z606⟩,⟨Z1395,Z6232,Z1395,Z1395⟩,⟨(R u107 Z2235 107),Z7480,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u62 Z3267 62)⟩,⟨⟨Z970,Z5368,Z970,Z970⟩,⟨(R u78 Z1548 78),Z6745,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2508 113),Z7626,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3551⟩,⟨⟨(R (R Z1093 u69 69) u86 86),Z5541,(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R u16 Z1644 16),Z7077,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u62 Z2749 62),Z7775,(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3831⟩⟩,⟨⟨⟨(R u72 Z335 72),Z4940,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1249 u86 86),(R Z5792 u102 102),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2049,Z7413,Z2049,Z2049⟩,Z2888⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z5224,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u26 Z1424 26),Z6348,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2277 107),Z7514,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3314 u126 126)⟩,⟨⟨Z996,Z5399,Z996,Z996⟩,⟨Z1587,Z6796,Z1587,Z1587⟩,⟨(R u113 Z2554 113),Z7654,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3632⟩,⟨⟨Z1151,Z5567,Z1151,Z1151⟩,⟨(R Z1675 u80 80),Z7142,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨Z2810,Z7797,Z2810,Z2810⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4322 u86 86),Z88,Z88⟩,⟨Z1178,(R (R Z5690 u60 60) u124 124),Z1178,Z1178⟩,⟨Z1837,Z7216,Z1837,Z1837⟩,Z2839⟩,⟨⟨Z459,Z4992,Z459,Z459⟩,⟨(R u58 (R u26 Z1316 26) 58),(R (R (R Z5836 u60 60) u102 102) u124 124),(R u58 (R u26 Z1316 26) 58),(R u58 (R u26 Z1316 26) 58)⟩,⟨Z2092,Z7438,Z2092,Z2092⟩,(R u109 Z3147 109)⟩,⟨⟨(R u16 Z796 16),(R (R Z5274 u60 60) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1488,Z6446,Z1488,Z1488⟩,⟨(R u109 Z2327 109),Z7569,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3437⟩,⟨⟨Z1022,(R (R (R Z5478 u60 60) u86 86) u124 124),Z1022,Z1022⟩,⟨Z1611,Z6839,Z1611,Z1611⟩,⟨(R Z2651 u50 50),Z7696,(R Z2651 u50 50),(R Z2651 u50 50)⟩,Z3721⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4470,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1197,(R (R Z5747 u60 60) u124 124),Z1197,Z1197⟩,⟨Z1882,Z7247,Z1882,Z1882⟩,Z2856⟩,⟨⟨(R u107 Z557 107),(R Z5029 u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1369,Z5992,Z1369,Z1369⟩,⟨(R u43 Z2217 43),Z7458,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3241⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z5324 u60 60) u86 86) u124 124),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1515,Z6585,Z1515,Z1515⟩,⟨Z2435,Z7597,Z2435,Z2435⟩,Z3503⟩,⟨⟨Z1038,Z5521,Z1038,Z1038⟩,⟨Z1630,Z6863,Z1630,Z1630⟩,⟨(R u49 Z2688 49),Z7744,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3799⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4700 u60 60) u124 124),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1224 u8 8),Z5773,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2017,Z7289,Z2017,Z2017⟩,Z2876⟩,⟨⟨(R Z614 u80 80),Z5201,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1408,Z6302,Z1408,Z1408⟩,⟨(R u107 Z2239 107),Z7489,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3274⟩,⟨⟨Z983,Z5377,Z983,Z983⟩,⟨Z1574,Z6760,Z1574,Z1574⟩,⟨(R u113 Z2512 113),Z7634,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3579⟩,⟨⟨Z1099,Z5547,Z1099,Z1099⟩,⟨Z1653,Z7091,Z1653,Z1653⟩,⟨(R (R Z2781 u102 102) u126 126),Z7779,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,Z3868⟩⟩,⟨⟨⟨Z346,(R Z4946 u42 42),Z346,Z346⟩,⟨Z1293,(R (R Z5799 u60 60) u124 124),Z1293,Z1293⟩,⟨Z2054,Z7418,Z2054,Z2054⟩,Z2892⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z5247,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1444,Z6366,Z1444,Z1444⟩,⟨(R u45 Z2306 45),Z7527,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3322⟩,⟨⟨Z1000,(R (R Z5409 u60 60) u124 124),Z1000,Z1000⟩,⟨Z1591,Z6802,Z1591,Z1591⟩,⟨(R u49 Z2576 49),Z7659,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3641⟩,⟨⟨Z1155,(R (R (R Z5574 u42 42) u60 60) u124 124),Z1155,Z1155⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7158,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2816,Z7811,Z2816,Z2816⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4336 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1183,(R (R Z5702 u60 60) u124 124),Z1183,Z1183⟩,⟨Z1852,Z7223,Z1852,Z1852⟩,Z2843⟩,⟨⟨(R u78 Z498 78),(R (R Z4999 u60 60) u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u58 (R u26 Z1320 26) 58),(R (R Z5847 u60 60) u124 124),(R u58 (R u26 Z1320 26) 58),(R u58 (R u26 Z1320 26) 58)⟩,⟨(R Z2096 u102 102),Z7445,(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u62 (R u58 Z3169 58) 62)⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z5288 u102 102),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1494,Z6458,Z1494,Z1494⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7573,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3465⟩,⟨⟨Z1026,(R (R (R (R Z5485 u60 60) u86 86) u102 102) u124 124),Z1026,Z1026⟩,⟨Z1615,Z6847,Z1615,Z1615⟩,⟨Z2666,Z7701,Z2666,Z2666⟩,Z3739⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4570,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1201,Z5757,Z1201,Z1201⟩,⟨Z1886,Z7253,Z1886,Z1886⟩,Z2860⟩,⟨⟨(R u16 Z570 16),(R Z5035 u102 102),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1383,Z6174,Z1383,Z1383⟩,⟨(R u107 Z2226 107),Z7467,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3255⟩,⟨⟨Z936,(R Z5332 u102 102),Z936,Z936⟩,⟨Z1519,Z6598,Z1519,Z1519⟩,⟨(R Z2483 u80 80),Z7601,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3519⟩,⟨⟨Z1044,(R (R Z5529 u60 60) u124 124),Z1044,Z1044⟩,⟨Z1634,Z6874,Z1634,Z1634⟩,⟨(R u113 Z2713 113),Z7759,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3821⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4923,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u72 Z1233 72),Z5779,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2023,Z7401,Z2023,Z2023⟩,Z2880⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5205 u60 60) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1412,Z6310,Z1412,Z1412⟩,⟨(R u43 Z2247 43),Z7501,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3284⟩,⟨⟨Z988,(R Z5382 u102 102),Z988,Z988⟩,⟨Z1578,Z6783,Z1578,Z1578⟩,⟨(R u113 Z2516 113),Z7643,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3595⟩,⟨⟨Z1106,Z5554,Z1106,Z1106⟩,⟨Z1660,Z7114,Z1660,Z1660⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z7784,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,Z3878⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(R Z4952 u86 86),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R Z1302 u90 90),(R (R Z5808 u60 60) u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2061,Z7424,Z2061,Z2061⟩,(R u43 Z3018 43)⟩,⟨⟨(R u16 Z727 16),Z5253,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R Z1460 u90 90),Z6406,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2311 45),Z7533,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3352⟩,⟨⟨Z1004,(R Z5420 u86 86),Z1004,Z1004⟩,⟨Z1599,Z6809,Z1599,Z1599⟩,⟨(R u49 Z2591 49),Z7666,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3671⟩,⟨⟨Z1160,Z5580,Z1160,Z1160⟩,⟨(R Z1754 u50 50),Z7189,(R Z1754 u50 50),(R Z1754 u50 50)⟩,⟨Z2820,Z7823,Z2820,Z2820⟩,(R (R Z4242 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26182 ok26182)
