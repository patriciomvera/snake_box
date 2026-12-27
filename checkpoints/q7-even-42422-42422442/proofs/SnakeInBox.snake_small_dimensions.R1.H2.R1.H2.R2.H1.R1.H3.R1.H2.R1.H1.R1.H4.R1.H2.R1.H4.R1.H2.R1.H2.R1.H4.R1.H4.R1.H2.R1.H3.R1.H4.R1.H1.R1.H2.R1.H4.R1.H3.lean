import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s40231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112434676557187077582389300) (lf 950362887816708152) (lf 57349)) (node (lf 1384489) (lf 107212585271320) (lf 9002803834970951778346) (lf 1384489)) (node (lf 864792845495894168) (lf 774706005648179230) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8120901705) (lf 1008918473160097844) (lf 8120901705) (lf 8120901705))) (node (node (lf 40134926082057) (lf 8121098337) (lf 7674638242969750470664) (lf 40134926082057)) (node (lf 8633913991695749628042) (lf 107214866972730) (lf 9003056044246666379320) (lf 8633913991695749628042)) (node (lf 1144019870952112302) (lf 8265096195010743402526) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 1925349) (lf 8265042167208377647162) (lf 1925349) (lf 1925349))) (node (node (lf 1204243) (lf 3162419) (lf 7231970431693979353102) (lf 1204243)) (node (lf 131403384938639) (lf 711652312061558808) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455598217) (lf 9371864816135868874792) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388457) (lf 9371873840927309676616) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671579275) (lf 3514795) (lf 9002776810074652622884) (lf 10671579275)) (node (lf 33538930286613) (lf 8855274908481676066840) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750395977) (lf 1080958476622889004) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735727) (lf 1062965519663857672) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 1204359) (lf 17114783975) (lf 1098994320172548156) (lf 1204359)) (node (lf 57727112224777) (lf 819747502097350696) (lf 8707800044979138199594) (lf 57727112224777)) (node (lf 12550824107) (lf 954849988058710046) (lf 12550824107) (lf 12550824107)) (node (lf 1810643) (lf 131949449314356) (lf 1810643) (lf 1810643))) (node (node (lf 5033287691) (lf 3482023) (lf 8560136001704948105224) (lf 5033287691)) (node (lf 103915460059301) (lf 109964249989192) (lf 9003083068043453907004) (lf 103915460059301)) (node (lf 106115557171377) (lf 774711502937882664) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315726437) (lf 1080966173204283450) (lf 7315726437) (lf 7315726437))) (node (node (lf 10182981059645284720644) (lf 3277113) (lf 8707601874500905631764) (lf 10182981059645284720644)) (node (lf 4362477609) (lf 9371702677753190219800) (lf 4362477609) (lf 4362477609)) (node (lf 15772262603) (lf 783720896652492844) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 8265096220299510841420) (lf 15906726091) (lf 15906726091))) (node (node (lf 4362330137) (lf 3162479) (lf 8560118002699601379364) (lf 4362330137)) (node (lf 11437233557518980268054) (lf 8265042148516679974936) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 132506252353741) (lf 7527136368864564609070) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 1062965520469164052) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1122437) (lf 17114816747) (lf 6272559592575707807752) (lf 1122437)) (node (lf 128104447402121) (lf 1080971124630487086) (lf 7674692308155511570480) (lf 128104447402121)) (node (lf 68723839311917) (lf 7822257243650597011486) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510321749) (lf 900819989085880374) (lf 6510321749) (lf 6510321749))) (node (node (lf 1171471) (lf 3473689) (lf 6272559595874242691086) (lf 1171471)) (node (lf 8707709976289488486564) (lf 116561319788628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8412670172896167502018) (lf 1080956277062271016) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 8855355995265201438784) (lf 15906676901) (lf 15906676901))) (node (node (lf 12282159251) (lf 3227973) (lf 6789203541226405904404) (lf 12282159251)) (node (lf 1080961229026328744) (lf 8264925054926368129048) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14832771277) (lf 1144008871808237612) (lf 14832771277) (lf 14832771277)) (node (lf 110016824881924623630630956) (lf 1008919574282502222) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1351717) (lf 3506553) (lf 6494019617145101828134) (lf 1351717)) (node (lf 1515577) (lf 954846692208443416) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 9371900848231422787630) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 1098994318561935396) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 11208302727) (lf 8523849849) (lf 6789149491433807593480) (lf 11208302727)) (node (lf 8560118009301034107016) (lf 10939727924) (lf 8781478939281100046386) (lf 8560118009301034107016)) (node (lf 12953510063) (lf 8855337962174994251806) (lf 12953510063) (lf 12953510063)) (node (lf 1826975) (lf 9371954895824997842998) (lf 1826975) (lf 1826975))) (node (node (lf 927828394254614662) (lf 3227943) (lf 6494019603950962294798) (lf 927828394254614662)) (node (lf 97318524510351) (lf 13087244408) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729796874309) (lf 8855301938875533361192) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1008911877701107776) (lf 15503777959) (lf 15503777959))) (node (node (lf 119309428007061) (lf 3457359) (lf 6272640672762163413028) (lf 119309428007061)) (node (lf 837769598262853778) (lf 6863008534118911098904) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131405666967695) (lf 8265060173910305767468) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 1144030862041382996) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1368103) (lf 878288798956634136) (lf 7231970444888118886438) (lf 1368103)) (node (lf 66524279119897) (lf 7379454321087469649950) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777863) (lf 100063880069172) (lf 1777863) (lf 1777863)) (node (lf 111830139851395719213236274) (lf 1062965521945559082) (lf 111830139851395719213236274) (lf 111830139851395719213236274))))) (node (node (node (node (lf 90119) (lf 134706416615636) (lf 950367286131720252) (lf 90119)) (node (lf 57727112241189) (lf 864780749256523806) (lf 9002812842170206535722) (lf 57727112241189)) (node (lf 11584825526706189451290) (lf 7527055295275178770462) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14564368585) (lf 1008919572671742004) (lf 14564368585) (lf 14564368585))) (node (node (lf 110512261111943) (lf 14167666970339759226944) (lf 9002803816279254106120) (lf 110512261111943)) (node (lf 59926672416811) (lf 954870336271843392) (lf 8707746011679214305340) (lf 59926672416811)) (node (lf 35738222010417) (lf 8855446048566051340318) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 918836586618650682) (lf 1925351) (lf 1925351))) (node (node (lf 10403094675) (lf 3391797) (lf 8781496933888400261134) (lf 10403094675)) (node (lf 35737416622125) (lf 6420223625954293252120) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311039013001) (lf 8855392010868080934952) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080992019110461608) (lf 8855446071655795523656) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1548443) (lf 3309923) (lf 7674638258362913259556) (lf 1548443)) (node (lf 64325255864341) (lf 7379562404179991855128) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583965261) (lf 1144008871808794668) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762366017742) (lf 1004392886386851854) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 1335435) (lf 8121147497) (lf 1062977069569114216) (lf 1335435)) (node (lf 57728185999369) (lf 954870334661230632) (lf 8781713122063677227050) (lf 57728185999369)) (node (lf 16845856939) (lf 86869740519454) (lf 16845856939) (lf 16845856939)) (node (lf 1827027) (lf 139646433427508) (lf 1827027) (lf 1827027))) (node (node (lf 1663115) (lf 3293449) (lf 7674728314962298044424) (lf 1663115)) (node (lf 130304812884139) (lf 1008918479804039244) (lf 8781713156148537688168) (lf 130304812884139)) (node (lf 1630403) (lf 7084333443002902364200) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1144016568390221882) (lf 7852630117) (lf 7852630117))) (node (node (lf 14295441557) (lf 3440955) (lf 6936723450620822208532) (lf 14295441557)) (node (lf 97318524526761) (lf 6862963498122637312024) (lf 97318524526761) (lf 97318524526761)) (node (lf 1679437) (lf 7822203208151649861676) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 8855446073854818779212) (lf 16040943787) (lf 16040943787))) (node (node (lf 6510092319) (lf 3342703) (lf 7231970443788607258660) (lf 6510092319)) (node (lf 12416639155) (lf 9371846792941266337816) (lf 12416639155) (lf 12416639155)) (node (lf 1080987069898670284) (lf 8855301942174068244526) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856716849) (lf 1004396186398179364) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1220741) (lf 1144052310303654074) (lf 6125057697579801018376) (lf 1220741)) (node (lf 101716168319113) (lf 107214061666350) (lf 9002857881465015205936) (lf 101716168319113)) (node (lf 11658900736126696767532) (lf 837756400431480862) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15101305045) (lf 918834387863830582) (lf 15101305045) (lf 15101305045))) (node (node (lf 5301985295) (lf 3408159) (lf 6272631653468280750094) (lf 5301985295)) (node (lf 61026184060971) (lf 123158389522528) (lf 61026184060971) (lf 61026184060971)) (node (lf 8412670172895966150788) (lf 7084369471799921393704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 7822347334334842257472) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6715326495144419672198) (lf 3375433) (lf 9002812830075578630164) (lf 6715326495144419672198)) (node (lf 1466419) (lf 819738698689445912) (lf 1466419) (lf 1466419)) (node (lf 15906480325) (lf 837764096744439852) (lf 15906480325) (lf 15906480325)) (node (lf 132507057873101) (lf 9372026966613175435342) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 88255274414894044227608610) (lf 3375485) (lf 9002776811174164250662) (lf 88255274414894044227608610)) (node (lf 66524279136309) (lf 1008889887736987672) (lf 66524279136309) (lf 66524279136309)) (node (lf 134705007206597) (lf 9371954891426951331886) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856721) (lf 950362886608748582) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 13355835527) (lf 8523817073) (lf 8707610875103090622472) (lf 13355835527)) (node (lf 90067113590792198824411146) (lf 927848737836482614) (lf 8781496953679609561138) (lf 90067113590792198824411146)) (node (lf 17114341551) (lf 7600977379558972555294) (lf 17114341551) (lf 17114341551)) (node (lf 1013431976714764496) (lf 100063880609846) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7600842271574514024582) (lf 3457321) (lf 9002776797980024717326) (lf 7600842271574514024582)) (node (lf 131403519221927) (lf 6346391613663047041048) (lf 131403519221927) (lf 131403519221927)) (node (lf 99135754527527676485877828) (lf 7527172394363048755240) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642281) (lf 1080969472007602240) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 972878684850667668) (lf 3424597) (lf 8560036937906308562980) (lf 972878684850667668)) (node (lf 8929061901273685835922) (lf 7822239225953552613400) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092566125297862) (lf 9371864818334892130348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110621361578709332567834702) (lf 123153624793184) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 88859811084653856798556166) (lf 878307490654584856) (lf 8781496947082539794470) (lf 88859811084653856798556166)) (node (lf 66524279021593) (lf 756691606870229022) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023635) (lf 102262903357492) (lf 2023635) (lf 2023635)) (node (lf 16846348531) (lf 950362887279837232) (lf 16846348531) (lf 16846348531))))) (node (node (node (node (lf 548875) (lf 134706416615636) (lf 1044951124644003900) (lf 548875)) (node (lf 31338833174537) (lf 954870333990141982) (lf 9002839863767970807850) (lf 31338833174537)) (node (lf 11585104749883086422042) (lf 783713204902936606) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564270233) (lf 1080980466318344244) (lf 14564270233) (lf 14564270233))) (node (node (lf 756688309476966532) (lf 3219847) (lf 6936804508817045258248) (lf 756688309476966532)) (node (lf 33538393350181) (lf 1080971125838446656) (lf 8707800054874742849596) (lf 33538393350181)) (node (lf 532541) (lf 1080950780041494558) (lf 532541) (lf 532541)) (node (lf 1990891) (lf 8265096210403906191418) (lf 1990891) (lf 1990891))) (node (node (lf 7748434236364146507923) (lf 3359031) (lf 8781713106670514438158) (lf 7748434236364146507923)) (node (lf 3288719401) (lf 7084306412609045069848) (lf 3288719401) (lf 3288719401)) (node (lf 7969930299079227113608) (lf 1008898683830009896) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992018976014504) (lf 1080973869785677896) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1810621) (lf 3228009) (lf 6789203550022498926628) (lf 1810621)) (node (lf 64324987297813) (lf 8265006119719660945432) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858317001) (lf 954858784151732270) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372026984762097385646) (lf 1004406080526581774) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 7158066364012550996100) (lf 8121131065) (lf 6272532570977943535624) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 900827139401121836) (lf 6936777509209513541680) (lf 101716168335525)) (node (lf 35738222026805) (lf 7379517371482252951582) (lf 35738222026805) (lf 35738222026805)) (node (lf 1728715) (lf 837769594571014198) (lf 1728715) (lf 1728715))) (node (node (lf 11476885643) (lf 3391763) (lf 8560226073697495678984) (lf 11476885643)) (node (lf 130304007577765) (lf 1144026468625399884) (lf 130304007577765) (lf 130304007577765)) (node (lf 55531042086981) (lf 8855220874082240544808) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 8265042170506912530496) (lf 7852564517) (lf 7852564517))) (node (node (lf 2080579607) (lf 3195197) (lf 6789167512429386874900) (lf 2080579607)) (node (lf 132503030849705) (lf 7600833261072361553944) (lf 132503030849705) (lf 132503030849705)) (node (lf 12249124497688531386436) (lf 783720901484331052) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941613) (lf 1080976068808933452) (lf 1941613) (lf 1941613))) (node (node (lf 303139) (lf 3195253) (lf 8781496945983028166692) (lf 303139)) (node (lf 12416639143) (lf 918817895189413912) (lf 12416639143) (lf 12416639143)) (node (lf 1745107) (lf 900815591307804718) (lf 1745107) (lf 1745107)) (node (lf 7584194641) (lf 1004400584444756004) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 13221666949) (lf 68727329366077) (lf 6936714436824497684488) (lf 13221666949)) (node (lf 128105521225897) (lf 105564055535668) (lf 9003056039848619868208) (lf 128105521225897)) (node (lf 12953559227) (lf 7600923336363444011038) (lf 12953559227) (lf 12953559227)) (node (lf 1810645) (lf 9371873831031705026614) (lf 1810645) (lf 1810645))) (node (node (lf 96217938911371) (lf 3178789) (lf 7674584203072756809742) (lf 96217938911371)) (node (lf 25841409253391) (lf 123158389555296) (lf 25841409253391) (lf 25841409253391)) (node (lf 15503843527) (lf 8264979106917989695528) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 927847084676726848) (lf 7047274535) (lf 7047274535))) (node (node (lf 3825410069) (lf 3375437) (lf 9002839851673342902292) (lf 3825410069)) (node (lf 32439284424723) (lf 918817891967991832) (lf 32439284424723) (lf 32439284424723)) (node (lf 61028331806735) (lf 7822284272944942678060) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057627309) (lf 1008922872817385556) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95119098552453) (lf 3539325) (lf 9002803832771928522790) (lf 95119098552453)) (node (lf 31339772715033) (lf 9372026936926361485336) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834406036) (lf 95665834098734) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587536) (lf 1004399485335765034) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1122313) (lf 8523751489) (lf 6936741458422261956616) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 100066497888310) (lf 9003074055346641010738) (lf 90068884532267569981440010)) (node (lf 17114292407) (lf 918821193724297246) (lf 17114292407) (lf 17114292407)) (node (lf 843877) (lf 7527136375461634375738) (lf 843877) (lf 843877))) (node (node (lf 401423) (lf 3326251) (lf 8707655914397899292686) (lf 401423)) (node (lf 11745452199) (lf 6862900447727854010392) (lf 11745452199) (lf 11745452199)) (node (lf 114912455614661) (lf 8855337967672552390696) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807456308923179341512744) (lf 1144019866925105216) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1269787) (lf 3359063) (lf 6567806592340562624548) (lf 1269787)) (node (lf 64325255864371) (lf 819738703387082776) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092016033906830) (lf 9371873825534146887724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110621361578709332299202606) (lf 1144046255204139120) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 127005338443943) (lf 1008913529116033048) (lf 6567833617236861780010) (lf 127005338443943)) (node (lf 94300641436780481642561560) (lf 6715389548831227346974) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1630359) (lf 1080969471201902644) (lf 1630359) (lf 1630359)) (node (lf 2007157) (lf 1062972119417978928) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1204357) (lf 7986896951) (lf 1062952873400983612) (lf 1204357)) (node (lf 26940786647049) (lf 89620801880094) (lf 8707709972986590625834) (lf 26940786647049)) (node (lf 16845873339) (lf 864777994169122846) (lf 16845873339) (lf 16845873339)) (node (lf 761883) (lf 1080987063388209204) (lf 761883) (lf 761883))) (node (node (lf 900812294652502150) (lf 3293443) (lf 8781478916191355863048) (lf 900812294652502150)) (node (lf 11068532865974057410602) (lf 107215269625920) (lf 8781695117560772362300) (lf 11068532865974057410602)) (node (lf 532529) (lf 1144001175227400222) (lf 532529) (lf 532529)) (node (lf 1990819) (lf 8855446063959214129210) (lf 1990819) (lf 1990819))) (node (node (lf 46732801122309) (lf 3506487) (lf 6567779561946705330196) (lf 46732801122309)) (node (lf 3288703017) (lf 8264898033328603856920) (lf 3288703017) (lf 3288703017)) (node (lf 8560262142083443753096) (lf 9372026945722454507560) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 1144024264971583560) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671579279) (lf 3178861) (lf 8781451909986754379812) (lf 10671579279)) (node (lf 93091568025198314593222676) (lf 9371810764144247308312) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132505178595529) (lf 95665833541678) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211053) (lf 1098956382189281294) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 4630585349) (lf 2056315) (lf 7674485120582419595272) (lf 4630585349)) (node (lf 97318121824393) (lf 927837191689322542) (lf 8707691961886615994416) (lf 97318121824393)) (node (lf 68723570860085) (lf 819742001653530654) (lf 68723570860085) (lf 68723570860085)) (node (lf 1663131) (lf 8265006136212335362102) (lf 1663131) (lf 1663131))) (node (node (lf 1417349) (lf 3293461) (lf 8707908112678497615880) (lf 1417349)) (node (lf 12684992677) (lf 113262784905294) (lf 12684992677) (lf 12684992677)) (node (lf 117111747322053) (lf 864783491727261736) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 9371846814931498893376) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671562903) (lf 3350935) (lf 6789194534027151147028) (lf 10671562903)) (node (lf 132504104607917) (lf 9371720692151699734552) (lf 132504104607917) (lf 132504104607917)) (node (lf 130305886871749) (lf 1008900880973856812) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 1144026463994871884) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1351843) (lf 3375481) (lf 8707908128071660404772) (lf 1351843)) (node (lf 12282388647) (lf 927825094444171288) (lf 12282388647) (lf 12282388647)) (node (lf 1744981) (lf 927837189072076846) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 1004406082002976804) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 4764803079) (lf 17114816759) (lf 8781388844198808289288) (lf 4764803079)) (node (lf 8560118009301034123428) (lf 113262784528436) (lf 6936804531906789441586) (lf 8560118009301034123428)) (node (lf 12953542839) (lf 864777997927317534) (lf 12953542839) (lf 12953542839)) (node (lf 778271) (lf 9371900852629469298742) (lf 778271) (lf 778271))) (node (node (lf 113810124955783) (lf 3309861) (lf 6494001589552452780046) (lf 113810124955783)) (node (lf 11142328842871013457934) (lf 131952335093872) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 57729259987013) (lf 7379562412976084877352) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 954868682172563520) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122774184073) (lf 3490125) (lf 8707709960891962720276) (lf 84122774184073)) (node (lf 92487031319405306755432466) (lf 1080947480969248792) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929432590) (lf 864785694777147436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994218401956012) (lf 1080980467123880020) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1026915284316102818) (lf 3473791) (lf 6936804525309719674918) (lf 1026915284316102818)) (node (lf 35737953542169) (lf 6346436652957855711262) (lf 35737953542169) (lf 35737953542169)) (node (lf 974871) (lf 954863182198259764) (lf 974871) (lf 974871)) (node (lf 1085498367650955440) (lf 1004406082405629994) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 4899020805) (lf 8389599297) (lf 8707628889501600137224) (lf 4899020805)) (node (lf 6862972516324592599178) (lf 927848738104918074) (lf 8707709980683172020280) (lf 6862972516324592599178)) (node (lf 17114259631) (lf 8855364983772758523934) (lf 17114259631) (lf 17114259631)) (node (lf 942183) (lf 8855301948771138011194) (lf 942183) (lf 942183))) (node (node (lf 663561) (lf 3211569) (lf 9002812826777043746830) (lf 663561)) (node (lf 16040452267) (lf 7600770210677578252312) (lf 16040452267) (lf 16040452267)) (node (lf 114912455614601) (lf 8265060171711282511912) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404873) (lf 918844283200045128) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1269907) (lf 3490135) (lf 7674611236765148987428) (lf 1269907)) (node (lf 29140480991253) (lf 7527109335172172431384) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412361) (lf 8855446056262632734764) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735783) (lf 950362884595482632) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8486322024707362447522) (lf 107212585238552) (lf 7674638261661448142890) (lf 8486322024707362447522)) (node (lf 106115288604825) (lf 7822194193255813709854) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973385289) (lf 1080973869248479284) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867093) (lf 1004406082942500914) (lf 68727597867093) (lf 68727597867093)))))) (node (node (node (node (node (lf 90117) (lf 112434528969722038816768052) (lf 1044957721445335096) (lf 90117)) (node (lf 26940786663461) (lf 878297595452440606) (lf 6789203553321033809962) (lf 26940786663461)) (node (lf 105565532782744) (lf 9371720695450234617886) (lf 105565532782744) (lf 105565532782744)) (node (lf 5973286937) (lf 112158239719476) (lf 5973286937) (lf 5973286937))) (node (node (lf 79791760605869319544422404) (lf 8121098305) (lf 8560081958509419560968) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 900825483422728227) (lf 9003074058645175894072) (lf 1417261)) (node (lf 1144019870952046750) (lf 8855392005370522796062) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 1990885) (lf 900822188109135930) (lf 1990885) (lf 1990885))) (node (node (lf 3422724115) (lf 3195187) (lf 7674692289463813898254) (lf 3422724115)) (node (lf 16040452239) (lf 711652312329994264) (lf 16040452239) (lf 16040452239)) (node (lf 128107668906181) (lf 8265069178910537269288) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 954873080219074632) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12550660251) (lf 3162467) (lf 6567833613938326896676) (lf 12550660251)) (node (lf 64325524332597) (lf 837753101628162072) (lf 64325524332597) (lf 64325524332597)) (node (lf 62127843418185) (lf 1080958476891324460) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507191861423) (lf 1098953083654496264) (lf 132507191861423) (lf 132507191861423)))) (node (node (node (lf 1335431) (lf 17114783927) (lf 1099000917242314812) (lf 1335431)) (node (lf 31339370061833) (lf 900827139132686376) (lf 9002947950159027896362) (lf 31339370061833)) (node (lf 12550824091) (lf 1008893184392462366) (lf 12550824091) (lf 12550824091)) (node (lf 1810635) (lf 131949717749812) (lf 1810635) (lf 1810635))) (node (node (lf 1171595) (lf 3514795) (lf 8707709954294892953608) (lf 1171595)) (node (lf 11611234469) (lf 109964250021960) (lf 9002947964452679057476) (lf 11611234469)) (node (lf 106115490054320) (lf 774711503206318120) (lf 106115490054320) (lf 106115490054320)) (node (lf 7852597349) (lf 1080966173472718906) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268876947) (lf 3309881) (lf 9002749779680795328532) (lf 10268876947)) (node (lf 7583703081) (lf 6420241640352802766872) (lf 7583703081) (lf 7583703081)) (node (lf 15772278987) (lf 7379481350381815316524) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 954875279242330188) (lf 15906726059) (lf 15906726059))) (node (node (lf 6509813785) (lf 3211631) (lf 8707691955289546227748) (lf 6509813785)) (node (lf 11437512781245968695334) (lf 8855337958876459368472) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 132506252353737) (lf 7600923345159537033262) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913457) (lf 1098959680724262932) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 10000343173) (lf 17114816699) (lf 6936642379230459625480) (lf 10000343173)) (node (lf 101716705222821) (lf 95668451344430) (lf 8560136023695180660784) (lf 101716705222821)) (node (lf 68723570810925) (lf 8264979101420431556638) (lf 68723570810925) (lf 68723570810925)) (node (lf 6241820749) (lf 900819989354315830) (lf 6241820749) (lf 6241820749))) (node (node (lf 5301723143) (lf 3490073) (lf 6789068429939049660430) (lf 5301723143)) (node (lf 1433647) (lf 1080987066810892384) (lf 1433647) (lf 1433647)) (node (lf 7822338331541218279556) (lf 92367030222888) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 918839885153534016) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671546503) (lf 3260741) (lf 6936777493816350752788) (lf 10671546503)) (node (lf 1080969475564880044) (lf 8855220865286147522584) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15906513101) (lf 8264961094718503436332) (lf 15906513101) (lf 15906513101)) (node (lf 110016382146554406048989228) (lf 1008919574550937678) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 29140078370853) (lf 3539321) (lf 6789167522324991524902) (lf 29140078370853)) (node (lf 35737953558581) (lf 9371900836136794882072) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974708232082422267924) (lf 8855446057362144362542) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192074449) (lf 1099000915631702052) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 13355786375) (lf 8523849841) (lf 6936723444023752441864) (lf 13355786375)) (node (lf 1400875) (lf 13087211572) (lf 9002839868166017318962) (lf 1400875)) (node (lf 12953510047) (lf 900806794946347038) (lf 12953510047) (lf 12953510047)) (node (lf 1843297) (lf 1080963974181027894) (lf 1843297) (lf 1843297))) (node (node (lf 927837190347636870) (lf 3260711) (lf 6567806580245934718990) (lf 927837190347636870)) (node (lf 131403519221931) (lf 139651063988344) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535120437257) (lf 864783495485456424) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 1008911877969543232) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 119309428007049) (lf 3490127) (lf 6494001601647080685604) (lf 119309428007049)) (node (lf 1089973376620322978) (lf 7084369463003828371480) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 113813078204559) (lf 8855355984270085161004) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574767) (lf 1080987063925211232) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30239724216359) (lf 89620398637080) (lf 7674692302657953431590) (lf 30239724216359)) (node (lf 35737953443865) (lf 7600815249972386922526) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023641) (lf 1144014369366392884) (lf 2023641) (lf 2023641)) (node (lf 16577896691) (lf 1062972119015325738) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 155655) (lf 16443654372) (lf 1004410481660166204) (lf 155655)) (node (lf 31339370061863) (lf 878307491057238046) (lf 6936804527508742930474) (lf 31339370061863)) (node (lf 11585104750433446281258) (lf 7822203200455068467230) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14564368537) (lf 113257751363636) (lf 14564368537) (lf 14564368537))) (node (node (lf 92919001325701) (lf 14167666970339222224960) (lf 6936777487219280986120) (lf 92919001325701)) (node (lf 33538124898341) (lf 1008911880586788928) (lf 8781532987974186729532) (lf 33538124898341)) (node (lf 4362575929) (lf 1008893186003435550) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 918836586887086138) (lf 1990887) (lf 1990887))) (node (node (lf 12013707411) (lf 3424565) (lf 9002857862773317533710) (lf 12013707411)) (node (lf 3288719405) (lf 756688303771942936) (lf 3288719405) (lf 3288719405)) (node (lf 128107132035209) (lf 954855488033030184) (lf 128107132035209) (lf 128107132035209)) (node (lf 8855486620552901755048) (lf 1008916275747618888) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1548437) (lf 3342691) (lf 8560081973902582349860) (lf 1548437)) (node (lf 33538661720085) (lf 7527136356769936703512) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510223433) (lf 1144008871808827436) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762366017710) (lf 950352989393338382) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 1597579) (lf 66528440295481) (lf 1099008065611399276) (lf 1597579)) (node (lf 89464347826477860678582280) (lf 1008898686447255592) (lf 9003074050948594499626) (lf 89464347826477860678582280)) (node (lf 138001260109995) (lf 1144001175226843166) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827019) (lf 139646433460276) (lf 1827019) (lf 1827019))) (node (node (lf 10403045515) (lf 3326217) (lf 8560172030501967134728) (lf 10403045515)) (node (lf 15906218155) (lf 1080976073842098252) (lf 9003074085033454960744) (lf 15906218155)) (node (lf 1663171) (lf 7379481348182792060968) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 7527172407557188288576) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108257235077) (lf 3506491) (lf 9002758786880050085908) (lf 117108257235077)) (node (lf 106114751783085) (lf 7084324427007554584600) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162629) (lf 8264925065921484406828) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 1008918474770874444) (lf 16846250155) (lf 16846250155))) (node (node (lf 532505) (lf 3482023) (lf 7674692301558441803812) (lf 532505)) (node (lf 101717107957927) (lf 7822338305145354944536) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898670280) (lf 864786794020339758) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7584194665) (lf 950356289404665892) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1351813) (lf 8389566573) (lf 6272631650169745866760) (lf 1351813)) (node (lf 128105521160357) (lf 1144021519413788718) (lf 8707800048277673082928) (lf 128105521160357)) (node (lf 11658900734477227950124) (lf 9371783745845017919518) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15101305037) (lf 9371864823832450269238) (lf 15101305037) (lf 15101305037))) (node (node (lf 25840603750411) (lf 3440927) (lf 6493992582353198022670) (lf 25840603750411)) (node (lf 26941189316623) (lf 123153624596515) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302198343) (lf 8264961092519480180776) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 8265069192104676802624) (lf 1892455) (lf 1892455))) (node (node (lf 1253401) (lf 3408201) (lf 6936804515414115024916) (lf 1253401)) (node (lf 32439284441139) (lf 837753097467363352) (lf 32439284441139) (lf 32439284441139)) (node (lf 15906611405) (lf 7379562415175108132908) (lf 15906611405) (lf 15906611405)) (node (lf 132507057873069) (lf 113258020143182) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 88255274378863047984037892) (lf 3416479) (lf 6567833615037838524454) (lf 88255274378863047984037892)) (node (lf 35737953558569) (lf 9371954879332323426328) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470204565) (lf 1080959576134516782) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 1004406082137194534) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 11208417415) (lf 8523817057) (lf 8781397851398063046664) (lf 11208417415)) (node (lf 90068884532267570048622626) (lf 1008906383028650038) (lf 9002857882564526833714) (lf 90068884532267570048622626)) (node (lf 17114341535) (lf 7822338308443889827870) (lf 17114341535) (lf 17114341535)) (node (lf 123709958095064) (lf 1144014369366933558) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 122889) (lf 3162411) (lf 6567833601843698991118) (lf 122889)) (node (lf 11879702671) (lf 6420178589958019465240) (lf 11879702671) (lf 11879702671)) (node (lf 99135164195684672269221896) (lf 7600959370658021179432) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 9372026958916594040896) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7969822186296669536392) (lf 3473749) (lf 8707610890496253411364) (lf 7969822186296669536392)) (node (lf 33538930286643) (lf 8264961083723387158552) (lf 33538930286643) (lf 33538930286643)) (node (lf 8191291231262545068174) (lf 8855364991469339918380) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110621361578709332567834670) (lf 1144037459111116896) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 88859811120682653817520134) (lf 900827138058944536) (lf 9002857875967457067046) (lf 88859811120682653817520134)) (node (lf 94298575369917379513745432) (lf 756691607138664478) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728663) (lf 900825483422728244) (lf 1728663) (lf 1728663)) (node (lf 16577880243) (lf 1004406082808283184) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443539668) (lf 1044957721713770556) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 1008913529518686238) (lf 7231970447087142141994) (lf 57728185999399)) (node (lf 12685107379) (lf 9371729702649489375262) (lf 12685107379) (lf 12685107379)) (node (lf 1008925627771322520) (lf 116556286296116) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 900803497552822404) (lf 3227907) (lf 7674674271766769500168) (lf 900803497552822404)) (node (lf 59926672416805) (lf 105564055994432) (lf 8781587031169715273788) (lf 59926672416805)) (node (lf 4362543153) (lf 1080950780309930014) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 954865383637680186) (lf 1925315) (lf 1925315))) (node (node (lf 1220629) (lf 3408183) (lf 9003074035555431710734) (lf 1220629)) (node (lf 4362477615) (lf 7527028270378879615000) (lf 4362477615) (lf 4362477615)) (node (lf 8560226109437932765320) (lf 9371954888128416448552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 1080973870054113352) (lf 1925227) (lf 1925227))) (node (node (lf 120958896783508) (lf 3260777) (lf 6936777502612443775012) (lf 120958896783508)) (node (lf 93091568025198314593337380) (lf 8855301930079440338968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085573325) (lf 1008901980485484590) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372022478413690945710) (lf 1062965520066510862) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 1089541) (lf 66528306077753) (lf 6493893499862860808200) (lf 1089541)) (node (lf 92919941079177) (lf 927848737165393964) (lf 8707664940288851722288) (lf 92919941079177)) (node (lf 35738222026797) (lf 7822239229252087496734) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056403) (lf 7379562420672666271798) (lf 2056403) (lf 2056403))) (node (node (lf 13624500363) (lf 3178773) (lf 8707800026287440527368) (lf 13624500363)) (node (lf 12685025453) (lf 954876383787122766) (lf 12685025453) (lf 12685025453)) (node (lf 97926681079912863791333380) (lf 783718702192640040) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 8855337980866691924032) (lf 6778560549) (lf 6778560549))) (node (node (lf 3691192343) (lf 3244349) (lf 8707628896098669903892) (lf 3691192343)) (node (lf 132504104607919) (lf 8855211858086892765208) (lf 132504104607919) (lf 132504104607919)) (node (lf 12249124504285802504266) (lf 9371729710346070769708) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68726792478797) (lf 1080976069077368908) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 319523) (lf 3277173) (lf 9002857874867945439268) (lf 319523)) (node (lf 16577405111) (lf 9371864807339775852568) (lf 16577405111) (lf 16577405111)) (node (lf 1728707) (lf 8855355985369596788782) (lf 1728707) (lf 1728707)) (node (lf 7584194609) (lf 950360687451242532) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 13221798021) (lf 114852565098911132447113276) (lf 7674584199774221926408) (lf 13221798021)) (node (lf 128104984289417) (lf 107215269134388) (lf 8781713125362212110384) (lf 128104984289417)) (node (lf 12685107373) (lf 7822284265248361283614) (lf 12685107373) (lf 12685107373)) (node (lf 1810637) (lf 8265096208204882935862) (lf 1810637) (lf 1810637))) (node (node (lf 113810124955787) (lf 3195173) (lf 8707601871202370748430) (lf 113810124955787)) (node (lf 61026049810471) (lf 1144037461594194016) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893165191) (lf 8855274917277769089064) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 9371873836529263165504) (lf 7449927719) (lf 7449927719))) (node (node (lf 31337759285257) (lf 3391821) (lf 7231970434992514236436) (lf 31337759285257)) (node (lf 63225878470707) (lf 927825091356950552) (lf 63225878470707) (lf 63225878470707)) (node (lf 100949364644900102929465414) (lf 8265006130714777223212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152652) (lf 1008922873085821012) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 125905692598437) (lf 3359103) (lf 6789203551122010554406) (lf 125905692598437)) (node (lf 66524279136297) (lf 83571206193176) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002017000365523092) (lf 1144009971320422446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587504) (lf 950357389318963242) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1677795335) (lf 8523620417) (lf 7231889363602151653384) (lf 1677795335)) (node (lf 102816082665643) (lf 107214598537270) (lf 7231970454783723536440) (lf 102816082665643)) (node (lf 12550791327) (lf 9371864810638310735902) (lf 12550791327) (lf 12550791327)) (node (lf 876645) (lf 7600923351756606799930) (lf 876645) (lf 876645))) (node (node (lf 663567) (lf 3391789) (lf 9002803819577788989454) (lf 663567)) (node (lf 96218744414351) (lf 7084261376612771282968) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147973) (lf 900812292504485928) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751456828358694338600) (lf 7600977402648716738632) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3959676955) (lf 3408215) (lf 6789167521225479897124) (lf 3959676955)) (node (lf 33538661834789) (lf 9371765728147973521432) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712209) (lf 8855392013067104190508) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 1144046255204171888) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 100616656707719) (lf 1080971123154092056) (lf 6789194546121779052586) (lf 100616656707719)) (node (lf 106115288719529) (lf 7379472335485979164702) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023575) (lf 105561169854516) (lf 2023575) (lf 2023575)) (node (lf 66528306159701) (lf 1098994319367241776) (lf 66528306159701) (lf 66528306159701))))) (node (node (node (node (lf 1335429) (lf 8523800631) (lf 1062972120223285308) (lf 1335429)) (node (lf 57727649128485) (lf 107212987924510) (lf 8781496949281563050026) (lf 57727649128485)) (node (lf 103916399648939) (lf 900806791724957726) (lf 103916399648939) (lf 103916399648939)) (node (lf 680011) (lf 123153356161076) (lf 680011) (lf 680011))) (node (node (lf 900812294652502148) (lf 3318163) (lf 9002839845076273135624) (lf 900812294652502148)) (node (lf 97318390292645) (lf 1144021520621748288) (lf 9003056046445689634876) (lf 97318390292645)) (node (lf 12953559225) (lf 1144001175227432990) (lf 12953559225) (lf 12953559225)) (node (lf 1597603) (lf 1008908579166224442) (lf 1597603) (lf 1597603))) (node (node (lf 10182836929063844724740) (lf 3522871) (lf 6789140490831622602772) (lf 10182836929063844724740)) (node (lf 4362477613) (lf 8855193843688383250456) (lf 4362477613) (lf 4362477613)) (node (lf 5302231115) (lf 92367299215400) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 1144024264971616328) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671546511) (lf 3195245) (lf 9002812838871671652388) (lf 10671546511)) (node (lf 1499191) (lf 7527172385566955733016) (lf 1499191) (lf 1499191)) (node (lf 132506252353743) (lf 8264961095818015064110) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946257) (lf 950352989795991572) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 2483200005) (lf 8389615675) (lf 8559928836122088685576) (lf 2483200005)) (node (lf 128104984289447) (lf 927848737299611694) (lf 8781478938181588418608) (lf 128104984289447)) (node (lf 68723570860077) (lf 819742001921966110) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056347) (lf 8855301946572114755638) (lf 2056347) (lf 2056347))) (node (node (lf 1679493) (lf 3375385) (lf 8781695088973470040072) (lf 1679493)) (node (lf 130304812884133) (lf 1144027568137027662) (lf 130304812884133) (lf 130304812884133)) (node (lf 125907840344261) (lf 900812289283096616) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 7600977398250670227520) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268893319) (lf 3547567) (lf 6936768486617095995412) (lf 10268893319)) (node (lf 132504104607913) (lf 783709901536215064) (lf 132504104607913) (lf 132504104607913)) (node (lf 13758980293) (lf 1080958476085526572) (lf 13758980293) (lf 13758980293)) (node (lf 62129722466349) (lf 954876379022393422) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1368227) (lf 3408249) (lf 8781695104366632828964) (lf 1368227)) (node (lf 135801968418983) (lf 8265096191712208519192) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 9371873826633658515502) (lf 64327135043605) (lf 64327135043605)) (node (lf 7583965233) (lf 1044957720103157796) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 2617368583) (lf 17114816751) (lf 9002749773083725561864) (lf 2617368583)) (node (lf 8560081976655523119240) (lf 116561319460916) (lf 7674674294856513683506) (lf 8560081976655523119240)) (node (lf 12953542831) (lf 864777998195752990) (lf 12953542831) (lf 12953542831)) (node (lf 1843423) (lf 8855446061760190873654) (lf 1843423) (lf 1843423))) (node (node (lf 113811198697607) (lf 3326245) (lf 6936723447322287325198) (lf 113811198697607)) (node (lf 11142328842871013425166) (lf 131954482577520) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 40136939708425) (lf 7527136365566029725736) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 954868682440998976) (lf 15638257831) (lf 15638257831))) (node (node (lf 101715094462613) (lf 3359055) (lf 8781496937186935144468) (lf 101715094462613)) (node (lf 133603213631667) (lf 83570937200664) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405666967755) (lf 900814491527741484) (lf 131405666967755) (lf 131405666967755)) (node (lf 1067481769849749676) (lf 9372026969911710318676) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 8412490009117514285188) (lf 3211649) (lf 8560118003799113007142) (lf 8412490009117514285188)) (node (lf 66524816023605) (lf 6420223629252828135454) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038938879508502) (lf 1008906378532012084) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085497268139327664) (lf 950367284923760682) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 2751668233) (lf 8389533793) (lf 9002776794681489833992) (lf 2751668233)) (node (lf 8633913991695816810658) (lf 1008913531397734458) (lf 8781496956978144444472) (lf 8633913991695816810658)) (node (lf 17114259615) (lf 927828392710619166) (lf 17114259615) (lf 17114259615)) (node (lf 942187) (lf 864793391090106426) (lf 942187) (lf 942187))) (node (node (lf 5436219401) (lf 3244337) (lf 6936804512115580141582) (lf 5436219401)) (node (lf 131403384971407) (lf 7822131139562495524888) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147913) (lf 8855355982071061905448) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 918844283468480584) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1269899) (lf 3359067) (lf 8560054952304818077732) (lf 1269899)) (node (lf 64324987412517) (lf 7600896311467144855576) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465225) (lf 1008900882584829996) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058063) (lf 1004406080123928584) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 8486285992611741450374) (lf 83571205496856) (lf 8560081977201117233194) (lf 8486285992611741450374)) (node (lf 105565532897448) (lf 8264916051025648255006) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120901717) (lf 109959216431156) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867061) (lf 1098994319501459506) (lf 68727597867061) (lf 68727597867061)))))) (node (node (node (node (node (lf 155653) (lf 112434676543674628493180980) (lf 1062965522885083192) (lf 155653)) (node (lf 31338833174565) (lf 89620801290270) (lf 6936777505910978658346) (lf 31338833174565)) (node (lf 1531963) (lf 783713200071098398) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 112158508154932) (lf 8120901657) (lf 8120901657))) (node (node (lf 92919001325703) (lf 8120967233) (lf 8707655911099364409352) (lf 92919001325703)) (node (lf 26941055131685) (lf 900825483422752832) (lf 7674728343549600366652) (lf 26941055131685)) (node (lf 1144016572148727966) (lf 954849990474891294) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 1876163) (lf 900822188377571386) (lf 1876163) (lf 1876163))) (node (node (lf 82814444134824463330082835) (lf 3227955) (lf 8560136005003482988558) (lf 82814444134824463330082835)) (node (lf 8781442908838841073806) (lf 9371657641756916432920) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595131529) (lf 927833890268758056) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 954873080487510088) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12550627475) (lf 3195235) (lf 6789194542823244169252) (lf 12550627475)) (node (lf 31339638464533) (lf 837753101896597528) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 9372026947921477763116) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452495) (lf 950340894765252622) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 1597575) (lf 16577781943) (lf 1062965523690389572) (lf 1597575)) (node (lf 57728186064937) (lf 918841537642201128) (lf 8707908131370195288106) (lf 57728186064937)) (node (lf 16845856947) (lf 1080950779504132126) (lf 16845856947) (lf 16845856947)) (node (lf 2056413) (lf 1144046255204073524) (lf 2056413) (lf 2056413))) (node (node (lf 1269899) (lf 3547567) (lf 8781496930589865377800) (lf 1269899)) (node (lf 130303739125925) (lf 927853686511222860) (lf 9003056050843736145988) (lf 130303739125925)) (node (lf 565315) (lf 9371720700947792756776) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 102262903865402) (lf 7047258181) (lf 7047258181))) (node (node (lf 14295408787) (lf 3359035) (lf 6494001592850987663380) (lf 14295408787)) (node (lf 7583834161) (lf 774702702281457688) (lf 7583834161) (lf 7583834161)) (node (lf 13893197963) (lf 7527055302971760164908) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 954875279510765644) (lf 16846282987) (lf 16846282987))) (node (node (lf 532511) (lf 3244399) (lf 8781478931584518651940) (lf 532511)) (node (lf 11437512781245968695318) (lf 900803496411463704) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1008921229322191048) (lf 7822284274044454305838) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7584211025) (lf 1004393987374891044) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 11074084997) (lf 16846315707) (lf 7674512142180183867400) (lf 11074084997)) (node (lf 97318121808009) (lf 107214061633582) (lf 8707709976285125509168) (lf 97318121808009)) (node (lf 11658630518499585720364) (lf 8855274911780210950174) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 8389369941) (lf 9371846809433940754486) (lf 8389369941) (lf 8389369941))) (node (node (lf 3154370575) (lf 3522841) (lf 6936642382528994508814) (lf 3154370575)) (node (lf 26941189349415) (lf 1080987068958376032) (lf 26941189349415) (lf 26941189349415)) (node (lf 8412634141899923931268) (lf 92367298658344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 918839885421969472) (lf 16443547813) (lf 16443547813))) (node (node (lf 12282224791) (lf 3293509) (lf 7674647256766074994708) (lf 12282224791)) (node (lf 1080969475564880040) (lf 783709906099617816) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 130306960629957) (lf 819749698234925100) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630434348) (lf 1080977168320561230) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 55528894308389) (lf 3187075) (lf 6936741474914936373286) (lf 55528894308389)) (node (lf 31339772813353) (lf 8855446045267516456984) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704738771141) (lf 1008901982096457774) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192074417) (lf 950352991003951142) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 10134610055) (lf 8523849825) (lf 7674593206973476683784) (lf 10134610055)) (node (lf 32438747504683) (lf 10939760692) (lf 8560136024794692288562) (lf 32438747504683)) (node (lf 17114341559) (lf 900806795214782494) (lf 17114341559) (lf 17114341559)) (node (lf 794705) (lf 1080963974449463350) (lf 794705) (lf 794705))) (node (node (lf 927837191354310794) (lf 3309863) (lf 6936741461720796839950) (lf 927837191354310794)) (node (lf 11879702695) (lf 139651063988348) (lf 11879702695) (lf 11879702695)) (node (lf 57729259970569) (lf 864783495753891880) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 9371954901322555981888) (lf 1908841) (lf 1908841))) (node (node (lf 828746454143238280) (lf 3375445) (lf 6789149506826970382372) (lf 828746454143238280)) (node (lf 1089971177395601554) (lf 7527091320773662916632) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405532717199) (lf 918828890037256236) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856700463) (lf 1080987064193646688) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 88858040197222780681601030) (lf 878304192119652376) (lf 8560136018197622521894) (lf 88858040197222780681601030)) (node (lf 66524816023593) (lf 8264898036627138740254) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777815) (lf 864793387331960884) (lf 1777815) (lf 1777815)) (node (lf 16846332147) (lf 1071972721200316458) (lf 16846332147) (lf 16846332147))))) (node (node (node (node (lf 548871) (lf 16443654356) (lf 950373883201585212) (lf 548871)) (node (lf 26940786663433) (lf 900827138461597726) (lf 8560118005998136262698) (lf 26940786663433)) (node (lf 11585104750433446281242) (lf 8264925058224903012382) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15101272265) (lf 113258019799092) (lf 15101272265) (lf 15101272265))) (node (node (lf 110512261111941) (lf 3162371) (lf 7674647250169005228040) (lf 110512261111941)) (node (lf 59926403964965) (lf 1008913531800387648) (lf 9002893916859104002108) (lf 59926403964965)) (node (lf 4362575929) (lf 1008893186271871006) (lf 4362575929) (lf 4362575929)) (node (lf 1892547) (lf 9371864826031473524794) (lf 1892547) (lf 1892547))) (node (node (lf 12013723795) (lf 3506485) (lf 9002947934765865107470) (lf 12013723795)) (node (lf 62125695688749) (lf 6715371531134182948888) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107668906121) (lf 8855446054063609479208) (lf 128107668906121) (lf 128107668906121)) (node (lf 1049465172316979368) (lf 1008916276016054344) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1810581) (lf 3178857) (lf 8707655926492527198244) (lf 1810581)) (node (lf 64325524299813) (lf 7600923333064909127704) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965257) (lf 819750793317351470) (lf 7583965257) (lf 7583965257)) (node (lf 8855513644349823500462) (lf 950356287928270862) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 1335443) (lf 8121131113) (lf 1099008066416705644) (lf 1335443)) (node (lf 89464347826477860678565896) (lf 107213659013160) (lf 9003083058147849257002) (lf 89464347826477860678565896)) (node (lf 9224218816401005428890) (lf 6863008537417445982238) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056415) (lf 7084387493895012302902) (lf 2056415) (lf 2056415))) (node (node (lf 11476787339) (lf 3162383) (lf 8781532959386884407304) (lf 11476787339)) (node (lf 103915728511141) (lf 112163273244748) (lf 9003083092232709718120) (lf 103915728511141)) (node (lf 1613893) (lf 7600842277067709333544) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 7600959383852160712768) (lf 7315693605) (lf 7315693605))) (node (node (lf 14295408773) (lf 3522875) (lf 6494019607249497178132) (lf 14295408773)) (node (lf 132503030849709) (lf 7379472332187444281368) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344827939109294114947140) (lf 8855220876281263800364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 1008918475039309900) (lf 15772246187) (lf 15772246187))) (node (node (lf 794649) (lf 3391859) (lf 8560136017098110894116) (lf 794649)) (node (lf 101717107957911) (lf 8855355973274968883224) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080987069898653896) (lf 864786794288775214) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 1004399484933111844) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1613957) (lf 8389566525) (lf 6493992579054663139336) (lf 1613957)) (node (lf 128104447385737) (lf 100066497314868) (lf 8707908134668730171440) (lf 128104447385737)) (node (lf 11658900736126696718380) (lf 7379562407478526738462) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1843421) (lf 927841586850152502) (lf 1843421) (lf 1843421))) (node (node (lf 43433863667727) (lf 3473695) (lf 6789140487533087719438) (lf 43433863667727)) (node (lf 61026184060967) (lf 123156242071648) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893181639) (lf 819747499211669544) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 8855365002464456196160) (lf 7449944167) (lf 7449944167))) (node (node (lf 1677910037) (lf 3424585) (lf 7674674278363839266836) (lf 1677910037)) (node (lf 63225610018867) (lf 864774695634239512) (lf 63225610018867) (lf 63225610018867)) (node (lf 8707854109071898132676) (lf 7527136367765052981292) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 1144027563506499662) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 88255274414891845003001860) (lf 3441021) (lf 6936768496512700645414) (lf 88255274414891845003001860)) (node (lf 35737953558553) (lf 1080947481506611224) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406084) (lf 1080959576402952238) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057660081) (lf 1044957720237375526) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 13356032135) (lf 8523817025) (lf 6494019600652427411464) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 1008913531129298998) (lf 9002893911361545863218) (lf 90068884478223274941366282)) (node (lf 12550856879) (lf 8855355976573503766558) (lf 12550856879) (lf 12550856879)) (node (lf 123709958095056) (lf 1144014369366966326) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 3288457225) (lf 3195179) (lf 6789194530728616263694) (lf 3288457225)) (node (lf 16040468655) (lf 711652307498156056) (lf 16040468655) (lf 16040468655)) (node (lf 99135754527527676485877768) (lf 7822320299542938452008) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 105561438748736) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 972878684850667656) (lf 3490133) (lf 8781397866791225835556) (lf 972878684850667656)) (node (lf 31339638579237) (lf 8855256894083166552088) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125297806) (lf 927836089292013612) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110620845065368920025317422) (lf 1144037459111149664) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 88859811120685952352403462) (lf 927848735823216664) (lf 8781695105466144456742) (lf 88859811120685952352403462)) (node (lf 94300641436780481776877608) (lf 9371702681051725103134) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1826967) (lf 954868679756480564) (lf 1826967) (lf 1826967)) (node (lf 16846315699) (lf 950367285326413872) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 1106053) (lf 8523817079) (lf 1062952873400885308) (lf 1106053)) (node (lf 57727112241161) (lf 1080971123556745246) (lf 7674692304856976687146) (lf 57727112241161)) (node (lf 12685107371) (lf 819741997224329246) (lf 12685107371) (lf 12685107371)) (node (lf 778333) (lf 116556554731572) (lf 778333) (lf 778333))) (node (node (lf 900812293645844612) (lf 3252619) (lf 8560117987306438590472) (lf 900812293645844612)) (node (lf 59927477755949) (lf 107215269593152) (lf 9002947960054632546364) (lf 59927477755949)) (node (lf 4362543153) (lf 9372026940224896368670) (lf 4362543153) (lf 4362543153)) (node (lf 1925283) (lf 954865383906115642) (lf 1925283) (lf 1925283))) (node (node (lf 46732801122323) (lf 3424567) (lf 6272631656766815633428) (lf 46732801122323)) (node (lf 62126769446959) (lf 7600815246673852039192) (lf 62126769446959) (lf 62126769446959)) (node (lf 8560262138234951729288) (lf 1080956277599633448) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 9372026963314640552008) (lf 7449976939) (lf 7449976939))) (node (node (lf 1302559) (lf 3309929) (lf 7674647265562168016932) (lf 1302559)) (node (lf 93091568025198314593337364) (lf 864774699392434200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595533) (lf 1080959575597154350) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 1062972117136277518) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1409359877) (lf 8121032761) (lf 6789041405042750504968) (lf 1409359877)) (node (lf 128104447402149) (lf 95668450787374) (lf 9002812845468741419056) (lf 128104447402149)) (node (lf 68723839311931) (lf 8264961087021922041886) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728667) (lf 7527136373262611120182) (lf 1728667) (lf 1728667))) (node (node (lf 1417355) (lf 3195157) (lf 8781587002582412951560) (lf 1417355)) (node (lf 130304812916909) (lf 1008919579315667022) (lf 130304812916909) (lf 130304812916909)) (node (lf 97926681115941660810297348) (lf 783718702461075496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 900825486644019264) (lf 15906709733) (lf 15906709733))) (node (node (lf 3691241495) (lf 3277117) (lf 9002776801278559600660) (lf 3691241495)) (node (lf 106114751766697) (lf 774702706844860440) (lf 106114751766697) (lf 106114751766697)) (node (lf 12249124504285802504260) (lf 864785690750517292) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129722662989) (lf 112158508515404) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 352291) (lf 3309941) (lf 8707800041680603316260) (lf 352291)) (node (lf 101717107859607) (lf 7822347312344609701912) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990867) (lf 8265069182209072152622) (lf 1990867) (lf 1990867)) (node (lf 7584161873) (lf 1004403882979688484) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1105927) (lf 2089087) (lf 8560027915313891016712) (lf 1105927)) (node (lf 128105521160329) (lf 109962102112308) (lf 9003074054247129382960) (lf 128105521160329)) (node (lf 12953559213) (lf 8265006123018195828766) (lf 12953559213) (lf 12953559213)) (node (lf 778319) (lf 954863184614424630) (lf 778319) (lf 778319))) (node (node (lf 113811198697611) (lf 3227941) (lf 9002749776382260445198) (lf 113811198697611)) (node (lf 61026049810447) (lf 1144037463741677664) (lf 61026049810447) (lf 61026049810447)) (node (lf 8486430125394151096454) (lf 837761897721184296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 8265096213702441074752) (lf 16040927463) (lf 16040927463))) (node (node (lf 3825410057) (lf 3440973) (lf 7674692292762348781588) (lf 3825410057)) (node (lf 92484965266054652776169490) (lf 954846689523826712) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100948774286038799349235726) (lf 8855301941074556616748) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152620) (lf 9371954912317672259668) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 125905424130181) (lf 3383707) (lf 6936777503711955402790) (lf 125905424130181)) (node (lf 66524279136281) (lf 1143997876692516888) (lf 66524279136281) (lf 66524279136281)) (node (lf 778329) (lf 1144009971320455214) (lf 778329) (lf 778329)) (node (lf 8892402629997261095088) (lf 950360687853895722) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 4899020807) (lf 8389599345) (lf 7674611221371986198536) (lf 4899020807)) (node (lf 129205167038635) (lf 864793393975787578) (lf 7674692312553558081592) (lf 129205167038635)) (node (lf 17114292399) (lf 7822347315643144585246) (lf 17114292399) (lf 17114292399)) (node (lf 942181) (lf 7822284280641524072506) (lf 942181) (lf 942181))) (node (node (lf 5436219407) (lf 3457327) (lf 6789203537927871021070) (lf 5436219407)) (node (lf 131403384971431) (lf 7379409281792660979736) (lf 131403384971431) (lf 131403384971431)) (node (lf 110514274869385) (lf 900812292772921384) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487591464) (lf 8265060189303468556360) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3959644171) (lf 3424599) (lf 6936741473815424745508) (lf 3959644171)) (node (lf 33538661834773) (lf 7084387477402337886232) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523156041) (lf 954857687324721196) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090831) (lf 139646433460344) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 127005875314855) (lf 83570937061400) (lf 6936768498711723900970) (lf 127005875314855)) (node (lf 106115288719513) (lf 7527046288075924013086) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002143725928598) (lf 105561438289972) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329415221) (lf 1099000916437008432) (lf 68727329415221) (lf 68727329415221))))) (node (node (node (node (lf 1597573) (lf 7986798647) (lf 1071972722408276028) (lf 1597573)) (node (lf 31338833158153) (lf 1144021518340046878) (lf 9002857878166480322602) (lf 31338833158153)) (node (lf 103916399648923) (lf 918821190502875166) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007643) (lf 123153624596532) (lf 1007643) (lf 1007643))) (node (node (lf 1138699) (lf 3326211) (lf 7231970428395444469768) (lf 1138699)) (node (lf 11879686315) (lf 927851487487967304) (lf 8781713131959281877052) (lf 11879686315)) (node (lf 12953559217) (lf 7084324435803647606824) (lf 12953559217) (lf 12953559217)) (node (lf 8929278100447367282850) (lf 1008908579434659898) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83418980840614172431630340) (lf 3178809) (lf 6936714443421567451156) (lf 83418980840614172431630340)) (node (lf 62126769446957) (lf 756688308335345688) (lf 62126769446957) (lf 62126769446957)) (node (lf 5167996939) (lf 1144006672785539112) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 8265069198701746569292) (lf 16040960235) (lf 16040960235))) (node (node (lf 999886538786652302) (lf 3244397) (lf 6936804524210208047140) (lf 999886538786652302)) (node (lf 31339772796967) (lf 7600959361861928157208) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556937) (lf 8264979110216524578862) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946225) (lf 950356288330924052) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 4630683653) (lf 8523833403) (lf 8707502788712033533960) (lf 4630683653)) (node (lf 101716168335497) (lf 1008901984982138926) (lf 9002839867066505691184) (lf 101716168335497)) (node (lf 35738221977645) (lf 7084387480700872769566) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956932425629850) (lf 864791192066850870) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1679533) (lf 3408153) (lf 9003056017858387312648) (lf 1679533)) (node (lf 15906218149) (lf 1008922877850550356) (lf 15906218149) (lf 15906218149)) (node (lf 117111478853765) (lf 954855485616848936) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 7822338327135587500096) (lf 16443613413) (lf 16443613413))) (node (node (lf 12282175639) (lf 3178821) (lf 8707655917696434176020) (lf 12282175639)) (node (lf 864788446912544936) (lf 7379481339386699038744) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15906480331) (lf 94566053478444) (lf 15906480331) (lf 15906480331)) (node (lf 68726792233005) (lf 9371900865823608832078) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1400995) (lf 3449251) (lf 8781713118765142343716) (lf 1400995)) (node (lf 12282290327) (lf 8855392002071987912728) (lf 12282290327) (lf 12282290327)) (node (lf 102762974726248130400632900) (lf 8265096203806836424750) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 1062965521542905892) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 9597689991) (lf 17114783983) (lf 6272640657369000624136) (lf 9597689991)) (node (lf 8560118005452542083208) (lf 123156241842228) (lf 8560118010396182773810) (lf 8560118005452542083208)) (node (lf 12953542815) (lf 7600959365160463040542) (lf 12953542815) (lf 12953542815)) (node (lf 1827023) (lf 1008906380142968886) (lf 1827023) (lf 1827023))) (node (node (lf 113811198828687) (lf 3162407) (lf 8707610878401625505806) (lf 113811198828687)) (node (lf 97318524510375) (lf 1144046259834699888) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874311) (lf 7600923341861002149928) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 9371900858127027437632) (lf 16040911015) (lf 16040911015))) (node (node (lf 101715094462601) (lf 3408207) (lf 9002857866071852417044) (lf 101715094462601)) (node (lf 133602945163411) (lf 83571205636120) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858300559) (lf 900814491796176940) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080994217999302828) (lf 116556555026516) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1026913085091496068) (lf 3342721) (lf 8707691956389057855526) (lf 1026913085091496068)) (node (lf 31339638497305) (lf 756691602306826270) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777875) (lf 1080963973643681844) (lf 1777875) (lf 1777875)) (node (lf 1990771) (lf 950373881993625642) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4899151881) (lf 8389533761) (lf 6789194527430081380360) (lf 4899151881)) (node (lf 8633859947400709554314) (lf 107214866939962) (lf 9002857885863061717048) (lf 8633859947400709554314)) (node (lf 17114194079) (lf 927828392979054622) (lf 17114194079) (lf 17114194079)) (node (lf 106994141370981130044981282) (lf 864793391358541882) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 663601) (lf 3260721) (lf 8560117990604973473806) (lf 663601)) (node (lf 11745419407) (lf 8264852997332330070040) (lf 11745419407) (lf 11745419407)) (node (lf 119311039013061) (lf 918826691014000680) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608430249) (lf 8265069196502723313736) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1532059) (lf 3490139) (lf 8707628904894762926116) (lf 1532059)) (node (lf 64324987412501) (lf 7822257240352062128152) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223439) (lf 1008900882853265452) (lf 6510223439) (lf 6510223439)) (node (lf 132507192058031) (lf 950373879711924232) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8486322021408760414342) (lf 89620399226904) (lf 8707655929791062081578) (lf 8486322021408760414342)) (node (lf 105565532897432) (lf 8855211861385427648542) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973385241) (lf 109959484866612) (lf 5973385241) (lf 5973385241)) (node (lf 66528305913909) (lf 1098976173398679602) (lf 66528305913909) (lf 66528305913909)))))) (node (node (node (node (node (lf 548869) (lf 112434676557187076642734132) (lf 1098994319904112696) (lf 548869)) (node (lf 22542605918217) (lf 878304192522305566) (lf 8707664936990316838954) (lf 22542605918217)) (node (lf 33539064487979) (lf 7084333437505344225310) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272277) (lf 1144026463994478644) (lf 15101272277) (lf 15101272277))) (node (node (lf 110511187370119) (lf 7584096321) (lf 8781442887394336833544) (lf 110511187370119)) (node (lf 33538393350187) (lf 927848738507571264) (lf 8560172059089269456956) (lf 33538393350187)) (node (lf 1581121) (lf 954849990743326750) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 9371846811632964010042) (lf 1876131) (lf 1876131))) (node (node (lf 10134659219) (lf 3375413) (lf 8707709957593427836942) (lf 10134659219)) (node (lf 1450033) (lf 6346436649659320827928) (lf 1450033) (lf 1450033)) (node (lf 128107668971721) (lf 9371873823335123632168) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080992019110461640) (lf 9371900862525073948744) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1269909) (lf 3228003) (lf 6936768495413189017636) (lf 1269909)) (node (lf 64325255864357) (lf 9371783742546483036184) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 94566322470956) (lf 6510223437) (lf 6510223437)) (node (lf 140203773255855) (lf 950349690858405902) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 1204363) (lf 1144050111280365750) (lf 1062965524495695952) (lf 1204363)) (node (lf 57727649128457) (lf 927848736896958504) (lf 9003056036550084984874) (lf 57727649128457)) (node (lf 12550758555) (lf 86869472083998) (lf 12550758555) (lf 12550758555)) (node (lf 1810587) (lf 8322482228) (lf 1810587) (lf 1810587))) (node (node (lf 1400971) (lf 3178761) (lf 9002857859474782650376) (lf 1400971)) (node (lf 12684992683) (lf 1008918477656555596) (lf 9003074065242245660740) (lf 12684992683)) (node (lf 1614019) (lf 783718697629237288) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1144016568390189114) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268876933) (lf 3391803) (lf 6789149498030877360148) (lf 10268876933)) (node (lf 91882494649641645491191848) (lf 6715389545532692463640) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8634004080183119200394) (lf 7600842279266732589100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 9371900864724097204300) (lf 16040943819) (lf 16040943819))) (node (node (lf 794655) (lf 3285391) (lf 9002839860469435924516) (lf 794655)) (node (lf 11437512781245968597014) (lf 900803496679899160) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1080978823360118984) (lf 8265006131814288850990) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7584210993) (lf 950352990869733412) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 13221568645) (lf 16846250171) (lf 8707529810309797806088) (lf 13221568645)) (node (lf 128104984289445) (lf 95668451377198) (lf 8781496952580097933360) (lf 128104984289445)) (node (lf 95509714830349899919687724) (lf 837756400163045406) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8389369933) (lf 918834387595395126) (lf 8389369933) (lf 8389369933))) (node (node (lf 5301854223) (lf 3359007) (lf 6125057700878335901710) (lf 5301854223)) (node (lf 26941189349391) (lf 123156242038880) (lf 26941189349391) (lf 26941189349391)) (node (lf 8412670170696942895236) (lf 1144006672784982056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 9371864829330008408128) (lf 15369543845) (lf 15369543845))) (node (node (lf 12282159239) (lf 3342661) (lf 8707664924895688933396) (lf 12282159239)) (node (lf 1080969475564863656) (lf 783709906368053272) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14832738501) (lf 8264979109117012951084) (lf 14832738501) (lf 14832738501)) (node (lf 110016824868412175078228012) (lf 1080977168588996686) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 88253503491431971867082756) (lf 3219847) (lf 8707628905994274553894) (lf 88253503491431971867082756)) (node (lf 31339772813337) (lf 1008889887468552216) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771093) (lf 1008901982364893230) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507191877809) (lf 1004403883113906214) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 11208351879) (lf 8523849793) (lf 8560036922513145774088) (lf 11208351879)) (node (lf 58827831861259) (lf 13087244340) (lf 8707709977384637136946) (lf 58827831861259)) (node (lf 12953444511) (lf 9371846796239801221150) (lf 12953444511) (lf 12953444511)) (node (lf 1013431976714764496) (lf 9372026953419035902006) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 927837191354310790) (lf 3326247) (lf 8707628892800135020558) (lf 927837191354310790)) (node (lf 97318524477583) (lf 6198817661073102192664) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729796874249) (lf 9371810772940340330536) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 1080969471739166784) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 972861642219094152) (lf 3391829) (lf 6936723459416915230756) (lf 972861642219094152)) (node (lf 1089973376418857106) (lf 7600878297068635340824) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 131405532684431) (lf 918828890305691692) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438094895) (lf 9372026976508780085344) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 88859811120685952419553314) (lf 864780748853870616) (lf 8707709970787567370278) (lf 88859811120685952419553314)) (node (lf 66524816023577) (lf 8855193846986918133790) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728711) (lf 1008908577555300404) (lf 1728711) (lf 1728711)) (node (lf 16443662515) (lf 1098994318964588586) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 155659) (lf 134706416615636) (lf 1004417078730031164) (lf 155659)) (node (lf 57727649128487) (lf 918841536971112478) (lf 8707691958588081111082) (lf 57727649128487)) (node (lf 11585104750433446215706) (lf 783713204634501150) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15101272217) (lf 1008922871206674484) (lf 15101272217) (lf 15101272217))) (node (node (lf 110512261243017) (lf 3187075) (lf 9002812823478508863496) (lf 110512261243017)) (node (lf 59927477723179) (lf 1080969474624847936) (lf 8560226102284798001212) (lf 59927477723179)) (node (lf 4362575921) (lf 9371954882630858309662) (lf 4362575921) (lf 4362575921)) (node (lf 1892515) (lf 927843786141843514) (lf 1892515) (lf 1892515))) (node (node (lf 12013756563) (lf 3522869) (lf 9003056021156922195982) (lf 12013756563)) (node (lf 35737416622121) (lf 6862945483724127797272) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560262142083443769540) (lf 1008898683561574440) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110232232) (lf 9371954905720602493000) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14832607381) (lf 3211625) (lf 9002803831672416895012) (lf 14832607381)) (node (lf 64325524299797) (lf 7822284261949826400280) (lf 64325524299797) (lf 64325524299797)) (node (lf 7584096337) (lf 864786790262145070) (lf 7584096337) (lf 7584096337)) (node (lf 9372026984762365821102) (lf 950362884998135822) (lf 9372026984762365821102) (lf 9372026984762365821102)))) (node (node (node (lf 1597587) (lf 8121131097) (lf 6051171642093026263048) (lf 1597587)) (node (lf 97318121824421) (lf 107213926858796) (lf 6789203556619568693296) (lf 97318121824421)) (node (lf 1548349) (lf 7084369466302363254814) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 8264979114614571089974) (lf 1826971) (lf 1826971))) (node (node (lf 13624270987) (lf 3457297) (lf 9002893888271801679880) (lf 13624270987)) (node (lf 11879686309) (lf 112163273277516) (lf 9003083094431732973676) (lf 11879686309)) (node (lf 46734412161093) (lf 8264925063722461151272) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 7822320312737077985344) (lf 7852564549) (lf 7852564549))) (node (node (lf 954846693886673028) (lf 3178813) (lf 6567806583544469602324) (lf 954846693886673028)) (node (lf 106114751783081) (lf 7527046284777389129752) (lf 106114751783081) (lf 106114751783081)) (node (lf 12249052440094493458500) (lf 783720901215895596) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9224444023324234301610) (lf 9371954907919625748556) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 794689) (lf 3178869) (lf 8707709969688055742500) (lf 794689)) (node (lf 135802102669491) (lf 918817894920978456) (lf 135802102669491) (lf 135802102669491)) (node (lf 696403) (lf 8265042160611307880494) (lf 696403) (lf 696403)) (node (lf 62129722695729) (lf 950357388916310052) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 11074183301) (lf 8389500989) (lf 6789140484234552836104) (lf 11074183301)) (node (lf 101716705222793) (lf 102265520603188) (lf 8781695110963702595632) (lf 101716705222793)) (node (lf 106115557187757) (lf 7527136360068471586846) (lf 106115557187757) (lf 106115557187757)) (node (lf 14832804045) (lf 927841587118587958) (lf 14832804045) (lf 14832804045))) (node (node (lf 81605370723245044522893318) (lf 3490079) (lf 6936714440123032567822) (lf 81605370723245044522893318)) (node (lf 61026184060943) (lf 123153624596547) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512007) (lf 819747499480105000) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 927847084408291392) (lf 7047274567) (lf 7047274567))) (node (node (lf 1677893641) (lf 3457353) (lf 8707691946493453205524) (lf 1677893641)) (node (lf 63225878454323) (lf 900803493190074392) (lf 63225878454323) (lf 63225878454323)) (node (lf 1695823) (lf 7600923344060025405484) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 8855446078252865290324) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 88255274414894044026257412) (lf 3506557) (lf 8560081975002093977638) (lf 88255274414894044026257412)) (node (lf 66524816023607) (lf 1080947481775046680) (lf 66524816023607) (lf 66524816023607)) (node (lf 8117540287063797563540) (lf 9372026949020989390894) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132506789224625) (lf 950356289807319082) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 7305658333200028598407) (lf 8523751521) (lf 6789167505832317108232) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 100066497855542) (lf 9003056040948131495986) (lf 90068884532266470469812234)) (node (lf 12550856863) (lf 918821193455861790) (lf 12550856863) (lf 12550856863)) (node (lf 123709958062288) (lf 7379562422871689527354) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 5435940873) (lf 3244331) (lf 6936768483318561112078) (lf 5435940873)) (node (lf 131403519221903) (lf 6715326495137909162008) (lf 131403519221903) (lf 131403519221903)) (node (lf 99135754527527676485861384) (lf 8265042157312772997160) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820840) (lf 1144019866925072448) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 972878684850651272) (lf 3539285) (lf 6494019616045590200356) (lf 972878684850651272)) (node (lf 31339638579221) (lf 819738703118647320) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125265038) (lf 927836089560449068) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110621361578709332567638062) (lf 131949717815408) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 100617059377319) (lf 954870333587488792) (lf 9003083055948826001446) (lf 100617059377319)) (node (lf 94300641405253634983526424) (lf 6420241643651337650206) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 2023623) (lf 1008911876090232884) (lf 2023623) (lf 2023623)) (node (lf 9224480056519836713138) (lf 1062965522348212272) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1138821) (lf 8121147447) (lf 1062965523153518652) (lf 1138821)) (node (lf 31339370061861) (lf 107212987891742) (lf 8560136020396645777450) (lf 31339370061861)) (node (lf 12685107355) (lf 837756396002246686) (lf 12685107355) (lf 12685107355)) (node (lf 761931) (lf 1144030862041055284) (lf 761931) (lf 761931))) (node (node (lf 7379454317793297612932) (lf 3285391) (lf 8707691939896383438856) (lf 7379454317793297612932)) (node (lf 59927477723173) (lf 105564056027200) (lf 8707908141265799938108) (lf 59927477723173)) (node (lf 532537) (lf 86869741076510) (lf 532537) (lf 532537)) (node (lf 1990851) (lf 9371900854828492554298) (lf 1990851) (lf 1990851))) (node (node (lf 46732801155093) (lf 3473719) (lf 6493992585651732906004) (lf 46732801155093)) (node (lf 7583703087) (lf 7822176175558769311768) (lf 7583703087) (lf 7583703087)) (node (lf 8560262142083443769480) (lf 1080956277868068904) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742795) (lf 109959485259848) (lf 7315742795) (lf 7315742795))) (node (node (lf 10551960965571011592206) (lf 3342697) (lf 8707664933691781955620) (lf 10551960965571011592206)) (node (lf 93091568007182266614972436) (lf 864774699660869656) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709085573321) (lf 95665565106222) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 1071972719321268238) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 2483101701) (lf 113643491687329514818043960) (lf 6936615357632695353352) (lf 2483101701)) (node (lf 101716705222823) (lf 878307492130979886) (lf 6936804530807277813808) (lf 101716705222823)) (node (lf 33539064504365) (lf 8855256897381701435422) (lf 33539064504365) (lf 33539064504365)) (node (lf 2056395) (lf 7822284278442500816950) (lf 2056395) (lf 2056395))) (node (node (lf 1679499) (lf 3277077) (lf 9002947931467330224136) (lf 1679499)) (node (lf 15906250925) (lf 113262784872526) (lf 15906250925) (lf 15906250925)) (node (lf 97926681115943859833552900) (lf 9371729708147047514152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 900825486912454720) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268893331) (lf 3326269) (lf 6567833605142233874452) (lf 10268893331)) (node (lf 132503030833321) (lf 774702707113295896) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027432139) (lf 954857684640104492) (lf 14027432139) (lf 14027432139)) (node (lf 68727060930637) (lf 1144026463994839116) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 417827) (lf 3252619) (lf 9002947946860493013028) (lf 417827)) (node (lf 135802102669479) (lf 927825094175735832) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728659) (lf 927837188803641390) (lf 1728659) (lf 1728659)) (node (lf 7584161841) (lf 950362886474530852) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 2617319431) (lf 14093884496544902529118) (lf 8707601867903835865096) (lf 2617319431)) (node (lf 6789194545579406164104) (lf 113260637044788) (lf 9003083061446384140336) (lf 6789194545579406164104)) (node (lf 105565801365676) (lf 8855301933377975222302) (lf 105565801365676) (lf 105565801365676)) (node (lf 1040479) (lf 954863184882860086) (lf 1040479) (lf 1040479))) (node (node (lf 96217938911367) (lf 3260709) (lf 6272640660667535507470) (lf 96217938911367)) (node (lf 61026049777679) (lf 131954482544752) (lf 61026049777679) (lf 61026049777679)) (node (lf 1646665) (lf 9371783751342576058408) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 8855392024062220468288) (lf 16577798375) (lf 16577798375))) (node (node (lf 84628054252196339615170568) (lf 3457357) (lf 8560136008302017871892) (lf 84628054252196339615170568)) (node (lf 92487031301390908245950482) (lf 1008889885857579032) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465358) (lf 864785694508711980) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855504637150434525356) (lf 1080980466855444564) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 774711505958748292) (lf 3441023) (lf 9002812839971183280166) (lf 774711505958748292)) (node (lf 35737953542185) (lf 1143997876692549656) (lf 35737953542185) (lf 35737953542185)) (node (lf 581655) (lf 864791188308672564) (lf 581655) (lf 581655)) (node (lf 1085498367919390896) (lf 950362886877184042) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1677795333) (lf 8389599329) (lf 8560054936911655288840) (lf 1677795333)) (node (lf 102816082649227) (lf 878307492936286266) (lf 8560136028093227171896) (lf 102816082649227)) (node (lf 17114292383) (lf 8265069173412979130398) (lf 17114292383) (lf 17114292383)) (node (lf 876647) (lf 8265006138411358617658) (lf 876647) (lf 876647))) (node (node (lf 401417) (lf 3178801) (lf 6936777490517815869454) (lf 401417)) (node (lf 11745452175) (lf 7526983234382605828120) (lf 11745452175) (lf 11745452175)) (node (lf 128107132035271) (lf 9371846801737359360040) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205353373736) (lf 8855355999663247949896) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1302683) (lf 3473751) (lf 7231889378995314442276) (lf 1302683)) (node (lf 64325524299827) (lf 7379535382582227583000) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436465229) (lf 9371900847131911159852) (lf 5436465229) (lf 5436465229)) (node (lf 132507192090799) (lf 950352988990685192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6715398561535624495238) (lf 83570937323544) (lf 7231916403891613597738) (lf 6715398561535624495238)) (node (lf 101717107875993) (lf 7600833264370896437278) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777753) (lf 1008916274136809524) (lf 1777753) (lf 1777753)) (node (lf 64329148440629) (lf 950360688390766642) (lf 64329148440629) (lf 64329148440629))))) (node (node (node (node (lf 1138823) (lf 17114783987) (lf 1071979319478042684) (lf 1138823)) (node (lf 57728185999397) (lf 92369915904040) (lf 8707746001783609655338) (lf 57728185999397)) (node (lf 138001394393267) (lf 927828389891833886) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608356753915930) (lf 1144037459110920244) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 2885804043) (lf 3350935) (lf 7674692286165279014920) (lf 2885804043)) (node (lf 130304007577771) (lf 1008916280780783688) (lf 9003074060844199149628) (lf 130304007577771)) (node (lf 12953526449) (lf 8264916056523206393896) (lf 12953526449) (lf 12953526449)) (node (lf 1876069) (lf 9371954898024021098554) (lf 1876069) (lf 1876069))) (node (node (lf 10182981059645083369476) (lf 3211577) (lf 7674584206371291693076) (lf 10182981059645083369476)) (node (lf 7583703085) (lf 756688308603781144) (lf 7583703085) (lf 7583703085)) (node (lf 13893214411) (lf 1144006672785571880) (lf 13893214411) (lf 13893214411)) (node (lf 16846266603) (lf 8855365009061525962828) (lf 16846266603) (lf 16846266603))) (node (node (lf 253977) (lf 3342701) (lf 7674674287159932289060) (lf 253977)) (node (lf 31339772698647) (lf 7822320290746845429784) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178579145) (lf 7379562416274619760686) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211049) (lf 950362885400789012) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 4630814725) (lf 17114816755) (lf 9002650693891923230728) (lf 4630814725)) (node (lf 128105521160359) (lf 1008913530592428078) (lf 7231970450385677025328) (lf 128105521160359)) (node (lf 68723839311925) (lf 7379535385880762466334) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810525) (lf 864791192335286326) (lf 1810525) (lf 1810525))) (node (node (lf 112161729888388) (lf 3424537) (lf 9003074032256896827400) (lf 112161729888388)) (node (lf 15906349229) (lf 116561319755860) (lf 15906349229) (lf 15906349229)) (node (lf 125908377247941) (lf 1008898681950601256) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 8265060184905422045248) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671546515) (lf 3195205) (lf 9002803822876323872788) (lf 10671546515)) (node (lf 8855301943827497320616) (lf 7600842268271616311320) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14027432133) (lf 94566321913900) (lf 14027432133) (lf 14027432133)) (node (lf 110016824881924623630630988) (lf 8855446074954330406990) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1466531) (lf 3473785) (lf 9003074047650059616292) (lf 1466531)) (node (lf 9076626847213796245654) (lf 954846691940007960) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 954858786836348974) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 1062972118612672548) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 10134560903) (lf 1148555360443678942) (lf 6494001586253917896712) (lf 10134560903)) (node (lf 8560118009301034123400) (lf 123158389325876) (lf 8707691962986127622194) (lf 8560118009301034123400)) (node (lf 17114341563) (lf 7822320294045380313118) (lf 17114341563) (lf 17114341563)) (node (lf 2089183) (lf 1008906380411404342) (lf 2089183) (lf 2089183))) (node (node (lf 783713206178758790) (lf 3211559) (lf 9002758783581515202574) (lf 783713206178758790)) (node (lf 11879702699) (lf 10939760760) (lf 11879702699) (lf 11879702699)) (node (lf 57729259986953) (lf 8265006128515753967656) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 8855446067257749012544) (lf 16577781927) (lf 16577781927))) (node (node (lf 101715094446217) (lf 3440975) (lf 9003074038853966594068) (lf 101715094446217)) (node (lf 133603213598867) (lf 1143997876691959832) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858267791) (lf 9371846803936382615596) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 1144030862041350228) (lf 1957999) (lf 1957999))) (node (node (lf 1026915284114751620) (lf 734173610880778264) (lf 9002839861568947552294) (lf 1026915284114751620)) (node (lf 66524279119913) (lf 6715371534432717832222) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827033) (lf 100063611633716) (lf 1827033) (lf 1827033)) (node (lf 7852679219) (lf 1044951123436044330) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4899282953) (lf 8389402689) (lf 6936768480020026228744) (lf 4899282953)) (node (lf 8633913990596238000266) (lf 102265521143866) (lf 8707908139066776682552) (lf 8633913990596238000266)) (node (lf 864793395251757214) (lf 9371873817837565493278) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1892581) (lf 9371810782835944980538) (lf 1892581) (lf 1892581))) (node (node (lf 1225023082331226120) (lf 3326257) (lf 9002839848374808018958) (lf 1225023082331226120)) (node (lf 16040452263) (lf 8855148807692109463576) (lf 16040452263) (lf 16040452263)) (node (lf 128107132035269) (lf 918826691282436136) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 8855365006862502707272) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671579283) (lf 3318163) (lf 8781415881189735350308) (lf 10671579283)) (node (lf 33538930286629) (lf 8264979098121896673304) (lf 33538930286629) (lf 33538930286629)) (node (lf 7583965263) (lf 9371954890327439704108) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735759) (lf 1004417075240370184) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 8486322024707295297670) (lf 83571205759000) (lf 8781442906086034505770) (lf 8486322024707295297670)) (node (lf 101717040758936) (lf 774706005379743774) (lf 101717040758936) (lf 101717040758936)) (node (lf 8120967257) (lf 1144024264971190324) (lf 8120967257) (lf 8120967257)) (node (lf 68727329169461) (lf 1099000916571226162) (lf 68727329169461) (lf 68727329169461)))))))
set_option maxRecDepth 524288 in
private def p40231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d6485987190d421ebc13588eb111e26344cc86ef259e1fec99f535985764d5e84f838f267d34de1318201023a34dc141934f21264d56118824b20ca4bfc85886d103ce237c44888ed26a709ac9a8c719057a42ca9a7c1d307124cfe85b93338fce202a839c4d70de934de8399093071234da839c2630402047484081b90462092c83292ff21621b440f388df112223b402581df0d8242cc38c828904d504760dc82af2666424c99f9045023a0e24839534b938e23b208ec11d045e4d1a9a4c015002e07ec344827ca68f0abc98cc1b925d3012c0eb5073a16e1b142564d37a16e26c63628802924706e40ef48b9a57a046a08ec11d216e1b141578803837212b602581de823b419415781b9023a12b48588247269512b61578803211a0e6c403909f109a12b245ac2eb0685225e2458b2a900f06e498c44ad855e4ccc84988330d464cfc82282130da212b437984d7116a201c4d9889712861bbc3f88f7d117226bc85484a5007a12dc9a489231a6e1cec85949af894e014c36384c492471e5436087570e3a1e7c85a48b9a67e411429488b92152129401e84b691731eac2a490b2916b16e42dd90a90a33129c02986c7098d12b61579333212620cc351933f208a06e44c788911362201c2dd84ac867f1c8c13f411da0ca4cfc82282af2666424c08e8201048e42c435188330da20cfc2dc85bb2152129c02986c7098e135c3798993112e2484491433fa0ca0abc0dc833f095b42a402992e8867f047412390b10da20abc999909310661a8c10081b3267e411401e833f0f2a1bbc4c6898f111e224446e88b50a32002c08f433fa67e411401e84ad094a047412390b10da20abc999909310661a8c10081b3067e223c46e81e71246247c4908891112e24fc4d88993096a201c45c86ee92474d1c84948b9855e4ccc8498833117242cc39c8d3c91731b043aa871d0e4641ca19fc4a50d4624f44c689af096e1bbc4038529067d047699f9045055e4ccc849932f21521294357803d0b764d3c85888330da2084c9a88807023a2374447893d131a12dc37785290f2a0cfe39b87592165047684982130da206cc82281e70a320b0c005833f0f2a1bbc4c78891116a4af408e433fa08a424c19f848707da4af4491811d1137226c45c535184261b440d989af1362223c44888dd123e263c0f383ed0dde0b0c2438795067d4d3e157934d83724d2e35d81d8a69319442e9491d938a23aa401c1b3267e411415793332126040c3ef839d06ae240444789af123a4cbc85486af0b7620c4401491d855e4ccc849839d03661f7c99f904502060d5c480888f123a080412390b110664d1e95e83eea67f0abc0dc804f267e42cc9a1c6c103bd240e46f89c712054cfe02782af2666424c0dc81df0d8a42dc99f907526860e0c9a053458c1605b29a1d0b70316427c428828f1a7d4d060c5909ea67f0abc0dc92b7014e0b7c13e533d8c124cee32885d0a67326dc4a053378fce0d9a999c04b26654cd616f8278a667090c998c1b903ad4cbe0dc80530d8e076a996c99d265726dc46a53298d5a00ec0e753278e5a02cc13f53258836427a991c6c50fce0d9c00c81dea643128422b531f912a261c33e531d8e5209f298dc69f0d8242cc38c87af04d61d0c47589c513314c66209875d86c20d8c00c868303bd19a632486070cd11d663ac86810eb9231e0da805b05a207a2073c9d5118d0396072801f01cd4c5e64880c71e894c3e3f3880e9dff414c84f838b20893bce9878ef31dee15dc77f4ef38b1215fc779531587ca0f3c1f38b0ca55f427c2469092a55b4abc956531390ea218443c8eeaa62306fc0bc817d06cd4c3e2c685850af63c7a957d2af0f324aaa956d2af25594c365ad807d1bf54c1e4169306a617015c36881e8a55f1eac3cf92aea6133ad45d283d91bf54c1e3d5884b1edd4c162ef85dd02f63186059863c929f1adc40448a3815a1c8c14047118e222f8463186e918c122864df89c11142228c4a788c309da175c0ab5303937e4c064d5894ea5ff419484082c520e942b660d8c270dce3092839d07305a642d427090aca0e741d427090728e231c445f486e717cd1c4637586ed19211c3e388867f0e1d4bf6107820320a94bee0bb819ca5b3197496c4503836606c40da916089e7140c27985f4a5f31ca43c652f788420da43488280a5eb21743c752f38e5609f2978c42d25df211c422869c8a331b440f545138a32178428952ed894e172c36184c8a5d706e4974c6c703bd4b9e16180c525cd1c9639387250c794b9e57580c915f14b960bc817b00614b8e308816c8def272c4b346f58dee19c437a52e18a3614ba96fc5250ae14b7632f85f510b218f24b1c8a312c54b6e32e84cd0a3e16442b552d9899a15ba96bc65b0b3a192c33352d58a3e1532969c8430fda0d9a3c8c72905011e3e3c886890f1d4b46411848282df09e413e817d0e561cb431e416582de17940b252cf8e321d02966c6cd0e361db2965c30103fd4b2635b8706a58f0d2c1d252c58266045c0ab52c394c6298434e52c18f421e6c94b46158c2a06bc0d28c8a8c2b31640d38ee08bab16bc2ea86150b814afe96092bf1c7a0f1c6f952c1972a2dbc1e18b5aa57f0f641e68ddea57b41140a89092a57742d4859879d21014ae605280a90c794ade34a8681256b013c0ef52b382160d92958c1b10395) (ReplayFast.packedGroup 6 0x240f288dd05720af4447909f216623dc24493b18f660c9a9d7c9b520ca1b4c85a8677212634ec08e92ff20ea06d498d820104da23b444888df03ca015402d90391b1b4e2469d811d25fe003484083031b1a124c6c7846301bd4eb6025811d136a06e412f86bb03bd4eae85a830320714ea64ea89b8a74f23bc9b288c6a71304749c49080a6db1f7c9b64d95936a092c8588d3b023a4bfc0069081057642cc3d787db1b294e9638d90b4a747117c1b293a18d221e2a446c88d00254e7e98d800d1a414e76179806704fa1a240ff4d3b854606e469d86bb09594e4e161805b272607a29cdc7e7216d4e6636087549a7742c498d800d023a42040dc82a30096029c0ef86810d8209f485982f90f5e1f5469d4445823611140a5848707f94e5e0cd80dea72b06cc16181e900b60bdc81c53938da60be485a53918f461bba9c7c72b0c794e364db899ca7170a0c401538981464e1e0789038a70b16e42dd90a92707129c9c0c54909914ad625286af0b7612da2a2c1b9256914e62a285390c7926d602593809203271448048c587520fea452c8a511892016402811f113626d29bcc8050a524de20eec1b90d7607729c0c1d7213e4d5485b800d03724d6c0ee86bb0d8242c428990b310a233146fe86ed1c4d4dfe4198cc2a6fb1b049bdc1b903b94de62dc85bb099242a29bbc4a709914dd603685f4a6e71b543855371934e26ca9aec741064e4c8c4cd41d78372012c15c81d6a64b019c0fd5323938e23e2354c1f703f2007c3448280869f1b6c858434d8d8a07660dc81d8854306e41a6400d869e06e41a69323069e0a8400681b90d8a1aa485b90750572427c2038383211a4dc48495323a6320d3e150800d080a06e49ae834f21264c948469323216e0e249ba532383724c8a1a7d35d13620a8400681b9216e0d3c846937326e2427a1a7c24b21621a8c11890650da24d7410082a1001a04740dc834f06960df4822804f03be1b0436390b3215212949bb907525fe1c640f3867d11be271c4c25377a56e0a8400684050372029c13f5373a6ba0a84006840526e61d729bad045009e042c0ef868306cd4dce9ae82a1001a10141f984568ebb06e43ae5371880a0ea41b183610fce042c85b838f20894da685b933782164cda9aed369211a4d749b15369854641d4150800d26bf101c9b1489f913e267a9aec2a1001a10140dc935d021641141c78381216e424c3f383a906c54d76150800d080a06e49ae5343938a2372150c1b9036606d40db906520ea42349af823121264d0c150909f07020e0c82290b70216108499b5343836641949af8231212606dc84681b520ea06e49a19045009e042c0ef86830d8a0d9c85b841b0706427a9afc1b50d5241d2974c1b925d11aa61519318801b06e400686a925d30a0c97446a9801a06e435486c103b2077415d804f213e41141c78375216e4ccc84646a9801a06e41a6800d26aa42dc98c82a320ea42cc354811d210206e434186bb21621ebc15c909f06ee0e3c428908d208a4b3c959899926c2223c4759352a6b706e402986c703b94d560dc86c5069b012c0ee41d58daa1c22006c1d5211a0034849836b26c64c92006d36905464da498d824b216208c483286d126b60754846820120ea4d549a9834d11da224446f81e9001a4dc485986a126bd4dc615e936980964da29b7c7dd101d4da60ea908d0372077c36290b706ee0df484f9367831641129b2c89511c14d7e1ad871911e2262e33e889f13154c6e08e908103720a0c9af931b20e94d7e141811d210206e4053804b03be1a04360827f21660a5420a909ea64b06e41b78371208a4c9485b535b83aa423408e81b926b64bfc118909306d60dbc1b8909f208a42dc02786c50572077a9adc2c3023a42040dc935b212608c483282cd059642d481c8729015a0a8c13e535b83720dac1b78371213e411485b82a1264b013c36281de930f4c9483a435b8e3209aa0eac1d5208a06e4027835b03be1a0c95986c5216e042c1b3935b0826427a1adc1d5208a080408e908103720a0c9af907506b6424c118824b26aa419497f90b107364d4c36892b311d623b447787dd0fce223c4488895216e23dc46f89870d4607a4006867d0e3242cc15d909f0f6e123c193435ba6ca075482281b906b64acc3f390b707064da21add36503a60d6c9b382bb213e0e0c9b6c80b216d4dae3a987218e3e1c8431e5367a6be41d408e936126a623b444888df11d6223c49e88f707364d940ea904526ce4da6229909ea6cf42cc0e98283040204748408383091242dc19387950f5e4aec85886d5046a4194964930f03ca079c26b85b90b9600040068671096a42a29a9c28326a54d969af81d5208a042c0dc933706c242dc1cd935521260e0c9b1c2b9213d4d861dc92fea6ab41d41418201023a4d529afc1d5208a042c0dc82a1213e10849aed33706c242dc9adc3830752424a9abc327269f23744e288f683ab075483a93430542074c9ab53438372200c34086830d8a42dc1c7909f08360d9c013827e867f106c19f41d5823a42040dc934f03aa4c6e1448d37a166012c9a141d59a6e0e6c9a79359216e0e24849824b2162098c08e823125fe42040dc88030d06075498d83650a52009c05f535983721b143f381df00320d929a7c26304020474840828303a64d3c84982310496419497f90b10da2)) (q (ReplayFast.packedGroup 6 0x240e47588dd04d609a433b800903d113264759065210206fc00690530362009c00c802f0202043c086810b208a00ec4818d3d06c61a0c34887dd0fda1fac3f390b70d620e440e688d511ae26dc4d3899d116e26cc9788d2104fe4c6c84f82a92166047c00690530d623df47bf85b90b7642a426384c909e614a485887af0e854c6e006905307221ac498d90b310a24de43a3531b801a414c1c8803b1efa3dfc08f85b90b7642a429c84c89a430034829803b03620e4435881cd11ae269c45b88eb210241d49d1826d0da6027c85a90391a424c6c1609385023d4c6e0069053007606c41c886b1039a23544db899d057e42cc3d9884b259d34861818d20a5e300348298283050a09fc83a4d3d801a414c69e8d9585220a144c34d3d880a003482981b104d634da481c00d20a623ac46e9065210206c433b81e90012016c81c8903080a294c69bc42120e9294e0d8828504d1240e389800d20a6042c822810d004e06fc1b186830d161fac3f390b70722294c8598d3704b6240c6534a538e261c645298d3b850241d269bc00d20a60e443898f7d1efe34dc14090750e3642d43de878d0ace17d438384f30c1242a42dd8d909a6f1c4c481cd35120641d269ac2ab04fd294e38c871520ea0bec85a49b580420d821d6c3ad021a0d924c8c6b7266522ce30485f4912b1adc385488f801a414c34f86b1267d201e85484938b96204a0efc1df2151099e03681fc83bf0034829837906f6411485b818580a24bb208ec1bb001a414c84f8eff06e60e3484690b707561f9c959400d823a42044da81df0462424c0c2909f091200344038235216234ec83a81b5263608040dc82bd21661c643d786a126ba0c9c42888f7216e223c475938926a6423420283b90fce0d8a0c2c2b9100d00364038d3b20ea04741339361211a4d7c2498d3b20ea047484089b503be099c0f982c720720b0c00681851bca118c448c0a301bd061624989b503be099c0f981f5023a34ec9b0907521020b1c81c880703a2074c00681b908b2294c15c80a3030a4bc2249c11d210226d40ef82310926424a403c1df136a08d4858823121264c6c00688351a79004613680110cf919ee47d84ad936e2642133c1df1a7641d408e90810372099a247c71d0ea906160c2803084cf0b2416390b520721b7403392ca83bf047484081df213e123c4da8201263634ec83a9065023a4bfc133824b21621b4425693a3111e23dc84083270f5e42cc15e89b504ce092c858811d2102080498d8d3b20ea419497f86d1095a4e8c44788f7064e1e8c85a87af21661c7436087950ea9077e15c81df04ce0ea440344ad9a7641d438c90b30d8206e42568d3b26a241d20efd065211a26d41008d3b20ea047497f8267049642c436881df11da224446f88c7207223ac44788f72636420433d8895060642d43d18327091e4d8a44ac9b503a634ec08e92ff20ea06d4832820104ce092c85886d1211a077c476889111be07a400588ef112a24140068d95213e101c1ac87dd26d919ee69d811d25fe4c6c0068d2120ca26d41008d3b20ea06d408e92ff04ce092c85886d103be23b444888df118e40e40f4800b000223ac44788f711664c6c0069081060642d43d18327091e06ac84f811b26cd077e83289b504ce092c85886d11a76047497f9075036a4c6c100800d03724e2433d8407273e427c9c388dd111e22cc69b826d0006003c025818b03be411436386c5023e34d48544d379a7641d40dc87191a6d4e1e83289b504ce092c85886d11a76047497f9075036a4c6c10081e9118e002481c826d12070c0c9d2467b836a09ac134867b0012003c0f4890306b1099e69d811d25fe419483a81b5136a0804849825f0d764e1c133908d073a079c46f889111da200c9c4cd3b20ea06d49af93529b1b1aec4014d358b7642da133c26721264c6c0068d8d1a6a047469d92ff04ce4c6c0069388a74706d446e88eb03d2002413653899a42118422d875c9b1b047484084870912427c209845684cf4e1c8498d3b023a4bfc8329075036a4c6c4da82012102099c85a871b1b1a07a4004826d11d6223c47b84931a7626d408e92ff263608048408327057a4aea6c6d31b136a080408e908111ba223c47b82b9057a427c95d8489064d099e4da9387023a097c8498d3b25fe419483a81b52636080436a82670736079c46e88df111e224447b88ed26a610146c69039013e4e8a6c6c39b136a34ec08e92ff26360804006908103720c0c6c684931b1e0084193846506ce1e549d04267823a34ec97f9075036a4e249a993ad04ce4eca9d6cd3b023a4bfc83a81b527124c6c9d1d35104d94e264da811d04be1b549c39093271234ec97f906520ea4c6c100800d210206e447588ed111e224447b88df118e40e49d6909f09120c9c3ca93a2a75b26d498d8201023a420415d90b309264ec29c3c11d212634ec97f9065210219dc36990b5275a4ebc1cd839d211a4ecc475888f11ee4e1c2449362a76734ec83a81b5263600340dc935304da101404f836320721f9c15c82bd060642dc84f90b310a236629c3d09320ca4ebc1ce908d073626d436990b50d964e2469d811d25fe4c6c100800d210206e41938795270e4e8e1818d8f2746008406f846b08ba1e2c3488362a7474e8c1b053af936a4eb4832811d212634ec97f9075036a4c6c1009081275e) (q (ReplayFast.packedGroup 6 0x147c9cd40cf813e003482981b104d209b420287130e3611fc06790b4869f07fc007c067275e0d3c0019093001a414c1bf8d3d11ae269c45b88d1138a23ac345868d03ea1b7485a871b26be000c0df800d20a606c41b4840504de02740078031009222e29d7c1bf077207da9d6c2e70db608ec992434f8006424c0df800d20a6080410f834f03f54e8e3d58ee8a7370a0c0019093001a414c1bf8d3d11aa26dc499848d270a113269ec00d20a606c469e4d3fa0ca0804476c21f21621b6c69f467180b60b440d888ed03d219c433b81c927364e1a476c1b111ba237c4e289c711a223b40e48673270d34f60e48d3d038e1ab485b8d95216524d64d38934a713042c1b0c1bf06c14da60019093037e0fb41f5883126d24af29c3c09f05a209b277fc2d31dfd4d7e080810b11713bfe36993a29173003482990450076424c1bf88b89a7f06fc17283b903f134de1dc81fe94a71c4c0069053036209b416183b926a5261e32485d088970a7483a410f815a4e22008c0a7017d000e1d48a53001a414c77f90b300060a5c146898680073bfc859800d20a6043c9cf90b70d62294c2028011036234dc159909f270e21442258eff2166004469b829d20ea1c64087939f216e0acc84f8851270e003482986b114a610140d8800304de23bc47589b7138a235449781c9088e080424383fa9a6f3bfc859810f273e42dc00690531a6e00ec822818b213e4e1c4288d3e9a6f043c9cf90b7001a414c69b938726bd34de0069053021e4e7c85b86b114a606c40e78d3711aa26dc4ce88d1138a23ac77f90b3001a414c087939f216e1ac45298405002206c41ad82c3093e104c84f834310a21e54967539b923a234277fca53273605f477f539f837e1f9c1b2539b821e06fc3f683649dff3df47bf84451dfd25164bf8944a7130b8413e4eff80220adc77f5387837e0034829838d27360d929c2c7530d7a213485b53818d6a1d4a9bcd34311a14ca6006905303620b0c17693a504d5112e0e788d5136e24cc2254eff821e06fc1b2835f8d061a443ad410f94a600348298f7d1efe009c00c810f06be0a0c994909f0836107c83a828d1dfe42ca994c28314a600348298f7d1efe0a2c14b9075216610ac77fc0bf088b14f42a5863c86bf0034085904514a60d7c080840526f2427c77f9329216611149b190b6888b0034829803b03621ac40e788d511ae26dc4d38933116e1112994c10b001a4de477f904502020044994814b093e0ff2994c00d20a606c499488d7134e22dc01d811aa6f3104c52953638d7a202a529c011093e294a99fc6b71015294e1d48a52a64314ec31e4a5394a606fc006905303620d8c1b087e70202042c85b90450d6200ec1c881cf11ae269c45b811b02960ff2529c011037e0034829828314a641d4145932094a70a0c5299321a642427a529c00d20a60a5c529531b85160a5c83a8a53a166029c39189b2936b127c175834493670a7413f488f8f2e26ca264c4cf00610eb625285bb09690046840800d20a60044101906504020eac0df821b21621b6c0fe806b00da00847be8f7f06ca1a0c3f585f507fe18443864011a10206fc0069053036213241d589b5080a4d8c161938520ea0a141d69379267e07f484f823f111e42c49c087dd0fce42dc98d88d1138a23ac4c18a530022027c85a830120714c6e006905303624c6c0e45381801a414c14282c3037e06c49599381208a42d401d8301039640e4468809f138a23ac1345379801a414c34586dd0db642d485886a727010eb6202806726f240e43f383ad216d4e1684084c9136a0bc49b1c405075606fc006905326c64de40fb81ff047e1b7485890b50d4e34dc9c0c1bf001a414c0d8828505921c6c13588ef136e23540e5803b256641129bcc3ab26db06fc0108364a6c710141d581bf0d161f9c0ff90b700ce40e469b83ad801a414c35881b1058e0a1404f826911de26dc46a83ad03924d7e84f931b87224d9a4dac4c9075606fc98d935f0d1626d40ff40cf8f1a06542a780cea6bf06fc1d58362a6bb21542405353837e1a2434881ff00420da298dc4c9075606fc9a989b526354d4e26483ab037e1a2c1b1531ba10213241d584f3037e003482981b103fa08fc85886a726a641d4142836306c21f743f3810b216e411401d8391038e23444e288eb13064c6c008c71b0d9a004299fc3ad11a22714475933f013e0bf481c535385e213229a8c2a704fd4c8e4699323064d4cfe0069053052206c4136871b26370bfc85a44f3837e0b0c2798d3b803e009c0ff868b06d113ce16181bf09e607fc010806706d240e434882c71a7513ce16186890dba0a0485a82c920e9132684081bf20ca132416182cb25fe0b3481c90b5015a1ca42108280899342040069053036213244e288d1075a427c19f888f09e6072a19fc1bf001a414c1418285052641d485980a7067d4bc6006905309e700ec9b343ad801a414c0d8842f052234f485b87e7075a42cc35681c903963bfc01f90a90d86172c40743ad837e1f9c1d6800d20a606c47be8f7f0d7a36540e381cb1dfe1acc35392b3215242c41d784a700a2172c27984c69b2b1af40069053006600fc01d90a9208a129c2e593809a7b06c4358838d039113261d484c89a4342cc85a92bb13671c543a044c9a0ca42040df800d20a613241b08d95001a414c20281b11a6e) (ReplayFast.packedGroup 6 0x3c83a82b5213e033c859828d0551033e15a909f001e41d4161800d20a606c40ef8405019e0a1484082eb05da40e485a809f0e361b4c9d38270819f0ad484f81df0832105c202800f20ea0b0c001908d001a414c0d880cf12060de41bd89c5208a42dc46885391b2a072a15ac00f20ea000c846800d20a60dcc14580ce83bf000c846800d20a6077c154c0cf06f24d9a067c00f20ea003482992f10ce2234481c89c50606033c85a426b856a247a0efc00f20ea00348298283050a247c840400f801a414c0de82df05f2420485a86d3272a23744e2899911a2003c1488293213e42cc20a8d34801f42d4001908d001a414c0d892f106e60db484f9093082a126c00790b325761ab438a8743039614a401f81de801f0aa422b4003801a414c0d880032126003c840821704d60ca419f842311a2271446e84f320ca19cc451907505ee4e4c81c48a38ce613cc832826b06520cfc21188d1138a000c849800d20a6003c8408217019e19c49d546738006424c0069053001e420410b84f304ae19cc97f826b0652329a339c673207213cc832826b06520cfc21188d1138a268446e800321260034829800f2102085c0df81b1015a228c140879125761c4c85a82cd0da634ec0f3876b090e0e6c9ae467389e641941358329067e108c46889c511ba000c849800d20a6003c8408217037e06c4165867100b641d40f486d3216a029c3c844f384d60ca419f842311a6271c4c788d1138a23ac0079081000606fc006905303623dfc1dc84f31a7e4d4c69b8d3d050240e483a809f115a09b485a86730cee1c6436e90b303fe07e4529806d04c21e3435a856b0a3e1d4a69fc26b06520cfc21188d1138a23ac006905303620bc417f82fd117241d269ec067165e09840fb433f801e4204006905305220cfc84f4d358e46029c69a4d3b84d60ca40019093001a414c0079081042e06fc05688a304f21e4414192bb2646108a597c6db255d23b635e875a8a7300348298f7d1efe14e2211c00321260034829800f2102085c978426b880a000c849800d20a6003c8408217036210842098425084641d484f828506fe34f446889c511d623b485a82c90e3609aa476c00321260034829800f2102085c84f837f20ea0a1469e88d1138a06c447682c305fe240c83248ed8006424c0069053213e0dfc007908120ea0a1424482171a7a23544db8933088e234c4e3898f11a227144758f7d1efe23b438986730cee1c648598a53088a4e12529c00321260034829800f2102085c3ca87bd216220d437748ed801e4204006905320ea0a140df81b104de09ac04f92ff26c24c6a44bc8350f3e1bba1a7c0b10c79003e00181bf112e0ca400788ed213e1274849818b257a059424b8b4c801f06fc00788970eae41d41a7909f123f127422b4757814e4cd21a7cd3f112e0ca469e88d1138a23ac1a7874785da4e94597434f8e8e42cc69f8897065234f446989c7123e23444e281bf0eae294c85a871b1dfe41941dc8067069d294e0518897065234fc0078003001a1c743e083410686121c9b4839b14a6037c235878b0dba1b5412e4a53837e00841b486830ea91d5e3a390b31a7e225c1948d3d11a22714475800f037e003482981b11efe40e404f867120ca0ee452988ad216a1b743e081ff0f1a008403683690ad61a0c29e87569a6f06fc69d47479a7e225c1948d3d11a2271447581bf001a414c0d88719165e1d1c00f809d014634dc1364b2f801a414c0d882c305d609b404f90388e8f000c00787471a7e225c1948d3d11aa26dc4999093017e012495e816509162cbc5958b07089a1cdc19d8b328e8f1c6400690530d5a34fc44b83291a7a23544db899d0e8d225e69f800f0006424c006905303621014210841320ea427c1bf828b1a7a234446a89c5136e23ac4ce9329275e42cc356871904de027404f9039112e1d1e294884f0e8d4ebe2109075001a414c209909f05161014001909306fe34fc69e88d1138a23ac9948423084a003c0d88f7d1efe11149d78269013a027c44b90389a7f000c849800d20a6081469f53af9efe3df42128423088a108483a8413001e000c0df82c3275e007c0518d37a0720b5416890b520ca1b7469b53af85860034829909f0516225c9d79038912f424c05f80150092037c22e92bd02ca225a9d7c2d5216a1f043ac539b82960fc29afc6830e1114e635986ad215242cc028853925d94bc60069053036234f40e392f1213d4cde3488754a6371b7481c92af80ce07fa476c00d2636414a225c7cb0d6a1b6c11d87088653000c849800d0652414a007c2b3001d0ca61c28387208a0ca485b400f801e112a194c1bf266d003e0078003001a0a0c832909320a6081484f837f1a7a4abc46a89b71266000c849800d20a60dfc14182b72166213c22640cf8e363bfa007c00321260034829909f001e23b40019093001a414c1bf82831a7a23444e288eb07720b940df800d20a606c49d781f90042019c34586dd06d240e485a8405013e1c6c16a8270801f000c849800d20a6427c1bf8283036208041948d3d11a2271447580cf0dba003c45cd0b5207222b638d82d5013e09b2067d09f04020a0c0019093001a414c1bf8d3d077223444e288ad11d60cdc1948335037e06c47bf81ff00420154033806d2072027c06782d5216a0d84202826f0e261c643c690b30ad6)))) (q (q (ReplayFast.packedGroup 6 0x6d4134426f836a09ba138c1b504e112ce25284b2896b129425a44b7894a12da2e1c5af0b8507260d881c8839f06c40e745558caa15522e0c5af0b8116f62d785bc832f19640cb48578cae215a2acc6550ab1154e32a85528aaf19542ab41cd836207320e3c1b1038d24b649d892c921f24ec487461f9302187a458c9811161224e4db889292ef271c4bb493f938e24fa498c9c71261234e4e388d29307271c4cd49579356255a457c9ab115d23a64d588e892e726f44b9490b937a242a3f0c9cb0fc104164e581049213272c48448f3939623ca4bac9d512e924964ea8924927324e44ee497f927226a24bec939132d251e49c8946915325fc4544921934e248245bc9a7116d19f64e2867c911b2714446497b938a26823f0c9ad0fc119f64c1867c92f3262433e4977930a19f230fc97d0c3d25d64bd861e8bb725dc2ed497392ea176a458c9790bb522764b985da820b22c40824013913a004a449c89300254d4636881eb836607aa9a0c42104f61a4413c802706cd1736304864f0b99201e32f88068ceb16c433a52b5807a4ad2597c1bb165d22b60da88ac821f06f4087532583764c9229cc1bd0a714bee33092faa5e706f497952df8cba4b7a969c1bf25a51e460de87908983129c26044c7894e131a3f7c5b50fdd04462db811083b706e40ed41fd837607f20ffc1bb03fd09e60de82788cdb196c33646678cb6199a0fdc1bb03f507e60dd81f883ef06ec0fb45d38b62174a2e7c5b10b9d149e25585268987129c26144c5894e13122b5c65d0ad519be32d866e89ab12a426a4281837a0a0213dc1bd04f509fe0de827e84fb06f413e456d8cba15b22b4c65d0ad115be32e856e8ae319742b8485f8cbe217a1b3c1bf06cd0da60df836886cb06fc1b24363837e0d8a959c1bf25650676330819c94a7207c5294d35837a34d299ec1bb27594c9e0de9326a5af183496b533b8062049c09b8166a66b1934335c65b0c1a19aa994c64d1dfd4c8e3128192a63b132c25784eaa637008409752ff80820242978c68b0e11201e4108806a5db1b5c38652c78be605a295ec65d099a17d295dc389072246724e7c927119125662dd8ff292834e344a04953939e26044ac48c389964b8427588c312a51c2e35d870aa55f233c27450b78be2145a85ac64b0b2615324a6c9bd129925264ad89488b7f16bc2df50b38cb619aa858c4cb09d92266009897f113134862668d20a0d717c40b348c1a60223024b6c98112d9416685d9059041241aa4adc9d512b524160de89048b9b16c42e646738b6219ca849c1e3074d42362cc92d891eb26ac47a50818a3e18f283ac129027a182c0b450658b5e1fe42e050538ac20392650c65b194141162d8933ca073103448989279396249a7bfc5af095e16f2652c041017d24464ea8910994719343308ca18c1e19aa475c65111d5327e9d48910993b132c4b8c9d512e2176a5ecc81f10421a72583cc9d19423dfc64f865b0c9a19ac3078b0719462184652846b033e2f627bfcca110ee328a7bec5b126753bfe32d85a30c1a199a6cac9d912c326ac4b04c9d9942327443c8ca29a7f205c1e492c69a7b16d431e4d3ba57200c24c3c5b1130d24564de8914917f26f445f4d218efe15a2653c841107e1a72529c5b5107e1fba4e9c2d5248d17462d885d08b9b12e42e6499f8d6a1d524b4c5b10b99026e26785f48133026400a809a92cf01f4275494b8ee61de434e491f8c9a064a48dc93b12352416391827c920727544e948eb8252064a093c127024600c2470c4cd0a2d23761a5839491ab13bc467c9671187272c4a548bd937a25a245cc967139622f2451c13902d1201e36a885e8e8f260446746698cb619a20e5c03f039519d630486510b9d19ce32784b90b9d14e605382f5263913ce37086df0be9124e394878a88471a8c41686ee867f4e7c3f3802f0d39099e0dd86e104cd0ca634a868900c207ea15ac98111850aa6361849284d71b6c0efc6b50e11071635b8708823b06f40539350819f1a2c405400f8d22202a001c2c3001a414c0d8800f0402033c83a8003050a0a2c840909f05ca0bac176849d20ca40e485a820500b6027c38d86d32126047413888ef136e238400281ec823b003482980cf20ea000c14690b3050a4204145909f080a09aa067c00f001a414c16f82f12102080c8324003801e003482981b1000626dc47787472102080c83282ff05fa22e2001c00f04020b0c00690530362238400182e505d60bb48329039216a081402d86d3212607b424f800587360fea001c0cf120a23540078201001a414c0d89081042e080c10d909320ca42c417f82fd0db642d481c88ad11e224e44cf80032166348442590b70d6e1f5c38440038006423400690530362047485b837b0fbe073c002803b06b241142039340823b0ec40069053036236540e781df0239033e482800f0402000c846800d20a606c433a86ad038a42cc067904502060d5c1ac839b080a101c84f826b2102085c84981df89360fea067c00d20a61ac40ef90b6801f000c846800d20a606c4007906505ca0bc417f82fd210241d485a9039050a1c6c45688ef11e226dc49c88d5133e4bc41bc837b208a42dc06781df8d3e1acc40340cf80064234006905325e20dec85b8379208a06c40e58033007e365485490b325764bb42948742801f000c846800d20a6) (q (ReplayFast.packedGroup 6 0x1144024812f004e008420280df036a3ffc4068fc3249106d61fc8049025e008401380df05062034085802f005a121c1008449126a23f40da82691f8648d2134c80d090e509c7e190f9058e48220dac92f123a0a0c100837706e609a411882bd03a61a743658933222643a487990df058a06d2499c93511fa24cc9b2942b2402231c8e8542ba84e0b2c16391c8a84f3754434832684d346048c790d5013e0b1c134542182fa1144024812f021616dc0138021085a20347d882a301be5084a13837706e650a68c780f121a9509e4068fc3284b48d407890f8a84320347e19413a4923ffe078910a9ff3166c3364fc3a8421ff40cf8c869f6309f40b792b71f62408c7dc837b1ff13ec67e18fff071a3ec27e1c37706e63f0a98ec2ab120949b65e98f07833e325a745c19f190939664068bbf0ffe504a4b6c049025d24364b6890c9ca32f045ae8bd7170a2dc4435886906962f245e7926d0cda3bfc2d08ba7095e2ec2722c60510ea218443b8f5b1cb23a5c7aa8eff1c9a3c1c486807d056a4f12367ce671cc23bfc3368e450ae616842cd807d1c964c747284619826616bc30283c110d621a4a1285c10b86186432186cf1d3a3a8c74587e18b4219b2367c4a50cae205c1e0834b1a7e244c48c8911122a126c48489270fc222c44dc89d724d60e5c208883710ae10dc0d886b30e361b3c0e5898b11b5509632b8817026616bc302896512de1bdc4888971114a26ec4d3883709be34fc74e8ea31dfe3a12a11c6050c8a21d443088770b8238946f18e1f12de3bfc09988a51bfe507603e81569c8317f49da896b12de4c0448788a51c82269c7268ea710c621947508e9b1dfe01f47414e4d88722372720c5fd1cd6218c4328e631cba3bfc3368e410ae616842cd807d1c8e4c74726541396b6504c5e94f0380fa06b478b866b1ed138167498e551eba3d7c1a5813310c6219440d83a51eae3d4448c8eff056a3c0c301941c905f5084702882f0ffa1fec72b5421a83e503c3fc8b5ca83f1ff43fd8bc0905f04cc4178e050ffa1fec7b08e9510d621a469f8f531eb2246477f82b51e0a507603e93c49c0b20b4417940f0ff238ac43588691c3a388c77f866d1c0a37f2a0dc19f184d506631d9322a82f137c9f453a596b6389c6ef8e290bfa04cc32286571036218c4328e211c363bfc6fd866d0b5e16842cd8e031c1612bc26593a4a8272e0c21c9412a82b2efc4308bc2a8272dbc1a59411893649aa5c3cb8710c22e0a702c5730b4201f446a8e04a81f384c70b88611c29503604783f7027a4b8aa05c4bd025a19d2a04c5e10ccd501e36d81fea80b005c0494997815a00c2039c0ad132d004e4c5807300254e663919398a807029c13e54018f064ffe2ca856ca7fb018497f53fb895618f29fcc8651b11136626c8836a7ef1dfc2b453f585d20d029f9c6d50d6e1a729f8cca710bd0b6620382d8a7df1bf4381869ca7db4ce42594b2b928e236a06bc0d716564fae30793e4a7d3205c1e48836a7cf0604069819ca7cb193485953e3818e4d829f0c5bd25d614d29efc64325c24bac2de53dd907625d29edc47301c5270645889c0a7b31adc06792c893a31b0c260492d881a24b44e853d78fca202a9eac4cd0ad14f4e042813b02cd4f4617d92f8a79f05cc9e6c51b12e94f2e42f93c98bc617cc0b34d59809a130a6abc04d1aa71b0c26340d79aa6356443b8d5681a3034406b803086af019c1ab53c78ca64b940c952d58b2a4b529e0c6c726ed4ef609c92faa72718840c94d558be605b26a8c06104b135362d8863d0b9e013429d93ac9a9719fc9c948d5895e190c46a85be96572cac0d68d530c9a352c2b9866c9a972cac6a585fd278235426a5cb2b035a354c3268d591aaa4ca46a593bd165601f40d68d531aae19143fc8d4d0cd94ef69de8d50a78b04cc1e38156a787013426253c1965606b46a993bf8c9a4ef630390b29aab35546ac88751aad4eee06c92fa9a9f028c05f4d4d8b42166c6a68d4f095e132c4ea85bca77316649b353b78c9a25e630686668e2f1c5c4bc53b58c8a045c3ff85c0a767011c04953b180ba024a962c17d10864b1204dc06501354ebe2a6804d098d4eb695c80bea757176c98084ec8eeb148c3ba8568a753260c4c753a5913a1bdc2de539d8086024a9cac6b725924e4e3458808a71b13bc9c3c8cf0b79223644688d0a70b2f6442f5369808202fc00f80928acb1c942b28526a6cf13342b55361899615529aec6ef12ee263a9a4c6bd0ea94c2e290863c8283051c0a045539b2a154a97ec4af0b7e4bde29692eb92ae25aa965c9111a7d4b1642f855b0c794abe32184af255e16fa09fc13f00614aee36184c49027147c2b4480d90261a0c4064d218d4e4ac24eec13f0221275646784ea939725c44b24979913225e24e3c6b90989271602884c4937b134465349b78086011c2e749b380c617d20a0c1410061228630188a082df06f40b749ad9036424a19fc1bf067d26ae02592ea935306fc97b49a78bfa4b124d0c38f2575266e2cc8d2083971acc0e546a9837a1aa24cbc1bd2739223e350888e8eaf0a743ab4989837a26ca4c2c1b3270d260610692fc86b7085498541b5836a0d6a49dc1bd269107960d981e486af06ec96541b7836e0d5a1acc1b706b10d560db835483d306cc0f441ed836607b20f3c1b303cd09b60da826c84d3) (ReplayFast.packedGroup 6 0x193485985f70cd620bc406931b07e606d49c4811307824e745b38b69185a2bbc6188c33107610e403e90a7094211548448c3987322fc25b4c7fb0782205c5b48c3f15e2310409984d900fa3e0a5b4c34b1ca230e25b3c19f0cb22d4c30c8bc30ff60fe432690b30bee06d408983f31bbe2da45b085af0c8a20ec0b985c112ca25d443a8b6d1ff21f845b3851b16c9377e32c813507f24c6c326866b273a2d4c30c8bc30ff642cc2fb882f101a270c1f981b52712044c6ef908f069621d45c0833b1ff2422407080f11f85377e40b87fb01ee30e45be8b770b5e19142e089650dee25c44dd9416987310e41a5926b094248d25e1cb5307f21934335882f0c32203498d83f3036a4e249ce8bc3033e2e145b8941f0696423c24f80f724692f0e61d8c4918ca2c0c643834b00fa1ff48474b5387f220bc499818f07f21934417861910aa06d408983f3078242cc2fb866b17863fe43f0941b0c8a1fe42e0896f114a2d4c5768c1b1bc650725a9c6450ff217044b285af0cb2067c5a58b5316a220ec9e74bc3a83619143fc85c10dee26ec5c390ad033e2d3c3738b58970f20dc43a88171bb92dce0cf8b5892373a441a58e528c33063c1fc83f30c3211aca18490d833e30e230cc1b507f218645c1882f1073067c6234619831e0fe430c834b08d6211a30cc619101a0fcc0da938907f220bc42390f908721ffca08482f88d6063a367c90d1c9918661fc818f08d649b20c7c1b502260fe41f983c10c32063c7528f751eba39a45e98e27069617f440d8133074a246415a81571e0618641f983f9036a063c5e9864d035a3da20c7d38902260f040c7882f10721b3c6ef87ff1c8221943268e5c9073384c70288650c9a3d42417ce5916b51b3e322818f022617f436787ff10c621944258e211c36193433693290fc23fe42b98dfb1c06246c70546cf831e044c1e086450bfa17044b7890f10ca18fc3268e41274918fe70d8e4d1d35063e406938902260f047148ea71ebe2f54735843906961ffc935818f1c8118660da83f902260fcc1e0863f0cc6193441790b30bee18644308875170e191441c85c116e625ac98086ce970f2184a078e45178520e6430864d216618342fb8645107217044b7890f114a39347438b8700fa269a30cc63f07f21934859860d0bee0fcc0da8113105e20349c483c128aa38c430c8f6117ae39b47158f1b02660d2c7fe84d88c330fe431f864d0cda15cc859860d0bee0fcc0da8113105e21a430c8e571cca390c3f08ff91c9209a4727461987e60fe40da880d0c7e1934089882f10d237f41e090b30bee1834718883d28aa4c6c9c482010c32503c7ac834b067648d49ce8e5181ee423a6fec64d216618349c48e51179e01443f084c28c33195c1e081330c3213646fe4e31a8aa38c47548b851d0a3a54099865709b1515640b88151cd918fe40683f3036a4e241fc8113040218faa28c7fb0ff2383a31fc3c128a618fc430887728a2398231fd45309be22f4a2a8e5f17923db47a98133107a34fc3fe89130c321bdc31f85c0a8ab21ac0d68bd6a8a7514c754886b1d39514e43088771d3d514626f886110ee387c7aa8bcb0ff6393448693b4a89f480441691faa89b0a1414982912431512e145828d248905260838148a637005498d5449809e51163628922a5fb2f2c0cf8c8e9387005c013812e8bff04d469f44df8bfe511226cc5af09b225944b786f712e222944dd815709be20da48dc51b25f9175648d944289b701449bb44d98b5e17542e184db02ae22ec45289711386136226dc4db09ca25c44dc8836a88f04d40998b00a88b17ec3028bbaa887190c2e054418a0e13dc2fa46d98db21b5c2fa543fa87e15aa46ec43711b950fe1818568a87b3074a1dc19f16a150e65a7819f183550de5e2819f191150d60cf8c6ea867190c29992eb0b8150c661c819f16dd50ae360942aa85f2dac0cf8c34a85b310c0cf8b7e9237246c4b7542b857a248a6f1c1310266378c2358c14a85350a4440886b1c4950a670c88691c3d509e6119425833e2d5aa11c6610cbe1212a10c1331a7d506e6109415833e2d522dfc4af0b7d504e5d8819f18e143e67458bbea1bf067c5b44fff9ffe2c040d38bc69fff06b40cf8c8a9f631fac9594dc18fce4aca4e6c8611ea906d60c681b4917b38744358e2a836b117c22e83f902260fcc1e081b5117a24ce5ae819f185122f6a078839108f506c5ad483990c21fe4a118b5e836b0fe40be8451009204bc08585b7004e008422f845b093e117408983f3078206d440688471f6210b441c893310ea218443b80bf01be22f46bf87e11b0922f63fd8443249248748858399058e37021ccc4430ff617ec32285c112de22f448789cd07320a4c4294b45917a2734429493381be24ca423c0df108e24ce7ff886310ca2d143ff893328293ffe5ea819f19312d16431886512662c045e38bcd1dfe024c7e180c516893f0e87980f7207d24ce32b819f187232146458c910266206c2d785fd276a19b477f89650b36318c4b884cb18f5211e3fd94130ff6213c423942906e65092423c249057a42fc0759112836b0fe4024812f004e117c22e926d036a02fc4238bd7033e326a423c86b10d2211c3f0892f979223f60cf8c8c908f2f3c422c19f192509a625793de836b0fe422e845b08be127c93694211f8620342148847108a))) (q (ReplayFast.packedGroup 6 0x25f446d49cb82ee194c0c9495580b2032c1fc8b5b16ae190643b8b5c89bf12bc265864127be4b844aa894d105a13a2082c5e50be21452050c1a715e1016602c80a1020a117422f84df0346170643588771935137e082845f01420fe44e68058820b016408280a107f2032c26f83f30b82272c4e6c86b10ee2f5a4e5c3f30196016405083f909be04142e0846b12492706348880e924b069c31fc8771605170631f846b0346170443b8c3a8b831ff432081170b8225944888877026634fc624463f8ffa045c43586410b822594488863f026634fca29463f90ee39b2082c3f90196028402c863f08d604145b4463f90d621dc7b040a181420fe431f8bbe81430fe406580a108ba3ffa31fc1ad00b1028602c83f907e618fc0d683c116de0284235890f90ca2f5231fc05907f206b45e9405981960fe41f98059078239745e38fff1ea217f408b8f690ffe4ed44b7890f08ba18fa02cc0cb00b224947a9846b13992496065805907f22eec0cf8c8087332cac2594059924a01641fc80cb0732270447e8861285a032c1fc845f25f9270640681170ffa126c8ae843911f90e6649281170ffa032c02c83f3078227044068e5f08ba38bc21c883b22ba128422a913f0732350a4e0c9c10196117423594529383249408b87fd019601641f98405069620348a4836306c21a2c3488021004e126c24f846722ba44fc0ff8281087244ac89a82c51b8d26e62f18514925b05fc4ee471782e610e441d8716924b0fe4065892516fe0fcc5b589b915fa24ac0628b4108d224b24dcc46b125b2f2c4308bc8925704d42ff817312321d1c0cb492581960fe45e4886108be2f2a48dc1770325242e166885692132dc41a58b84920f22a44ca48dd8ac216a2458c51b0aad1f864358b04827f050c09f4717869640e42ff46198caa32722edc7810fa5170e32587e0872b195426593aa87274c042ed42b59c4a1b9c6ff4119833e2d7a065c3f900b20ad40658393072a0fcc08c85c3101a126c326866b0a523564326866d0ae619ac2fd9439126612bc3fc928d109e063a2e1c2b50c9a0f042e1864d033e2d745a887e110ea2d622e1c66b0cda17ec2d7881718522bb460d8c1d0ff204cc3f08593215a307c5c386550996270208cc3f307f201640658393072a1c5c32681b507821ff41a585c3022e04cc40681192596241a2e1c7fd0e2e17ec15a864d101a22c432185c3095e16f44b289110c3217fc5814619869606d430c48b18c9a19b41a587fd0bf616bc15a81b511ba186440b8b031762196409a85931a7e2ee448c84cb116123763358ba717361f84446c8751745170e1a587fd0c9a06d4321866b174e223421c873d0b861154596488d86962e9c57a8439107605cc49688528e2f0ad432681b50782203438b8c17033e2d2a38bc817105e22345788659026a1ff42fd85af10ea19ac5c08b771ff21f845bd87170996272a446c7fd0bf6205c08b81331f461364335819f187d20be6248819833e2e1238bc645276a16f45bb84af16f1187e0bc85270c790e561c980cb00b20ad432681b507e60e546108c410696203464387fb0c3310e424d85c3832649ac1cbc17906c10e5632683f90cd60e540cf8b9e872b0fe4a0a864d00b206d41fc8395033e2df21cac64d216617dc06581350726205c1fc83c1069605cc1d2891912221d1c4dc8197033e031c5da8ff9177a1b9ca0f93e88727016415a83f921f20fe41f9805901960e4c15a884687270ad440683930ffe49b21c9c64d2166178c1e081b5056a028408b8393036a126c24f84690326457489f863b02f605e442f83610f22452489a834b06e60a1c75291231a92213c15e915e8727028408b864d1c8249b208cd149072a0d84217811582f2064a050c5af288e27dc4fa8b8316022f4c1a581730cb219143ff883b08721034494892b124a242c48a87470c3e2724726839307420e940cb88530232045440c881d0142016c356871681970fcc06583f900b20ad4a1840cb87e6016415a80cb18660fcc1fc90de856b19340bb849b0325032e02c864d036a0fe41f980cb182a067c5a441b582fa11440c9418f8c8612bc9f040cb80b20fe41f9880d0196063c0cf8b70831f0fe41f9818f033e2d820c7c7fd07f20fcc41d8439033e063c0da833b10ea2db20dac4390c9a0fe41f981b5164e11540c9924902f20d8493580f706f2429c12491b2836b10e432682830936064c924817b02f20d8493583792366012ca158923253e1a04144827f2439063e3fe83c122ba128422a913f07322c9a065c7fd078230ec6168aef107610e408b915d0942115461c913e80b32d4c417861907e601640658c3b10ee30d2065c3f307f218644178059285e21dc0d18b7080b30fe430c84df105e063c40683f3036a4e2408983c116ce0164065810590ee068c5e040cb9c1e3d4c748891b0ff610e4a08405987f20f04100805910ee50941e087f90c8a17044b7890f10ee0fe4726942c80b316bc09a8659102e30c470e8acb17922b3c74e87fd069605cc69f8913123211a448486f7020a0ad43a388b11b8e23741cb85c3278a065c06581cb007201644464c319862068c5ae4c318c8204d43fe85c112ca24440d18d3f17092d9e26f8b6916ce2f0e64681ad16052da6643887719012d9e32287f90b8221dc4b78c431846243c7264b5396a618645e187fb07f2) (q (ReplayFast.packedGroup 6 0x102e2e584c68813102c30e84089f5b02b4394912a9f533eb47dd8fd905223ea27ddc2871f753eb67f58fad05163f4298ec0a7263a116c69a54598cbe196ca2c94991a3a21dc6894fbf802a007c05f4fb59f6a3efc14882971fe13efe7d682951f7d4e0e02686bf27051dde3be87770d39528e0d68afe9b6b031c6da54a18db608bc35d81db002a07eaa4fc7671d9d527632e8661018a526e0648c7ca933197c32d9497a8b2347aa4acf631ede524e4328f70a923029c98e548f85fe097a3f7c7ef0d393f8e7f18fd9051a406a7f1c28b052e3f8a1adc1b306b552367bd8fb9040e3f2aa45c0610121400e2f685df02cd3f36344827c9f8f27743774fbb850a3ee27dad01b1fd60a4c7dc4fa59f6a3e947dd82051f993e96109821f1f493ed67e3900304123ed2a3fd47f039952260538278a90f0ec4a42c6db03f10d663ef835889bf180426f54838d76093402281daa8db0904a36548192f62632a3fc8a911b151f612987cf068d51ee7b988731ec951e62858094a8ef17b42ef8168a8eb1b6c0fe547380c201741825471816a00c2a37cc53095e3132a36c6db00c207f2a0dc65f0cb651b4a0d8f7510e63da2a36c65f0cb63bc4771886b1dd951ae77181a718b51d863b08db8a8d31b740fc546780ce07daa32c0c71b45518e38a8742a59b154496654619f723fac1018fcaa8bf01840fd545d80c207da816c6db03f5408e81690231096406a816c84f109a40b27facfeb109a3fd2a2cd45910ca516e4308d0ea8b3346c4358d1097c703240628be2a8af343ca23c8651a3950c63d18326a85f4de49e748018d621f7c40040e985e603a2a16c057274950ae36e81faa84b221c438887d1ed9507602b81eaa837197c32d886d282f221443c8f6ca82b197433080a323b5504638d826c9dfb161c2bb85851df9503e35387a30d9a27d40e453e98f464f8636686f0a79f016c16b93a4a7571c549d553c585a64e929d5c799109e1d029d2c6d303d14e7605180e0a59721ac7b2526f8cba197c39486d50f2549760568790a4b707a4919c6f1240f25f447351db80ba038258ccb1917ca06b45734b19834e067c58c519f8dba4c92074c65d0cc202b403380e887470e041c291b28743089410f918e82b30e8c2ec83a0829305640a45195815a0bcc13e5171806e4ac28a6c06d00ce15aa8a2d32d0e85450628089aea2570bec13e511fa23e45041c59190a23f0dd41b9911aa1f3183c0b443bd8be6217c36e82ff077a07fa856d0ad229a467c1bc925aa1bf0e141b79182a15b42b48a28385232942b61b6836f223d423e847838506de465a847d1a306f2497a82fc71d0ea51dee3bd84d10ad1415628286b9008e131a0c7c5f9031d41260538280a073011c35c850509893ff61ef83c907c22c327e1c2e304f93e8e09485ce8b0316048d09169042241522c0c581040a08748334581a12a081c8ed44df8b02137a65dccc10dce32ea6fecdfd0436083c11390489bfb37f4110820920bd37f66fe904c9f073e0c90b91ad050a490a7c1cf83050e0a448bd4f83a3160a2c8fd4ea98e52500a74ac77f0b4a1f6a748c10b06d13a1e0a780829cb308240e44e538412083c8c34e518f7a077a727c023004a2f62726c2f503f10286a1681ad0141391602c83fe9c83050c1ff4e31a2ca032c8ee4e0fa30246fc144918e9c130b8c7004e059b2609946f34e018e5209ea6fec21522c537de12293309bc7386c74d834b1cb9377e6ef8de324660a148cb4de385120a348c14ddfa40e47c414991709a7f069c6234c9d993a34fc8cd8389223134fe1c3838522913276931914107224642620cc4124de20c492e4c41906a20b49314c39805a00bc5ec4c358d8207621abc6dd06ad305636b88268c83143c12a851082870fe460a8b5b160a19040a14c33984e21dc6144c3190ee2992616ce2710ca38a260acb05035a050a5ddc6870d32202a5cdc6850d2e202a5c3c0d901a600c25b4c5a516cf1f6c2b087d296c3013c2e94b5f809e014c2e74b538d021e325a8c26524312bbe328896892c3165457748cd8ca206d230dc8cd12c2232c32c80c7099625cc30d8554960b4efc02c49f78fce4d8a4ecc80b0d86173a485c7050a2d19ce29280308aaf1824339414387f22d5c02c849b0aae050a481c049009a173a2abc19f18460124328891a8aa71d9c265851b0aa6215a0a1c49b07f20fcc6ed8e1b00b2050c2ab42d9887638720a1cb570266205c30283c1033e308c328845d08ce05dc24f846b1bce364c0c98e1f0226049441e814301ee055c45d89111206242c1d341439c3e2d5c0cf8c230266205c52f8a5d028600c405a80a7014634e413290e1285203cc06480eb23f2382483685992739050e41e814325f6030406c8e090ece215c4eb89d9122a23d416c83a48aaf126c1fc8b5707e6376c0998e1b102e181452f8a5d00b20f0424f819f18461944235845d08ce05dc70f8de71b26064c41e8113024a27dc018814325f6030406c8e090ece215c4eb89d9117e25840ab80f700fa03e46fb92410aae50a42cf851b1c0127de05a80a71a720c2c13291f492ab032c35a825a8197012ca154059819601644aa89f7160a067c6114b0580b2032c4fb8e1b1c3a21842358e1e95e3028c0714aef8efe147c3ec85690df61c042f793f0959f16643bf87d895971a0c1b149f7835a25524fac6f113bb) (ReplayFast.packedGroup 6 0x1fe470b5579818a24aa46ac07f0b0a1bb446a55778d0e1a3c38444db8cfe136aabac3d31bb555ce00a80beaae3028cab7c05d01bd55b603f8b16aad70164aa353c180a64f02ab4c7bf10bd559e1f083d51bc1559634086890e11558e027937aaac3142c387555f809e547aaaec6810d062122a95c10b06cd411632885d3208a54ac9e1555b8cfe209aaacc7eb104d555e0fb81f900d613caa93c19f163d22ce94f9255052246fa391c6c3278504c6302813102ad185e0598280899f133c45945358e4609fa298c5310c2e14d2823d0472a4d55560cf8b0aaaa71e543748cba938f13fc4e355518d8e1512aa7c42d08b24aca832c5fb20c955360cf8b20aa97157431e5549830e18f2aa3c335094555163448752aa87013c0975541899e022428a400f8d02003aa9fd52926c554f602e8090aa77457c0a790beaa0f205ca835539a4fe468c1109096a08f05440aa9046aa6f05448ac5535853a0042a99c6c3009a4dda847d08f229e44841b69146aa630adc3ac552f8bbe18f2a96c7e729fd54ae35e86bf0ba554a634186910ea5549e8a7814f212d4f765ab843916fd196632c93dcaa4b1c5c66855238cba18f2a90c19f1791547e3608922917f22fc0ab551d8d8a4deaa7bc651208a53da9c2c77f2709546e2698570aa33194431e4f7d8ca227664ec8f7caa2f1fe40c7551584ca482aa89d139029e41f206dc0db00614e164cd8acf0c6e148c37f9384aa23188c31c8192aa1f09840208d519aa20982a86c07d1c85542ea0f8b5ca887045c3fe94429bb31fe43fd8dd89aa335440494e959d2a1f4aa84c73d0a6552fe2cc94beaa0f2054733550580821442a81c2392a03018404a54ff8d8a202aa51d4a3191153f62b68571099a16b2a7dc07d19e138463fc87fb1c2153e636282a3100553de4d785d2a897182ca25440f84ca103a6eed4f707aa0f846ee54f796b20f245b654f58252536418ec9b702cd0c5618a831d164553ce00a801701bd53c6190831b160d53be4bb89a2825b04940968030a9db1bec3808ca6a9d72e240cf8c4ca9d325b40c951fda31a473c8fe4407a4f2483c203925ea9cf48ac94f828b237d37b6a7387fb0ff237b2a73cdf50ffa3b6aa72cc5b033e2e5a869d10721a60a2c87354e3833e3142a70c27f29bf1a04491461f804e16dc30f54dd833e315aa6dcb75033e30f2a6cca310c164aeca2554d78bba17ac0b34e0f9c1e535c14982852455535e92a828d2401535634086890e19534e09b8110a9a317742f58168a58f178c96354cf837e06ec1df54cd8bd216d41b383be954304f4550816ca99748fc92485bb227541ae2f0906aa993145c28886b926ed09de328860b04ed531e02e94c580820252a61c1af034a3232640c1a5035e32029c3c1a5035e308a274c6010c8e12bc3fc938709d153062c186e711a952fe3c193d4a7bb05cc9ee54bd81aa4b7aa5dc13b010e059a13bca3128961b0c48184c484e709dc13980bea89704a47be49c18d022702a07c823103e0d929fec60d0b2e199a9dac1a5160516fe32185bea55f06940d78afca54b086ca0745658c46159246ac5f911a947b62fc92ae95bb181456e4e598d4e39621d1c3890745473e142944a934f0f1c4d3440b8d86102a8b6c23927f9394636a8e509c9b1b7472643bd80d60ef20a4c05f02913f0e3948fc29bef01146fb51698bfa4ed24cdc65f1335072e0d881ca8eaf06f43ab461d8c0e1872339c56f0ada134c33948b38b6222ca886c5b10ca23e8e31e8565815e159256ec81707aa20da0c1c18303392b0625386970d0a19448e74aa5954a21fc557c87715292a9654c888515c12a8e34986970d361a343428fd910d62b72533ca6715460e0c1c691a2954749e494f8387235d2a862f183be94cf4a0c8df837f253d296e5508a5b0ff2299a550c7fd0ff62b0254ec6970d0a2042518c6511f4527ce34b8685101619344f98a310cd62a824f9c9f31463067c9f58a0093e71934518866b13e528c60cf93eb13f127ce342868d0e0e00ac0ca8025154603844f9916923da2a9405e8a31018e2a7451986e70e724aaa518d113221e1ce43738a30954b00ac0ca802501c2169c7798aa5018e4432551c9f322d242d45518aaf10ea45b2551c6850d1a52e438384a70c9227cc5508ae115462b0437384af254a1ff453350b5894e12ac85a516d894e12ac85a8aac9543129c32489f322d21cdc8b68aa1157e12bc95387ff14c552e630685970cdd47b625386490ff21fec52d516d90ea27ce0cf864d194227ca324c6070c9225a282cc4a70d2e1a143038649239d37f66fe9059042a08848b651cf901625a28ddc8490c7945a634286930eaa02f43a950bb993a45441b69122a0cf09140ed49f1834e067c4f84dfda17647b410391ba930337f48e7898122d2086483354b7820a4b8aa5ac4270c7952ce2c2818ea96348e4907829323e548e6142828d247152be23083fea95b412416054ab80b252a619d84a2a94f0ce42515199904646627d1c60b1f4552960bb863ca9335264442887315c5526654a886b153549a625584a927ed473e6fe90832316081c8e751a5848e4d327eccfd910f61a747dd8ae08b9f19442e75199827a17d2895d12b233246941b9927aa3330db41b591b0a2574664930837f24d13f6634e8ac91f77220443a8ad094bf24ac52f4989814e262230ec6490b9d))))) (q (q (q (ReplayFast.packedGroup 6 0x3416358839100760732679c6a70399269e10281cc84db239c478800983d2002413648bb8efe2f649f8481ba88e2c740d58ce3033e2fa440d8d052cb2343c2358d1d0c9a3fe468a88631a35206e40d966119e5206ea238b1d0356338c0cf8be908d634742318ccd103604cc32b860300fa132cb3189711176599468589a719855996b2c93bf1a1d598eb2c8d0f0b5e4efc6855661acb24cd46875659a88e06b458e5447a7d6343cb2c93eb1a1e346c0d78ce308d6511a299c9510a65597e4318d14acbb0174578565b8a7e19a2b2cc1a717d1595e09488ccacab126c1fe565387520d82b28c1030235593e9c38c19034e37ba957cb57035e2d325c8d2af15e6069c5c8564d8056007405f564b8052006c05f56498a4615c2b23c321064636a2b22c021004e038ab21c30106ae039423d878eabdb57b4b218871110e3daab21cf6310e63dc2b20d63f1dd621ac76f563f90da220c4428f66abdb57b4770563dac6e337c68788831a1958ee4958cd0ac6358c472f5637ac6e220443b8d16ac7321ec64b56379a2a21ec68d56359932219464b5633a6b64dec35d85149b3b36746c987171b8d58c643b88751cb558be43d8ea0ac5b2204649562b84c2096403081feaaa721dc43088751ecd470e02281dc9c6347648e1828f051638c26fcc0ad04f132ee43588771c550c76aa98cbb0dda37e2095c60b02560c72b14c7e706c5589e713887f185a11ac6f9562582e604d40cb56238d421b4427387ad0de15886352835b2c0312cc49f88de9a671acc469893f2c020732696c05d0126005c07149d588d634cc4348d2d0b8627520bfc0a3012200c4ab7817f29a5587e395827eac3b58748cd926b06fe498ab0ed61d23660db493e561d86d60dcc8d35205886e0994902561b87ea41d2b0cc63b02f234eab0bc91b0936228ab0ac1771a9e067216dc1e305b5584e43588611c3958462b4856d09a6037ab07c05b059607a204bc0610466025a88dd11b06fa469ab06c45b08da0ff21e7c487079e4afab05c72b04f558262d885b51021581e40b83d32125390672083fcac0b11c441182810e56217ab01c84310bd44961c5838d06e644948e88dc1239534a61d88d28ac03045c25a515189ca12ca698c4210f2134a617e823103ed349e0b083fc9a4b0d841b180210d1607fa691d14b22a20e3488d49d59a4a19344ea93bf1a51275669886050ff24ca47fc866d1a46349c2b984af2b4e01f426589d4abff1cb413e55fb9b5a21ec6d455f9abf6219443f8eb8abd757ac43f95f8a977008c01480de9c8b39141fe45658c7215922dfc5f90b7d4d4e30894ba8c2f1cb430b4d3787720bc42108d3726a60a0226cc60309b135363288d4ca58b1974962461b8af6186a2a9c81b0aa54e362fc938c918715d44614aa38cc62a8a749c7ff1d2536de06380c51b6d57f63bf9592abf73adc4398f1aabf33bb44398f74abef00bc00e812eabeb042caa14ced80fa33b225fd445097e248aaf9c07d19e557c62db85b506c957be776887b1dcd57b6777886f1dcd57ae77788651dd956bead78e2b10f63892ad7c86f10ca388aa49d5af10f6524aad7cf6f10de3dd2a8dc51f2a35564e32e851f0b2a56bc4094105811e04125b1d593169a0f245b153fb8dfe4feaaf4c04b2b410416308810502d5579e3f8944b1bd94fee37c869c9b331ff46cc4f3b8b664fea706ce0d1e7557962be8eacabc74a7c90e82892491578621b8e7c9bb3376472b87fd1bc1250e45b89428a1f1c1428753ff8a3e4ffa840c65d210152fe28f94bea803147ca0040db8a8614f42b440d581aa036aaefc93f131d164628f859127a9577632e877b1a7b1a749778d3ca7ef147c2ca93f6abb7333c3748e649a7717ac09d8d3a89a313442fa494b94a6252a6aac5e31aa95766aec8b1107be2d32aecc3e107d232e2aebcc61016209f2205c0370d5a073218ac05108150c2618a8b4306122ccaaeac97f11cd574e08992c687cf013c99843e587b60f941f38b0aaba30834a1640cd9612033458a55cf809e5472ae6c4cb0aea13aa849c1352125572e35f86bd12d123060ab88c12161572642f878108fd571e3448754ab8b017401855c385aa09c2ae0c037039956fe29f8d58ab7b031c6dc44bf897e174aaddc06701bd56e67fc877f2b6f166c31186250ad217bc42f55b596f615d45bb55b382fa23aaad8c64b194141963229064ab5f179c31e54098c96164ca048812ab5b203431b862527ae12fc35e854cab5718f43928526879f0f3c1ed83e7169138363fe8e0cab5328c4a6c8129008e0592ad3c4af0bf6190c2de55a5ab36514470e55a386423432ad0c2a30021567e14193ac89831afc260559d895e4a32acdd4510ffa3d4aa7ac6510c1653d259fc0c5018e2cfaaccc72d0a4d565e2bb92e0a7c7161428d93e2ab2b4efc5c75583a46e0a749054d918ff61fe46c849878c0e261a708d5831c22388a264c4a90991385e3fd8e16ab270f841ea8dd6ab23208c42f558f8e0a1f52630cc6102dd563635a8706ab17194440655898c7a02a429355878f22185c0bd863c819f19fc0675585a4fa0e2c8d3511fa23e467492c83792295240e560890325c9209e3418826ab0738443fe8f58ab0349540789112aaff07fc26886dd0ae155f627981fcaa8b19fcaa251bb8d2e1a4c25591ba8a4b12ac2928126aaf7095c59782609c2f) (q (ReplayFast.packedGroup 6 0x5ad602f815d0121496e10486d100b6496ab59d05504a61414a25809892831404b5080928e7f250439f435982060d62b58d3eb0b5934ce4c789951a6622a404156af8da25a52833c04520cd5ab634886bd08ae2044328817d0e41241e379890701055aae007875aad53577c37a494392860482b53c4d701255a963f68366900b16ec01e81030fbe0df440256a390f23ce2b50d4d909852cae17395ba80ef2cac0e5401380ee004ab13c04101252d860d58c3716ad014e0298b60ac2f04fc2fa4807900e1c32b09c73d0a615426265857b0ab1399e28d9508986f4fac61b8e672c26386a733cc3710d6589a72dc6510252182cb0b4c37986e11ac9f58e3b1c36387443c8dee9c77589c43b8df5110a389a61bd3eb1c3e38ac43b8e2882ff0174020817e84d318043fc826896db30dc71d8b6d035e396a5b6cc371c7606ac9f58b6c9ccb1c9c2934c379cc630dcb50819f16d9398e731846b1cce218473256a1ad42069c61b846b1cce219473256a1a7d6396a42bc767107a215ab4fc5610f1d5a66434886b1a1921be43788631a214546352915080131b4c38d82d3001126169a1891d118e19dc4c25697a42e47941689104ad2b07a490386eead27193c25c854cad1f57c495987ed0c795a2e04792e285b70c4416d568780ce0bcc0fb55efabde21dc4408ee8a77704ec9dd4e939d263a92b0dc0230052038a531cf5714c5586637b9064ab8f306c2578c20ab0b059c1278168aa9716d41b354b78e1e09441298164a58304e40ce51cf9dce0c5c6d551998626372a705d4f101ae0c6418f8ce09b2f382c3b28d969c233d5c6134a639c2230a252dca5b14c5464605780e29eaf3d5c64b87ff19093d5e3fd87fd190d38463fc8c209c03197c8cc4ded82ee282c50492e49b7f25fc1364dbd834a2afa6d7c67f2b8d2afe6f68eed1db21ffc6f944d589f2018c26a4a63957e298c3ff8ae09b3306946134d919c223dbc71087ff1ead35ae6c88d991b7d34ee09b8d3a9a5f1c942ad852698f331e463f8765192931e63b3876318f134ae3b187671ad52fbe0cc954a93ab27546954b2382fa10a463049d5a7d62c8c69781ab033e035c4ea8bee968311c4b058e0110bd2a8655092c1251e1e5c9484aa1a5264a643d6929c937f26fca2691cf23e926fe8c391af051245d2116cdc5045a2d041548dc908d65a1a154c8611b8d08b6550849d093e28fc51e822d0552370c19d8caf0dda36bcb3889bf10190aa637286e90dce32bc6d7808f02ca0aa4a5b422d845a2a8424e849f147e28f440688cd8c1604a44668a3111d619440b281692846011cb0c49bfa8164b94475422dad262a843f884651b92205411688370bf6586c6de422d88ca3724b4988691b860ce4695833b195e04f424f8307137e23a48c88daf25c601c41165191937e23a419c8d2b067632bcb49830700fe08b611681c31b25366e41a88312535348e10e821122cd2a8624e849f1b262a84b478d9b2d2a268669189a12b09366e550968f1b8a364c24f8d9b07c20f7c5a08caf048a05926cdc49f093a364c6e280cb2d152a866e28d93093a127c8c88aa116820f84b4582b11a564694aaf9697188249f41be914a9543364cb4c968b07920f7c6cd8caf045e091455056998562557c6fb8164ad17371cb4587fb250546466c9849d093e5874b4c837707060e361c69190ad3b0ddcb0e56999b26127424f96992d375a6c1b8838723255a6e8ce837b24b15a6624f849d1b265a448ae961d2d1f5a3cb4456918746268493e568fad1e34acb4c9690ad1f371419c968ead33364cb4bc4431b8d5a4634587e72d225a566e296939b260f241ef8d9b195e119419d8dc910d2370ab48cdc5093a127c93e882d24ee5a44b3292791096371ab48c33b2d1f370cb46c8751b8d5a2e3fd884f24f95a2608592b308b20d9ab43c19f18194e36257938cad0b08fca3a5683806a1a8c27285bb096a577c379567d82be59f2b40c037283a4de4958567f855a37dab3ec043049e54f2b3dc2cd0ed959e609c8182acef1cf439b8d72aceb08ec8165673ac8a53a2207c83b0876103a985d30b0d3901b603681faace304ec04392e29387270c98d80e2acdf1d3434e566d9086115ab35c27d08b609fa9d3d3a7130955b617986db264933b6ab6807b19d955b6ab68b9eacd31ae426356678a56138c25956418c1e19ba1c5c03b07164eaab1fc7cf28821c3aaf6d5ed2c7e590444088691dc94eae35693aa84df1c6413756658f96077a9d5c2972756598699681ce871f0bac176838ea8c72a94a17ca8d15a221e456452fda5fa50bc6e288791b4d50be43f88771b554bf66e88dc7110a36b28a4d42f0399305624f83448daf3ac42bd8eca8767007c00b8094871f0ecc12a83fb2cc2305412a86d703be1f2c98e830486e70e3c97e9463071a0dcc8a4438facca0e3c8d9837d23250e3e1ba838f2335599688c911d06ee448aa31d2fd22860dec8ae52fd87220e2c1bc926a991f322c6468861191d24be5e58bc910c22f1a3f0c7e125fa218449747e1834e06b43f0535f803e005c0484c1587660954b3283fb07661b5c12a846926be305428586830e194d7e1d986d708d21f5c9af8c148f3b1e74a3156658766095424f83faacc71e6ca315153acc600ec01f9152acc7447401e91a8acc30edca36565982be064aa23c1630a1a0262685c5070e1d) (ReplayFast.packedGroup 6 0x5f479d41c383862a1c0fe81ab13d907f66ae81c3150e21fc55c41c39572070c55b845f10c22aea0e1ca5903862acc5cd8ab7094e192455a88771571070e017869706ce29e455b801d0d1a1a1401285b90ffa2a746a28a6907920d2c9318059144e07f49bd91d72336078c10181c3147648d41958a329a8b2adc2dc802f0d2e0d9c53c8ab9087235146ad95f710ee35769f58ab49ab716e454e8ab70ffa00743428d491246115493e915d06de49aa6a4cc9d21760dbc1bc91a69a8b00bc34b83670b722a7400e868500b20fd49bd812f09360dca6a0c24d238534ae97d846701c5300e319862d0be91dc638a86ad0e824cb48b8476f818e36ea33bc76f0cee1dc25fecbfd2bd63daa600cd191102344a5fed4171de221dc7724bfb85ce4c925fcc6a309ca00f25fbd2e30c2242da5fac2492a392fce29f96a0966330dc0d68b3a92eb218c6e545338caa146c4ba853295d3119c2358b311ba6119c2358ae91662373c43a8dd496632ba42338b311b9621846e64b3188ce218c4348dd0917317e445c85be95d32ba45988bf18c9a3fe2598c17715d22cc40ce8b3d8bca4f9259cd07f166f03c481b4b319662119cb228ae927d6126c9df864d29d12cce3f1955b10112cc657485c308ce19349f28ff90bca4bec4a48b2d814655cc578494988aa529a2aac4cb095e146cae689490aa90e4e26583932b992ca65948b0900fa32aa594c07b00fe2cf2574c46708d62b2c233846b055337241548dc495972b2c43588771ba92b2e6e988651ba1262e0d986d313152756565937a92e74144106916692cf21d46e7494d929a452c0aa9042929b05440a790909053095ca0382608c3718f429b93ac8ab3045c3fe84d88aa712bc4b344ed85de0d0a275c4eb0aa6186c5fd84ed1b16357c43a96ea89db154c2758bfb10c221a4b748d5c89d72fec9df84eb0aa6186c9f5864d0cda13b42ac8d771ae2164c2cd8ae91b0a01f4a6081171a8115662758bfb0c9a154c30d85591ff235ba2acc55310c221a46c144ed8aa6186c5fd8b39166221a42cd8b3289d7154c30d8bfb27d613b42758b3910c22cda276d6d517f513ae0cf8bfb277e01f426586550aa6180430d855912be253427684eb10521b9c4ea8b291ae64fe42d780d712e6118c0998b6c96532fec9df85530c362ca42578d7710c235d2594cbfb0b86154c30d8d6910c2359a4eacbfb277e135c5fc96fb095e170c5fa45598996154c30d8c0317f6193485985e50c36198c97d80c10aaa156428d8b2d17e227542338b2897e3153c69587651b092cb62a9861b17f6198c2e18d6910da1d9c06b846713a92ca6b6780d6964f20b49ef4ae99ac6154e30d96d10c3636245748bfb2652356c5fd8663164e035c23389d50b86359430d8d890b0a11746a4883d0c9a118c7fc8d450aa635b2593d6db17f52ba66c088631b0d186e5fd861b01ae4fac0d5861b01ae2cd443c8b368c375bf45f98b2d2da62ff423584650c3630045fb8bf115d219542658817026618045fd93bf0b862fe45fa85af0ff225c44b295a68c37119422f96d32dfa2fcc596860108d656dc063819f164e2ca4b6f88170c365892adbc19f16612fceadb8bfc965b2fec2358bfd2dfa4ca45f9819f165956de3bf95b697fb2fec2358bfd2db72ffc0cf970097fb11ac5fe96fd033e5b6ab69cbfb2e0a183cb698b34ae0b4f945fd4d639ace21d46b155b797f656dc7fc57038bc6217ab80d3eb16695bfe2328b6cadfb4fac5fd4bfd980221d45fe4b5f96be5112b7dcbfd17fe1b9c5f956f985c237e2b73c50b0b595b96376822aa3a745941bc91d2ad9704ec0b656c988c2517a6bfc34b24c52fee5fd8d7ea0fb424424e907d20c2080c827515180fa42426bed32d03952fee5fd8d7d2dce5b2406b50998b72203281ac2cd23a535f65fd8d7c9af700e48a84d478ee61cba367c7ff022e45a41e386ce9a87426483782d5206934e6691906297f75b94b6580d71a8e5b94b6580d708ca350cb6580d72dca11ac5fd8d7b2df234e44ea56e590ee21fcb7280d6adf35b2c23480d6adef473487782d123e95bd625788c2a3ab0d2c21c91d506c64e243ae87e72252459c1c891eaade716dc2d8863529d15bc617f9468addf0ec4a3456ed808604bab75d3291b095ba69948d82adcf069c2358c009a7303144958d389a8f117c6a356e588d6069c5ff56e392321d1cb1256e18b324f52b6fcb27026a2ba2b6ed3eb07fd5b6e5998875166d58560bb96152db301240c94d739aee21a46b950ab895e42aab69c46b2da55b5e2e1875a9adf35c44308d6e917322e40ab56d58ae65b32601cc0310c23002b69c19f17fd5b3eb6793f8ada35b44433886d1b0d5b466c488791b155b3e44188711b114fe66c0886d1b0935fe9fc96cf1afe21846be56cf90ee21ac6c553f99af64fe46c356cd8c9a19b2b65c87f10f235eab64cd7d110a361ab63c6b50f7a1d5220cc41306c5105e20b8419088902ae0cc80ab2d8b584407256c39b52370c43f8dccad8332d4654887f195d5afe29f89c6ad7b1ae49e156bb8da2084c02d82d12d295ae6174942a87df0e6c1f756b78bea0edcabe48c78da2231a903c6cd0de226349a182d306b5231e3789207118d4c860269321275948ce2028368875b085436884e500721aacb10835b0e7648ca01ec03d0759014e327805292874ad401e85bb1285))) (q (ReplayFast.packedGroup 6 0x16c479b8f758d3e1ac4b048fe69e774e0c7f04f37934e072401f803b1fb63e6c9c18dcf03163f5a77bc36d2be23f4a772c5b706c9399e02085b30b6e028cae24e63873a29326f6cdcf1f7a0a3c7d34dcf852e0a2c7f04dc98bba54ba6ddc2071b2f1b4c9e78d95abaa1db24fac9f5256135266a48ec69b171af4b0443e387c6330a6c4c67f0d021e2a6c3c58b0b1e3bda6c2c5b12a31360e012802b01bd2ff65fe8d6310d621847714d818746104c52c4d758bf23dfa6b9cd711ee221f47ba4d7190ce21c47b74d6f9e2e21fc7854d6d8b12163c77a4d698bde21742b44d679ace21b44338e269acf38ac43c8e289acb12bc7ae45638cba179c2b1863c9ac72ff4439886d10ce3da26a4d6a31e6d268679688791d7d23161b988c5074726846a483a3223a0e1c8ae438d871a5a6cb0e4d5d9aba3884713887d1be5357e010802701bd35766ae8df510ea37c26aec88310f2388a6adcd9111062afa1c6d69d071935264d083a306fe0e0c8914d47a5a211fa6a2c1cb14224a22525c4292969285611c8a149493292492787ab24a529263cc879f249928de06295bc940728dc5014a458ff2569a51bc02f146e56e45258a4510c22922520c593147f192c3364a379482292443a8a44940728fc51b81a715d2280a51bca3f035e28da698c4e50969111e1f68447073648ca543c0a30ac2019c5434d2b8d421b3444793a90de132763e388dc942f00e4b1049f9807e285a402c64713f11abe3578804980321046a34b4190462d025fac6ab2ccd20061bd8800946716dc5194a2f8d6628ba152c2a527312e8617f96ee86b30df41ac4ad58e3a5b1a20cc3a908312ace12a9446807b1abc01e4097808a025a558c23f290d2a963f1933e95470be469845658c62159254dc04517e92a3615791a495030af461a4a7d8166566253dc0b32bfd29de934802e94db42d40174a5f86260c2c06b4a5b85e64c9434491949183180c460464f8e52561a25fc64f097d28ce2f594cc87cb0f94aec4a2f807e12da516c1a7035a309461b8b5894533654a844a25a84607fc035937494471b6c12096c928d928760a980829437194c3289376942f1acc1cc81ca942b0184b5c4a138602467a508c6ad2561283e8d0821522c928366cb8e20941756bca148e1a90df21bc6894a078b0e16145d04a018d5a45c239fc6ab0e7e12da4fcc5771ccd27ae17d925c93d305441f549e591f20c9a4f0c327269e079a0fecc5b18a61fe462c41c38d064bc20c1c9e115a100be0fe81c3005e060c4f481a715a2218422f8ad4805f4fac0e1905908a200ba0fec1c313d227ac4f28a99151a07f442189f293cb06940c141c38306070c4f281a714f527960c181c327d6067c4f249eb834e060e4f481c3030627ac53b8879150127be2d991ba93d727ac0e189ef030629ec32681770cc216cc551418393d611740c189ef285d060e59e818293e7218454d418393d600ac012847301c6060a4f8c817026625c24f7c9eb13d221dc0e18a8113d221ac43b847715c927ae50d89e913d621e450549eb8386281c4f4845f1436218450e49e9838629f44f789eb20b211444f4802f82fa193401794e893df27a44fc81ab152927ae4f489f9035a2b224f4c9eb142e4fac4f449eb838629f4015802527b659e24f4c1a71591070e0e189e91592069c50b8a33035a27e24f4d3eb038627e40e18aa5156527863fc8abc8a1f218455841c393d210140e186970b6600ac3468685004a27840ca8a0d13e627c432d864d0a1e41642e1866d101203842b989ef23760624b2683392ad61c344f549ef8b86007401589ef067202fa4f7c469080a1194017869706d21a4c0158281141d27ae50889ef1402067c4f54a018dda284c0cf8a0094271fe492880f1221d27be0cf89ee9423288c5148a2504d228b2507c6970d0a416440485c3003a1a4c72295f714b625243ad89231c1e296451749f193c228344f849f393c227cc0d38fbb1589283650689e927d627840e180c7141e2b542328a5f14d9283e0d389e0941b27840d393eb10c22b424f0cc0113c2286c9f58877142527866008a15143627840d68a130b86283c4f084a7003a1a5c34280250a1e4164506809314222024257807d0ff242ba600c9e9154a11ac55dcabb10c221dc56a4abb95a221ac5724ab9a42a47e41489178954b27a40bb8661080a16cc3268aa388d646ea50ac9e9080a16cc551865b0c9a28542358aa4942b285443a8a1a95472a8c509888114292a8e4f4846b15452adeb4c8c0095471a4c34b869b0d1a1a147ec8aa3158928ce51989e8955f1824577450f894e007425480250c1a143c2d18aae956b18447004aa582ee46ea4f4c9e9154a4fac0d58a0110f227e2559c19f142d2a964f48ab3154a2b22559c885285d2abe048851095131fe45444a9d8c3a512432449e9880a2a745578ab3033e4fac4f44ab38c9a196c00e85b3004a37b48dd4aafa9322a32287c4a70952143a54eca9d155e2a32287c60d0b46143a557d3eb13d200740158025155e067c50593e50bca11f4071819c955f067c6f64a9d955e2a62543c30101c529e62318e6294d306b45004a599a9232741b8837b223528ce09c8a32871b587451d838d2d3528eeb0e83832d3528ce01580251a55196632385af095e17e432c895112ca14b4513c84b0b7927b625384ab0ca615320fec65b0c9a) (q (ReplayFast.packedGroup 6 0x14a429f89f91fb5253e49a8fc505fa2ac249ac2cd2ba1240606b82831eea4ac2470c2b71fc120062d88ee48d6316dc245c15f2dd90d561d8945c81af0d5422380d7036f2ff46b195eb1dc1035e0db80cd1faa035c1aa86330bd2217c17685e70bba0d0c19e87c10f8e1f141278fe11fba3f7c7bb8517109620b42738f16888f18842ee90b286b3139450b435581ae033424f8fd4836f3f9c2d8880c81af16c406b880d1fcd035e7e780cd1faa13ac1498fe101ae086c10182191fbe06dc7e240d786aa0d642d893831fb603347ea80d700b216c465e818b0b763e6a1acc3911efd035e06b86b106aa03347ea85b5039a2344480818b08ae3e6c202835908323f4a1f8c5bb1c290d567eb829109d506de7bb83b128d903360db8fc5019a0d547e781bb07e23e2c07b8e671eed0fc607680f51eee3f741f5c04100c20904a3c4355819a3f3c10b894f1fae0a440db8fc503760f040e0835505822c1c1f5826086ab03347e781b71f8a06ec1aa8f7707d7399c0788f8a81af16c401f80d686ab3f7c0668fcf129e3f5c14883c1038216c40388261164a139406bd3831fb503364f481b71f8a06ec2da85b3019a3f9436e8a151eee00dc10e80d7090e0d5438e869d0d3e1ad435e81cd1fbe3f9c46b8833124205541f8435581ae121c0db8fc5019a3f9450a8f77043a00dc79b894f1fae27a46e781c711ae24841f5823b06aa52121f5c94f036e3f140668fe5142a3ddc01b821d01ae3f5c6e789e9038e235c9b8893512423f8424383eb0b6a16dc7ef848b1fb623847f3883310a220042238fd291c316c42ee9533009a14fc4708d52891706dc7e280cd1fca28547bb803713d208744a78fd71b9e071c46c89451fc22fd463c40d7929e3f5c24581b71f8a03347f28a151eee1b740dd85b50b66179c2ee80d70e3a1a7435a86bd0d7e3f7c7f38fdb0a2a20cc2728eb481af06dc7e280cd1fca28547bb821d129e3f5c6e7899301ad31e67ee8a871441264e7f08fd7109e339411d833727463f7a1f5c1b71f8a03347f28a151eee087436e8f37129e3f5c24688971b9e13ac1f58335067251a4232878e912f1f0438e878c87d73f5c7f0884f1b5a339476883370192590c7c5435587360faa066c8970ebe3cdc0db8fc5078218c42f385eb0bba31e47dd835504764cf45118f8b0ae23ddc0b6821d02aa03321aac5dd0c4242cc4a78fd7091a225c0ca89e91fbe1a9c10f86cd106a1e7c377899312420d5263cc94f1fae12343af86330bd2217c65b8fdf18f220d47774cb78ebe06dc7e286310bce08ec99e8571196d31e63af86330bd2217c7ef821f106a1e7c68e833b1ee1225e3af894f1fae06dc7e286330c62179c2f48c79112e15c499e8fdf043e217c24688350f3e34747b8833b1ddd225e63c8897196f1d7c79b81b71f8a18cc2f4885f196e517c36d8fdf043e20d468e4cb7929e3f5c3af86330bd2217c79b89e90bce18842ee8f77006e08749d58d07196e3f843b28d190f9a1f2c7ee86670a2e15ec2be8cee912f27a40db8fc5040208e411d8f771fbe00dc35386cd19e6236c4be889687d705541f54c7998f23eee79b894f1fae06dc7e2848d1f7642bc36d823b28be3ddc10e8ca90ece3372857cfdf106a527c6d54fbb929e3f5c246875f13d206dc7e286310bce18842ee8571267a3f7c85986a7043e20d4366879f0dde3b844c981ad12420fc263cc75f13d206dc7e286310bce31e42b8933d1fbe1a9c10f88350d9a1e7c377881b131e08e446995c11eed31e679b81b71f8a18d42f58c79033a118c5748067267a07dc3b387631fbe0cec41a8f4498f3177431090b310aa3cdc4a78fd71f761d9c63c8c77067219942758fdd0f9a373a7ddc5dd0c4242cc116886b181d3cde0db82e51f893bde28594c49dcb135c27284e71fb656fc7ee4b2593d206dc7e292a501da3f945098f8a929f062c7cd815103160f04a68894e94673f7c9bf8fe6929f06dc7e2894f1eee062c7cd89e90b622d5451982391616087c7ef90551fb616ec4b68fe6946727a40db8fc5129e3ddc03081bb0b6616dc7e78217161609045198d8b1fc20a4c02094711649253e0c58f9b13d206dc7e283c10b6217ac2ee8071043a054c0b58b0b16aa253c7f385bb1fb628cc11d8fcf009a5afc2404a339fce3f7c4198b5a929f27a42ee818b078217ac038816b1f36054c10e8b0b036e3f140e0894f144303ac7c5494f80e206ec2d985b70bce177403380a3006201347ed894f267a3f7c28a84e5169d253e2da85b1129e09824f4c37f070a3dfc7eb496d8d6e58220dbc3c103c206dc1bf836d1dee28cc7eb84131fa50d567ef883527363ffa0dbc1b7073a3f4c2da839b1dc906de79b88d112024d0c10283c1038225b47eb835513d206dc7bb941d0da63f9433c8fcf093a0acc3e283428cf303dc7bb448181f63f720dbc9e909023f3c51081e703ca19e4005805b036e3e2c7e981bf1ccd288616582cd1f163f9402e8af10ac203f47ee49e98586079c0f286d300b63f941818f8a890312741598253067a0b0c17681e70da63f921aac1e10c6a18cc2f485eb0c423f7c3689351283a079c02a800b00b63ddc1618f8b0146399c07181bf299e3f4c510835504b2101424e82b30902592cafe834292db3cdc46b8921040a16c42db848b13d20fac7cd814b12d927a624589e89eff062c7cd4f37840a) (ReplayFast.packedGroup 6 0x21f46e84545abf621fc4438dcc85771b0415d8544946721d45e24a25858226fc2754a21977a21d45df4a1da6921d54360838c942f0e8ca95838c93b3429c42590a2936b21d443b8e1893273d8c5b6871719111ebe3d7906292db12a40178d830efe15c2365c3c70d95253e03e9094920f572c3e986b90d6e25a2480c6a10e2a1bbca40876a91c313cc51248a780b61b4416596949137332c1a58cd08f5f1ebc8f248518c1627623fdc7fb0ffe3952400c2d105aa47a23dcd07f042a490a3d7c22122cd1eb62db954a8de7164c28f93ae8d970d2c92c46b18d5a59843a1467985ee37e22d9c2f31bf116ae7758ee910c23b9a28bc86d1ae1122e2459028898f3e8481585bb2049122e81588332009040e166810289133edc10d90108903083c2d543f184622e821bac5b50b664fca1adc6cd0d460894419939086ab0ec417e946683cf08cca2f410384160e7436981e6819b0894a18403585925042002c0051f4e00d46a080051f4e00d402280cd057251147f381031fb63f7c2d881d7031609247cd8fd50b760e244198e12820700147d380cd0d8e0d5201ac0051f4e03340818fd5006a092c0eb40359fbe00d47e78f77044e00147d380cd02063f5402582b91002075c065818b124651144d582311fc23e6c34f8fe71fb63f143d78bf90da205aeaef86f082073ddc06680051f4e17ac2ee83c102063e6c0b5815306b63f7c02582b901ae2004a228b4f07123f9a1adc0051f4e1aec066835580960ae449140cd9fae18d431985b50b6e0334216836507360ee41d484591f8a00d47e78fd50912082c0028fa70372032c7f0829506aa35047338fdf1f161ebc36882cb13c10d560028fa7009600d47e78fd5091216c42db8f77069a04bc7cd815307022d321a6c5eb0bba05b2066c5b50b6e0d9c0668fd2839f092c0ee40cd806a3f3c066867881af16c42f385dd0a2a145c29f93c0819b00d47e78fd7000a3e9c0658fe1052a012c0dc8d411cce3f7c7c587af01ae03347ea8489044a073c1198fc50da20b2c1ce89e0839f00d47e78fdf044a00147d3951d146503367f08fd7000a3e9c2d88249153603349ad8fe71f363f6c42883f081af00147d3836b01ae09247ea41038b6216dc2f585dd009e05b40974035800a3e9c157803481af00147d3837506ee3e6cae78fe6806b00147d38103069a035c7bb80051f4e040ca248f9b006a08041178243048e3f147ea8fdf00ae1b440e78fdb09ca2874453934303d60e6c1ce93591fa5073e00289ab1f4d040e06b80051f4e3f9c08181cf040208bc12182471f8a3f547ef86a3106655447ef86d11eee015c2f385dd1fb6145401c84e50de626344ca9343115207ac04183c71bf5073e00283e71f4d040e0028fa702063f5412181cf269a3f7a0e7cf9b000a3e9c0818fd504864cbc7ed85bb01ae17ac2ee81670bce177406b86e50a2a3ddc7ed84e50b62053c5cf410381ae3ddc7cd8035000a3e9c2d885eb0bba0f040a9816b0206080411782471f8a3f7c02b86d10d4620ccb418fdb0a32135c483410381ae3ddc0a980051f4e16c49978fdb0b762c5c10882291f8a3f7c17294a081af00147d38df7000a0abc7d340cd808a16c42db815f025d00162d885b7019a3f541ad800509163e6a002c1cf1f1600140788fce800b040c0668fd506b6093c0e78f8b007612047ef80d706720d547e2820900b6240446988df000a4d421aac0d7065a03347ea835b049e0d52081c1031fce0d6c0668fd50d623f141728061049e16d42d884c703f51ac60668fd506b6093c0e78f8b007612047ef82090da2016c48088d1268607a41618c148b571b44b0744c78cfe203a0e7c1031fce0d6c2da85b10d96203a081c0d7050600ec2408fdf0d4e0e440e788db12fa23449a1835b019a3f540818fdb0b563f14263824f0d61131e2408fdf0da208241ad804711b625f446893430b623f3cb078f8b0d96131c26b8501023e1ee47ee46cb8d0e399a358c4811fbe1b4410480cd1faa1ac47c5805b2c1e07a47e782c3182a1e5421146b186b6011c2408fdf0b62017404a84d70a02047c7ee87ad1e7516ae2d985b706b6011c0dd8061006202d406b411f8d4e082436886f08207035c141803b09023f7c3538391039e23644a288d7116e23449a1835b019a3f542da85b70b7600f426b85ab040208f47e2811f0016040c9a88fd307360d92240c35b01ae0a0c0668fd50b62095482a8fdb007e1acc2408f9b12da3f9c2dd8391039e23644a2889b007a135c2d5c09902960482240c35b0b6203343588fd4888f18d49c9435b86b63f7407c8f7686b70d6c7e780cd1faa111c12887cf136a3e2c0758f76888f3ddc7ef88011fbe3ddc01b82211202236c4be86a706b63f3c06b84811fba111c7f286cd0de21e5c47044819eee00dc110890111b625f4353835b1f9e035c0668fd501de3e2c15b8fe10f5a588c3788fc50d9608dc5fd44479eee28841ad8fcf0f8e3f7c7bb8221088e264c46e435b9eee12047bb835b01da3e2a1adcf7706b620047ef894f0f86135c22385610b55253e7bb835b100203b44a78f8a86b73ddc10c80ed1f16111c1ad8fdf1326253c4f4c7c311b9253e7ef8f77006e086448088d1268603347ea894f1fc9264e06b828313250d6e10c8037120203b47c588db12fa23449a186a727d23f945438fc50da20d6c18b86f09327)))) (q (q (ReplayFast.packedGroup 6 0x3b9c39b8ec2a467074c895520d81da429a903c71b00ae1b4c16991fd83d257543b5422b8dda01fc11551f9910621e47b251f383c605628f6d4410e0d417e360905ea39f032487a4b2180fa01fc5904d2b8f2e34aa5f9c04d17e544b689691cea3af1b4cb3d51d5840e5a02697c6311a5d38465318e108ce73e6c3394fa1890e3e82698c6a51a6128ee1e08a3aa33f1e848cf51d38c425bca592c03716492fd601c8bf49a53019c694462b809a5afa2b2c62b0ac9470e3bc87730efe00bc34e51c185de414a8ddc40523a934ce01d8d32a34f08549034d3b8bda34ea5f7c65d17dd34be3118d2e93e318144f851a58d4e496a8d0c6bd2d55467e16a92cc815718e405542698aea09a28cdc7e710a136de2a882d71b2d303e4d58a9c904b36dc60780c918f5134632e882509a1148e29188baa333146c8cc4f2197b255a227ac4a909563c821dfd27b24160b5487d41f389ea02520a3c14703e60efa8ccc57526c13f9e7f384eaa3230bd43c9518d864a568a8c2d2ef261541268248a24a2fb21f470e516f8e421d522aac5f90aea15528b2c655279936fe6df876aa2bb4a3c8d5820923c5452e00f81fe8de7571c60e44f38c961bca036c5f509e601b27b3d42528f621fc4338f66a27b1ffc7b45139991621fc64b51339d3621fc75244ef8dd613ba897c73b0e723cd2896c325233144ae33f87012c55449e265857523d92d4e36a8b5303a9274e87789d323e9446e29b85410c7944569aa82c092db12ac4b650ebab6a2de286fd0eb1cc6432a85dd1e50f56479a85bd0b7110e21fc64950b7991a21f464450b5a7ce036401850af840646aa815c73b09d53f9eb3b873b1eb13f96a7e85a89453535413f476790ae1d9c0648a289fc349e4149919c9e4f005c1404f25907a20ec7b04f238e9259ba790c571005d3af62cf958e98d742043c64bab97563c8479288771e452eae5d58c6b1e4a3f8475e846b1e4e21847914fe19e4a21e47914bab833e4fac5d548c99192346a7a6c20920c1375653e8a4a8ec71d9c85247618ec23d343b28dd48ec31d8c3b04fdf8d0e2eec324456380d2179c31e8563232101de03b8a2e9cc70db4731461dacb618727eec36506e53f6e02581dc9faf06fc0dc83729fab08248ec4fd385a649ea7ddd20b05a243ea7d0cfbb07c5339e40d8fa119cd3f3e8e991269f8b44e491e837d245d3eee1f283d907ae2c727d3c3e5257d0f8e1f28b5b07c637ca673cce319be21ac6734fa1910a21b468948a79caa080c10388a6998f32fc661886b198d2ae655c8fa705163e827d3cfa723553ebe1c89234914f41fc145906c8d471a8c41688a69f5b486c16790e49f4f2ae414391889f43485414292409f3712a42558569005d26fe4df8f9b1f420a1c14a917c9f434634147916e9f3726fca26829723f93e2e125934c9eff09242514f77814e09fa7bac5691f5a1e0c53d856a9e77029cb354d758c8635d23bbc1bd0eee1e4279bcf37233a482c14292369e6f3cdc8f9829122e53cde145828723093b968b09163050e459a72ace55238a0a148e64e5585220a2c8e047778f0600bc3bb4d539aa6445a6b1c2cb23892f6e6b18bda9c2b0114a8f4bdb97b64612709c049009629622c1c583095e14c20a7ce13029e05448374e13a08205548984df984f237e4058819c9ae30114119933096bf2d7c898921106fa480a5afcb5f226a0dbc9044b5f87120dc4897496996be25a26b1d4b122e60a248d14d53961e0a248904d1f8db21c3268cd61f0c7934266848d1922720de49174d19870a0db489b4d09a30a437c88b4cf186e23eba668c235269932f6022933097cf0a3489e4bdba47247ca587d133225a0a4c88a4b0dae06555a584c07d17c1253e279945e9193345c3738cf491374cd42d3440d97b6069c6574407880e117c19c833510361034437ccbd1a31103643488751a3d101e19a840706720cac24f8cd3129e2c240d38caf1a1a0314206846510dd103619a8cd102e6334c6b8889b2c4a23244938d111ac620ec2064b09866a101c19c832b093e334c4a78b08919b41d44664b09866a101c5f2833917ce21ec5f5494f96124fac573933510361c443878be101320f844a74b09833e4fac5878b091636031440d892b10d22c342328d5299a72f740cf81a716164fac65f4cc5a77e33069f5812e880f33149f5846b08ba0ce419a840719a6335c434881a880f33149df8cc108d6118c22e849d093e0cac19c8335017a05dc99a93e50c9a1794336819310364becb4f82af056e0a7408993891ffa44ac203879914f22c6c67d8d0929f633c409988b8998b11ac19c8335156f2adc40d4cc1866a0ce4660846b198e218c6624dcf8d164e826d3c58f0b0e33ea6b8c1a7199533460d38cd09ac7334421c8d10997b32f468b88691a35354eaa68bec9a3b3474b1b8d0e9a3b58dc68888751a192f7e0a583fe961b2c340cf8bde9a0f18dc42d8570997b2184b2f4cb78c4a217a63cccbf199658ec5f24b918c1e05b244dc89b197d27165c889c5035a067c62a49c583562e424c3d211105a4832324c649138a261a633c0ad01c50f361e68b11262a2c721e6c3cd19920f5467143cd879a4c546664bfd9e02031c6334b9f8ac2169a592c6a704424ac22a2c5451b4e370c43e8dc68fdf06f455187ee962f067c59d406580ca4e5a583cb07110621d46d64b079b56) (q (ReplayFast.packedGroup 6 0x64c7fc92cd08ba518c09343eda8de1f4a019c03307da24d42949187248a491c920879b0e2a1e741418fe91fd628940538d191ac24266329816e9ac30bdc5124d19a9fa4902679d49f17eb02f4275493587da2fd41f68033017a24d427543ed8066150407b8529230e491492387150f321e741f6949897f30bc4525948894030eac9cf43ed85063fa47f58a25014e0fb23cec6ad228a28021f6c2f702dd01ce356879c806701cc1f68032926b0a4c99f4033944a00cc8c39247248a1ab401b924300220124026913b247e13949d4898f11a624fc68284b521324922019c4eb0fa62894a97949f19e6521c8d791ad0d4200440198049009a44748d484e527d226344c79343127e24d45fc84b50b6646cc2dc89c1232933ce2758a2505264a5ca4086a7052600dc0088049009a456494484e527d2263c69988d3127e015c67984b50b660e142dc831b0616296c179927900b236a23b8c2f32b750fb6039828301ee461c92292472486292435687711402212c46d924912fa4ea426b84e50e4648fa19fcd852ad50c9619281f708c63382039ca25014e0cfc3eb807307da13ac7da8d19248249147f492470f361c546db90ef05ee05bc32686651ac1346619f807307da346499fc0fb25213466275829317eb03ec8d543ed8fae0a0c1f69241230e4914923879b14021c5435687710da6234446c88db109625ec4a2889f24922fd4b3186b7247e01349bb86690b0e15dc3b488611ec50fb699f893511be234c07d91ab14024a42039c33f0fae289468c9241230e49148e683ed050601cca7e43eda48e49043cd80a714021dc446b88d9109624844a2924917ea1adc91f804d26ee0614334913b07da53f607790ee87db55b41798b2f047e0e6cb0292371ece554c1c283ec9a330cfc68c94cd81f603b4881533f81f64a4a68cc33f0fae289463380fb23c5319e05382f300ce2cbc06f960508c65b34af6433f944a029c3158c67036603dc8c3923f1fd649147f49247006e1ab425287150f321b4c99f94cd21de4f3c16b91491b76237c2a7897714fa1f74a7e92371a320e441bc924924621adc00780cf07520cfaa7ec38506da44ec91884212a5553367f48feb144a029c17b8011291205bca7984770c9a11740db54b58202046aa4fd29d052646c268cd13b030e06345258d189b2b1b4c6ca942ca5df06f4977961ea90303b4883533f8c560a0c07b9187247e491492380371a8a1ab425287990e2a236c4c5889f0fba4cfca50547b8e8251c63b58867064d319e63384eb0b6628940399499290e53f42754073814e019c03945b3a99a459a039c5b305e601cc23780de98cf51c4633949f296a0a0c36d947b230e491492387990ee2212c0e29248a8f754bc36d828301da433c0e2948098cf319ca3d549981d643ba633cc6701ee461a633d471293218ac14180371a8a236c44f8a25014e1b6c11f82f300ce2cbc63380df2c0a118ca8c923f248a491c359879929421adcaf685970e0d5466a8c952f8f661e9c94e551985065424a97951924f154be3b8927b2a3312547745509a62644b2a7ec0ed299f43bc1499106a99b473414991e6a96b473407690daa963072c94454a1a48a491c924871510961d02a40d1072902212c885549f944a55b4a4c5471a8e2526607b91cca8e351c4a3d548781da433aa40d1090ee2441aa3dc0eb01ee43baa3cc5a5036e518c45d5471944a51be05382f300ce2cbc57880df2c0a166c23181b6a8cb0104b5a544d85de1f1c8e0969f08d60d0a171c2e30e52500a0b5c16b1af5511e359803f040e015c27196012749510624f8346a8630b9c11c805d15e21644a635403853a500aa17c98d131e4d0c49f81e9000212caa14c4e123495096120956ca8470a0c998541d80ba0252385c50b0e15505e10182930d5a598c1668999133a4d0c99593a500022842a08c6dd0e5215844f5835708e21e4a385c7c30e15501e35386d1023e26344c7934311a607a400092b0a7f31f24b7353f3876e17d29f0c8db12fa4ea29edc7cf2dcd4f46b5a809509f21424b5b49f98a5627e26c3c5871b0d4f3611793309b1b0a0c6c653af858a1b44378897d04d92da65b485aca3af24d4aea91d6a7571174a7953a98f2e4f829d1c28313550ac636082b120cd4e861418df6a73708249ccc98511a2072a9cbc2832a3d1c2e36a824d0e154e4e1418758a71f1aec3864325a71e0c4c1928cb0a71f121c1879646a6ff029c0b75375960a128a9b8d32d1e5d46362b093d08647463476f832319bd4d8614180bea6b701740208af10b324ec29acc77f26a3341c42f4b11a7ce03644cd81270c46246a584c283068d2bd65c4807f16212b9e5848af500fe2b9a9a7caf70b0a2bd29a4c0c516512c2603d8b08980f301c0629464980f31440648c06a66f0cc41fd532d9eaa12bc7875325816a0a0298acaf715f612bc57a530b98ca12bc64352f1833e2e2a971cc4f0e6e316a3c4c6810f114b3616094ad2057185c9c74d619ac23d948158f2c9af31a84b574d61a59a35e439b8d609aa71a0c99b4be78e562122587cd53161e0a145f352d1a8de313a966c7390e7a3ca2952d2a5179e1cf45d652a58e721cec5d852698ffe507c5e9525da35e0db4933525b8e7a063a92cc3e1078e39aa8cdc317062234322e8c60b233617423b7c0c50edd336603e807b19b1493e0649198a473) (ReplayFast.packedGroup 6 0x4a9780e3059e03f4356947b23c6440c369805b232a072c5089285007640e44bd40e380021f5ca978a2501c60b3e94880f5220d038e0719039037a029c7cd804101fa1ab4030928f22061b3416791950cf6284493a803b047a455430bc1270121038e071861711f20b3c88288ff220123e617886ad11f2072c07a91008c2f1ab4947928522061b340e582cf2329038e12080738db60bc4a2f400180821f5ca978a25014e06f499f805d00024a74949807323d2136c945903925321fd426b9407058655bc07193d50c2e11748a284991dd11fd6020947089b714ac4fc84d70b164ec49f58f2880e74a4c17996cd18ce08f493d84a30fe900060208a250fae54bc03984db207233cc000929723ce501c26b947099e70b3449ac0fd23c5000635690391aa246545088001007625ec17b89351b6525ee94791e322aa5abc0c2882d2529136e26d879b81fa4a4226dc79b09b6478494282cd05ee24d6b668cf289b71ab40e5852b126a478a039c05d0fae3e6ca978a25014e0bcca1280e32d9a153c26d897b0d66072c03988db25224a5c4be84e127d1136e51280a70ee201040de805d0062136c51280a70ee25b340de804105e6017401892e5282a13ac2518d37125a06349668477228a3d9c7744da7847a128a4bdc2f3250a319c11e84a324e61fd624a8ec10b0e3b7a039c6ad0e2a072c46888db12f6227c4be80730e8214ac94786cd272221843b4400781d200cc84f800701ea40da003c0332a5e03a484f90a3214a001c83184eb0fae3e6c51287f5214223fc84e80a70ee20bcc033909f037a02e4b66803118ce098426dc2f300ce06f469b83b1125a07fc09684da99e7161c6e14c679b4e466c65848ff89c227e23fac7d718cd001e356871503621b4c1669417232a14ac50881c9213a0004003803b274a410c46f8185130625dc85387f50e8103a607488ff19e5277641a927a91ff03a401989dd22b623fc51280a71f6a0a0c7db8ab0a2b73ed414185410a6e14fc51280a70526405c8519289008200fc359909922b60bc4a4fd4cf1f6a0a0c05385b32292292cb0f827f0c361a0434881872622202c1b9515b944a029c7da82830526405c558c2f721312796359803f0966577c08f49dd97ea03a23cdc073133226749a1932b039628448f08001059a4e92074c79b01d203c488440e980661e6c8528a250082527c275901d236254bc07491e913ba51bc26b850b0a024a649459509023d2776019879b214a017451280a70082527c8d881bd0fa618ac2858ef725164ec437d870104aa00fc0e5814b29b24fac25188d7116e27743498031024e04048ad89c12d22046a4eec1bd28f103a61f680e88f3700cc512879b0f3b13ac008804120a20a4c851479b8f361e7447fc0f1219d1e763cd803320a23edc7dc952f144a1e7407489e522cd1e76019879b20a201748d7871501720a0ca978a250fa60fb42858ef722ce4ec412a86d3059a4fac8ce85a5092a153c193876d12fe23fa3cdc2832a5e00cc512879b0f3a1f4c4ee8d4528f635443569195156151ee16682cf21b52ac60e58b37156214046ac93bf0b59354636686d323c9277651282830f3a27746a2c0f1220d19ee3668835092a4e4433d832693bb029c0de82f10d5a02e414189dd0396284401d8d45059e40dc88090c500c21404253812d1ab135166588ab1166e08f428096a11aa1277638a88d111b625ec44f897d0e8223e416791050d9a4fa49c884d710c2169c2a7876891f3234c47c8cb1232a0c9c3668495214208f493b479d8c561e744ee8d45220e4a249cfd3cf26f2072a6a2c2cd0da618ac356919503962ac6078910093bb478486d81cb059e234c47c8499064d1e7631583eb213a40dc0e582cf11a623e4193849505e22ac4848479baa5e00cc51281bd267e1e6c80d90a30f3a27748f389e5859a0bdc02e80a72ade038c2ae939f15d21934b6149dd80ba406c1418a25014e0bcc3b883eb01c64a5c2ae86a7273e19340c685ad22b2135c280803b27d227746a2479d8066428c02e82832a5e28943e983ed0c563bdc8f3928904aa0b340e5927911a612544f2479b944a00cc3cd82f7144a54bc0de933f01d21ab405c82830f3a1944326818d0b5a135ca7e947b059a32c4ab596c2a8f74794a3d93e92a1327740e554fd8d5a18ac285915320c6351449ac6d3059a46523ceca252a5e06f499f80e90172029c49a879d28f60b34658825b2ade505402e80e30aba4e7aa3dd1e120c61404a38d6a127611e763568715144a06f499f8283014e072c46888db11a625ec44f88f90e821e747e590632ade05dc8a292cc926b1ab438a80b9050618ac49a81cb11a2236c469897b113e23e43a0879d20c6142ca37c05d064b5ac404940e9814e03a4179877100ce038c2ae939f0c4a194432683252ad657b4b02885f0dbe07fa9cfc17714964b3299fce671ef1451623b845d2a111e6ea978033144a1f4c1f6914505ee1e6a8cac71511a2236c469897b113e23e4a3d51458c561ab438a82830ca206348a98d4511a2236c469897b113e23e43a0884b0f3a20348f5479b8c5602e451280a7037a1e6c49ad09d23c255bc285805d059a4ec4501812712351e6e35687150506072c46888db11a625ec44f88f90e821e747e48fcb0f351e7636982cd28e11e6e05c8a25014e06f4831956f0a1601740bb93b101c6))) (q (ReplayFast.packedGroup 6 0xc14a9782250fa637343e9820b060a54bc3fa93751b520c6c433826d01da4394884920721b51fd66e188771b95089602595a1039e082c182952f0496108c24a88f9009656843eb862b0e0a073c1258423092a082c18287f50b364dd46d182251b42367c6d58dad016a09a454e8da48feb128c97e42a995960aa20e7c04b2b42028c05f8283039e03dc136d52f20e2428c85290a120c61fd416986a10e321b34136889f12fa223c43c86ee921f5254aa992cb1ee523ee9eb881f10bd073e47d804b039d23fe1678d0f10fe346a47dc04b014602fc14195a12a5e23ec47f80f70fe923fea9784950626424493d927923b2482c93b86a100ae481c43696ae91f7028c2518224912b219467b45bba04240242dd8f9e8feb41c48529063058a0c9c47d88f726ca1d1648e80088e87243c5e3472390ee2184a288f2f265a4a32112c04b2b4202fc1418723044a0772391d52f092a424493d927923b2482c9038715059a1b4c136886723ae227c3a087450d5615dc93989c724e90896112952f1dd21aec77386af26262a94358d3d710bd089635d87d70e0a1bec315804b037208943578eed1bea3adc3588b9707c24542358ceb71d8a5364af3959d1db51abe07b89d8844b003c40693bf28f1001e0038001044a19ea2d9d1072202431488590f710961aba26dc04b09b508960258d2909b6088e11290a1044649da112c227044a424226dc20103b9001e000952f000e136c3e985b30cf703dc59b45b39a52128c670831305fa32c226dc0071fb50b3e43c88851a21001e02595a1046a08c400382cf00e6108c24a8835046a1f4c118952f09b50b3e05180bf05060b3c84880fb24e90b3e3e9952f092a5b342518edf1d82161c947952f25224a4c90a86a1059219ea003c2350fa608c4025952f000e02fc05180a900e6108c24a88351fca4dd47734007846a1f4c118804b2b4254bc141800700e6082c167842289b7128c7734423a12203b487d42cf892a20d41938ee711f64dd425690730b59082e7d682c9058e4422039d0a101da4412003c7d32a5e128c17e8073092a001c773407381ee4242003c495106a36a490b82c92531000651280010402001c2118073041647347299243059e49047f48feb014e02f484c82f705e303cc87742cf9fd23fac05e82f08417108c03980010402082c5124073800e136c92087d708460b3c1418041248a491c3cc8715230e1ab40d88fe91fd600041008073239a394c10286d3248648dc81c8ab32d6a48fc36c84a5007e14ac35887431332267433e9339145e12cc3fb84d7112a4922039c4230082289405384db1f36001c7f48feb230e000410081bd00c201cc048809500624b949218611024e534c09b821f2afa0eac91b44db8846001c8c380010402136c8e68e53040a490c91b8ef700ba16ca26dc00708463fa47f5918700020804039846f2486087c91b4423800e41fc0038a25230e000410391cd0442490c100956d2931001e0008319000d0bc605386530a6e142c5258a288417018402080a7037a024404a8591005e03a609393c681c70a4c94b400789d602f4000820105e2108c07191671ca6082c8d6919d000e433c2d980f52355001e02e8ef7000d038e17884231f6e3ee40008201144a01cc8d68225233a11bc8d580e3014e0bccb438771065203a2211c0010402289410d82170406108c26d90db23ca47642d980f523c516ce77b850b00c602649f5815f0b4a54442b844db944a000421182170436080403991050912404c93b846f01ea4a3a237c06100824f42039c001040201cc51244238406085c10d8201298e108c8f2850b1269108ea129687076249da1f6d03701ea427a192c32520a2089c8d643258436086485042f185e20c94a439050864b0bc40008219166d0bc600080330402289405382f30ee25a1c03381fb0d1203a62378280806725cc10c820320c5000651280a7006600047f592451fd2491c83f87150f3203a414182cf064a49041f690ef1b6e16cc178909887db0a0c1678fe91fd625ec512432585060b3c0209245248e461c3568fe91fd62894053853f0a6e150484c923f007e35845fc949e859f01040088a2481d30004019907f09d603a43eb9241017a491492387990e2a461c16790ef1b6e473419292432072090491f852b19f50c9692292470f321ab436688ff247e0c944c784232752492426b8722864b491492387990d5a234c4c18a11294200ec0c2913a859f01043cc86ad09b648fc81c87f52486135c69593a91096263c92488d3030a284401d913a81d300cc000907f0082491492387990e2a461c16780e921de0fb43e99243064a01848e682d71b2e501c2a7879d89ae169a192c6ad12820c9491f84d727c2072a1f6c62b07d648fc9cf91cc859f1ab4294853f0e8635f491f40e98066000483f805d008249149238799230e1ab44a0923f0396236c44f897d294203a4a3784d70a164ea492140e9800200cc83f804100ba28944a0923f094a461c92286ad248e1c543e983ed0a161adc8e693b1131653649b74001944a03a4000879d059e3edc8d58ab101c50b3e3ce8a2501d200041499017059e2ac67da828312f7029c558479d97ea00060198a2500020a0c3ce48f9894636a2000c0e90002001a071c0f5219d001e07e91aa800303a401980070002038c94980f52211038e01980e9000e) (q (ReplayFast.packedGroup 6 0xdd636a86b70e1a06f439483750f86029c4f5879104fe1ddc1f682f501721f8c55996b509f634342fa4b37966e11641ff4ce5944a029c672818d05f22a8c15483730622331a672ca25014e339468ac2f90f213436a30945899cb28941e584a308ba2fe459bc17d01ee06d422d842902be49bc59b8f791f45201e00083cb144a1ca44038ce519f71e04754845f295933ce86790f706f24312672c3cb07f24dd451280a70e520be4b3594ad08ba2fe63f08ffe900f000425183ca87db53341f643cd84b21b74b1543cb87964fac40384030796193477f93eb100e026432d8a25014e1ca45fc87810efe3aa4a568e6508e2210c0be8e4d0c7a00cc1e6900097f30f2c3268eff277e4fac4038099144a1ca43f787db064a166c5fc8d4b05f21e4a5fcd3eb0c9a33941d1838d030e042c5fc4ce59ace32e2403c3cb0c9a28940538729100e1e043bf8ea9295a3994421817d1b9242ca403c3cb18ce0f2c40382010c9a3bfc9f58a250f2a1fbc3ed859b11fe096c02093b101264da401082830d46166c47f80a71cca1fbc10093eb0c9a196c3ca83fd0736339431e817d277e1e4416189e189322afc94d91eb0da22782351d0111f923e3c351902099cb19349f5863b17f34efca7448ff8e521b748c848078c9a3bfc9f5950f0fdf1f0cb6643cb944a029c3949463036e197c3c0877f1d5252b497e8e65108605f46c2830f0fde0f2c406880689ff11dc4e2430f89fe0c3c47f44ff862213fa403c7db036e3a5451287290f023aa4a5692fd0efe201c047825b282211dc18988f891f717ec9ef4807836e11c41fe43cb9086197c0be8d850ef2029c39481bd0e020f2a3f7c8430cbe05f46c284710ef21e040538729037a44ac1e5cbd9101a1fba003c045291500061e580070002201c92188fb17f13386983924918cf4f94303880c97f34914565d30726aa492247dd243248a2b2c9ba92470f3223ec28b4acba48a491c3cc890f11f74c1c92486c511f653fa0eec1dd0d8f1b1c7b1887f1edd201e1e5880715964cd43874acb800e000411a91cd049a41fc4039375040219341e59245248e1c543cc8acb10aa145a565c0571fd23fac4019207058647d4151937e900f001c1e58001248e3f6c12584a3246e49143cc849703b90f2e1e580010fa617a47ed472d901a49222f4c24b09450f2e3e987d7000e491492387150f3200041e585a10b2a17a405e934c8bd300bc32986bb248e3fa40dc8201049a08d483f91cd036e015c42a94ed1006481c42f82c305ae47d42f185f30bde2f64877872d01ca05dc96e43cb80021f4c00383cb049617a49f584028bd31aec1259563036e518c2f486bb049606e437c8ca72b220fea2f4d419100d0f2e3e986bb0fae491491b83cb0b464fac565870d01321b6c83f91cd042217a2565c7d70796168c9f592370fa61aec9228201049a08d483f85e9a48e473436981b300ae26bc91f86ab094a1c543cc804b2b4247d490382d303d2237c4c189770fba17a49678283153a02fc40480a324920c144188dd08bd3219c4308eb500fa2e521e5d2370bd21f4c35d87d7248a06dca3183cb0e1a1b6c8e68d4120fe0844558c8ff09ff337c47f8ce510ee338a1e5c6bb03721be427f8ca710be564440f83cb2492573c33a8808879720c44258eed1a360f2c73445e98fa61f5c9228705248e1c543cc81b9036e518c42a94ed10be564440f85e90b49200e36991fc8bd3491c11a91cd049a41fc100920723ea1b4c02b92370a9e1da44d2936503d60e74918842106c5001e0008007159617a44018a11809602f49984803900654bc9ba80bd09d6243c185889f88d2136a401ca1127d64b5ca9788031562026444f4ab18462092450893eb14da4b5ca9788030ca606e428b90b3138e12643628eb317263ba403e89d89007092c38792d7156117a6251800700022b2c2f446c7910a47e22f4d52f10062fe49f5865b017a13ac05b851703ea17a436386c5153a3644af1929b24fa426441a8479257d17a6a97851710062fe49f592d7017a13ac6338e0b0ca606e49df90b30932178c4e38ee917263acc42f823300fa20fc40489d883eb17a4319885e83e3210c65381f503e211fa5fcc0bd17f213aa633c31b15212fe618d81dc900f201c0db4acb800e00043e988038d7602f44014ab1abda1fd40ee830f0a8a11e41fd4a11aa5e2842517d6371a19227ea97889f27d61fd42018222945308c42514a11893207724e3c5e10bc6266637193f08a2f16ac28b8d7310f23dca3b8c0ad0ee125eeb5a84a2926b57e475847438e862f4a47ccabf180e442a003c8f9000e00043e9952f126a012cad0899912f626769f59335013125ee487846b12f526664cc93eb113d2666048953d28e6082cb238cb0926b0924251893492f7243c23495710416136a49ac7d3049208cc100804b2b4254bc49a8973a77e25ca49ac1dd063624d24b9cd91101a4a6c94f927d106a125491c8f6e926b57b40ee8855092a0c4c905927b24ee476438d86cd1b7d23e60038d410001227eb1e832103b91fd668b8ce110f2345226dc7f51b9909b693d927923b243ec93a87151b6d0776af78ede839f3b8c7768edb1d6e3b4426f8ec4800f001c00081cf03ba0894850820f20c50896113820d23c90776000800709b6073e02595a12a5e073c182820b044a32c40ee87d2844b012cad081cf0416) (ReplayFast.packedGroup 6 0x1fd69f587250c9e1fd41908311172636a43f4c47d29b90bfe517872506220bfc26d4323862628943948323113e21bc51287e90c9d227e22f8469209121be51287f506420c4417c8da886470c4c19187b30f76193c8d792912ac2428c10c8d1c86470c4c1918a2f0622227a3bbc0f521b6080c86743238646077424ac8872bdd0c4e3bb9375092a0c4c3c3889b2d990c4e32793eb225a1e441898b9310de0ff423d94dc90df193c4b94827833e2e4a3c8cda910f237323bbc4950c9e07743c887770492209c46e867a904f03dc07e800c8eef128c0ee44958daa1ddc35d824b0e0e4cd425181dd0f6649e424a95ef1dc2201e43a8ee28eef28943c887770fd30be43f1c64d144a1ca436a92f920922174b6690b30bba4b123c8c4690efb2894394845f20911dde0ee87b30f764a440ee85a9062e1e1c58342ff86060bfc4034649814e06f413f964d1a791356039800109aa192412f87250c9e145c3f1890e8e4b1aec0ea464989aa1924275825f0e4a243caf6864f1f16128a392d3750d5f0c7c28b464989aa0be416081d30c924dd428b864f0daa1a8e99a87068c93243c3d987bb0c9e4a446a089e92902428a26ac78f1b12373c351804b09aa4dea186c30d160d135626a94ff0c9a4ff49ba86490a2e44b43d98d5b253d1a8e51284930daa1354327851726ea2674192886e8c9f1ecc3db929689ab243c18b82a8899353c452f8319195112660ed932f0cfe1a0496a8792879705dc4e243758cc2585a193c13f25f509ce1518ea8839f1fb41b14073800201cc13981ce85431dcc3c0845f264909ce3bf8781017a13ac75489bf054209cc3ed948308d603941f642738f020a8405e84eb0f023aa44df83cb094602ec32f865310b6186c0c3827314210a8605e84eb0b860c2c97e41cf80e600042e180bd09d60c2c154825f0606073c33d82491421073e03984a3039d09ce25f805884bf0be451241cf8b8606da04bd05308ba27aa039c2730002025c03981cf05421aecaf4877f0f02128c232846b07e20ffc072842327d6201c20641ef8efe00bc3c081b908ca097c22f86510f22009c40683611295073e3bf878108d603941ba4073800209cc04b81cf0f020c3c3268eff03de1f6c9f5864d1dfe02640f793bf00e619343bf8781064d0c3e18792fc84bf1dfc01787790f02197c8e18ca70b6a375432741cf8efe1e0402595e9039e08ccb2e842325fa19349f58eff277e024c02f880d166d073e0e787db0cf607463bf802f0ef21e0432f81b90aca414cb228b2d150e05dc23b81d304be329c6c29653101a252a0e7c77f005e1e0432f81b90f860934a76870507da159407281772d9a12646c281cf101a1aba04bc1d1012e09cc3ca800109921e0c3be87250eee1f6c33d8045133a45044bd84d50b4a142400084a315360fc4230880728b21a8c3f485f5104e558a403c0f1220a083c86d47e9a8b21a8c07885f52ab216ca3f1d3eb295e128a3bbc725000209cc3e18d4107d91c960008273012e074418184c99fb61f6c26495e90cf6267415484230dba079a264c56120a6118c251804b15e2017403496dd08c61694b19861107fd108e21190e5058a436a0e8c00104e6025c0e8830306e9074600082730372074404b4423858e358a201d023293a3e420e8c5e90fb64dd4154830b09d607440cd83759efe19ea0cdd3750aca158482996450b4a198422e81772ad6066c2d886510c123614051872510921fa42648c02812f09cc00081b70c9a3bfc04b81ef06ea0c0c0db93eb013201ca1e5d017051200121bac1b7000209cc3268eff012e07bc3ed859b000207bc0db93eb01324efc03993eb06010c9e829964502ee53a2039c4030446108c0398495106a338a0f7c6d5271d025e13981b70c9a3bfc9f5879500024efc0f783750fb6166c04b83cb064e092424c880d157e442c4068abf24190c9e0db93eb0c9a3bfcaf493bf06ea1f6c1e582c304021e5417f825f26d20a0c4068499064e2afc47b921d23d6261488543cb8586012c1008795150e4ec4051825f017e0a0c1fe880d0736278204bc1b7277e08049f5864d0cb6000404b823106020f2c0bb8499101a23e21e5c8070f261a2c6a588490d465622180d05302ee1f8a04bc1b7277e012c10089af27d6193432d800106024ec404b9369012602d4010931b101a399435183cb0e4a05dc55143cb80021e4c345884906ce18f42d981770932301a180c1b70c9a097c1e586dd150e05dc3c98499138223e20f7c1b70c9a3bfc9df93eb0f2a0dd43ed859b0eee2da4b06825f060207bc2118073106a4afa5b4c17d040206dc9f5864d0cb60f2c11887e3100e1e4c6a590b30bca2cde97d8aa3893223e2403c72513821a8a3f1c64d2ce51dde0be804b0c9a024c01094e8879706dc32d825f0dba2a1c3c984230e4a270424a8d9b202e40844258eec86eb1fbc0db42738002289439480a70796201c1ba8cfb04e50dd6394865b0c9a4f942ee8ff91cca0be4b358a4b295909ce51282730eee562c1ba4777814e3452139ca2507961ca425180a70eee06345d082f9154659aca56837304e6331a3bbca25014e34541bac3750fb60f2c251845d02fa1ddc0c9845b02be414c33d4777879611741ba87db144a1ddc2cc88ff163209ce0198311008209cc154477786ea1f6c5b480990cf50dd651283cb094633941ba958b166d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cf42c28f0c86031e242c5857b1e390bee94982d722050bd68b382a1851a47120f4c72b280601ce19981b6800307a403b807300020a8492283010daa0bd45128729014e1f8c3c382fb017a11d413f42fb8c9a226c92086670c1a3bca150c07703d201cc000924505420bec180cce124850bee36a82f58d761a8a150d245144a0a8417a924285434c1c92493bf1a960a8217ac6d505430be424941e9800207a403b82a10fb6166c2d085a300e6490c3c08fe9248a3fac32682f5144a375418641e980ee0a843ed85a10b4601cc9218795248a000418081e905eb26bc91f93bf0e5a20b4425831b1aca3cd20f4c2c327d649143508a25230e0bd417d93bf1ab24734877923f1ca61b4402d91a5007e07a427288df20fe234c9b4828325610c062cd8300863720b44258f1686034fac92293bf060243bc19f92491382352c3c942a180021fbc03b4273abf23c320f3c05b2d5d074672996ae812f0314573407780e6000403b81d1012e11a40f38097248a243c3d5886f248507460f3924503a21c94565924283a349140f381d1012e17a492187ab260e4924a96923108be11ac2328b6d0946050c1fc834b014107461548d8903a2243c3d587b1248649040ea969f046a5bda0f3ca2505f2079a12fc20720fd08c633a92c90ba5079e5128097248a1df40e8c493121e1b543d59242812f49140ee87ab0f62490c92086d5012e1c9435d870b046a1c1c83f84f70a0e0744181949883a3518c7f4831b0a8a09ccb7b804b20a6158405192f506e9025e92281dd0f56490c36a87b1248228948c690ef05f22894af681dd061a15147548477017a031485b92e280ef01dc000809700e6097c92281d124861e043c1804b060643bca8e9249105a212c26280c71e9507460008077012e3f6c12f4097800201cc03b81d1012e4914150924303ce1dfc11890ef26aa492419fc82d109637440648f4a83cf490c04b833f046243bc15496f7018a1b74a3481e708c641fc1f89237106a08a45f442318096490c5b38231103654744169248867f09cc04b42a180e6000403b81d11fb6025e9228a25061a461c754845d017202f422f82a90542490c3ed809721de03142629249067e166447f8be31ca6473219fc45d257648fc19f907f0132595c406433f844213945f042a188ba1f0c92082f12ae21e420e8c001033601dc03981d1000107be43f8f3483a307440f79243036e1dfc97e8ab104e608c487796f7019225cc1f88835246d08c6509965d239a085483f41ef8f8649040db877f01f241fc079965d21dd07461869187036e2ac43bf847128d211dc8e680e5041243bc92180f30f86490203bc073000201dc0e8825f0462473492292430d421f6c161879503de47d415080bd0a7e13ac91f83ad20fe092491b88352d760c0c87742a18f0608043ca85a509ae0c0c46390ee83df074412f924524861a843ca81ee846308cc118948e83df0b0c10082f505f64734877805b2d5e20b4a7c924883a3066c2f4825e83371e040db407780e600042bc807703361f6c0e8833f0f2a3fa49228feb0a5207bc8fa8719094602f429f8059049248fc4d885b920fe00e4924884b0e7d07be3298773054209ec42195d683a3066c3ed833f248a490c350807704021e5474a84d703de47d40e890ef118e28a48e641d18efe07420f7c77303de074c22f827a833701dc22f85e9061901de03b87db067e490c154819b0b2a167c13991f5017a14fc275923f04ca227c829965d08ba41fca2984e51d0527864308c7e83371f6c19f831b13c209cc025889f03362cb24f0c7db067e2d9c139889f94525bda262c82d109613147b493bd035a1d0a19fcfeb144a0c340538ea902fa02f46978429067d1fd61bc913a898b20b44258c9680ef080438087c30e0a49042f49245144a461c7548283017202f4262923f0a5627e403b858b0b723cac9b886af90c23cb22bcc073000206dca3185790d5e1fd4924889f017a26c244fc77f0af2518c35787db24864bf4139889f246e20d44b980c921de0746b2e81d092e73d2c767887f1e81227e118824903a25bda3fad243248a20b442587e99ed206bc77646af8efe3fa47f5831b144a0c340538ea902fa210c05c80bd1d2a29f431e818d08ee2714047861127a64cea2bcd4630efe1f0c38292410af21abc126879181f241fa3c4cef51df221dc77d46afa5fa4914512830d1d5211dc05c80bd01ca4aec877923f018a03242958c688af31f0c92087050e021dfc922831b2492252c42586af049648dc4188f4b1e2e15e47b446af944a1084186464faa3a3c9c88a431b837206f4512430d944a1ca482442ff85fe080c10791ac85ff459c10d91e480e7000403982ff0d5e193c9f5830d08d202f4275831f06361fa45c9430d8c9e02f405d8ea9144a0c349ba9330861b13ac186912d14be1e42327c6af0c9e02f42758469063e0772327c789017a13ac7548a250fea193c437c6bb0946092c0ea47f58616136a3c4c1dd062e1512357c0bd017613ac3fa886f0d5e4dd412f96cd03b6164c33f878890df4b5c3c78d890b2619a427947f5863e243a26ad1e30a564782191d215058a478a17fc4d500e60bfc0004313850609ea17fc31306461c9432782ff0c9a012c0dc865f2bd21fd499a93e5133a5b342ee85e10bca216c23284692de2169c2b0855b0c7a108c0378a0325c9) (ReplayFast.packedGroup 6 0x7a419e8fbf0146224405f817708f6012402084fd04ba064c312885f27920ff227ec1ff0dbe4c8c42f409b867e00040f487d106720cdc04d929d252e46bc27e92188a471a9c1108fc7164913f655892fd04420b5485184c5220d13c683890a505aa40da269c2d320c5099e8d690a1040e479204dc0b50172000419b8339067e07a43e881b725fa518c04d849304ce169426981f50cbe000418381f903ee555c33f868b1042008403584cf0c2213f4404960308020da498d8fa70b66560c16a927a89a706ec0fa865f08f6208c0a0806d0c222712133c1bb03ea197c13395911046050468385e100d9099e13381f910424d6204dc001067206dc0fa946325fa0cdc55880b501720cfc0f487d1060e019429184c51bfa026c269859909e213f4b0d8af101ca05dc23d852b0c46149c0c98681030a4ddca2584011f4e15bc16995828a57197c2fa8c0117b21b0c96e818d26a623141ff894d255d134e9e185a509862fcc3438651138a42d40bb81250325026e00081e90fa20cdc2628339036e197c04d86230c6e18e42ae856310be26e42d244c5a98e1664b2e409b80020ce40db833f180207a43e88337016a148c262809b297622440728d47138a01a42cc8a310dc651e440686c8813700040f487d1066e02d419c81b70a462ac46fe8d51067e4bf46008065098a07d432f946305061e540bb847b0a56063431e8859107e3a4426985992c362bc404d8611138e100434f856f05a6078c8ba91d520e115be8f29167043e4762269c1771aa21c540db885528c616942a7855f01b21da496e89a31306134c425856f0c2605840938bbb071a30da2b7ca310b8e04b420091b323d649f4731926a8a5706dc23d817728c6064c312865110be4f24200894d101a1b2446289e317b1148ea33847b1655134e38a8741111e1ab48d644c583ea05f423b960300ca55bc07285e30bde157496e89c5031a4f2219fc00103d21e5414e953500920104026833f06760ccc49d84c5253a4a5c8d7915921464a248f38d51042a1a9c27280571a661bc2262c001053a0cfc199948908be500c34886812a6a0cec49d804100920aa426285231096202c95084d323d5148e0009535009a012422e8421001e16cc1b980c5185113161998fbf08ba224219fc2df03d254d40208049053a3efca01833d29121a240db8b412c0607fc9e483fd04b90c0653d96f9015a1314034856908ba0392136c9a11e5507a63e7879503d24a7494891af04da486438d830106760ce41998fbf205a479c169833f220e36dc102849f24f10cfe19c8fbf06662ba44484301a4321c6c3e792912036405c3ca830105860cb41988fbf067e479c17591070aa236dc6dd8205214649e4020809509f61434a32838f0be90cfe1989475063711e40db430186020cf411d831a86031f3c948833706020c6e8f382d325f90c0699e86db28be441c07790a284db07a48d787cf25224a743ca80a7053a54d47df8041214609b419d83331276500ca4491e70e2613141038db7220d09b685187cf252209b417080ef220d09b614e80a725e609b20f4c7cf03d20c6c180833b06720ccc2758fbf06ea0cfcac8846b290a224426ac4930cca08b219fcfbf09d60cfc37c82a903f6124c0518b2d112202fcb7081770092188c0c9433fad7a0fc429587890b163cbc3578f2a86030c6c0f487cf1f360cfc19684eb2c960dd40db865f03ea217c2f185ef103e0bac2b7830127f630043118639275a4c84a82433f863607a43e78f9b067e13acb25833d06ea1c0438286fb036e0c0442f85231ad10cfe18d81e90f9e3e6c1838337017206dcac8885f15624bf4a4285e30be617bc186849301560cfc26a81e30af25974ab8953d162229ac537887714e115e605c94c911d610047d38fd32b0513562bc866520725974ab8953d09aa2a9c588433fa90a4bf42498ab12d7a4bb4a6386b70af2078c19f8e471c9221e471a457981f2418a18dc7cf014e0a74a9a8fbf0092010418d833b066624eca44845f098a0aa42b682fb09a6442407790a48adb478c83180ef21b5134e16b90cf206e127c22e820702ca2c62262c45d01bd0c6ea9a804103d20b7c136c29d0f9e1e54a019489067a29ec0be8201047609440db865f2b22217c23b8d850bc617cc6b480e502da270413683cf11f107a63e7863703d21c149ea86ff0df2134c18d81bb2c960ce419692fd2c36124e24991e9238a0b5486d431b89a63e6c65381b706720ccc2758fbf06360aa40fd84c505e9134e31d86370c5a1894395829d0c9107a60f486870d1e592c19b870c83d318dc3e781e9108621044c484d306720ccc275831b06ea15b418044d3908621044c487cf1f3653b431b84d3065a13ac1ba830105d615b2269c8431082262431b8f9b060e0cf497e80b9016a0c3418085690ada58442f084d3267a531c23d933b08023e9cac1927b05a64762186d293242a0b541699103267a478a0f4c1e90619124e249880105a64422262c49305a60a348d84493a4360b5c87243f1a3520a349094375a42a0a348d5433f867e14ac8d4928b2426427410382d32d810cfe9499215213e46ac94a82d3040e212c65a430d8c6e1f3c0db833b06720ccc27582a9061a3efc0fd82f5063615b417d83019dfa0c0218dcfbf0c6e189457880a301be15a42f89614861b13ac3bd86db165a0bd417d83010b0e)) (q (ReplayFast.packedGroup 6 0x13ac05b819b06621c941178a150d1e171c29084e7092e09ca392c07703360cc4000830d0f8e0b8c3e280bd09d61c9412181b70efe4bf41ba91e3251e485493a826505a220d488180e508ee44cc73d472580ee000418687c705c602f4275868f036e125e3bf837586ea162c2bd89731e8621e476543758d723ab42be8eb084e709cc49a419b861a000405e807703360cf2186c001017a01dc186859f0fa21c1419e82df000202f403b830d0b3e1f44382833d151a13ac34782eb0e550c3600080bd09d602dc32985290f2a01dc18687d10a7e0dd41008331092e08bc11b82390a421a8c0db865f03ea05ba351c5c7001a1c942728d7b128a265437886f50d9a277224bc07706ea0cc4000830d0fa2165405b80bb017a1a8c24b94df04f9125e05e8077048613ac0db92fd0926039423b847b13964e24a24872d1b36125c73d8df31dda38f4902839d23751cb693d920b05a638c2269d07109a64292351c07706ea0cc4000830d0fa2165401780bd016e02ec329872d0d465974042840d037a09f4a4492e5006206dc34086890d2216dc32f91848e5b01dc1ba833100020c343e88595017a02dc3518d2d036e197c0fa909908191a8e03b837506620804000830d0fa214fc05e84eb016e194c29487950a4205aca4481b70cbe07d4591416b8b8e0bd400687250da213940b54375800202f403b833d05ca1a8c00080bd061a02ec1ba94c7277a4cc439645f186e6593a2b7c56f0be249dc10291ac8e5b000405e8077067a0b0c3e8853f09d614a43ca8ab1036e215416f85c705ea003439285f10da208240af91b1235e454c38a876b0c2a269437693ec86eb0dd400046b99ade221443c8f0c8d47000405e8077067a0b94000809906eb02f418680bb15624cc40f6430d800202f427580b70ca601dc3e78a8d06ea094c198852125fa06dc32f81f502de03e418645219ef63de484c86fe86eb0dd400080bd00ee0cf435187cf151a0bac05e8077067a13ac16f838f8d1e03bc2b14375800201dc05d80950132531c030813b06ea59a435c96b30b6217140db865f1a3d0dd600080bd00ee0cf43e78a8d09d602dc329854d0c6e148455881b708ea217c13f838f0ac60dd417a9279040a46ba1bac0f306e91c8e8d8828d24351a8e03b8a8d000202f427582df0dfd0fc6674807d16250bee17d91e283cf019c578400d87e24a22000c00103ce003419fc33b06724c6204dc09b250e139c84e409b89c2138c850400d83ce0004157804b279a079c00082af01360b8c3e287c7067e09141218331001916ce7dd91d8801b012c05f80a9014606e4b268fbf25ca06dc97e865f0e0e216c9d68d85031a4f041368165129a144c503800d01d6440a19fc1e7268e00020f3c00101361a8c199833906763efca15833909d61f1c171868f06660cec3e287950e5a1d0419f877f165a1c8c2d981e6867f13ac19f868e8e8313ac39fc041017e028c39541e785ea171c39285630e46079a19fc33f0b0e3444a2d8d128e5b13ac17185c7093e17c2351c00101360b8c351833709d61f1c3478331036e1dfc596872b81e6158a392c6a10d4e46ba2e3c5c7252d1c8e17a856305a203bc83846a395621a8c50a87c517421922385d28f2356088484f46a38f8e06dc3bf87810f8a1c2cb2e8ab105c64bf4b4b86a30412478c07990da8e171f140f68ab08e0f00147c782d11f911bfe82890a3051a41c2371c6af23260dbc88e46af86da0e148a146a3a2ea459c16890ce8be317c42b7468f86ea4a42324c649235a4144114919c8c93192410e821f21410f761f28fa107ba2e52324d2770442424230bd299242e0b54882461381d603cc00145f1842608248ce433f9a0233fc4308cfc84db09b40d78ec310ee3b1204dc09b00020abc025833f06764cc22f4ccb30b6732bc43b8cb4867f026c0258001055e02fc0519535067d13f61579330867f0004157833f067a08bc206c49325f90cfe0008271855e012c198933084cf0174021861683db13f43d741e983ee07e400f8fcc813b217cb01960a813700040f487d10f2a0cfc04d82c3065a0cc419984eb1f7e01cc42a847908ea0bac2b182e50a060bd4133805b0082250405f8095004e027426b85b307e2171c35084a50da246948d891750e2a1dac4d289a326ca4c7c9a581ed0fba09c41a983692325099e5588267081a0bd617a91e68b8f46b414692168b674a5c8d791a523cd13f6133840d84120854828409b867e000404d840d09f914ae51b8c10881b0cec0f487d11f7e592cb2684eb0a56158c2d981f508ca07dc24985c708d6103402080910a1213e405f92e50152127c2e9818d02924b722e9c193258e32da206cfbf08ca07dc24f840d0ade099c109821520f9171e19d846503ee124c0f4849f045a53143e885a508d6171c6aa81652b52203442f93590092130c36489bc8b8f2c647ff826710ee1bb46d845b39f7e0aa424981f703f6118c37080c5019216cc2cc8c7b13c231f22d9c5a50ae24b7c2bcc6230c725b6405f45638a4e441a295c33b03d21f447df80a3165a131444880bf0b32118c0bb80190092013423581930ca2127c22e8165129a20341b087431c261c8c45e4273abf209cc4338f0e89fb026c19f800125fa13f4295929d24320b54883452b867e000404d84fd25fa0cf4249823909e213ac0758527a19e0a3487244fd836e) (q (ReplayFast.packedGroup 6 0x167c19a81d48b3f1194a3443cb9f3601dc000808d071e0c340a08335047213ac37c890e828306ec0008077068202d405c83cb22da0184a2e80950c22049c1fa814102d10f2e00083cb00ed12eea33846316550f2e4878a2f08ca52141e5430d86560b74173830c892b32bc43d8cb488071b543c7878b1b121c9c9b393728387482c93c828d233902361c7800100ee12ec0e185ad0b3e1354201833509d60234a2682e30ac60bd439582d10a1648643d59216811b0cd47df85a90b5a1bf424980a3112202fc235808d09291bf619a84cd280654d4a4493ab2c91125619a8fbf0b5219742d68493093e028c448825d017e019423196150dfa1c0ca0580490c4247b459983a31415100e24a834127b6100a2cfc5ad0b5213341978d1d0656167ca2682e30e0f0cac275832f05ea158c38395610b8e1eac10491ae8e0f03ac37f459fa97a32940f441c389760e3c03b80d703360b8c0e1833504a607562b584ea838712ec06b80010b3e066c0ea8d8900ee0b8c1c78341016a070c29080770002100c1a044d58e7e371443d8dd0838701dc000834103361c3c06b81d516a636240e184d5080d070e0cd800101ae07546c486d5038a070c38380768e7f2204b464707893e119422f822d06c621ec440838d1c4d100e24f84028b3f12ec06b807705c60e3c19582ef061b0c3427544e781e61a3a25dc38f000201dc48784bb0e0e139c19a859f0002243c25d8077071e1c1c26d84e70e7e0cd47df84eb0b8e1d0423588908e830cd4275846b0e56158c12780c50b6620d4648473f80ee0e3c19a8fbf09d600049ed846b11221cac1718a7b1fc91cae37f872581d6158a273ca2f092a4f6c273470788d2243a25dc001121e0e3c03b84970976125419a84eb0b3e1a3c39f856a8977125c000890f071e01dc25d833504a613ac37cc56b0b3f117ca44456b8d1e153607c86fe8977136c4878341145e1c3c05a829d09762d4c26a84e70a4311acab744e7982a07b226ac4cd0e0e11ac2b5849f08ca2174311863903da064c2868149257912ee249849f08d655bc0f644978002243c234838e892b0d0424f856f080d100e0f68406871f00040eec1dd092a0e3c770887d1ed10e3e44188068603478c90a82d325250bee17d887d110e2b3217dca8b10f62a5a133c58d1ad907b60f68d3923b107b60f682071a4646720f6d051040a42420f4c1e90f3246bc8f38207214507a68f491b1040e42920cdc19b25221eac947419b8f621ed494b416b95b22b0c43f8a8e81af035c94987992521035e3d287b1253900361d886488003000403b80bd01ae0cec006859f02d607a40cd934d265e1f4450a851283d305ac000807701ae0ccc19d80bd03d1066e0b58001001a167c03b80d706660cec05e84eb016e1a3c0f687d1142a284c0cd41ed800200342cf80bd09d61a3c0b5807701ae0ccc19d80b70df24cf4a2f819b8ac603bc290416b800201dc06b833b017a02ec9988001001a167c03b80d7066602f427580b70ca605ac7e1827d14f6522418087d10d021a44b49854d08be202428282a90806148417d80ef1f1e05ba0b5c077000202dc05e84eb01ae0cec199800d0b3e27b4347816b03361cacab789cb04ce59f4332856f1455066e00080bd016e13ac03b80d706661484006859f033505ae000800d0b3e02f4275868f00ee035c19980b70f8a16440b585212cba13520b5c001001a167c05e819b09d5003603b80d70676000405d80bd2662000403b80d7067605ac19980bd03da00340f4d48908b207a2006c0bd016e13ac05d833b2a020ccc290800d0f8e284c1c7400d8b8e0ccc19d87d10b2a14fc0f3800d0ac6139413983cb893e1922139ccab019233aa0f6c001017a02dc27580bb00ee035c19d816b2a020ccc29087cf267a0e3ca6a827c82d701dc06b833b000202ec05e933104e601dc06b83330676000405e84eb016e05ac3e287c705c61dfc2e3868f092e07b429084e719de15f4675416b84e601dc06b83330676000405e84eb016e1e5422f948907961f3c29f816b298e124c2f48499893e15ba1e5c0bd09d602dc34780f90a42531c186427380ee035c199833b000202ec05e865304e6126403b827305c61f1c3e280d706660cec00080bd09d602dc34785c70796125ea63872a879713ac0f6852109ce33bc44a8cf484e701dc06b833b000202ec05e933100ee000406b8333067602f427580b70ca61e5413987d10a7e05ac04c94c714620f2c13e94890d021a440da815f102215bc9a0838d198d0f2e24982a882d714a4290816b092e42647e58fb920160f2c80944979f923edc8049011079713944f2427386660cec05e84eb0176194c3ca87cf04e60264a63830d14f652242a696572cd10c36395868e84e702f427580b70176194c290819b04fa29eca4492f306021c4c2a6817d2cd236147e5948d203e403c6db8f90833703e4347416b8a5207b40b5852081af000405e84eb016e01dc18687c705c6035c1748a15067a08bc3478521036e1dfc07781e70ac5035e0cd800100ee0c343e389ed0f8a02f43298273037206dc32f87790f020cf412182450a26035c25d8ca726422fdc1e54273800202f403b830d036e1e0419e877f05c613ac3e285c70f8e4bf4139824f2cba158c2d980c9106a25ca139c0bd09d61a3c05b80f90a41066e0008077061a1f1c17187c5017a) (ReplayFast.packedGroup 6 0x4414369871b0d4e082427382cf10aa339a167c7950ed6269416784ad0ddd139e2738cde89b700043e687cb0f2a124c26d84fd0a4247a494c91b100b61a9c16796ae8a431e54249852123c646ac90a928f00b61c6c35396af10da200a290c7950aa214846819401211a33e42c28cee8a43154443988850b1619dc4d284ad26ca1bd49e791e489fb1e542498cdf09ce478c8d59215251e016c35396af10d64a4c38d880289cf161c2be8cdb27fe337226dc0010f961f34079915c80db01b404e422988be1194354420b8416274a111c223248648dc114907e8977018425d92fe864b0c948c3907f0442490a26ac23f094513461f68d1920fd133611a850b008a540225dc3f528b9125e883828921c9108e12a84a28807386c1ea8b56879753b442f439d873a2ce21ddc1b70f024bf21dbd2310fea461a1cec67b29310e3e27296a91af50c36350805b106a0b5cb5742fb81f24a4202fc05f13650b2e165935709010b7621196f6841b525ca2b88770419097e41a8522841b218468941fb8f72083c10690a083d300cc12f918683ab135426d419b9d8a3afc43b8ec282d70bec0b540d78976243a03bc0f909a501b636f914b04f101ae232945c8003000403b806b017a01b454681d5076e035c11793f481af01dc0368a8d03aa0edc03580bd0336513417181e901ae13520f4c1fb2175075603b806d00d607541178a1083ab01dc00081d503ba243c22f875683ab01dc036806b0002035c0f481dd121e02f41a08243048a02ec329885b08d607541dd816512460d340c392b70cfe31aa0f4c07700da01ac05e800101ae0d0412181dd037213ac05d84db121e124c22f846508d62db46c181d507762334a22875d1b221cb4935839d23d507560a581ad286d035e03b800100d601b40ee832f142101b603580bd000201dc03681d501ae0b74171834104760eda06bc077000201ac05e806d03aa07a427580b701ae2854186872a81af01ac05e84eb00ee01b40ea83b701ae4cf41f5872a83d30d1c1a1823b05d20eda0eac06d00d602f4000807703aa0b74a4483cb0685075603b806b016e01b40ea80bd00020ba41a1830d09d60d0411d85c7046e070c41a84db03d2243a186cb2b08c60d5a0f4c56308d6100a0eac06d037601ac05b80bb0ca601dc0ea916d2862018427a92e5024e064a0eac06b017a13ac37f806d0a52000403b81d50682080411d82370d4614fc2b541d580d601b405e84eb00ee0b9c392406d80d602dc05e865300ee01b40f481d505c65224979830d02fa318480b8799203907560f4807700d602f4000806d071e13ac17a834109aa125c12985c703361eaca2681d4892f125c275438f80d602f42758077000201b41a081e9076e09440e182530dfe035c29f838f09aa124c0aa84bb08be11942358d5f099a28c44068361071a133e267888110ea3872267ce2710f6386a266cfff110221d45e444bb8976524c7b588631ed112ee434888110ea3db20f4c07703d20b8c03580bd09d612ec2e3800100da0d041c780b709b6243c3a0944d0d1e14842a644bb80d602f403b81e9000201b427582e30682094c24bc72b289a15aa0f4c06b017a0004036838f03d252241e5c45f121d07a603b806b017a00040368341071e02dc0f484db121e124c235849f2ade09720f4c06b017a13ac03b800100da0d0412881c304a61bfc0f482f5071e02dc329890f0e561194032846b16da03941ce81550a3e16441dd94b7268a061cb47880d1b2249aa1ddcbcd286e21dc5e743b7838a0502186d01b0f32407a0f4cfe31f7101b603b82df00d9050694b808d8f324a62036c07700020e3c03682eb065e125c0cd87071a3901b603b82df071e01dc197806b017a13ac000849700da0bbc68e85630e0e139a036c32f01ae55840f48d1c80d701dc03582af00964f3403b806b011a090c03682af00962a3400083432bd202fc0518141217613540fdd6970f56075690c82d1220d0506000890f09b611ac2d99697106a3d8c0d38c90811b01ac02584fd00ed01b6035804b00ee0abc0009331065e0772035c077011a0e3c0ea8141061a01b464e82e30dba01ac19a823b046e13ac7df85c70386158c0ff883508c613540629639191501ae000830d011a01b403b81d50b5219742d6838f068202e4a34800100ee285423286dd03f601ac01094691b9e362455b87090c920fd41d583b7099e203c505812f06e501b6186814100ee075400085a90b5a0e3c046806d066a08ec37e84eb0b8e07163cf87ab253901b6186807703aa00042d4865d0b5a0e3c0468341016a02e425d8fe509ea188c3188637038a01b40dd916d28ba517c2848d3b09a107162328b0c80db2adc0368c150c9101b636d902d290a141c0e2806b00da0edc1dd838d1415050603b81d500020e3c046830d0282327417186dd07960cd411d823709d63efc2e381c30ac607fc41a84631b96100e0628c9087970c340468141071e51a40008465121d0506186807703aa00042d485ad071e02340a08335047608dc37e84eb0b8e070c41a80011b963cc44878f6f08be1cf45a88ea082830c3403b8001071e02341a080b5097613d40a0430d80ee075400085a90b5a13341c7808d06560ba41738fe5297a15e20eac38f011a000403b830d03aa035c0cd933d0476167c20141d5800201dc046838f061a0f2c50a82e3121e)))) (q (q (ReplayFast.packedGroup 6 0xb720efc0010a860c840008003012616a43c281df0006417c00043218002150c0008003061e0c842d684a300b21824065825b0a0254a49b18aee86431c7436a958d0f1a158496d9380861f11a4049410d821a0d82180c0cb04b50b3eac685670c121902155d1cd21de461c9209429247d0896947909f09ca4a12096c12d0f761ed4921412da4821edc947409381ae08940008093036e000c15587510aca1ef43e0871d057a028c12d825900820174a0a83f900b24ec432883030c1255c4560845d02ee36140c988490d3204b2155c2cf044b000400187bd0f822a0411240938002024c70a81b70602000400187c10f7a096402c83f90e3a024c17f82ab008202dc167805d276218242e6855715822eec09642cf800206dc98e81b70002000c3e082dd059e0aa2180c00100061f043de822485571d6c35f86bd041a09641fc805904db2abc9b440938002032c00180010f7a1f0412d80930419077e68e81df05fd03ee17f8a2e800700041368001000603ec053890508ea14d213dc653036909de00f940484db0aac001425780320d82112c2ff041907ee22c846104f507a60538ca481f706dc000931d0005024e0fd8093239903d63cf9206812707ec04940ab95020002049c22520c501de0658000800700040658003061e02ac000809308d201dc29e854303aa0b74051832080ef02ac187809308d2000c0fa865f00ee00040ea82dd094611ac02c95712a7e25548228651030e4daa049c1dd000702ac187800308d2000403b80930e921d343a8853d0a8613ac3ec8f9b15720f2c011802908d62244b0882dd147215f451e409381560c3c0018469000201dc07a80fb04b201641fc84990fb201040fa865f09ea07a43a5874f012613e4280825717762aba12bcbd91331024e2d2809300c6393c9ac41e98082592c05f8fbf26d24b9405489410ca21424557863d120e4f5a07dc0f50156000c211807681eb02ac187800308d2000403b879510aa080412d89550f923e6c07d80a301ea1d2c1e5846b297503ee2b683ed23ea491c903907e800702ac000800301f61d4497e8a5f095903ee001830f03ea197c055807700024bf416e84ad068e028c52f80650e961d3c07d825500825974ab8805d0fb22b3c2af809304ee058c0af8c37101a17d41b98c39281d03ee256825b09a61f2407d830080070c3c05580770002095c00187510a8613ac3ec8ab904aa057607e87908007000403b80ab061e095c23e8305014607d432f9463081a1d2c3a7800304aa0104a3987d901c225042cc855f0126058c0af815d146217d44068c39281e17c2001c00108fa518c206874f0e96096c38287c9079609b40f4924101ee000a0f4c1e90b0a1ae21e5cbd907951036051964b017e3efc02080e104b625543e494ed0eb6217c2f7877484af11f418280a304ae096402094730df61c1438087c901c2024c7cd84930e9215244b081bf0d3228c420644938146010481c80bf14621d2c45d81bf0d321036404838d258630c452e430f861e035a1a3c0ab095a01dc000825704b24fe407e8300861f01dc05581b7061e0aa425682dd01fa03dc251830109a60fe49ad430f80ee02ac0db82cf88ce128c1fc8bf881eb02fc024804104ae255402c875b001e4112055c0f50156000415b8343059e0c3c05195310a7a150c190c46b2d890c3e07a80ab09260752178d2e50e410b3e05580d682d71ed43d29298805b006c016812e81eb01dc19781dd015703d40518077066e13ac00087cd06620cec97e8301015606dc07c84d3049e0104b2e9571017e11dc23d874d0a961644ac989cb276220fc4059389186e28ec39640f580ee0cc419d840c80ef01dc07a816b05e20b3c25682cf062e28ba0b5c07701ea05ac1788001061e13ac3a5874f0bd20834a2c82dd095a07d4051846b2ade037c032896d2976134c0348e4f0bea03ec4e387c906010c3e2f4830b09590bc60b580f500ee0c1406082c315d211a4230845b103631e40d3886b17d90b3e24a8cb080ef03d468e80f502d601dc19985e9041a1264249407782d603d400083330f9a17a403b830081eb0bc40198041059e05ac000897b05fe00cca3095772ac20c3c1a38e671f1e03d47f4430f83be1c3c28686d885e30b3c00082b705e2267c344966485e351042b740e9816e03a2167c16b059e00cc17f80010f920c3c19082f1093311acab842f180020b3c17f87c9068e1ddc178432185520c44256430f80820c1423394730146531ca9e80e109f650fc31186392cb2128a167c00102d61f2c24c416b861e58f4167830f09b6028c000946100660bfc02083211dee3e6ca63953d0a1a05ac7338031026e1b640ef44db85ba0c142a2432180ba51cc16e8544861f0b3c19092fd061e12b68e691f505a6491a190cab1059e000417f87c906420d1e92090af23c50bfe17f91cd1ca6490a190c2cf068e00cc182805d25fe00043a894c701461d3c16187950a0615cc3ec8f9b036e40e442a847d146203842a79385037e1a6440481e9064247348c391f5248e48fc91892490da61c6c33b84a50d661f7ca7741e98336161c545403383d200cc8e64347859e0c14275834701460174a638041017e1644070847d036d0d1e0f488a722cd0b3e1678001056e0cf2167c2eb09264bf41678001056e0d1a167c49300021f2c3e684db21b6439488490cf2206) (q (ReplayFast.packedGroup 6 0xbc23d80b501720ae452c81bf06c211f4b22832683f721e45e641f1834a06ac576416b83562d620aec605288505264068b5d2a162424931412d9d863ad406d8ed881f7254c40240db8c865bd2057c6471755024e0d593b480ef31640cf8b9480db06ac0d28b0080d73ad42c28ec280cb01ec03f8ba4801b57cc58e4003964233da000c001000601ac03282e7001a08e450a945f28ba1b8403683450f9a01dc23d81b680ef0b9c0728b2b015e15a2006c00300d60194173933d00ee01b40499467001a2ac2049c00100ca024c036806b00060b9c0338337036e224423d81ff0cfe1b843e687c105ce079c06d87750eb5024e0ee806d80d60004032800305ce01b43e087cd06760ce45fd94670cfe1a24370875b1026118c072406d800601ac03282e700da519c23280d680db000c035806505ce019c000833501ae36bc23281fe80cb000c035806700ca284c07d806d205a024c0ee84c50fb103ee001806b00ca019c036902d28ce03ec1d88223156103ee001806b00ca024e1aa84a280cb000c0358067037601b40328241047a128c0498041014659740db9463159e1dfc01893b102f2049c2e9406580da000c0358067000201dc09680fb014622445788661036e11dc3bf81f508f62cbc0ff88290fb21b7cab48065033223843128d27032503ee096807700da000c035806703760004051889101f608fc1f9814300b20d5c0ff87d90d161a342a180cf029200c40929044829300640248fdc825b0774001806b00ce01b4578889100ee000407d83f303fe1b841ab80db2a8903ee231957a81571f7c9ae409b81360892036c06b05fa000a035c003000205240368061015608e450a82b128ba40b4035833d053e2ac497e816b0c2e087c1d883be80d701b40018149015608e4a2e832900020ac403580d70552083419c81fb00c208e48168a1502d6185c25d821f077d02ae0368149000603eca2f945d0dba1b8405592fd036e082c0fa960526be2ad41d940ab800601b40a480fb28be1b74a2e800108ca02aa07dc14901f60b3c97e820b2922000207dc0fb00da000c11e82330482052400083cd0f7e0b3c97e81b70efe11eca4889c5011e0dd49209215058e440a07dc06d0006024e11e809281230fd4048406d8292000c000806d01f607c4225812d0f9a09aca488a81056e0cf424f815d0bd2206c41a83be83e303ec0368149000207c4268949115021f241058258815702ac15441f181f601b40a4800303aa035c0ee82290415074633f81d082bb1c2c07c80f3206d03ee0368149000203ec3e0812d856e0d0207dce5103e20af468e406d8292000c0dd800104020e7411d823704da13d40368795066e1f3419d92fd036e09ac32f81f5292213c41df883502ba3efc15584f10a2603ec27286b91d6901b61368003073a08dc11d8201029200040ea80d703ba0cd4232845f0eb201b42788617077e20d42a1812d02b909b6001839d0292000438e86dd0f82225c3c581dd066a1d6428f92db04da4534232957e84d7441485080ef251d07c63df84d08293000c172826b0586000c00081f105e22a04558832505960b74030804125fe540430881dd036e0eec23e84790fb255f423783bd029218ec2e942f183e209ac001800105e20184540804125fe54044bd861108d2118410682cb05ba55f217fc3b527e50bc60f8826b00022a04192846904190b762448fe883e309ac161800300020b3ca3181dd036e0eec3ec847508fa0e74119823d1a6a07c42758f831e6e20d430a41f18e9e1d2c0dd81f11e410b3e0018da707390b2e8098feb04363ee215eca8106490aae35f804d14360bc43ad426b8006000413587cb0f920aac268831b28d90aae000826b0f921f2c0018a2309a109ae155800104d6000a155c003000208ec12082ab0f921342155c1dd000608ec26a426d8a8616b212cc3250bd10746344875a82d746c486782d522e905762948549071e03ea096c16b0f3e4a4a07dd28b22020b5490940c3807234c2055d4910415024e25181dc8007024c00180ab0efe1e04061965d00021efc3de812d01ca1f0403b82ff292211acb60815d01f5030e001800101561ef43e0807705fe024c3c094910efe1efc3ca82dd04b232bc656857d2482440c94791ab1572478c06186a7059622140e842598002000c05587c101261e04a4882dd07760004055807700061ef43e0825b057a09641fc805904da024c3c094910f7e13ac55c8f8305ba1e5438e875b0a9203f4155426d8d7e1af43a6826c857b000c00080ab0f82024c3c0949105ba0eec00080ab00061f0403b87bd04b2024c3c0949105ba050c02c82bd148e290c43b8a3c857b16c40498003015600043e087510e9e01dc3df8a770ef21dfc32f871d194e117c05a86510c3e3994b29863d030e0edc0788cf283bf15dc2c38eca825b1ef43e08300815702ac0ee40fb86464902055c0ab093e0c3c00080ab056e000c38e875506821b0456a82e3012609740ea8d5308d6117c232957106c65a5c2d98a1d106a133c71040ab800600040ef82bd0156394409680fa815702ac15ec34703be0c3c04980030002075419082bd094601642a482cf0932096a167c71d0daa0b3c3c642bd80021c7436082bd0ea90d1e0ef800100061c741a38e51025a1d4c51786c105fd0d1e18780930002000c38e875303aa255424c8321a922) (ReplayFast.packedGroup 6 0x3ec23b847b2d9a04c499a85a727ca17742f292fb17de20fc1b193eb07fa115c00a81f107da0f6c43c93eb035605220f8c0fb08ee115c99a93eb002a11ec1df840c82634fac0f8813100da01da098c1f10c9a3bfc07d95b9101a4fac07382b107fa0c8c55f82bd04da53941e5847502610f2e0728c0721fd0ac60f8864d1dfe03ecadc93eb01ce11c4191826d29ca04c6a7582b102622bca158c19f00fa0ac2191d3eb041721e404941f183e203ecadc880d27d64f9423b847b08fa179422b83fd25f6270c10541f1a7d607c49f580fb079611dc1918457081a0efc0d58b5a881b0ff41f6c2bd05550efe0d583be87974fac23d81f185e236640f883bf90f22d720f8c19f03e230621ddc9cf2c490ed60d58ba482632dd45c68131171d00965818c65192e01f401243b380fe15521d8c8751d810d560d58bb0868f146c265857512e2254429642f185e22d32158c60318324b446288c532b9a233c8b4429f9e32218c78842258caa089212ccb9507762f32098c51b0aea1962096c883053d03ee9df93eb026203ec09680e708a2115412c84eb0e7a0b1c5df82b11d150b1e39e864d0cda15cc99a82c70562067c4238c631eae063a158d3e50bca115499a8463002a4bec722846705610b1e5ad9269031e2e92158c64d01ce062c59690471ff21d6212ccbaf1756380c74486cf1c8e118ca1a413181f604b406dd3eb01ce3cd45e98f5d1c4e193499a8455022e17f43368f1709d616fc2b9807d095e25ac06d89571e9614c42cd912f1edd03ee9f58347025a10bc15881311ec2193422884550c8e385c43a8e971aee3d6c792873d1ff2214c07d8f3c82630ac41a3812d0bf604c43fc88750c9a4cd422a866d09d615cc39e818f175237fc78a81171ff250cc28d8f00826304b41a382b117ae38ac99a845507c2045c0ae8f1b09d625bc03e8259114a04c464d42b1825a039c430886905622f047ac864d266a11547fc8f0509d601f412c819f00490ac643083470bf6193499a866d0ae60ac40cf83b1174e542c7fc84af27be2ee2158c12d0c9a21a443082c716060ec47fc82b0858f0d1c096845509d64cd432685fb04b20ef46328ff900fa036c63e425988c6005472282c7093a2ba41858258868f039c1a38355033e2eca1aac34701ce21840cf8bb0868f039c5d5812d068e31cc79c8bb308c611447258e070d9e3a321a3c0e7068e21844348f32868f2fc4073812d0562218463842b1a7ca179422a80e725f6119c596412da7d64efc15880e706aa3b6499a8eb5172a17f403e864d025a3b3c1a38ff91dcd0d561588355173221845cb435585624efc07383550c9a0a7c28b8eff0c0a0ecc4308edd1d72291403e84af12d64c04ae68ff91da50ece07383550c9a0a7c28b8eff0c0a0ed403e8edb0c9a036c7fc8ed086ab35244308ec4856306ac15840e78c96328407343479dde218c776429f90ea21a47784225899627c2073c64b053e19b42c98573277e115422885c325ae10bc112846b068e0d541cc8875177e2edc5808b5b17062cd432287ff018e20ec39c88531392039cb12846516dd0e662358b0317722f4c5ae8b85018e24ac2328b7086ab2f3c5e68b5917022bfc38b96fe868f11ac9df93e508aa1144217834706aa067c7088875108e311c6428bff107619148b4873916890d5623585f7277e3c1c0cf89331c2231f46438c6507c2045c03e8398868f11ac9df8845033e30946418c450d9e5bfa112c5c3044a0b2e16583b117a6218c5ea42cb87622f32112c5c3033e08941658335866a0ecc64b433590ea21a464d42cb844a0a7c2e1864b0cda164c9df880d27ca1794228846306aa4becb2a849d15d2119c18b878f2c8a0d8419a83bf10c60b2c1a343bf9e061d84843433590ea559c19a42258b86067c1de829f0b864efc6c8880d08c60d5453c9655093a08946ee83c71c410ef66488c9310c232521cac3bf17290a7e14f8395172a0ef41dfc875172d0ef614f83950b862e4a1ddc88310e22f521cac29f072a0ede441887d17a50e5614f85c303f50b3e43c8b0283f707ec5e742b185622f5443c8bd6856321b44338bd2853f0e540d582b1059e21d414f4395876e01f49f286070bee5b342c9857303560ac41ab847b08ee0e5443a8ed91c7a39ec3678df2872b3bb47688edb1c7e1b9c2d78133102e0e521abc79506ae4c4c4318eee876f06ac15892d71d6a21d475b435786ae3bc2158c2b10b8606aca6e43b59d6e3c6c4368f1685634b5cb6693e50b42164c30383b508f62db409981ab1dce3acc7668ed7056237c440b86550ab10ed6b6685a1035616aa1d9cc9910c632421d8c3b117ae21a45e743b190c221d45e843998dce230445085d9106d0e3e40a876686eb21d473c43579dda21a477440af8c8a02ba1aad2d700290d1e406923d245e48ec5068e9306961fea19ad23d247635ac3b28e0c86534fac0f8416ba7d605aa191d32900290c860d58bb8804b321c6328c7118fa17ec06d4015802a0094b134015ac4e09dc00a802300ba0c9a187c39903990b1eab382c6860321d462c42f1833e306216ec2b117250b3e0cf8c5a8597496471442c796ba0f245b842bd96c64afa158cee707c237c2155cabf101a0acc112429f833e3162136d2f1189d09ae0cf8bea84b3062ca894241833e542a114c19f17a5089684d80f72479088e0c581648417))) (q (ReplayFast.packedGroup 6 0x502c2844171840205c40a583ff089e119441c8861033e312a0b8c2b1089e05c43268ff926524fac2e18b7b16ee43ac5c193bf16f2132c37684e916f905c622a82b1000221341008339089e124c74d93dd188613441fa865f08d238bc6ce813503c6581c06283111232245c3a388e911ea065c11582db02e23a043af88eb0c2207d440684c8892721dc69f431d835a3a720acc34b02b10ac618e82b108d6035a18ec2b127d6118c58283fe8563124c1fa84bb24da12ec24983f3103613c432684bb09260fcc1fa8455089e4efc859866d266a26744068d0b00ca0ac441c831d033e3842158cb8316b60ac418e452d8872211a290c0010a4221ec74d84391c35148671084391d4113c625d849307ea3ffa25dc49307e612ec32684f10a424efc859866d266a2674685826b101a01ec0cf8a630e2242f2290c3f508ca0b2a278c4bb0c9a124c1f98455089e13c443a93bf216619b499a899d1b2220346858521063a01eca7d431da17a429c21c831c8a43067c62244f18976193424983f307ea11542278875277e42cc336933516b2364458d8b81101a342c5d184390dda4a6a25dc4bb09e2148225dc4f109260fd425d44f18a5a14c226dc4f109b514b60d6819f0a5914c624983f510ee28ca291c4bb0a4306b447e44bb89762f22278c001087226d2249c521277e13c42498ffe89b721dc26d44f18a424efc29184f1191a14b643a8c8889e3067c2784523835a13c6249844f0a46050c49284f116fd148e24983fe8a433914249c4550926512c51888eb02522eec5cd86c3017a02e49e18509a6a64b92249c4930a124fac286ce1d136a386a284c49307d913e60d38c1689274fac2494115a71204541b044938926115422784c509f23da4281c439000113e61fc83c12b4a00042078439102e34447b28c8d1ea61ba42ff85fb193e20da262c4c51d39124e22a84f9000210e424944fd834e325a27dc8770927069c24944f9889e108a27ac1a7189113c65e48afd16d61c5c5e344cf899e472c12bc25713a913be0d38c2689cf1ff48e844db90ea3a6226ace1b10c2387a269c84f217d1346a298e9a877b0ef472e44c59d3221d474d440f881e3972256c1e323a112860858cc4889f116422784a12db9113e22e845b093e116422f84c50ca212b4250844f017202d464782a9041a20342688e5f1c3a3da40f18311018a566c8e8946721e5134640682a9041a0004426884f0622031492a90f326fa519cab7918f23a2081c84444c5895a1284227845f08b2127c05e84c50369133e8929162898b08345ef8c8f02260f0415484c50552044c1e083ff2cae05844068001099e397c70e8f2d1ed23d4c09a89ad2b3617ec2ea44cf8552213443083111cba3fd47f981e30993555c8e844c59eda2f2c7308f6b2cae205c8498f552c32244a0fbc1f903ee1a2c9b644ad88ba117c25644bb834e2c0a256c1a70929103e207963089432c141fc845d1ffe117c22e83f90fc10ef673088611cbd0cd619a83bc863b0c746618e210dd637ea1d0d23d0742494224cc77f18f908ae1e9831103c608aa24ac5c12c69124eb168c968913576c734446f8e0a1452225c07f09dd108e211887711023a8a211d62f1d49103e5b6887b110239a2206c66328a63a944328ea687c30f8443b83e110ca39aa1f6c3ed1c4e220471143ed90f621dc71043e19cda21ac73443dd997630b21e7c663139a1d0a1e5c74f29590aae2ef82aa877f190c9c643bb84020f7211ec23d08dd0ede0238940858f1b3416342bd879e0af21bfc37f0d5d0e6614184c886471a849d441e785ce079a003c233000d0c06012891e858f1e5c48042419b165ab20f8ce551dc9034606e802f01a1063e1e991f2826315f475d40fb835a06bc5cb40e7804a271206dc173018a0eec207402582621154275813108aa039c01287592d9a15cc07d93bf08d64cd49f581f101b61cf4120819f02920ac451082c7031e2232158c7ff283e2efa120c80d1c22062c6ac93692a764c5495340db83e204c407d802501ce4cd4b668573277e11ac9f580db056209040cf92a5174e063c5e042b19c22321c6328c930e76063a0f8c13101f60094073846b27d6504c0f8819f175e21d45d642ab8bba05bcb05930483e3039c9f5813101f611ac012941318da21d463740258262115427580fb2b7204c4235846901ca5b342b993bf101a114499a93eb01ce0aac012839903e202bc39e814905622df45df8bb5107605cca0f80c71f3214ca158d3eb02624cd407d93bf2d9a15cc22883990e7a052407380af08d607c42d782c70ffa063c5bb8b9d107605cc299414996b62d3ca8b8b54804b0aac07d95b9026211ac9f284692d9a15cc9df85f708aa4cd49f580e7033e03944068e11004a052439e82b118be31d4605807d01924da481f42b1822e063ca19851b18b90aae07d813108d611449f580e7287a0aac5d88baf15ee2de438b846516c90aae07393eb01f604c423595b9287a4efc23480e5033e20347088c6f18d230241f0830b019243fc25090f283e32c0457c8afb269e4c5457687fd11f505266138c21183e306c37986050c8601f44614131a77e4fac0a4813100ee052409893eb00d904c60a4813127d60c8ca7281f110ea209a0f8c30118ad052609893eb01f611dc23d9335002a115c1fe8149257e0aac9f581ab076e2f320a4c64d01ce) (q (ReplayFast.packedGroup 6 0x2b921f4d183231e0df488b43d1892200021e5c04b136212fca7b4381870237343bf852a8703031464980c909310dfe094891a86730ce48b082d5218d0ce616b82d321910cae3d387b325510c0614790c8829f053c823828f12990adea4489be84cf3f8491b4263935625a2114c1b9177629620b9d34915cd056688f837f07020dac88c40f1818a36d2063c377245d02f66c380f08103031c0408463017a2524232815882e31bac78b4159866a4fac0a5c19f059503c61338f090b0a3ca205ec45507961194040c0c7129202045b680f108d608a406381731292115432680b5010203c405e8177032602e40a5933502262db40b888751c86543472494c11cad052e0a58ca316dd052e5b693eb10ea2dc2078c0c702e625240408b6d08aa03c499a93bf067255ac4ce870f121a21d41f486e92a1a4252078c08108aa05cc05a80c7129203c47348a7314e22dc405c860f0296049c0948de1101a3764b3882b1199e122438783df2501052e87c813b06024b945dd8fd71499020606381731292196c22a815908ce098c195814b2d9a4f9499a93bf08ba128c19c956b133a17742f185e52c7e0abc15b83d100f62ba4a9c909501021eac789432b88d60fb2131c15908ce05cc23580c71292115413193eb27ca4efc19c956b133a0b2c2f281e307a201ec97d946720c105c682c86691fbe04940b885a682b3031c0b989490cb6115420393eb2d9a4f9499a93bf09460ce4ab5899d0bba178c2f2832b2c7e05641658b0317a62d1c22f84bb1709101e06381731292196c22a80f12d9a4f9499a93bf09460ce4ab5899d0bba178c2f2963f02b30f4403d9095033e1c42078c173017a031c4a4845527d64efc99a83392ad626746ac870f01e205645e640f190ea03c20acc06502b10fb69f582ca810308041e8808103c6026483086a92de2519c6a14339818e101c251417388aa0fb419c845502e60fb623583cb818e0fb20b9c17307961f821f6d4a701ad0f2e1e5845500020fb4646845f188610e461143ed833e115400083cb02e62f2422f93dc879706b40d381730c7d0ce60b98ffe84af135470e422d87d23ff41e98b48832f0fb4286417388aa031caa3840d08aa031c1e5832b02e6121472d8c37101a113a0b9c3cb080e0cac19c840d08aa031c05e8197101a11ac2498173098a08b470d8f511ed2378c18e87ff04ae498a116c22d081e136c25d8c8c892711ac22a83cb0672103427d852109f9113e157831c889b069c6144449834e3842208d5a51c3644f47a84197a89656a44758bbb1736065a206c3cb06720fce22f80d68797031c22a84a282e705cc70d83c51cb90ece01284a2872740ac140431d871a4e241d142b1810a5b2a131c26312ea374a131c86112cd08ae32794ac845339a44318e6a831f26dca9e417387be55d20b8cb87064d05665d78bbf174a1bac85540f1975a2ef45d1807f0dda42aa063c455018e11ac0bb84630cc2113c0ac805902860fe45828651016a064c4f780b9024a03c40b88ae9063a06b47b48e5f1eda2b34a2a9421027e0c9c48a90b513ae215c7a1417197ae2f4c4358bc881e311ac58283f9028603c428181ad1d36218474f40f180024f7421c80f082b311541588339018e118c22783ff08c6396c9f58ae9277a30dc2358467101a519c0ac8171031e05cc6888e5f2b4a0c44256418f9cd2346c1a581e30622133c0004173841a20341f081e310d63d8418884e682e3514c752415988d630dc281814d881a1342078c8771705031e06380f1029a05c41fc8b0502b21254646417197d6069c68893eb2a4d0536078814d07f22c145e18b0507f205660d39520829b03c40638beb034e34449f5846507fd03c606380f107e611940a68be910c22fb20a6c2b1018e03c423283f307ea0ce422a844f029a19347fc899d08c203940ac839d087255520acccd510c2335a0a6c0c701e20fcc232820c81e3115422780f100b2050c1fc93bf0a06028208cc68103a60f2a078c0c7089e0ffc9f580f117d221dc5f240f1834e332c6879525197d031e08c80c7192e08a49f581a71ed1031e0ac811904020ac40638c9b0cae205424a8c8d0c9a3fe499493eb0b8642cc9df8c7d18ca2b9c5818c710bee321c46a930b0b5e05341c940c782b204641588339089e05c40cf80f1079e24bc3268ff92652170c9df8bb9174e2ec45e080c7076503c60b983c107ea4fac24281a71c3a397c7b6834b0bfe24ac41e8913122e030407580f1018e249c4748f4308221e0c131908d060a3c340f096e482e3514c9f5881882b3046410082b106721e5422a844f07820a0c243885508ca11a40b88c971d4a39a46e888890996078c06289db2c4a24c4465844d122a05620b8c2b1067211a423281190402113c0b88c4907fe30441888c3b03c628644b6865f040230a41a5818f122e23a41158c650c224e1463e80e501923e34aab90d882e30ac419c845508d2119442a811904021e541418487099605c40d3888b13b624c422683ff27d6371cabc8e5e82e3112449b81a71272222a08cc17104020ac419c8455089e124c26483ff08ca118408c8861040214b426541198402046461584390995046610084cb08720462265c0010c9a3fe44ce80e5073913261fa93eb000210e46ed8e1b1846218470f84691b3a12eeb0380c52dc5124e3318877000210e427741978252) (ReplayFast.packedGroup 6 0xf54a8386550ff2136214fc8611d420a7c7a2843b00fa1d8a0aec15d119e154a204c0d70a1e1024b7f450d88760002204c16b08123d94287808109d610be22180008813143c04084eb085e11440b58e99069614b46e18265081224a448a850d178a50847b1450d8a1e3d942288e99010213ac2968dc301b63224132830b02d60d2c1cd8e5b027212747a78df90ffe1432296cf650a1e114474c816b07360b0c57489928a4310dc000450f9eca3b7c43c8f628a1b47c4b1492008a1310dc2218ea281d302ec0744285800a142414382851f6d14267f4828b1f55098e121824b049201640a18283181e0004286826307960a0ca24955f256e3ddc27e944f105a0a3c92a42638506303c0008443086e26ac14382950ca2098c3048e850796557c95b8f770a12487c27290788a1b10dc2218ea480cb01240c3844527590036032800c89fb142427e924c8a130a1c14a92248a074d7c19344fd851e47ea27dd3430e8913ce22f825689e30634aa4440f881e2d2a256d29123560a4c920421d82a60874a3f8082879f0f3c49740d58e5212b200ec01d01a913be00e8b8681d3007407444e9803a271a273c01d25dd0c9e00e832689b700744a544d5803a3c8a09fc01d027d05fe00e817e89a3007445d44cf803a5772265c01d29d9132600e93ee898b00749e34127803a049a25fc01d17b112ee00e92e4895b007434e4031803a00c2255c51b1aea12bc39e92f6895350246c4848f09e505c60b88f6f0dda3c4a0b8c6e902e1129e8259161042245ca24cc2970932425c10290688933087410391dc8927124c8dc828b2449124e14b828f22f51226244821f1fa912268b38213233911560408df681c711548d680e32485115622a8291052e493222ad1b9052a462a1f0c0811e750ef615481e307c20ef2229c08126310f7e8d991bf052a463a0a6c00104ae10dc0a642b781020adc27543c5878a0f7c71e4411ad9a06da1f2c6910d0602043ad438787ca3e84671436d86da3ecc803837b1fed0db61b68cf11f810db61b683871ff50fb6012841085773fb44ac8f9c83ab480c8b983792261065e0408d53032e4d8c0ea8091004a114404080d71aa60a96232836283ab009406b80811aa64d8c0cb84eb2a3e0a9415d801908ca0d945af845f08d20fb413281d4889f0abc11781d884af0f7412b40a1814210dc211d427034e06b4576440f88762d72206c40d081e497c1be9282881f10341c4836f24e110368af914706e2453a0cbc025032d101e1c48e0e817f1eb405f93ad004e5a921f6c423098908a601280d6837f08a40df85770afa3ca2114c57f0b12163c78e41bf9e7e161c78f402d848223b2011c01b005a2a4c016801b004621dc54b402d835e008e011802d159a21e4563402d805a00949f58023003606e40df8bbb04520e341fe81a527d611ec0d589de84534fac114802380362a2c01693eb13ce067c9f580250036294434c81b90d0e06fc504847b07fa008a016c01b07da1934012801b0d321a1c859860f0c0e20440168fd7030629440d28a0482b3056437143ed95162b4c4338acc85830b044df84ea845306ac4f1401b803600941148a5d14ca21dc53042298036126c0df818b045102460c58a588047202c1c6401b8036008c04881bd0372020427589bf0d0e1a543ad85431572000422180df8cca2b32048c02300360204275869903721a1c0df849f00020e34221843710222b3453f965708ba27f40d18a188047006c34c81b90d0e06fc011849f071a4efc4084023810213ac34a81bd03721a1c4df96d70ea9006e00d816b14ca21d4530401b94ca020427581b9005206fc01183ed146a0c2c00d8a4f08b211745268a0501be031404881e3143e050c19d90df21d902460de81b90376435c86d828b218d006e04084eb07da28d418581bd0372006c0dd8023087609948e2917523ea0cec50f81e3040a081c526920b012241c21f6c08109d606f40dc801b00520ccc4df80bf0a86170c55c8a5d0afa162c52b94bf14a9076e21d920a816b02d4275416b82d6389471188611c4105ae5168e1902d630949f58b7282d728b470c846b02d637c20c1c64d004a246a017c01d037a265a015c45309d500760ed802b003a129c5688a3114d100ae01784a9005621dc43a81db28c62b1455d80810305076e82c801c8057007434986970d361a34342802b15ae41647ec402b8056020401784a903b62b244328ae303074fdcb26402b803a4164a31401d803a0fb4015887d10f22b5a015c3ed003a2b844418ada803b007454c8081030600ac349868514da170c3aa4183803a060c54c401d803a0fb401580810d261a143aa8a6d2c99007600e8a8915290fb601581db97e200ba00ec01d0056076c1f68aad10ea2aaa1f6c4070055076e01795b90b86143c556401d8056009434b8685101200bc00e84ab0d2612a429483ed2b72166c206808109d61d6c7ba873d2456539c94f828703b60cec92a440d93e62a521f6c3ed152a21d454843ed810214a4b26402b8056518a0c1c0812c9900ae04084eb0d2e1a1400e86930d3600ac3468fd9030610345708adb10d60fb405f440d810200bc00e84a9005621dc4328ad715c64fdc05f41838d1a1a6c34b86850d263f6401784ab09522b2455e8ad103062b1455d899b27ee29dc54f8aa90ae6496a203ca41005d0fb601784a927ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1f41ea8133117e257a374c6e9277e3b6a374d3291d6e19347fc8ed10c9a19b42b981830226170c76285fb095e2c9c89346e39d5a01f45c6469b8d3640ca36ec0050dba0a1c1478fee8dbb3fa414490168a571b7429546e1a06e0a3c81846df8516432a36eca3729351b669738b3f15d51b56037803084d709ac58f46cfa12e0a3c83746b199b22bd20e1c1c30d6245cc14b920e8d630a2c14791a2885710ac5f346af8d5e5394219882e8d5f110421d94da8d531aa47d58fbd052a3eda354c6a905220a5c7f746a9a02e0a4c7f446a39bda001480b828d1f6d134e4ec884d09a51a7602e802e8d370a4481743e38d36492a1aeca17063a0d741c64387870e0f8a34bc69d0d461a5c82646a385260a54828469da10a415c14890a28d370a5c8c444cf8a3e1d342674697852e41fa34ac25306891a3638d809f2b851a1e007827c88af003c22b40d58daa035208bc1170105156e12485f08777156c732438787760e1a0a2c14502191a163f688488773495c90082d323a10b368e482cd245907de1dc81f68c2712fcb0145ed804a177e32f81b687d30fa42ef913706f644fa2efc3791f5d1076305880c86db1eb41b64397883a0e5a2c7c6612949112601281b6883f008c3c084bf08ea11e40e7885e8837009404081b68703008c25f86b0834712743428025138a177c0d1816529a2091401289c501160e0415943ed9902314c0d38ed4870300944e281890322036c19a858f289629641f6841b083e112495c863d0b42567c28f91db07020a341c292108703435407991b683471a1401289c50bbe06240c882b30486093ca6b93c90d1a17b40d1858f28960fb4224838120b603e48db91c10d29112689a828d22450fb622483ec8b1f20344288a310fca163a1c0c0db07220de4159828d0d0e482407c841f24461684349833129e5068e2f6868d0d0a00944e2824f279241ac0c881a30566036c309828d070243041bc839121c643a42e8880c870300941c086970d2700940ee438187020aca309c5ed0d0a00944e2824f279241ac12181a305661a6c3498381804a185439886130f2a0cc43e881b726b20e0443c8c068c27184c1a1469b804a077434bc7c70d2b580c0db4693804a40bc07c90d103ba06dc3e3857910bd17b619a82b28bbf177c2f695848d1b10543ab4687a0f60e4482041a384a2094c0b282b303461a161598685093a0acc19a847306851a16012833b066a11dc0db41a3804a27140d1833b0a461ce4a5141a3804a271419d81a30e72148a0d1c409034607ea33dd0c3219a0de487a401d803a500229ac60b0a6919e643c8e5c8cef4f5cae443dda2fa37ba06dc3dd004a19dc61180db034a37ba33bc02507ba036c5b08dee8cbb06ac5ab43a7903a1b441d340db81b619dc012846b04ad036e01283dd0102387412b84511bce11946ed80db08d2364a29ac1290a690f7632e83dd034e11ac33b465d8cba38ec33b465d832a1972088c111006119de0128c3318451976012964e8cb31fc4a258e108caf1ca413f464f8e5209f2131c08104c6128a132d1572142054c93b413f827e06720fdc265010207ec5c943098a865b32132cbcf04ca009420488771799099632c865715fe193c5e8865d172611f423b8b4306122e0413285ad068647d232ec65715fe193c2358bd08cb3195c57f8659179e10ec2208b8108ba2e4a32ccbcf01022e4c21f816a8caf195c32c8b6d0c9e11945e84659979a193c5e88657179e117c5c0871702d5195e0d28b92835306a4204464f8c9e2e4c4338bce8c9f2f3c42a8865053d0a0e04081390b110196141806489d70a0c7bb448f8506123a1afc28306bd0f2e14183ca817f0a0c05f402d850600b2115c22b09d5046608c84ea8c9348cc2754081810213aa0e8c28303a119061418d4e85570a0c155463f850622d231bc2831f7d0276141809c83d30a0c0f446238506513230dc2831aa5185e141909889cf0a0c27345ff8506303a2fec28322dd17de14189048beb0a0c7f345f1850632f22f4c2831f1517661418a9c8bab0a0c4d845d38506575a2e6c28319a117061418d708b670a0c4cf45ad850652222d5c2830cf116a61418a5a87cf0a0c1f345a585062cb22d0c2830c35090614182408b3f0a0c8d045998506419a2c7c28326411626141961489db0a0c276457f850659aa2bcc2832cd915d6141961e8adf0a0cb05456d850629ea2b5c28328890c2614183088ad30a0c6304011850600422b3c28329c1159614194828ac70a0ca3e455f85064d322acc2831d51154e1418e088a9b0a0c61a45458506512229cc28326d114d61418d4c821f0a0c0874533850614e2298c283265d14b614193268a1f0a0c3ae44d985064bca254c28312450ab615684ea857f0afc27542b9857213aa151c2a309d50a9e15384ea855f0abc27542b3856613aa05cc0b909d50a6e14d84ea853b0a74275427584ea13aa0ecc28303b10cf6141833c86830a0c1a04279850609e21a1c28306850cde19b84ea865b0cb4275445785061d6a13fc28304fd09f6141827c83a7074c275438f8e9e13aa0b7c28302dd0cd61418456853f10249f582cb053e067c19a429fa7ca17949f582cb277e5b3499a864d010213ac012846314f2060c00a92fb08ba5854089846715d25a7c254829f1ee63dbc7898f47071e3a8a14fc133053e3dc478a8f491eb6) (q (ReplayFast.packedGroup 6 0xd1c226c44d09310d1e1a3845101020d7c065818b01b629641df836688af1af422b808089330e8c0a44493810205241d1838d031a01943f69688891313d474e444d82925a241c64427816e00c2078c0f1181a032463b401b803603a2207c6cf21210fc68349063051e41721ead0b921420a3c83b43a78c6e193425841bf8d024e2a05ec573037e4b6405e434f8aea18f217cc5eb0bce16dc36a406f8bc21794037416582ca54d216cc1c303da026428581730912084c16c4211a1a6149c14b82f883db070c0f684990602129c108828f22d50c663478319051e0a5c8bc4319a4420a2c8da4301a0960a3c82b42f98602434a057d16d00c203a204bc09700d6020401283190c9a4f9499a96cd015e17842d382f903850c6624f93e50bc20094b6693350c9a01ac04085a705f24e4c16042f981020c641f082f905ee592204bc0250782025c251433fa4524a7414591bc863316b40be83b483a316b40e842ab8ede31fc0648c12812f025c057c08100d64e4a04bc06b0102009404b832f266a1c3c16f81d0812f02bc04b42738ada292c15a40af8102009432680af27c9025e0358081004a18dc41a88310c9a4f9499a93eb0bca16244488173012e4f64135d4e7051e0a5c8c04097810214e437f8155012e03ac8694097a54a0202035c081004a170c03584a3066619349f296cd0f9e1f3404b80af0386074641a81738926171a057c3b5084e0aaa04bc02500d60cfc251406b98ce4efc02c93290b8600940358bf127d65b344ce8173015e0ccc3e7809701ca09ac295807f0dda40ea057c081015e074418c807f0dda420c3e485e90d2d074602c826a815f15cc02c8081015e0744269807f00fa33b41f88b150ff212aa0e8c0590e621f240e8807f19da0fc43fc94b283a302041ea8443029105ce9df8059133a5b349f58bf100d6319c99485c3010200941a7809702e6134c3e481d107aa10ec1d3845b08b203940fc8a810d36260413943d5a14220b4853417381022b9c67687f910c205cc234819f175105ce0728b2902e60c2c879409786661f3407284d31652025c67687f92216213c88943a7987e067c5bb434fa7d601ac9948ba7033e3192194c5ff01010bc66cd9277105a49f215ac56d0ade0d3c13c41db829205ac37382b508d650e20a4c2f10102052497480db0651052617881db2652170c32d81490102036c31b851b00d62fc432693eb2d9a474c1d38af1081e390429c84a307aa37542d6440f818a032460f44038dbe43821dfc02700324d820edc1db09e60bc216cc21f22d608b6147916083b7036c00082f101020b640ed822d087613e2116c2f101020b640ed844c82cb0104024816483b70bc4040846708ba16b406d82f1186e05240ed8e412951076e0a48c3707fe036c178846708ba0e9c040822d035a376c7028de70806076c70e422d82920ffc178808101b62d6c5858b4b081e08b4a8a42d981b6379c2868e1c84af0b646f3414985e2118c12b93eb04ae0efc17893290afe4efc04096cd126615cc39e819f029115fe2e1943a87ab0bc404080db06761f34869943919a601fc370425785e2119412b43bf8afe308c994857f1846306c9df83d517ba01fc61386ed0afe308c2e18c1d0b0a308470883be8aff0bc42328c2b10d6309a1eac0db05e20ca60a194a885e30ca41ea8def00264fac178451b8666036c9f584a308c23902258c4bb0325121e61b8c2887ab198c71d964e86530f54194865d065230dc9c3432980260ca21eac4871c760f52225c441086637a21eac663270d0ebe2df92eb0b050e9e1d38c05186e2cec57483ae874f0f541d3442b850a032c36e43a7874e364a1ead3eb162d0ed60c9804900210ebe0d58d8e874f069c5988c0482330cdc08c437f866e19221aac58d089508c6328823082e305c4464402d805a0afa116c2010459090612082be86a71fb421540d5837a03521a8c65106fd0d1e2cf82be864315fc0404269875e3ec2112c655068d083e10793ae82af25ac4ab84af0c86565a06cc86700264fac049401380d6004c32693bf194203640ab81ab10f22f020abc0d900d6004c0ab88790c9a3284994817583562e9a0abc0d90c9a42cc2f2818325f603046508ff900d6004c08981570b7e25944ad919910f20c820abc8790c9a32842e1835481b3170c994864d00d6004c7fc93bf0c9a328485985e525f6030406c818302260ed40ab81ab175d055e2df896512b646640d58bb681b306ac5df406b8c9a170c0128081167a1622009c0131dda01ac9df8ed880d7170c0098ec30c8e4ca475a8a9300d6060c02481130b7216fc25784c312d6255cb0992e1016a3b3c193859b01b259045ca962700fa42a2009c6e910c2060c08986e90dd641944b285af2652170c0098ec71d5656e49f5847b1d762e2c1128e3480274ca42e1818300921ba437585b909861fe400981572966161425781751da6166c40692a282eb4ca42e1818300921ba437585b909860094adc93eb0dc60054427909c82af3ae4adc8eac8027060c08986eb20ca1bdc4dd896f114a259448887f90c8a17ec2d793290aee09a428d93df1d722a145419433096211dc9f5847b0e6639bc5c48e3310760f540998817074a2b748b28157074e0d4c1a8817500251bae43093bf0306044c99485c31dba2eac75795b908fa4fac23d86011d9236945c78e37249e) (ReplayFast.packedGroup 6 0x333215bc3c519c60f2466442a1985e069c71c42778dae162caf2426586661124196833308ea0cd20ffc8791919076e23b8334817f45ac8dc821520ad02367b7833b1dd90156035834308fa01ac1a182ed00d607fc1a18475004a076c2a1859316120b7c046864b017e328402a40bfa7d61aba046c237047608bc17380bf02e5015603581ff06860b7c23c81db16120804161853f0b26150c96b8529004a215402a808d0c7e099407590da84cb00941fe82bd24f649e4150920a811b2c240468563048e1bfa046c08d0dfe05cc127827723b602fe0e18211106a4c5c3d583f4811b08041228545056e429a02acb0904024b5c29480250c3a01541218a8d048a02fc04683d5081e42948518835058d023614182650f560232132c05703f6099435083592d5e20d493940bfa25242ec8ec80bf07e10ade16c82b723ce4c1c8f242d987aa4c1c85142b785064c1c94c921705431e649034283a52e0d6494440559612080402a82a105060adc12782510dfe05cc1ac930725110ade15e81c280ab46bc8ba916723621e6438a9207100601548284283901a0a0a02ac0552c4d0a8615091e68507539c146921c83ff28fc0edd6cd00d6076c326863f266a42cc2d385e10bc64d420edc06b06861e1c44d41d18d063df20a7c87906e904160408025074d00369f59335001901ae082849f00d50416082814f013a009422f8469056d053e0258282820b01ac24f806b01020414194804b00b2508a082c681013a00941f082c081eb0034037406b868e01aa037c4d302e20f52035d3eb00de19fc0128681061202741d9846908ca03d4035808103861a0c22f846b020a074441886b729ce285c499873902d5041607a8469013a00940378681061211ac04081050c9619b42c980e5104a0842082c46901020ecc037867f004a1a04184809d08ca03d403583410d464efc341845f08d6197c31b83bf0c9a4f9499a96cd03fe22441b485e10a72169c683825d2b3e4e540248e13029e2d6a035c081004a01ac19d93eb2d9a07e416c881a81eb4fac025806f07664efc2328469013a0094340830908be11ac04088550c9a4cd4b6680f526c20efc0bd94e881eb1aec36286810cfe020401285c30b260d043c680e5040208bc122850f01ea0f540828825261a443c882838321f904161788105051e261c418922681eb020401280f505e2041462081db051e0ddc1b5921081eb039441283130856444486e903d01ea439a215c84f0f563dba189d10b260e441a184c45f010211a4189409d86120282037c02300de170c05084692b7201ac22f846b0102009441280e50b5a08449f2842b094501be01284a30862192c04e806f089e2a3427490b280df216c0374105820a4a0c416927e820b20d441892aa80df10c404e80810b320414325846b0cbe11a4859866d06824704117806f009612ec2d0409d8862192cad8809d08d60204012846908ca19b42c9854301ca070c10888250a5621d46ee4431a7ca17742f2860d0c1e181c2188097087e020423484652d9a197c2d386370a720d043c281ff23da097221fc02508be11ac42f8465107e202418e8846886310ac9f2409d88be02042a98469013910ae2ee80810cbe113c546804b09d24d84326885b2571109e22195e087eb1e7c19f415982b2447a1f2d23f20fe490c1ac91cc86e710fc1b943bd877a3adc21c8e6e877b10fc2188e8486e710c45c2435f8e521c74160434d8132039460386b1206d0d1e2f193e485f311ec4e2424b80ba00c2112c63500be12ea0b6c5f90b5e191c30c822512ca289a097c85510d201ac14f41058bd6177408282f902da04bc08285b523a6036c22887ad29fe0d1c12580cb08190d1e2d885b72a850be622a812f855e4e84082834d009616c42db812f020a0d341578a8d0096032c2d880870a32111c125856b204a40148148f810916139498442bb8b620aec76d8edd10c23b6215dc0d91ec221e47af424b8346075a082c2af048618840eb863507ce064a05fc15303f5021e04393a3010e16c45fa93c0810f179c2ee8087017e2a3415793a10a29021e02585b10b6e179c2f585dd025e021c047968b04961452043c5b10b6e012c09781b90bce17749749633016a021c09340bf8196012c1a381b90c5216c42f385eb0c42177417c80810baa4ba49c580590d76041428a8e672bd2001421581b525f60aec01280db017e2eac206873d0a450be6065804b068e06e431986310b6a179c2ee835f0a2a1444b1987050d76132411a938b05461cbc17c88dd0ac2060c18180e485f302d417c435f868e0d7c15c844686bf57a40dc8e670bd64ba4215808f25f6039a1a3c1b90b6e17745fa804b25d24e2c35d9541084d0aee263828905750a1624c810b071a0522141c4a9010102861a3849f014105862218522814302049c9814906be02840adc04901020efc66240a1868e032c1af818b0092020400883bd050a06347d48637000210dc22180a105060fe40ad81612afa07c41b98488814302041af818b0002110c050845d0a4502861af818b010206340c383e5019601240088001050a4d847d492b90e4202842358848877b020423183f500021164050437388be0ef4106436586e605221afc081068e032c22b83bf06be4e4c0a4859f06e60ea41b2445789360d1a1dec45b08b20ef21a3c0812726032c040835f08ae))) (q (ReplayFast.packedGroup 6 0x51e03985da825f16040978f4d209d04be1108a0e823b203404c86090b9e00b40408043028d024608280db03aa19ec1688fce805b00b4048810501b606440c58189023a0d641ab8a59066a065c05087490a7a0544342812f1b920daa0a8c0a10cbe11940e78444825f028429e81970e9200941bd8bf8823b04bc0c58191005a024408280db004a0cd4050811c825f062c04880db025e150c0b3412f812200b419a818b0322041406d8025023b2f6c587836f02a2377cb1487e708ca04bc1e7402d805a036c012845102fa06dc32f8579031614d44068d80805b11440488105005a04745ed402d804a177c0c580db1b02362c20b802c823b00940db84710579024624e833503160964209809101b6068c8474091823a056c01281dd004a1f0404881b70d7a197c120838081230cd4209809080a70284029805882b70cec0cb414b8082028c1254147804600944e2953d0a0504be428880c823b127412c406180c259d2084ca490f6e0caa082c2a7020a105419a41078a6e0eea082c451031604742d686810d22003c9c5849b08c20d1a07ac495191d02ce2388448812f0adc6eb8cb907a637ca037c3df110e0f72027c53f009a004200ac0d90555000e012800327d64cd404e8c67009e389c98684d3002a211a027c00300d6198c097816b10ea38aa001d3eb009e02040018437088601bc1ff846308b220ba037cc6700dd013e02793bf004a016404b880d0719025e01293bf00b2193419e87e700dd013e040804f2715000e9df804f01024e2c04e80b318ce01bc02c800d0b86000a037c081009e4e2c012838d07460124250400d8102009404b800d133a0c02001c025010201ac96b95b101321c3c037817301ea000c43081708167029c19093bf01022034027938b004a1a44059838d2d120e8a059c49f277e013c0408025094601640ec809d0582029c190868906be02cc3e987d70b461c32059c02506be01ac0408663053e55940e280e2809f020405985ff020a0f9c02c804f00d6198c0ad829f004a1b1436086bb0d0219fc32d8cc5094616dc084810727420cbc3c592ad17225b341df911b2aba11740a58e10820b02cc0118147009604120a3c06b004a02cc04085ff0d06008c32595b12166178c025833d030606d497484c504c601640a3832f0909056e01280b3010217fc04094ab25d102ce05980a1004619fc34183f10c960204198866c81670b2c9df864d0d060094650833d23a6203436480b30b86056c1b242cba77e193433595bf0cd902ce9df866b194201ac04080250cb61c3c02c84a30166094c0e1830102aa0b2a1fac7cd0cd10fc626a80a087c70c441f443df9bea21ec6f743d7884e379421d8df487ab29d421d8a96878b14240b5434f8a5a0d3a1e1cfb50d52185a059c681064202c4059808104e6292c31e84692ab9006e042801a877301142b543a79f020a547bc40e9862601740744287850e41e21cbc0fd24890e5692292970f464a72033c06711210dee330845d0d0a18f219ed3110326042ca7441f383e622ca149c8430ae907ce1ef8297052649220efc33d0819059e4fb8d0901fa42b209ec0db0316068c1bd412b83be3afa031c13d0b6204a43288a3120ea182c700812b07ee059c03181f2867b0cf41448b5e86fb093c12c437b86fa0dec938837922bd0dee1c8837b228d0df68df912106fa465a1c4d003049251da166c7c50d2904360c580db072a020401281dd0836197c52c802b021a0d641c482cd0836036c1ca808114b200ac31283a701ce17441b642cd81b60e5401280810836077452c810d08f24bf4015835900460e5c42084cb25a60084013902d0502216c16682b307710e5e040802503ba197c1c4d5910efe06240c880b507110436015808100460d8c1b0810d072e1a0c34586910fda0084268841f07662bc40ce43b386c61facae443a7907e11ec1b143958d6e0204011802503ba58249eb880d019e003c55285ed036e1944268885f257206241c4cbf52b550e0e277832686ef0ae4048c09101b50dd62098334859b0b3416482c523dd0db66de865886d705a409e810c86af036c0c5835684d309a49e4435786ae2f6a1acc36d01b50cf619e8fc486af101c587434781b636041b18a5882d705240b541ffa27222140ff433d867a0e241b79234867b44fc1b8913684b30cf40398b08825b1e54af6812d068e4fac12c434783560d5a19fc39503f5031e063838306e248c2063c0c7246d0cce0dc81bd05810cc62a19392865b39dc0d38c3c852312b41f18295052246d2194d5b313890c6e27793b884e3240c0c9407384e201ca03dc6b101b2000e0018b2100f62ea2189c04b0c810bc619f82c7051e0a5c8bf427782522032132c159029101ce13b8333063609dc132832d00020ccc178807284ef09dc198832d0b864fac31b92ff0c9a004c13283331dfe5b343e6859b273a0b7c10883010d6203645908bfc86031bfc1808297051641e213bc32d27d60994199833108f210047d382df03861f34b66407384ca0cb4199833105be09dc189807306524fac7d34329a5d2070a189c3330f9a104213bc333266d085613b81c188661104747857d1d3902fe0e080bf042a0c02184c433088229fa178c47502920b6621e8426845b5b3400041c1852e0a2c0e08173044241e210ac21504590b1e391833e856f0adc1eb83db0786) (q (ReplayFast.packedGroup 6 0x188c90b93c5253100a60128d8d00524a3c07e9242805300946c680cb252e490c1449217014e012c2b385d52536404480993610ca605f42d0884306a649940129243063e03dc0b590a106e2156c93b40218da250bc3784019804a03e407983012cba0842006c0250032003401081f3005206dc000884d08fa0f44a354029804a008416080a70d523ed42d6856d09b200a2010c02500420b8c0398019001a016481181b7004a029c26c856d005616b202cc02500e6008405384d90ada16b41718019001a06dca0d802b83ea00a6278842106c90086012800d00321e5400080d1109a008418080f906321f3c0b9882d0fd10086012825906fa094c0e18173091a20d40464019adaa00942e1864d1dfe4efc6ac86370026196c006802100e600ac44880191756016418c859b0051016601280a7002205bc02485bb109e131a015c0250c9a196c039802b0632199c05385dd02dd00ae01280130b8618dc03988910c9a196c2cd87c70a560844053801102de01247c28f8f1f263e5c1c58f868033170c3268eff277e356400686370026196c39e80190b364e7401080730f8e00a4053801102de012426381f5057500a60128211180e21e44124021804a170c1df82c1014e00a40084019804a193432d82910632409c0398272801b009400680a700423ed435480190022194c30b802b030e116c1a7402b804a003400c80110042194c3548fb5014e0d9401584eb069e1a44988402b801a006413d80108033009400680a7003200a6024849900560d92010c091001b009402c82c1001a1f3c18c800101a2213401480df004100a601282c100b21f3c18c804101f20c02010c02500b20b0403987cf0f8a003400080d1109a00a419d936100fe008405f8463064e11aca42849f029607b410640bf804a02bc108951b0a5502beb62851f01c901fe0128059058201cc3e787c5001a0004068884d005200c424f82848053009417883190582007c00b80270052028cb3a8673042215446dc833905ae0b5414b91c680b3009402c82c102e601cc19d800d000202bc068801f002e009c01480a3015220b442682111ba2346c06280c9192e3d2c18d80951e2e01fc180400d804a0b0419d85c3001902be012805905820cec0b98001019e0344416884d15be346c05f80af01b60a5c104828b238d036e01282c10676346c00080e7051e036c8b540e7804a0b0419d8d1b01b64582057c025015d036e01282c10426127c0e140d1804a09aa05fc02506020b0400080bf01d603e410883190b2a079a05fc025017e05ca067c02500b20b049b08049093e126202cc09100b102ce0128192812301cca018691093e0216012844c80b3029c3e9855908b6195a029c6270c6a05f415a402d804a0f42015c3a908420da4348827e804b0094114802d0056041406d80850102175422880532716062c3418059054a077a029c085005602042ea8025272e15340298196810b1a4c012c02b019600ac01282b880c7477c91e82c5242100960128063010a0ff40598334804b02440158063010a156c0c594d70056075c1c4819100960094067959e8123018c01581d7010a00b42f487d30fb6156c01285950316062404889c50712535c88d80cf8af206da048c0b700564e2c34186810cfe012c0118419064e24b406881db0f2502160c5806300b300ac0eb83cb00b1018e016802b0baa041406d8063010a062c0ef8d8d27161f6c3e9867f0d021a0c228818903221eb428783672aba009c23081072a461e4a042c025036e018e016802b0baa041406d806303160dd40ef4063831600b401585d5020a036c0ef846500561144287402d893a00ac156833508920964121967f004a088c27f402b805600b4012849b036d00ae04882b30316024415f8081005a00ac0c8818901722fd405a8085075202440408025005a0afc0158191031202e45fa80b5010a0be40488081004a00b415f802b0322062405c8bf5016a021423c92fd01b6018c1fb880d07c62ac2042c02503ba008c1fd83fd028a534c018813b010a4d4c9e494f51d2a2034265870109b6217a048c0910af2197c016833502fa11c41fe80cf0a6a2032067c091004a0cd40ee847525fa00b423883fb0af2062c06d841301ce217c06787c10279039e048802d066a11c41fe83fb0316178c2f9958501220cd4209802508ea4bf40c580db019f0c2c1f44091893600b60168bf5005a020401281b7005a02441bb812f012200b4015811d019e0204012815108f2039ca25836d021a2ac497e831105660e820a8c3b30c4a0512097c02d021a00b4015811d01220afc0a3837702ee04ba0a2c65f00460d8c1b086830d161a443f684d10c3d04be0a2802308f606741b183610d061a2c34884d12c890476016815a819f00b4086802d057e020401281dd036e0cdc3e98147079a2fd423d8e95281a039a048c0cf012200b408e841d012104760408025005609dc45181dd101a074496390750ced0246048802d021a0afc040802503ba203419b87db04c2543c280818b0ce902460168bf50121033e016841a812300b40408025036e04743618185005a02041c3810d004a0544067880d15624ccc97e85c50b920be40fc812f031e02420adc0810d250546016810d057e0204012814703b904760168081070e043415f8025023a07740db80cf156204bc4e2847b03f2) (ReplayFast.packedGroup 6 0x1c490c82c90e360024022803b0ebe507477b84d70a024a5c1ca8021a5121a94010820f0a520c4a003c025001206e401a814b008a405c80d8233000e5404308813705fa253a01ac02500b601c490c8009008a491401d9107013e02548f382332a02133426b8501252e4a2435293e9131a24742e08034812b0094883924524321c6c01d80090ebe0784369960f060a4e9c47383990aca25f4124929724f20d6c2ea929e80e3002415180250012011402d92450aca4a5c0388249046649e48f38095220e02f494f835b131a4d0c0819267084216aa05ec3b90011025601280090902239c4be835b0ad64a7a038c5f10011016e012800900e2016c851407181b600940048071012a0b84056c0eb220d025614d95e9004a033c1a14071804a4864012800900e2037c1574071804a002402580612146091c11791e705a60094075910701460abc9b080430a520a0a030c00900b70914073403b804a002401d90a3004a080402d9245055e036c12c405b804a08041138fdb252d00ee10080e6805f09641574009804a46bc02d8009007600bc851805d004a080480b901b1dee4a5c104821f00c2479a017c02504420864103802e807700ec0388025248a016c1608009202e406c07b90a32ae259742ae80470c9a0002038c02500760b0417b805a808f02b40cc8a4b072500ee01280950076428c004805b235e1d7c05e808100e20a74468921909f6479c99e81e7252e1b34023823724f200940e2825e808f00940238344817b009406d83430002170c2cd85a4812b0bac02d40438a7e0134320403b804a016c01d92790216010c0b540478b360002021c02500b601740048043252e094c77b40438f2a016c3af81070c7e00948d786a700b600ec93c810b0ebe041c0e488d100860d1411c91e709f60432021c02505ce0b848f384fb243100ee012875f020e002402d91af2cfa093c1be91590076010c3ca834505ce0b848f3921909f655844688d21252d010e01291af00b659f48ac803b0ebe041c1be80090086135c28592970d4e1b344fa4043849e531a004c02500b646bc3af9291017a428c02e80090196043c083967d049e010c1be9159252e2a8401d86a70d9a348446d897d0de2135c2708095008e4a22087c02501a30e5c94840cb804a46bc06592450582086c1019297284a479a065c025040246bcb3e8043252e08248f381bb05ce519c1d5817e80872acc0654009804a016c8d792790012085c10f8205005f491494b933d23cd0026012805b017a428c93c810b00ba46bc0219159004600ec00480d1021e34140e6929f0d664a242829055008e4ecc2e2802f026e05a2087c025017a428c02d91af22b200ec08588d7116e54dc0a58025296a4562068c02500b602f4851927902161d7c0684009804a46bc02191590076016c05e90a324f2042c3af800901a32a840b54009804a1d7c16081070012094c468825901a1010e012927900b602f4851805d235e1d7c021810f252e04b4468811d0582041c129809504b21414a58411d804a02f4851805b02164a443af811c825b00940879297017a428c02d927902164a443af8009023b0bdc0b581490f52491408386948013009448e934300b61d7c90c82c1020e4cf412991e704b20022087c02500b602f4851927902164a443d0816a821700948d7925d070a008c8ac810b029503460129279235e072c69081c725124a5c53383850a0a0342086c29d24310326169942d11ca22a438d8057010615ec2c68d94817b009417d4071804a2c940e592970c564a22030c23d24f1016e012805b1a8a491202dc025220e46bc80b901b00e2428c020805b053a486445688ef26564d940309291017a032408691e707d6540c11e92970a0249e43539289043e00fc95840c9804a080411c80c8821b00949e781058412558494b40bd804a0cdc00085a327d60262030c02500b6441c14e9219115a23c44bf82d50e3601c48518551233e4a5c05e879500e61db403086d323cd02f601280712146016c3d28025220e154414e9219115a23c44bf82d50e361d7c3b686d323ce2fd48b693eb0179016e012875f00e2428c0838307220e46bc80a901904b20df408282010472094c93c92911542479c94b8db700b60b5c35387130e365abc8d292190532180441584dd280613ac479889d00e60e7c2368b6c820f0094073800104a60cec331806b252e071414f4105804a01c48519107235e06c42b1825906fa4a5c100823924f21a9c36691e7279e237c9a5810503d20efc31b9219076e1c6c3469289080a129401f897722921f741b3925c820b0094100910723ce49e48d79017203614fc29b9289007e4524533838524ba456408587e706ce1094278407180e2009488380eb2145039e012899d0001036e01280da81bf096406dc0030001034618a9158819f170c00040cb804a19bc00040c9a79e479a05fc1fb07b205aa048c47504fd023601281c50f6a1e3c2c9929080ff1f0442f4059825a145a01cc025094500ae012849721dd00a6012804b01961754a118d8d09524e8c100929b252e1a04341869f250e00a412193a1045e009493b90a123ca00ac07591048057009401c815501f24a3c0158947094a190408786230a52485c94c92b5096e1c641699157131650b43fb87df0fe6238c932892107de4aca015c02500ae239c0759105021e)))) (q (q (ReplayFast.packedGroup 6 0x1dc002849f02e10016001800107e602bc03b800502e20cec001800108b6020422e845f01ea0aa410680c503ea55c403381ec8073155c33a84bd0021001603b8003000200e4210845d000a194c0c6816502b2108a002c077015e000c000803905be500c3488681014e10a4035817d0102086c4058005037e0034ab240af813a00040508077263a150c0be80d7019618cc31680af2b5a08da06bc0a10a9600040da803901025a24212868b0c36001419d9664815f0004042c84301ad0016000845d016e194c0be80770102117c129845908b6035c01c81b5000a095c04280cb03ee3e94106408580ee020498e83e1001e0032002c00108b601dc04085b10b6a00141f089c10109001601a822b000a150c3e080f505520a2c05780c51f0d095e329817d0ad211140658dc10019094e000845f01ae0cec01c41bf8002020406b833b08b61d24125817080ef114c040825300ee000422e803902860fe40b0803480ef094c0df406180c201da129c0030676071606b806b80d6117c00041bf960a00e20a0c0a7037e09f204dc1c502810096012809a849b00941d3424b804a0f0a0a0c0250281071601281c48493009416341f3804a07ca063c025018d09160128332848700941324241804a1aa211ec02507c908e6012834c846f00942494233804a09c2116c025065108ae01286a28453009436e4227804a0c020f6c02503d9088e0128696844300941ae4173804a05ca10fc0250631086e01283b48433009414840e3804a038a10bc0250455084e012835084230094133420f804a0c7208ac025022904660128118841700941924209804a532a103c0251aa107c601281f0840b00943654203804a2ae20acc02502b107e6012954e83eb009410841e9804a246a0f3c0251fc507860128fb483bf00948b341db804a3ee20ecc02523c9075e012928c83ab009488041d1804a49ca0e7c0252139072e01292128393009491f41c7804a47820e1c025250906b6012910283470094945419d804a4a4a0ccc025248d065e01290a48327009494c4191804a49ea0c7c02523d1062e01291b0831300948ba4185804a46a20bfc02520a105c601282c082d3009489d4167804a3fa20adc0251fd50546012900e829b0094806414b804a410a0a3c025211505160129154827b00947bc413b804a3dea09bc025246104be01290a0825b0094921411d804a49da087c025214d043601291cc821700948c34107804a4902082c02523c5040e01291aa81d3009484f40e7804a476206fc02520c5036e012927481a3009483f40cf804a4412066c025219d032e012842c817b009490a40ad804a485a04fc02520e102660129036812b009491b408d804a424203bc02521dd0006012808100ee000412b8443086e3a7203bc02500ee0204286802500ee02040d3808d085e305a046c077010200d42218c37035a2d2a03bc07709120094040846b029901de0d681a700ee121c0128521010101de0408b5d086e00d2038c071050e4212038c28f052a41b2036c739000d0186878828f21c1016e01285430581011630a964f07b60f24150403b804a0e72019c025006500d60128000805f009417a401b804a0004004d3eb002601ac004807700d656e400993eb0c9a3bfc004800729ca170c136884b00362bcc5c68b8927c6257437b8d752b29006e03595b900260024a718007002656e49f5806b0c9a3bfc00494e50b8609b44258577033e313403e801b0c0a01ac0a384790dca30bc858930315b9006e0358c4d27d609b46038555277e314a004d3eb0026082c0364007804a00249228d45004a006c0049245000e4a742b080f706065974851401b804a0344004c025000e4a7400d808100120004b66866300d64cd43e3829f005e441c07590a301ce14e4129832f011a4a5a017c7c705de5a7a010c243005d006e0128007253a006c010910701e64a443e382ed06850086012801b000e4a74311822c8037009400d91e7000e4a7401090a3006a4a44079910700ba0bbc578803b066e531ca5c80008077009400d91e7000e4a7401090a3006a4a440799107008a4a5c36882af235e1a9c177803b00820d1412792790216396446d897d00b6135c2c6858b27625904204405b804a4a5c94887b50de1011617782cc80770094003929d040208241a287c5252d00d601282af235e001c94e82e324321f1c01a91070076011404c8bf3251204149cc4045804a142c280929727364a2201dc025235e080412789850ce249e44688a67070a072c8ac92890a020c5201ac05d05de15845784021804a001c94e80f901d64a4488387c717ea237499a8b9e80370094003929d142a428c00d8a870159006e0128007253a285417d90a2800f009400392910036018407c90a280370094922879b000f009400390a300b603dc9224007804a016c92280071a89002601293eb0001001e3af8009000e020402281b90296028c189801b0b22476c233964480370094a63801b2761001e0128009008a016c922803b0ebe01c490c82c9006a001c8f386d3012a09341249297072a49e401093b117e64a24352809f09f623dc4c6816b019a0f6c377409f804a00240dc8035008a008407493b08043009402d875f001202541268395252e001c8f38035248a01c490c82c90e3600ec26b850100410256012800723ce00d402e805b248a) (q (ReplayFast.packedGroup 6 0xec17b816e81ab035c03e810b02d203541bc8391026e26440f940d582d2015c085803702e2001c20588d111ae4d0c45b81212ca2046c104813702021adc3f380d503321b4ca1681eb05860e6c4d4403d8446043402b8033000e042c356803701fa05c402781c9014e135c11c93610092502c0b48d33022e1cec08f812d04e600f40f98247081623644548e86848f1adc0858379048d09ce003810b0d5a00dc4a288d904bb34140e681f306f21adc123d30f026d045e01b84b3175625144a388d91156045c0e6423981fa03462ce8034813f0344144809e817b072c27180bc83ab009407480f7027a04ec0ea85410a8614dc00382230512027c525817a83b3067c0fd417b814e05ec1a741d5a726064e0038223051257a404f40e9806a170c5f880130c6e4e7401d40cf8c6e190432693eb009207ec0c1807d273a006e9fe80d6802b0b0c12f87cd003603a401a8bf10b46004c00a85a501ae033c04c40e98b8600d206cc0d103b204b2010c0ad09ca072a004c009006900565f8801504e500265f885c301d20f0403993eb0c9a004c77f80e501ae064c4d7825d047203640ea800900420aac04c41d58b860fd4260419380e603940748795004a071c3e687c7000e064c123807d0db2033e06784e503a9091e097830d013103a603987950f961f3c3e28035000e2fc412380df032e03a438a8db70132004c07242478f9600243e786690b8601cc14a8337048e1c1400680d713a201f45f893eb00261b6407281ad09c6075214ad3290041041e01181291019000e01a8003088610f400240f381d203cc04c40fd81fa041a0ecc4e50391041e08380f901a103f607e80f701d105ee0bd804b02fa159a0c9c197034613940c941c781be071c27281d8804b144c01280d685170a2c143844a8467076c21d81bc818f031c91e415589ca035a04ac155012904a632881290c164f4c11942918c1a035a03dc97901ad00869f5807a8003000401040458002011202cc00100b10a2e00083d6850f000416c40978002025a0a7c001029d08e60008238850b000419f428380020cb213fc00105f109f600083ec81f7000407d427b800218fa13cc00105b9066e000819a84ef000455842738002301a0fec00103f906de00081b684e30004276426d80024bf2135c001157d099e00095e684cb000454b426380022a3a130c00115150966000825884bf00041a14257800238fa129c001189d08de0008ec0845b00045c6422b800239ca10dc00118a108660008eca842b000473a420d80022e3a102c0011da9080e0008ed883f3000476841f780023ba20f8c0011dc507b60008eda83d3000477641e780023b120f1c001171507760008b9483b700045cb41c5800239ea0e0c0011c5906fe0008e70837b00045ba41bb800239da0dac001169905e60008c5882eb000462a41658002315a0b0c00118a505660008c3c8287000462d413180022bca095c001080102c6000847e814b0004773409180023b5a044c0011dd501fe0008e7e80a7000473e4031800238e200ec00107f9006603980190062000431d86390c6a189c2c7817d0905006601880190a92006c0be808880330074018863b00321afc3a484bf00fd006602980190efe0004018853f003a01cc31d86390c6a189c2e1858f01ca05f49d1821f003607d40e08c068033014c01880a50a7e0074039863b0c7218d4313858f2c224e8c00c821e80a7007403980310c5e014a00ec03101620074298854902e214fc04887730faa535425c89c1001902c62a48244803b00c431d86390c5e18d431380b10e921dcc3978ebd02560ad49d1804d0a7e086400085c3003608540bc801c825705f401840b1806202442a493a302e1024631d862f0c6a189c2e980b101210226000830907a9021e000822c80634e8c2a4800d0a8e00c42e580b28063152400680310d861f9440840318002152429d853f009a151c6e4812b0bce16dc2d88087048208ac0de80a7001a09640188d570112242a043c5b1010e1462095c5490a76151c2e190810c7a00049d181e100e6052433080e5025610f46038f95052e3e22095c0012746078400680730cc2076c0f380a704fa09e411689c080f7000403d4115800205246ae411180020ec476140f183f64fac01640d7822a03c408893eb01ae21e45d2411581ae1ae406b93eb02e904460d580d680db2fd42a1806c81e31ae406bc00101e2035c75a88771d6d03c600080f1189a4fac0cf8b8881eb10ec00340f180023ad40788eb90002218475b40f180024fac5c48deb0c9a11ec23b8e3307fa39bc08a83bd040903769de93bb03d2034c09340d780023ac478688791e15032639894b2815f12ec08840a1800204ac2c38130813b000473a84391db5021600083fa810302d406e80b9064d01de0e580c9038d01be000861480d700040ee406780022712002c00128d5000e000806f02d500060008003038900060018001000a01dc040845b29220034053868701010016033809d00ce02843298081000a186c000817d036a02140fc400580ce02842e18001000a020422e803500d6050c1fc816080d7020403b800500ce127c05085c30002150c101866508b2116c03581bb145629ac51e81e303e101ae00280670142170c0008653010201dc24f817d0a86080c332803508ba116c3a484cf01ca03c407e840280cf) (ReplayFast.packedGroup 6 0x21e41308031102e04d4033808702fa20340a48443066e2fd400a802f019600ac1c781d30e0256043b8825a805f11c401883c100d60d2413483a52c0624643af877f12c6028445882188057210c06584db04ea184a014c19500dd00960db801d08e2021200ec02d001a06dc012847b0039009601a828b00d606dc0068021004a05240f881e904ca000c23d847d277a084c5fa81070232027400a802917ea084c9de847d04ca02d405c937700564eec06e81270c4a4f2a015c1f915e2137c03480d70c2211ba014c77f09b659141b0402588f60212008c01102850086016806b029200d421c81bb10ee0712008c01102f1003601a806b092200140068282803321e47a040158336005479688791e55005644281ee8007006400a824f04aa06dc01a806b029200740478021050e11dc0014021836e008423b80d7005a008c0358bf50252066c74a826b0e6252cc13e402181ae00b40358149004606dc01a8bf50252066c74a826b0192027200cc015036e0fdc13f4015808206dc32f80352d6a00540b1815f0046021441184710516089405a80b30c42017c1d480ae802b06dc13f812a802321dc0ba400d88720522005c02d03e10026b0180b0800300d4006800b00222a3401280390d8a176400485290b3a035c0008037005e4facafa4009802200342ec800900960efc660802a80030044005800d151a000412c822f0012097c1618021000e005401c80290d8a006410081c700ea13946bc883303ad0026005800d00222a340128259045e080400080350012168c04681d102aa047201cd38b00190066010801900160034546809a806f00840038019001600340088a8d04b208bc1008001039e065c046812f021e052c35582070f2e20cc95a95df0ddd00be01080070032002c0068011151a096411782010002073c0cb808d01be04bc0878147094a1aac10387150f2e06cc41980aa8057002c008800d151a009400c804b0c824d840548fe50c9a06e431b84bb016500860058011001a2a340214019801600440068a8d004a1f1c176825e802b04740e883ad01cd0036008800b001a00541748019004a1f1c12f401985d21f1411d8340802b0054005800d05c61f14026822704e200f200ac00b001a004401287c706620044012800b002a00341718007044e05cc01783ad030a0a340e5400d8016008401580730032003400794028057008400582df04bd0086008800b0056008400c803f032e068c02786b3006e096412f93930402094411d82c30a52150c0c8818f033a015c27180390965013e008802100870064041403f8042006401580110086020c00881cf007e1acc09d813d0032002c12c93930402094411d854b011a037c2d9871f00ca052c1c2914904f60262021c021003200ac008800b012a0094021803704b2097c100825104760b0c9c98529009e01dc1c281c3020a1acc02b93a526f2269a03bc037009e0e140a98077006e1acc271830e808700840088095004a1ad400c804301f205440a681ad028a028c02493610a96061c2fe40438182010a04ac0210a8600649c94021805600440058007044e09241468035004202f401dd3b701ad00860038799006a008406b85a30b3a033c01e402180fa00843e78033a7d607ea015c17f031600cc01e802b001605fc13d87cf020603bc01a803b019900ae00881850066001c355818902fe002c012817309ca1e5c06b91a703be00ac172825e806700440bf80190066020e1988024806703e40198102809f036c0e88191288e039a026c6b5091d00e649e8945128e4d0c46c88ab03ca07341e380828033004400587cd0f960092008c00b0022006412f853f00720b84079804381f203ac0d64039a746004429f8039044e03e410f4011a746013432080110072089c01ec0eb03e900e69c1854900164e4c1fa80348017002c01c854901d24e4a01cc03901f900ee05185c317e2004c31b80e08073002c01981d501b2035c0158331001500ce2a187c9272500ae2d18034801700ec0158039001500ae005803d012a00cc2e680fd03aa010c29f804f005603b40c9409582ce03dc126403d8016056c6c693a303a900ce00580070066027c01d80f700733634005831301fa010c06c80d101ad00ce005804b01fa029c02795e90a52194c30b817b058605f42d082930066157c35d84e70df60162019c1d50479002e11180f702e200cc01c800b040216a401d4039848207840b88033007205a401e86db01fa013c0e4810b0446001c28380d700fa025400681f3041208c42fa83911285025601c86db0d6e34dc38692c9047e090a005c24103c205c4019803902d200f4111810b006e03f402785cf0186235c46c88b7128a02541238d37026e594403e80d709ee002a04ac1690392001c00681f3041217d495a4039814e063401d82f302dd002e06b800702161ab401b81c902e2078412081690072030c46b88d9116e251425984b50412091c00585290c6e0352005c00702161ab401b8211012a0874005811a81ab0bfcb4240c3800e042c356825c807b001c0b880330a66066438a80fd009e0724252810b0d5a088c01b81b1014e0364071820b0d9a0c8c4c6898f0cfa234c49f81cd018612cc3fb852903e60efc9b0804902d20de41c2813714020842019c0fd02e2013c01e80d701b2088c0868033014e078412080d5031a))) (q (ReplayFast.packedGroup 6 0x224c44c88ef11b245c400882af0392003c8fb4011806645dc0c2800f803e09ba000c0250072000c0c180490046004401380b5001e0002014c0170051010e00b80388047008c00140198b7e006201fc4af003100f628e80188077190c00c401b803627ea01cc01b13f900de01e8018806700e400c40318a5e0062016c01b13fd00ae00d8bc08053006c5a3402780362d7200bc1ab002d007621e8016800b001400dc031002d002e0c180190226010c0054017804a006c0cf80168037000c9df8019003a193400d802902f2080c0c18113004e07a2014c64d003600cc015807d005207b2015d3eb03b500a600c803f0226060c0a14027806e010a00ec0030c9a19b400480228017002c01d4019803200b400c801d035e00a200ec01927d606ac015401980620072006c051004d0026004800d0031009e0068026803b003400e800880870ebc0044017802e002200ac00d002a0022020c355001100fea608008807b1cd400440398e76002201bc737001100d62c68008806721d4004403190fa0022016c00d03cd00ae0068bb080270c5c0044011824a0e0a000c02b0002110c0ed4009801200b400193eb002600441678b00802306ac004c02d0012000c326801127d6004c0988603277e003412981610c8612bc0ab81fd0b7900b60cf800d0012000c3268011034a4fac0f193e312ba1bdc0ed81dd148a4efc1064009805a000c9f5803500120694016c003002600d410d8c7d10f231ea015c43d000100a6796800d801a0086b668002801b00345fa401f880a00c200cc7950f39004600c8010803b1e5408840178f2a0a12009c013002100563ca9392801f007c00b80d303024b04b53400d8006003400e93eb002a02ec05b802b0a860914b53805d064e00342a185c3002200840148004801b003400185c308e6003c008402b801a01cc019800280531ce407a400f800a003c08a4005800a4fac01b400f888601b2006c00d0072097a006c00f001a012c007c05b014e00b2006c141272e003c0008229005600a401c8441001a0044010817d007a0a3c7e8911b1086000c2c9878f0ec247fa01ec02b007200441148ff12236210c00185930f1e1d84929402b863e00e40084029801e00a41148001007200ac001865b27d6005488d807d02fa08ca01cc5c3000500ae00780290002000c9f5801500fa08cc4218058801f150c05b802d0aca00ac05b802d0aca150c327800f00721584b2e40398a8602dc327824501760c9c00185c3002a164c00886e7063e2094030402d805a016a01bc093007100c60108031006d00e60ed819f028500de0da843516b900d65f880108067015402c403180420dcc21c81da805704243e98010804300cc01a8031038a00840e08133102e014c001864d029e00642e18bf1037e08ac01593bf042900d601a803300a5006600c807a806b00cc0e2886100fd00ce0d58020806300840d5847b02b2067c010c021004b4fac0014021837a2e0c43c8b84803b0a2c000401180221b1c01981ab0023000c0108237003a060c08993eb03f619340b5803100fa4efc0528011012200942eb88b880630a44859402385224f92010c01d030601249f5864d04c600845fa80b7078a0c9c000805d2d4e00543364021803a11dc04480a510c207da00ec02308120074010402380464fac0ec402f85ee011a016c5f7049500ae257816c804b1614012402980e20002013c4d709850096301815c803b008c00e81a90047059407881ab02c900860d38164803b068401940198b46035a00ac59d01ad004605f8278801f13f4003812d051202b2006c4330001002e2cb80d68013067c1164005a9860012001c009000606dc037847700410026001802d03d1000e0048885000601ac0058073001a003c43b81b701f611ec23b8213277a095c029964502920d844068267079235fa007c00d001221dc001802300d606dc3bf80fb027203749dd93e70c4a049c963885e801b002444288770009002e007800b036e11d4006400f801611f40db400b805a002c016826d036e01ac00a84770032003c341868b0d321a4441f881f14a6134442f8003036e11ec0bb865f00d60524010880d00a607a412b81f9221a0d2c1e491ce801f000c0db801908f601ac0088477001e0dfc016826d000606dc03580230292008440591c300a607a412b820f06960f249308c41245e08d481a400f800606dc00c847b00d6004423b802d04da09dc1888149012e031c0079363042d00660db806b000611dc23d8015005a09b40a480211a4a0d849c4962906c607a412b8027044253dc34883c9050209ac031401597ea00460db801108ee0a2c01a4011805a002e00881a700130024016802103e10026004800b03fe05d2005c477036d002600c81b708e2002c01a884d032a01ac23a826d1086000c248826100ce03140be801d002a1dfc00485e30bde207c6aa92c705624acc04585250246032c34e8570803b019c0db847108ea000c2a780e5020e011487f4019836e11c4005801908ea09b401a8195000609dc248806f2c0e245c47a89130dee065423880c505b6019c043875f040a0024ae99064803319e4018401580320862001c003001600b400a4003800621fc00ac1a70029000e001802d002b06dc00e84770021000e01a884d109e00940db806b003a11d413684711086000c0ca80c50052) (q (ReplayFast.packedGroup 2 0x202000c00327d6000401440078066005400e80068003008c001864d000200243364001800a009400b8039003600b400181830092044c32681770cc2004c011803500420004006802b0076002c2fc803f003200cc01b896b016a4c044578957070604fc0208031020216dc060855d007a03fc017807500f2) (ReplayFast.packedGroup 0 0xc9f58001000e005c0134001800a000400193eb0c9a008c33680090086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40231 : (runProg 6 (evenMask 217) (s40231,get4 s40231 0) p40231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h64 h70 h78 h90 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2968,Z6534,(R u1 Z3 1)⟩,⟨Z989,(R Z4116 u126 126),Z7576,Z989⟩,⟨(R Z1464 u124 124),(R Z5220 u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2250 43),(R Z5627 u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z161,(R u64 Z3281 64),Z6823,Z161⟩,⟨Z1094,(R Z4548 u126 126),Z7761,Z1094⟩,⟨(R u95 Z1620 95),Z5298,(R u95 Z1620 95),(R u95 Z1620 95)⟩,⟨(R u113 Z2507 113),Z5720,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z406,Z3553,Z7138,Z406⟩,⟨Z1193,(R Z4934 u124 124),Z1193,Z1193⟩,⟨Z1876,Z5396,Z1876,Z1876⟩,⟨Z2667,Z5801,Z2667,Z2667⟩⟩,⟨⟨(R u109 Z659 109),Z3763,Z7421,(R u109 Z659 109)⟩,⟨Z1319,Z5008,Z1319,Z1319⟩,⟨Z2060,(R Z5503 u124 124),Z2060,Z2060⟩,⟨Z2822,Z6014,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u107 Z3042 107),Z6594,(R u65 Z25 65)⟩,⟨Z1005,Z4266,Z7619,Z1005⟩,⟨(R u95 Z1503 95),(R Z5241 u90 90),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u109 Z2314 109),(R (R Z5647 u90 90) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3335,Z6851,(R u1 Z207 1)⟩,⟨Z1126,(R Z4612 u124 124),Z7794,Z1126⟩,⟨Z1662,(R Z5324 u124 124),Z1662,Z1662⟩,⟨(R u49 Z2523 49),(R Z5747 u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z485 u14 14),Z3585,Z7198,(R Z485 u14 14)⟩,⟨(R u8 Z1218 8),Z4951,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 Z1924 109),(R Z5418 u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2713 113),Z5823,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z783 16),Z3818,Z7448,(R u16 Z783 16)⟩,⟨(R Z1381 u31 31),Z5024,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2089,Z5543,Z2089,Z2089⟩,⟨Z2846,Z6218,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u109 Z3145 109),Z6751,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1025,Z4408,Z7654,Z1025⟩,⟨Z1534,Z5262,Z1534,Z1534⟩,⟨(R u45 Z2330 45),(R Z5677 u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z300,Z3436,Z7040,Z300⟩,⟨Z1143,(R Z4688 u126 126),Z1143,Z1143⟩,⟨Z1778,(R Z5348 u90 90),Z1778,Z1778⟩,⟨(R u113 Z2555 113),Z5764,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3635,Z7238,(R u107 Z554 107)⟩,⟨(R Z1250 u72 72),Z4974,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u70 Z1984 70),(R Z5442 u90 90),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2756,(R Z5844 u124 124),Z2756,Z2756⟩⟩,⟨⟨Z883,Z3863,Z7489,Z883⟩,⟨Z1413,(R Z5045 u126 126),Z1413,Z1413⟩,⟨Z2178,Z5576,Z2178,Z2178⟩,⟨Z2870,Z6342,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 Z3265 64),Z6796,(R u65 Z117 65)⟩,⟨Z1041,(R (R Z4458 u90 90) u124 124),Z7694,Z1041⟩,⟨(R u95 Z1603 95),Z5281,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5701,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z348 u72 72),Z3501,Z7095,(R Z348 u72 72)⟩,⟨Z1177,(R (R Z4724 u124 124) u126 126),Z1177,Z1177⟩,⟨Z1849,Z5378,Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R Z5780 u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z607,Z3684,Z7398,Z607⟩,⟨(R Z1301 u90 90),Z4991,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2032,Z5483,Z2032,Z2032⟩,⟨Z2795,(R Z5862 u126 126),Z2795,Z2795⟩⟩,⟨⟨Z936,Z4056,Z7532,Z936⟩,⟨Z1429,Z5199,Z1429,Z1429⟩,⟨(R u107 Z2228 107),(R (R Z5596 u90 90) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2916,Z6434,Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z2993 u124 124) u126 126),Z6574,(R u1 Z8 1)⟩,⟨Z993,Z4214,Z7586,Z993⟩,⟨(R Z1487 u31 31),Z5227,(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u107 Z2270 107),(R Z5633 u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z177,(R u64 Z3286 64),Z6827,Z177⟩,⟨Z1099,Z4568,Z7778,Z1099⟩,⟨Z1636,Z5303,Z1636,Z1636⟩,⟨(R u113 Z2511 113),(R Z5729 u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3564,Z7142,(R u65 Z437 65)⟩,⟨Z1203,Z4938,Z1203,Z1203⟩,⟨Z1881,Z5404,Z1881,Z1881⟩,⟨(R Z2676 u124 124),Z5807,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z3773,Z7428,(R u78 (R u70 Z705 70) 78)⟩,⟨Z1323,Z5012,Z1323,Z1323⟩,⟨(R u8 Z2065 8),(R Z5507 u124 124),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2834,Z6112,Z2834,Z2834⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3057 64),Z6674,(R u65 Z29 65)⟩,⟨Z1009,Z4292,Z7627,Z1009⟩,⟨(R u95 Z1507 95),(R (R Z5245 u90 90) u126 126),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 Z2318 109),(R (R Z5651 u90 90) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3357,Z6863,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1130,Z4632,Z7843,Z1130⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5330,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),(R Z5752 u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 Z498 78),Z3593,Z7206,(R u78 Z498 78)⟩,⟨Z1228,Z4955,Z1228,Z1228⟩,⟨Z1943,Z5425,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z5828,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z787 16),Z3825,Z7454,(R u16 Z787 16)⟩,⟨(R u95 Z1387 95),Z5028,(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨(R Z2099 u72 72),Z5547,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2850,Z6300,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3153 u126 126),Z6779,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1029,(R Z4416 u126 126),Z7658,Z1029⟩,⟨(R Z1543 u14 14),(R Z5266 u126 126),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u109 Z2356 109),(R Z5685 u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z310 8),Z3462,Z7069,(R u8 Z310 8)⟩,⟨Z1152,(R Z4700 u124 124),Z1152,Z1152⟩,⟨Z1782,Z5353,Z1782,Z1782⟩,⟨Z2574,Z5768,Z2574,Z2574⟩⟩,⟨⟨Z559,Z3652,Z7246,Z559⟩,⟨Z1254,(R Z4979 u90 90),Z1254,Z1254⟩,⟨(R u70 Z1988 70),(R Z5461 u124 124),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2763,Z5849,Z2763,Z2763⟩⟩,⟨⟨Z905,Z3873,Z7499,Z905⟩,⟨Z1417,(R Z5049 u126 126),Z1417,Z1417⟩,⟨Z2198,Z5580,Z2198,Z2198⟩,⟨Z2878,Z6366,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3269 64),Z6802,(R u65 Z127 65)⟩,⟨Z1063,Z4488,Z7702,Z1063⟩,⟨(R u95 Z1607 95),Z5285,(R u95 Z1607 95),(R u95 Z1607 95)⟩,⟨(R Z2483 u80 80),(R (R Z5705 u124 124) u126 126),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z352,Z3512,Z7105,Z352⟩,⟨Z1181,Z4922,Z1181,Z1181⟩,⟨Z1858,Z5382,Z1858,Z1858⟩,⟨Z2646,(R Z5784 u126 126),Z2646,Z2646⟩⟩,⟨⟨(R Z614 u80 80),Z3710,Z7406,(R Z614 u80 80)⟩,⟨Z1306,Z4996,Z1306,Z1306⟩,⟨Z2043,Z5487,Z2043,Z2043⟩,⟨Z2808,(R (R Z5866 u124 124) u126 126),Z2808,Z2808⟩⟩,⟨⟨Z959,Z4084,Z7536,Z959⟩,⟨Z1433,(R Z5205 u124 124),Z1433,Z1433⟩,⟨(R u107 Z2233 107),(R (R Z5606 u90 90) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2930 113),Z6458,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z2997 u90 90) u126 126),Z6582,(R u1 Z14 1)⟩,⟨Z997,Z4232,Z7595,Z997⟩,⟨(R Z1492 u31 31),(R Z5233 u126 126),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u107 Z2277 107),(R Z5639 u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R Z188 u72 72),Z3320,Z6839,(R Z188 u72 72)⟩,⟨Z1106,Z4576,Z7783,Z1106⟩,⟨(R u64 (R u16 Z1641 16) 64),(R Z5307 u124 124),(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨(R u113 Z2515 113),Z5738,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z455,Z3572,Z7167,Z455⟩,⟨(R u8 Z1207 8),Z4942,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1885,(R Z5410 u126 126),Z1885,Z1885⟩,⟨(R Z2680 u124 124),(R Z5811 u124 124),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z3795,Z7434,(R u78 (R u70 Z717 70) 78)⟩,⟨Z1327,Z5016,Z1327,Z1327⟩,⟨Z2076,(R Z5515 u90 90),Z2076,Z2076⟩,⟨Z2838,Z6136,Z2838,Z2838⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3065 64),Z6735,(R u65 Z34 65)⟩,⟨Z1017,Z4336,Z7634,Z1017⟩,⟨Z1520,Z5249,Z1520,Z1520⟩,⟨(R u109 Z2322 109),(R Z5661 u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3403,Z6869,(R u65 Z237 65)⟩,⟨Z1134,Z4648,Z1134,Z1134⟩,⟨Z1748,Z5336,Z1748,Z1748⟩,⟨(R u49 Z2531 49),Z5756,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3599,Z7217,(R u43 Z519 43)⟩,⟨Z1234,Z4959,Z1234,Z1234⟩,⟨(R Z1966 u6 6),(R Z5429 u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2734,(R Z5832 u124 124),Z2734,Z2734⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3843,Z7458,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u95 Z1391 95),(R Z5034 u126 126),(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5557 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z2854 64),Z6308,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3176,Z6784,(R u65 Z70 65)⟩,⟨Z1033,(R Z4430 u90 90),Z7680,Z1033⟩,⟨(R u78 Z1548 78),Z5270,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5692,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z340,Z3488,Z7076,Z340⟩,⟨Z1160,(R Z4704 u126 126),Z1160,Z1160⟩,⟨(R u107 Z1827 107),Z5368,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R Z5772 u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z577 16),Z3671,Z7255,(R u16 Z577 16)⟩,⟨Z1266,(R Z4983 u90 90),Z1266,Z1266⟩,⟨Z2006,Z5467,Z2006,Z2006⟩,⟨Z2776,(R Z5854 u124 124),Z2776,Z2776⟩⟩,⟨⟨Z921,Z3879,Z7510,Z921⟩,⟨Z1421,Z5053,Z1421,Z1421⟩,⟨Z2204,(R (R Z5584 u124 124) u126 126),Z2204,Z2204⟩,⟨(R Z2887 u128 128),Z6404,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨Z141,(R u64 Z3273 64),Z6809,Z141⟩,⟨Z1068,(R Z4506 u126 126),Z7728,Z1068⟩,⟨(R u95 Z1611 95),(R Z5290 u126 126),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u49 Z2490 49),Z5709,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3525,Z7114,(R u16 (R u8 Z361 8) 16)⟩,⟨(R u95 Z1185 95),Z4926,(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z1864,Z5386,Z1864,Z1864⟩,⟨Z2651,(R Z5788 u126 126),Z2651,Z2651⟩⟩,⟨⟨Z618,Z3716,Z7412,Z618⟩,⟨Z1311,(R Z5000 u126 126),Z1311,Z1311⟩,⟨Z2048,Z5493,Z2048,Z2048⟩,⟨Z2812,(R Z5870 u124 124),Z2812,Z2812⟩⟩,⟨⟨Z969,Z4104,Z7567,Z969⟩,⟨Z1439,Z5210,Z1439,Z1439⟩,⟨(R u107 Z2239 107),(R Z5613 u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2946,Z6480,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u43 Z3015 43),Z6587,(R u65 Z21 65)⟩,⟨Z1001,(R Z4246 u126 126),Z7601,Z1001⟩,⟨(R u95 Z1496 95),(R Z5237 u90 90),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u45 Z2301 45),(R Z5643 u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3325,Z6845,(R Z192 u72 72)⟩,⟨(R Z1119 u6 6),(R Z4584 u126 126),Z7788,(R Z1119 u6 6)⟩,⟨(R u64 (R u16 Z1645 16) 64),(R Z5311 u124 124),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨(R u113 Z2519 113),Z5743,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z479,Z3578,Z7191,Z479⟩,⟨(R u8 Z1213 8),Z4947,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1889,Z5414,Z1889,Z1889⟩,⟨(R u49 Z2688 49),(R Z5815 u124 124),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u95 Z764 95),Z3810,Z7441,(R u95 Z764 95)⟩,⟨Z1333,Z5020,Z1333,Z1333⟩,⟨Z2081,(R (R Z5519 u90 90) u126 126),Z2081,Z2081⟩,⟨(R u64 Z2842 64),Z6161,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3105,Z6742,(R u1 Z39 1)⟩,⟨Z1021,Z4394,Z7648,Z1021⟩,⟨Z1526,(R Z5255 u124 124),Z1526,Z1526⟩,⟨(R u109 Z2326 109),Z5667,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3418,Z6874,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u70 Z1138 70),(R Z4668 u126 126),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1768,(R Z5342 u90 90),Z1768,Z1768⟩,⟨(R u113 Z2551 113),Z5760,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3613,Z7228,(R u107 Z545 107)⟩,⟨Z1242,Z4965,Z1242,Z1242⟩,⟨Z1975,(R Z5438 u90 90),Z1975,Z1975⟩,⟨Z2749,(R Z5837 u126 126),Z2749,Z2749⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3858,Z7479,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u95 Z1397 95),(R Z5040 u126 126),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨Z2155,(R Z5570 u126 126),Z2155,Z2155⟩,⟨Z2859,Z6316,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u95 Z3250 95),Z6790,(R u1 Z92 1)⟩,⟨Z1037,(R Z4444 u90 90),Z7688,Z1037⟩,⟨(R u95 Z1599 95),(R Z5274 u124 124),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5697,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z344,Z3495,Z7083,Z344⟩,⟨(R Z1172 u31 31),(R Z4714 u126 126),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z1840,Z5373,Z1840,Z1840⟩,⟨(R u113 Z2604 113),(R Z5776 u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z593,Z3677,Z7261,Z593⟩,⟨Z1279,(R Z4987 u90 90),Z1279,Z1279⟩,⟨Z2021,(R Z5471 u126 126),Z2021,Z2021⟩,⟨(R Z2784 u126 126),(R Z5858 u126 126),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z931 u90 90),Z3884,Z7522,(R Z931 u90 90)⟩,⟨Z1425,Z5193,Z1425,Z1425⟩,⟨(R u43 Z2224 43),(R Z5592 u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2891 u128 128),Z6416,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),(R u64 Z3277 64),Z6814,(R u8 Z154 8)⟩,⟨Z1089,Z4528,Z7737,Z1089⟩,⟨(R u95 Z1616 95),Z5294,(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R u49 Z2496 49),Z5713,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3546,Z7126,(R u16 (R u8 Z371 8) 16)⟩,⟨(R u95 Z1189 95),Z4930,(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z1870,Z5392,Z1870,Z1870⟩,⟨Z2660,(R Z5793 u124 124),Z2660,Z2660⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3722,Z7417,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1315,Z5004,Z1315,Z1315⟩,⟨Z2054,Z5499,Z2054,Z2054⟩,⟨Z2818,Z5994,Z2818,Z2818⟩⟩,⟨⟨Z984,(R Z4112 u124 124),Z7572,Z984⟩,⟨Z1456,Z5216,Z1456,Z1456⟩,⟨(R u43 Z2244 43),(R Z5621 u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2958,Z6500,Z2958,Z2958⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2970,Z6552,(R u1 Z4 1)⟩,⟨Z990,Z4200,Z7578,Z990⟩,⟨(R (R Z1465 u90 90) u124 124),Z5221,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2251 43),(R (R Z5629 u90 90) u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z165,(R u64 Z3282 64),Z6824,Z165⟩,⟨Z1095,Z4553,Z7764,Z1095⟩,⟨(R u95 Z1622 95),Z5299,(R u95 Z1622 95),(R u95 Z1622 95)⟩,⟨(R u113 Z2508 113),(R Z5722 u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3555,Z7139,(R u1 Z414 1)⟩,⟨(R u95 Z1194 95),(R Z4935 u126 126),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z1877,Z5398,Z1877,Z1877⟩,⟨Z2670,(R Z5804 u124 124),Z2670,Z2670⟩⟩,⟨⟨(R u109 Z660 109),Z3765,Z7423,(R u109 Z660 109)⟩,⟨Z1320,(R Z5009 u124 124),Z1320,Z1320⟩,⟨Z2061,(R Z5504 u126 126),Z2061,Z2061⟩,⟨Z2823,Z6023,Z2823,Z2823⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u107 Z3044 107),Z6596,(R u65 Z26 65)⟩,⟨Z1006,Z4280,Z7621,Z1006⟩,⟨(R u95 Z1504 95),(R Z5242 u90 90),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u109 Z2315 109),(R (R Z5648 u90 90) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3337,Z6852,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1127 70),(R Z4616 u126 126),Z7821,(R u70 Z1127 70)⟩,⟨(R (R Z1677 u80 80) u128 128),(R Z5325 u126 126),(R (R Z1677 u80 80) u128 128),(R (R Z1677 u80 80) u128 128)⟩,⟨(R u49 Z2524 49),(R Z5748 u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3586,Z7200,(R u78 Z486 78)⟩,⟨(R u8 Z1220 8),Z4952,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u109 Z1930 109),Z5422,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),(R Z5825 u124 124),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z784 16),Z3820,Z7449,(R u16 Z784 16)⟩,⟨(R Z1382 u31 31),Z5025,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2092,Z5544,Z2092,Z2092⟩,⟨Z2847,Z6227,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3147 109),Z6755,(R u65 Z63 65)⟩,⟨Z1026,(R Z4410 u124 124),Z7655,Z1026⟩,⟨Z1537,Z5263,Z1537,Z1537⟩,⟨(R u45 Z2334 45),(R Z5678 u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z307 8),Z3437,Z7043,(R u8 Z307 8)⟩,⟨Z1148,Z4694,Z1148,Z1148⟩,⟨Z1779,(R (R Z5349 u90 90) u124 124),Z1779,Z1779⟩,⟨(R u113 Z2556 113),(R Z5765 u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3637,Z7239,(R u107 Z556 107)⟩,⟨(R Z1251 u72 72),Z4975,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u70 Z1985 70),Z5449,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2757,(R Z5845 u126 126),Z2757,Z2757⟩⟩,⟨⟨Z894,Z3864,Z7491,Z894⟩,⟨Z1414,Z5046,Z1414,Z1414⟩,⟨Z2179,Z5577,Z2179,Z2179⟩,⟨Z2872,Z6344,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 Z3266 64),Z6797,(R u65 Z118 65)⟩,⟨Z1042,(R (R Z4460 u90 90) u124 124),Z7695,Z1042⟩,⟨(R u95 Z1604 95),(R Z5282 u124 124),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨Z2435,(R Z5702 u124 124),Z2435,Z2435⟩⟩,⟨⟨(R Z349 u72 72),Z3503,Z7096,(R Z349 u72 72)⟩,⟨Z1178,(R Z4728 u124 124),Z1178,Z1178⟩,⟨Z1850,(R Z5379 u124 124),Z1850,Z1850⟩,⟨Z2626,(R Z5781 u126 126),Z2626,Z2626⟩⟩,⟨⟨Z611,Z3686,Z7399,Z611⟩,⟨(R Z1302 u90 90),Z4992,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2035,Z5484,Z2035,Z2035⟩,⟨Z2796,(R Z5863 u124 124),Z2796,Z2796⟩⟩,⟨⟨Z941,(R Z4070 u90 90),Z7533,Z941⟩,⟨Z1430,Z5201,Z1430,Z1430⟩,⟨(R u107 Z2229 107),(R Z5597 u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2921 113),Z6436,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z2994 u90 90) u124 124) u126 126),Z6576,(R u1 Z9 1)⟩,⟨Z994,Z4216,Z7588,Z994⟩,⟨(R Z1488 u31 31),Z5229,(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u107 Z2272 107),(R (R Z5635 u90 90) u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z181,(R u64 Z3288 64),Z6830,Z181⟩,⟨Z1100,Z4570,Z7779,Z1100⟩,⟨(R u16 Z1637 16),(R Z5304 u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2512 113),(R Z5730 u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3566,Z7143,(R u65 Z440 65)⟩,⟨(R u8 Z1204 8),(R Z4939 u90 90),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1882,(R Z5405 u124 124),Z1882,Z1882⟩,⟨Z2677,(R Z5808 u124 124),Z2677,Z2677⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3774,Z7429,(R u78 (R u70 Z714 70) 78)⟩,⟨Z1324,Z5013,Z1324,Z1324⟩,⟨(R u8 Z2067 8),(R Z5508 u126 126),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2835,Z6118,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3061,Z6694,(R u65 Z30 65)⟩,⟨Z1014,Z4294,Z7628,Z1014⟩,⟨Z1510,(R Z5246 u90 90),Z1510,Z1510⟩,⟨(R u109 Z2319 109),(R (R Z5652 u90 90) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3359,Z6864,(R u65 Z231 65)⟩,⟨(R u70 Z1131 70),Z4636,Z7844,(R u70 Z1131 70)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5331,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),Z5753,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z500,Z3595,Z7213,Z500⟩,⟨Z1229,Z4956,Z1229,Z1229⟩,⟨Z1955,Z5426,Z1955,Z1955⟩,⟨(R u113 Z2725 113),(R Z5829 u124 124),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z3830,Z7455,(R u16 (R u8 Z794 8) 16)⟩,⟨Z1388,Z5030,Z1388,Z1388⟩,⟨(R Z2100 u72 72),(R Z5548 u124 124),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u64 Z2851 64),Z6302,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u64 Z3169 64),Z6780,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1030,Z4420,Z7674,Z1030⟩,⟨(R Z1544 u14 14),Z5267,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 Z2357 109),Z5686,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z314,Z3463,Z7070,Z314⟩,⟨Z1154,(R Z4701 u126 126),Z1154,Z1154⟩,⟨(R u43 Z1789 43),Z5358,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,Z5769,Z2575,Z2575⟩⟩,⟨⟨Z565,Z3653,Z7248,Z565⟩,⟨Z1255,(R Z4980 u90 90),Z1255,Z1255⟩,⟨(R u70 Z1989 70),Z5464,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2764,(R (R Z5850 u124 124) u126 126),Z2764,Z2764⟩⟩,⟨⟨Z906,Z3875,Z7501,Z906⟩,⟨Z1418,Z5050,Z1418,Z1418⟩,⟨Z2201,(R Z5581 u124 124),Z2201,Z2201⟩,⟨Z2879,Z6368,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z3270 64),Z6803,(R u65 Z128 65)⟩,⟨Z1064,Z4494,Z7703,Z1064⟩,⟨(R u95 Z1608 95),Z5286,(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z5706 u124 124),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3517,Z7107,(R u16 (R u8 Z358 8) 16)⟩,⟨(R u95 Z1182 95),Z4923,(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z1859,Z5383,Z1859,Z1859⟩,⟨Z2647,Z5785,Z2647,Z2647⟩⟩,⟨⟨Z615,Z3712,Z7407,Z615⟩,⟨Z1308,Z4997,Z1308,Z1308⟩,⟨Z2044,Z5490,Z2044,Z2044⟩,⟨Z2809,(R Z5867 u124 124),Z2809,Z2809⟩⟩,⟨⟨Z960,Z4088,Z7537,Z960⟩,⟨Z1434,(R Z5206 u126 126),Z1434,Z1434⟩,⟨(R u107 Z2234 107),(R Z5608 u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2934 113),Z6460,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z2998 u90 90) u124 124) u126 126),Z6584,(R u1 Z18 1)⟩,⟨Z998,Z4236,Z7598,Z998⟩,⟨(R u95 Z1493 95),Z5234,(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R Z2294 u124 124),(R (R Z5640 u90 90) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R Z189 u72 72),Z3321,Z6842,(R Z189 u72 72)⟩,⟨Z1108,(R Z4578 u124 124),Z7784,Z1108⟩,⟨(R u16 Z1642 16),(R Z5308 u126 126),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2516 113),(R Z5740 u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z459,Z3574,Z7168,Z459⟩,⟨(R u8 Z1209 8),Z4944,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1886,Z5411,Z1886,Z1886⟩,⟨Z2681,(R Z5812 u126 126),Z2681,Z2681⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3797,Z7435,(R (R u78 Z720 78) u80 80)⟩,⟨Z1329,Z5017,Z1329,Z1329⟩,⟨Z2077,(R Z5516 u90 90),Z2077,Z2077⟩,⟨Z2839,Z6154,Z2839,Z2839⟩⟩⟩,⟨⟨⟨Z35,Z3067,Z6736,Z35⟩,⟨Z1018,Z4344,Z7639,Z1018⟩,⟨Z1521,Z5252,Z1521,Z1521⟩,⟨(R u109 Z2323 109),Z5663,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3412,Z6870,(R u65 Z239 65)⟩,⟨(R u70 Z1135 70),Z4652,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1754,(R Z5337 u124 124),Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z5757,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3601,Z7223,(R u43 Z522 43)⟩,⟨Z1236,Z4962,Z1236,Z1236⟩,⟨(R Z1967 u6 6),Z5430,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2742,(R Z5833 u126 126),Z2742,Z2742⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3847,Z7459,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u95 Z1393 95),Z5035,(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5562,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z2855 64),Z6310,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3183,Z6787,(R u65 Z71 65)⟩,⟨Z1034,(R Z4432 u90 90),Z7682,Z1034⟩,⟨(R u78 Z1553 78),Z5271,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5693,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z341,Z3489,Z7078,Z341⟩,⟨Z1161,Z4706,Z1161,Z1161⟩,⟨(R u107 Z1828 107),Z5369,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),Z5773,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z579,Z3672,Z7258,Z579⟩,⟨Z1267,(R Z4984 u90 90),Z1267,Z1267⟩,⟨Z2017,Z5468,Z2017,Z2017⟩,⟨(R Z2781 u126 126),(R Z5855 u126 126),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z922,Z3880,Z7512,Z922⟩,⟨Z1422,(R (R Z5054 u124 124) u126 126),Z1422,Z1422⟩,⟨Z2206,(R Z5585 u124 124),Z2206,Z2206⟩,⟨(R Z2888 u128 128),Z6406,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R u64 Z3274 64),Z6811,(R u8 Z146 8)⟩,⟨Z1070,(R Z4508 u126 126),Z7734,Z1070⟩,⟨(R u95 Z1612 95),Z5291,(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u49 Z2491 49),Z5710,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3528,Z7116,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1186,Z4927,Z1186,Z1186⟩,⟨Z1866,(R Z5387 u124 124),Z1866,Z1866⟩,⟨Z2652,Z5789,Z2652,Z2652⟩⟩,⟨⟨(R u45 Z634 45),Z3718,Z7413,(R u45 Z634 45)⟩,⟨Z1312,Z5001,Z1312,Z1312⟩,⟨Z2049,Z5495,Z2049,Z2049⟩,⟨Z2815,(R Z5871 u126 126),Z2815,Z2815⟩⟩,⟨⟨Z970,Z4108,Z7568,Z970⟩,⟨Z1444,Z5213,Z1444,Z1444⟩,⟨(R u107 Z2240 107),(R (R Z5614 u90 90) u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2949,Z6486,Z2949,Z2949⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u43 Z3018 43),Z6588,(R u65 Z22 65)⟩,⟨Z1002,(R Z4248 u126 126),Z7602,Z1002⟩,⟨Z1497,(R Z5238 u90 90),Z1497,Z1497⟩,⟨(R u45 Z2306 45),(R (R Z5644 u90 90) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3326,Z6846,(R Z193 u72 72)⟩,⟨Z1122,Z4588,Z7789,Z1122⟩,⟨(R u95 Z1652 95),(R Z5312 u126 126),(R u95 Z1652 95),(R u95 Z1652 95)⟩,⟨(R u113 Z2520 113),(R Z5744 u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3579,Z7192,(R Z480 u14 14)⟩,⟨(R u8 Z1215 8),Z4948,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u45 Z1892 45),(R (R Z5415 u124 124) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),(R Z5816 u126 126),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u95 Z767 95),Z3811,Z7442,(R u95 Z767 95)⟩,⟨Z1360,Z5021,Z1360,Z1360⟩,⟨Z2083,Z5527,Z2083,Z2083⟩,⟨Z2843,Z6182,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u45 Z3115 45),Z6743,(R u1 Z43 1)⟩,⟨Z1022,Z4396,Z7649,Z1022⟩,⟨Z1528,(R Z5256 u126 126),Z1528,Z1528⟩,⟨(R u109 Z2327 109),Z5668,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3432,Z6875,(R u78 (R u70 Z291 70) 78)⟩,⟨Z1139,Z4672,Z1139,Z1139⟩,⟨Z1769,(R Z5343 u90 90),Z1769,Z1769⟩,⟨(R u113 Z2552 113),Z5761,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3620,Z7229,(R u107 Z547 107)⟩,⟨Z1245,(R Z4966 u90 90),Z1245,Z1245⟩,⟨(R u70 Z1976 70),(R Z5439 u90 90),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2750,(R Z5841 u126 126),Z2750,Z2750⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3859,Z7480,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1401,Z5042,Z1401,Z1401⟩,⟨Z2175,Z5571,Z2175,Z2175⟩,⟨(R u64 Z2860 64),Z6332,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u95 Z3252 95),Z6791,(R u1 Z100 1)⟩,⟨Z1038,(R Z4448 u90 90),Z7691,Z1038⟩,⟨(R u95 Z1600 95),(R Z5275 u126 126),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5698,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z345,Z3496,Z7086,Z345⟩,⟨(R Z1173 u31 31),(R Z4716 u126 126),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z1841,Z5374,Z1841,Z1841⟩,⟨(R u113 Z2605 113),(R Z5777 u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z594,Z3680,Z7262,Z594⟩,⟨Z1293,(R (R Z4988 u90 90) u124 124),Z1293,Z1293⟩,⟨Z2025,(R Z5478 u124 124),Z2025,Z2025⟩,⟨(R Z2785 u126 126),Z5859,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z932,Z3888,Z7526,Z932⟩,⟨Z1426,Z5194,Z1426,Z1426⟩,⟨(R u43 Z2225 43),(R Z5593 u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2892 u128 128),Z6422,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R u64 Z3278 64),Z6816,(R u8 Z158 8)⟩,⟨Z1090,Z4536,Z7738,Z1090⟩,⟨(R u95 Z1617 95),(R Z5295 u124 124),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u49 Z2499 49),(R Z5714 u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3547,Z7128,(R u8 Z372 8)⟩,⟨Z1190,Z4931,Z1190,Z1190⟩,⟨Z1873,Z5393,Z1873,Z1873⟩,⟨Z2661,(R Z5794 u126 126),Z2661,Z2661⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3733,Z7418,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1316,Z5005,Z1316,Z1316⟩,⟨(R u8 Z2056 8),(R Z5500 u124 124),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2819,Z5996,Z2819,Z2819⟩⟩,⟨⟨Z985,(R Z4113 u126 126),Z7573,Z985⟩,⟨(R (R Z1461 u90 90) u124 124),Z5217,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2245 43),(R (R Z5622 u90 90) u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2959,Z6526,Z2959,Z2959⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2971,Z6554,(R u1 Z5 1)⟩,⟨Z991,(R Z4202 u90 90),Z7579,Z991⟩,⟨Z1466,(R Z5222 u90 90),Z1466,Z1466⟩,⟨(R u43 Z2252 43),(R (R Z5630 u90 90) u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z175,(R u64 Z3283 64),Z6825,Z175⟩,⟨Z1096,Z4555,Z7776,Z1096⟩,⟨(R u95 Z1624 95),(R Z5300 u124 124),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨(R u113 Z2509 113),(R Z5723 u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z429,Z3557,Z7140,Z429⟩,⟨Z1197,Z4936,Z1197,Z1197⟩,⟨Z1879,(R Z5400 u124 124),Z1879,Z1879⟩,⟨Z2673,(R Z5805 u126 126),Z2673,Z2673⟩⟩,⟨⟨(R u109 Z663 109),Z3767,Z7424,(R u109 Z663 109)⟩,⟨Z1321,(R Z5010 u126 126),Z1321,Z1321⟩,⟨(R u8 Z2062 8),Z5505,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2830,Z6102,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u107 Z3045 107),Z6638,(R u65 Z27 65)⟩,⟨Z1007,Z4284,Z7623,Z1007⟩,⟨(R u95 Z1505 95),(R Z5243 u90 90),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u109 Z2316 109),(R Z5649 u90 90),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3339,Z6853,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1128,Z4624,Z7825,Z1128⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5326,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z5750 u124 124) u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3589,Z7203,(R u78 Z492 78)⟩,⟨(R u8 Z1221 8),(R Z4953 u90 90),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z1931 109),Z5423,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R Z5826 u126 126),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z3821,Z7450,(R u16 (R u8 Z785 8) 16)⟩,⟨(R Z1383 u31 31),(R Z5026 u124 124),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R Z2097 u72 72),Z5545,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u64 Z2848 64),Z6296,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u109 Z3150 109),Z6758,(R u65 Z64 65)⟩,⟨Z1027,(R Z4412 u124 124),Z7656,Z1027⟩,⟨(R Z1540 u14 14),Z5264,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2335 45),Z5679,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3439,Z7044,(R u8 Z308 8)⟩,⟨Z1149,Z4696,Z1149,Z1149⟩,⟨Z1780,(R (R Z5350 u90 90) u126 126),Z1780,Z1780⟩,⟨(R u113 Z2557 113),(R Z5766 u126 126),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3639,Z7242,(R u107 Z557 107)⟩,⟨(R Z1252 u72 72),(R Z4976 u124 124),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z1986,(R Z5451 u124 124),Z1986,Z1986⟩,⟨Z2758,(R Z5847 u124 124),Z2758,Z2758⟩⟩,⟨⟨Z898,Z3866,Z7492,Z898⟩,⟨Z1415,Z5047,Z1415,Z1415⟩,⟨Z2195,(R Z5578 u124 124),Z2195,Z2195⟩,⟨Z2873,Z6350,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3267 64),Z6800,(R u65 Z125 65)⟩,⟨Z1044,(R (R Z4462 u90 90) u126 126),Z7700,Z1044⟩,⟨(R u95 Z1605 95),(R Z5283 u126 126),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u64 (R u16 Z2455 16) 64),(R Z5703 u126 126),(R u64 (R u16 Z2455 16) 64),(R u64 (R u16 Z2455 16) 64)⟩⟩,⟨⟨(R Z350 u72 72),Z3505,Z7098,(R Z350 u72 72)⟩,⟨(R u95 Z1179 95),(R Z4732 u126 126),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z1853,(R Z5380 u126 126),Z1853,Z1853⟩,⟨Z2628,Z5782,Z2628,Z2628⟩⟩,⟨⟨(R Z612 u80 80),Z3707,Z7401,(R Z612 u80 80)⟩,⟨(R Z1304 u90 90),Z4994,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2038,(R Z5485 u124 124),Z2038,Z2038⟩,⟨Z2797,(R Z5864 u126 126),Z2797,Z2797⟩⟩,⟨⟨Z957,Z4080,Z7534,Z957⟩,⟨Z1431,Z5203,Z1431,Z1431⟩,⟨(R u107 Z2230 107),(R Z5598 u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2924 113),Z6438,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z2995 u90 90) u124 124) u126 126),Z6578,(R u1 Z11 1)⟩,⟨Z995,Z4220,Z7592,Z995⟩,⟨(R Z1489 u31 31),Z5230,(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u107 Z2273 107),(R (R Z5636 u90 90) u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z183,Z3317,Z6833,Z183⟩,⟨Z1102,Z4572,Z7780,Z1102⟩,⟨(R u64 Z1638 64),(R Z5305 u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2513 113),Z5731,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3569,Z7161,(R u65 Z446 65)⟩,⟨Z1205,Z4940,Z1205,Z1205⟩,⟨Z1883,Z5408,Z1883,Z1883⟩,⟨(R Z2678 u124 124),(R Z5809 u126 126),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3793,Z7430,(R u78 (R u70 Z715 70) 78)⟩,⟨Z1325,Z5014,Z1325,Z1325⟩,⟨(R u8 Z2068 8),(R Z5509 u90 90),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2836,Z6122,Z2836,Z2836⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3063 64),Z6696,(R u65 Z31 65)⟩,⟨Z1015,(R Z4308 u126 126),Z7630,Z1015⟩,⟨Z1517,Z5247,Z1517,Z1517⟩,⟨(R u109 Z2320 109),Z5653,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3382,Z6866,(R u65 Z232 65)⟩,⟨Z1132,(R Z4640 u124 124),Z7846,Z1132⟩,⟨Z1731,Z5333,Z1731,Z1731⟩,⟨(R u49 Z2529 49),Z5754,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 Z503 78),Z3596,Z7215,(R u78 Z503 78)⟩,⟨Z1231,Z4957,Z1231,Z1231⟩,⟨Z1964,Z5427,Z1964,Z1964⟩,⟨(R u113 Z2726 113),(R Z5830 u126 126),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z3835,Z7456,(R u16 (R u8 Z795 8) 16)⟩,⟨Z1389,Z5032,Z1389,Z1389⟩,⟨(R Z2101 u72 72),(R Z5549 u126 126),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2852,Z6304,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z3171 64),Z6781,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1031,(R Z4422 u90 90),Z7678,Z1031⟩,⟨(R Z1545 u14 14),Z5268,(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5690 u124 124),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z320,Z3464,Z7072,Z320⟩,⟨Z1155,(R Z4702 u126 126),Z1155,Z1155⟩,⟨(R u107 Z1815 107),(R Z5360 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),Z5770,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z566 16),Z3654,Z7251,(R u16 Z566 16)⟩,⟨Z1258,(R Z4981 u90 90),Z1258,Z1258⟩,⟨Z1990,Z5465,Z1990,Z1990⟩,⟨Z2772,(R Z5852 u126 126),Z2772,Z2772⟩⟩,⟨⟨Z907,Z3876,Z7503,Z907⟩,⟨Z1419,(R Z5051 u124 124),Z1419,Z1419⟩,⟨Z2202,(R Z5582 u126 126),Z2202,Z2202⟩,⟨Z2882,Z6384,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z3271 64),Z6806,(R u65 Z130 65)⟩,⟨Z1065,Z4496,Z7716,Z1065⟩,⟨(R u95 Z1609 95),Z5288,(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z5707 u126 126),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z359 8),Z3519,Z7108,(R u8 Z359 8)⟩,⟨(R u95 Z1183 95),(R Z4924 u90 90),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z1862,Z5384,Z1862,Z1862⟩,⟨Z2648,(R (R Z5786 u124 124) u126 126),Z2648,Z2648⟩⟩,⟨⟨(R Z616 u80 80),Z3713,Z7408,(R Z616 u80 80)⟩,⟨Z1309,Z4998,Z1309,Z1309⟩,⟨Z2046,(R Z5491 u124 124),Z2046,Z2046⟩,⟨Z2810,(R Z5868 u126 126),Z2810,Z2810⟩⟩,⟨⟨Z962,Z4096,Z7558,Z962⟩,⟨Z1435,Z5207,Z1435,Z1435⟩,⟨(R u107 Z2237 107),(R Z5611 u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2937 113),Z6466,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u43 Z3005 43),Z6585,(R u65 Z19 65)⟩,⟨Z999,Z4240,Z7599,Z999⟩,⟨(R u95 Z1494 95),(R Z5235 u90 90),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u45 Z2297 45),(R (R Z5641 u90 90) u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3322,Z6843,(R Z190 u72 72)⟩,⟨Z1110,(R Z4580 u124 124),Z7785,Z1110⟩,⟨(R u64 Z1643 64),Z5309,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2517 113),(R Z5741 u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z469,Z3575,Z7189,Z469⟩,⟨Z1210,Z4945,Z1210,Z1210⟩,⟨Z1887,(R Z5412 u124 124),Z1887,Z1887⟩,⟨(R u49 Z2682 49),Z5813,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z724,Z3799,Z7438,Z724⟩,⟨Z1330,(R Z5018 u124 124),Z1330,Z1330⟩,⟨Z2078,(R Z5517 u90 90),Z2078,Z2078⟩,⟨Z2840,Z6156,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3070 64),Z6738,(R u1 Z37 1)⟩,⟨Z1019,(R Z4370 u90 90),Z7641,Z1019⟩,⟨Z1523,Z5253,Z1523,Z1523⟩,⟨(R u109 Z2324 109),Z5664,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3413,Z6871,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1136,Z4656,Z1136,Z1136⟩,⟨Z1755,(R Z5338 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z5758 u124 124),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3602,Z7225,(R u43 Z531 43)⟩,⟨Z1238,(R Z4963 u124 124),Z1238,Z1238⟩,⟨(R Z1969 u6 6),(R Z5433 u90 90),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2746,(R (R Z5835 u124 124) u126 126),Z2746,Z2746⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3848,Z7475,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1394,Z5036,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5567,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z2857 64),Z6312,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨Z88,Z3211,Z6788,Z88⟩,⟨Z1035,(R Z4434 u90 90),Z7683,Z1035⟩,⟨(R u78 Z1559 78),Z5272,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5695 u124 124),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z342,Z3491,Z7080,Z342⟩,⟨Z1164,Z4708,Z1164,Z1164⟩,⟨Z1833,(R Z5370 u124 124),Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z5774,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3674,Z7259,(R u16 Z582 16)⟩,⟨Z1275,(R Z4985 u90 90),Z1275,Z1275⟩,⟨Z2018,Z5469,Z2018,Z2018⟩,⟨(R Z2782 u126 126),Z5856,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z925,Z3881,Z7513,Z925⟩,⟨Z1423,(R Z5055 u124 124),Z1423,Z1423⟩,⟨(R u43 Z2211 43),(R Z5586 u126 126),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2889,Z6410,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(R u64 Z3275 64),Z6812,(R u8 Z148 8)⟩,⟨Z1077,Z4514,Z7735,Z1077⟩,⟨(R u95 Z1613 95),Z5292,(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u49 Z2492 49),Z5711,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3540,Z7118,(R u8 Z363 8)⟩,⟨Z1187,Z4928,Z1187,Z1187⟩,⟨Z1867,(R Z5388 u126 126),Z1867,Z1867⟩,⟨Z2653,Z5791,Z2653,Z2653⟩⟩,⟨⟨(R u45 Z638 45),Z3719,Z7414,(R u45 Z638 45)⟩,⟨Z1313,Z5002,Z1313,Z1313⟩,⟨Z2050,(R Z5497 u126 126),Z2050,Z2050⟩,⟨Z2816,(R (R Z5872 u124 124) u126 126),Z2816,Z2816⟩⟩,⟨⟨Z971,(R Z4109 u124 124),Z7569,Z971⟩,⟨Z1445,Z5214,Z1445,Z1445⟩,⟨(R u107 Z2241 107),(R (R Z5615 u90 90) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2953,Z6488,Z2953,Z2953⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u43 Z3019 43),Z6590,(R u65 Z23 65)⟩,⟨Z1003,Z4252,Z7603,Z1003⟩,⟨Z1498,(R Z5239 u90 90),Z1498,Z1498⟩,⟨(R u45 Z2311 45),(R (R Z5645 u90 90) u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z194,Z3327,Z6849,Z194⟩,⟨(R u70 Z1124 70),Z4596,Z7791,(R u70 Z1124 70)⟩,⟨(R u95 Z1653 95),Z5317,(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u113 Z2521 113),(R Z5745 u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z483,Z3581,Z7193,Z483⟩,⟨Z1216,(R Z4949 u124 124),Z1216,Z1216⟩,⟨(R u45 Z1899 45),(R Z5416 u124 124),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2708 113),Z5818,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z772 u80 80),Z3813,Z7444,(R Z772 u80 80)⟩,⟨Z1362,Z5022,Z1362,Z1362⟩,⟨Z2086,Z5537,Z2086,Z2086⟩,⟨Z2844,Z6186,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u45 Z3121 45),Z6744,(R u1 Z44 1)⟩,⟨Z1023,Z4402,Z7650,Z1023⟩,⟨Z1530,Z5258,Z1530,Z1530⟩,⟨(R u109 Z2328 109),(R Z5669 u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3433,Z6876,(R u78 (R u70 Z293 70) 78)⟩,⟨(R u70 Z1140 70),Z4676,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1772,(R Z5346 u90 90),Z1772,Z1772⟩,⟨(R u113 Z2553 113),Z5762,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3632,Z7234,(R u107 Z548 107)⟩,⟨(R Z1248 u72 72),Z4970,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u70 Z1979 70),(R (R Z5440 u90 90) u124 124),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2754,Z5842,Z2754,Z2754⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3861,Z7483,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u95 Z1403 95),Z5043,(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨Z2176,Z5572,Z2176,Z2176⟩,⟨Z2867,Z6334,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u95 Z3255 95),Z6793,(R u65 Z115 65)⟩,⟨Z1039,(R Z4450 u90 90),Z7692,Z1039⟩,⟨(R u95 Z1601 95),Z5278,(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5699 u124 124),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z346,Z3498,Z7091,Z346⟩,⟨Z1175,Z4720,Z1175,Z1175⟩,⟨Z1843,Z5375,Z1843,Z1843⟩,⟨(R u113 Z2614 113),Z5778,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z599,Z3682,Z7263,Z599⟩,⟨Z1296,(R (R Z4989 u90 90) u126 126),Z1296,Z1296⟩,⟨Z2026,(R Z5479 u126 126),Z2026,Z2026⟩,⟨(R Z2786 u126 126),(R (R Z5860 u124 124) u126 126),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z933 u90 90),Z3892,Z7527,(R Z933 u90 90)⟩,⟨Z1427,(R Z5195 u90 90),Z1427,Z1427⟩,⟨(R u107 Z2226 107),(R Z5594 u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2893,Z6426,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R u64 Z3279 64),Z6819,(R u8 Z159 8)⟩,⟨Z1091,(R Z4544 u124 124),Z7739,Z1091⟩,⟨(R u95 Z1618 95),(R Z5296 u126 126),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨(R u49 Z2505 49),(R Z5715 u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3548,Z7132,(R u16 (R u8 Z373 8) 16)⟩,⟨(R u95 Z1191 95),Z4932,(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z1874,(R Z5394 u124 124),Z1874,Z1874⟩,⟨Z2664,Z5797,Z2664,Z2664⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3739,Z7419,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1317,Z5006,Z1317,Z1317⟩,⟨(R u8 Z2058 8),(R Z5501 u126 126),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2820,Z6006,Z2820,Z2820⟩⟩,⟨⟨Z986,(R Z4114 u126 126),Z7574,Z986⟩,⟨(R (R Z1462 u90 90) u124 124),Z5218,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2246 43),(R (R Z5623 u90 90) u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2962,Z6527,Z2962,Z2962⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2972,Z6562,(R u1 Z7 1)⟩,⟨Z992,Z4212,Z7584,Z992⟩,⟨Z1471,Z5225,Z1471,Z1471⟩,⟨(R u107 Z2269 107),(R Z5631 u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z176,(R u64 Z3284 64),Z6826,Z176⟩,⟨Z1097,Z4564,Z7777,Z1097⟩,⟨Z1625,(R Z5301 u126 126),Z1625,Z1625⟩,⟨(R u113 Z2510 113),Z5724,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3563,Z7141,(R u65 Z434 65)⟩,⟨Z1201,Z4937,Z1201,Z1201⟩,⟨Z1880,Z5402,Z1880,Z1880⟩,⟨(R Z2675 u124 124),Z5806,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3769,Z7425,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1322,Z5011,Z1322,Z1322⟩,⟨(R u8 Z2064 8),(R (R Z5506 u124 124) u126 126),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2833,Z6110,Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3047 u124 124),Z6658,(R u65 Z28 65)⟩,⟨Z1008,Z4288,Z7625,Z1008⟩,⟨(R u95 Z1506 95),(R (R Z5244 u90 90) u124 124),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 Z2317 109),(R (R (R Z5650 u90 90) u124 124) u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3351,Z6854,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1129 70),Z4630,Z7828,(R u70 Z1129 70)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5327 u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),(R Z5751 u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3591,Z7205,(R u78 Z496 78)⟩,⟨Z1223,Z4954,Z1223,Z1223⟩,⟨Z1939,Z5424,Z1939,Z1939⟩,⟨(R u113 Z2719 113),Z5827,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3823,Z7451,(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1385 u31 31),(R Z5027 u126 126),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R Z2098 u72 72),Z5546,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u64 Z2849 64),Z6298,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 Z3151 109),Z6760,(R u65 Z65 65)⟩,⟨Z1028,(R Z4414 u126 126),Z7657,Z1028⟩,⟨Z1541,(R Z5265 u124 124),Z1541,Z1541⟩,⟨(R u45 Z2337 45),(R Z5684 u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u8 Z309 8),Z3460,Z7068,(R u8 Z309 8)⟩,⟨Z1151,(R Z4698 u124 124),Z1151,Z1151⟩,⟨Z1781,(R Z5351 u90 90),Z1781,Z1781⟩,⟨(R u113 Z2558 113),Z5767,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3641,Z7244,(R u107 Z558 107)⟩,⟨(R Z1253 u72 72),(R Z4977 u126 126),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u70 Z1987 70),Z5459,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2759,(R Z5848 u126 126),Z2759,Z2759⟩⟩,⟨⟨Z904,Z3868,Z7497,Z904⟩,⟨Z1416,(R Z5048 u124 124),Z1416,Z1416⟩,⟨Z2197,(R Z5579 u126 126),Z2197,Z2197⟩,⟨Z2876,Z6364,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3268 64),Z6801,(R u65 Z126 65)⟩,⟨Z1062,(R (R Z4464 u90 90) u126 126),Z7701,Z1062⟩,⟨(R u95 Z1606 95),Z5284,(R u95 Z1606 95),(R u95 Z1606 95)⟩,⟨(R Z2482 u128 128),Z5704,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z351 u72 72),Z3506,Z7103,(R Z351 u72 72)⟩,⟨Z1180,Z4921,Z1180,Z1180⟩,⟨Z1856,Z5381,Z1856,Z1856⟩,⟨Z2645,(R Z5783 u124 124),Z2645,Z2645⟩⟩,⟨⟨(R Z613 u80 80),Z3708,Z7402,(R Z613 u80 80)⟩,⟨(R Z1305 u90 90),Z4995,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2041,(R Z5486 u126 126),Z2041,Z2041⟩,⟨Z2807,Z5865,Z2807,Z2807⟩⟩,⟨⟨Z958,Z4082,Z7535,Z958⟩,⟨Z1432,Z5204,Z1432,Z1432⟩,⟨(R u107 Z2232 107),(R Z5603 u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2928 113),Z6442,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z2996 u90 90) u124 124),Z6580,(R u1 Z12 1)⟩,⟨Z996,Z4224,Z7593,Z996⟩,⟨(R Z1490 u31 31),(R Z5232 u124 124),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u107 Z2275 107),(R Z5638 u90 90),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z187,Z3318,Z6837,Z187⟩,⟨Z1104,Z4574,Z7782,Z1104⟩,⟨(R u16 Z1639 16),Z5306,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2514 113),(R Z5736 u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3570,Z7165,(R u65 Z449 65)⟩,⟨Z1206,Z4941,Z1206,Z1206⟩,⟨Z1884,(R Z5409 u124 124),Z1884,Z1884⟩,⟨(R Z2679 u124 124),Z5810,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u78 Z716 78),Z3794,Z7432,(R u78 Z716 78)⟩,⟨Z1326,Z5015,Z1326,Z1326⟩,⟨(R u8 Z2069 8),(R Z5511 u90 90),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2837,Z6134,Z2837,Z2837⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3064 64),Z6733,(R u65 Z32 65)⟩,⟨Z1016,(R Z4320 u90 90),Z7633,Z1016⟩,⟨Z1519,Z5248,Z1519,Z1519⟩,⟨(R u109 Z2321 109),Z5658,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3395,Z6867,(R u65 Z233 65)⟩,⟨(R u70 Z1133 70),(R Z4644 u126 126),Z7849,(R u70 Z1133 70)⟩,⟨Z1742,Z5335,Z1742,Z1742⟩,⟨(R u49 Z2530 49),Z5755,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z509 u90 90),Z3598,Z7216,(R Z509 u90 90)⟩,⟨Z1232,Z4958,Z1232,Z1232⟩,⟨(R Z1965 u6 6),(R Z5428 u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2731,Z5831,Z2731,Z2731⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z3842,Z7457,(R u16 (R u8 Z797 8) 16)⟩,⟨Z1390,(R Z5033 u124 124),Z1390,Z1390⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5554,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2853,Z6306,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3173 64),Z6783,(R u65 Z69 65)⟩,⟨Z1032,(R Z4426 u90 90),Z7679,Z1032⟩,⟨Z1547,Z5269,Z1547,Z1547⟩,⟨(R u109 Z2360 109),(R Z5691 u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z326,Z3465,Z7073,Z326⟩,⟨Z1158,(R Z4703 u126 126),Z1158,Z1158⟩,⟨(R u107 Z1819 107),(R Z5361 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2578 49),(R Z5771 u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z576 16),Z3656,Z7253,(R u16 Z576 16)⟩,⟨Z1261,(R Z4982 u90 90),Z1261,Z1261⟩,⟨Z1996,Z5466,Z1996,Z1996⟩,⟨Z2773,Z5853,Z2773,Z2773⟩⟩,⟨⟨Z908,Z3878,Z7507,Z908⟩,⟨Z1420,(R Z5052 u126 126),Z1420,Z1420⟩,⟨Z2203,Z5583,Z2203,Z2203⟩,⟨Z2885,Z6402,Z2885,Z2885⟩⟩⟩,⟨⟨⟨Z139,(R u64 Z3272 64),Z6808,Z139⟩,⟨Z1067,(R Z4502 u124 124),Z7725,Z1067⟩,⟨(R u95 Z1610 95),(R Z5289 u124 124),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R (R Z2486 u80 80) u128 128),Z5708,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z360 8),Z3521,Z7109,(R u8 Z360 8)⟩,⟨Z1184,Z4925,Z1184,Z1184⟩,⟨Z1863,Z5385,Z1863,Z1863⟩,⟨Z2650,(R Z5787 u124 124),Z2650,Z2650⟩⟩,⟨⟨(R Z617 u80 80),Z3715,Z7411,(R Z617 u80 80)⟩,⟨Z1310,(R Z4999 u124 124),Z1310,Z1310⟩,⟨Z2047,(R Z5492 u126 126),Z2047,Z2047⟩,⟨Z2811,(R (R Z5869 u124 124) u126 126),Z2811,Z2811⟩⟩,⟨⟨Z967,Z4100,Z7564,Z967⟩,⟨Z1437,Z5208,Z1437,Z1437⟩,⟨(R u107 Z2238 107),(R Z5612 u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2942,Z6478,Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u43 Z3009 43),Z6586,(R u65 Z20 65)⟩,⟨Z1000,(R Z4244 u124 124),Z7600,Z1000⟩,⟨(R u95 Z1495 95),(R Z5236 u90 90),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨(R u45 Z2299 45),(R Z5642 u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z191,Z3324,Z6844,Z191⟩,⟨Z1113,(R Z4582 u126 126),Z7787,Z1113⟩,⟨(R u64 (R u16 Z1644 16) 64),(R (R Z5310 u124 124) u126 126),(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨(R u113 Z2518 113),Z5742,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z475,Z3577,Z7190,Z475⟩,⟨(R u8 Z1211 8),Z4946,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1888,(R Z5413 u126 126),Z1888,Z1888⟩,⟨(R u49 Z2687 49),(R (R Z5814 u124 124) u126 126),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z750 u31 31),Z3800,Z7440,(R Z750 u31 31)⟩,⟨Z1331,(R Z5019 u126 126),Z1331,Z1331⟩,⟨Z2080,(R (R Z5518 u90 90) u124 124),Z2080,Z2080⟩,⟨Z2841,Z6158,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3076,Z6739,(R u1 Z38 1)⟩,⟨Z1020,Z4384,Z7643,Z1020⟩,⟨Z1524,Z5254,Z1524,Z1524⟩,⟨(R u109 Z2325 109),Z5666,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3417,Z6872,(R u78 (R u70 Z282 70) 78)⟩,⟨(R u70 Z1137 70),(R Z4664 u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1756,Z5339,Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z5759 u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3604,Z7227,(R u107 Z542 107)⟩,⟨Z1240,(R Z4964 u126 126),Z1240,Z1240⟩,⟨(R u70 Z1973 70),(R Z5437 u90 90),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2748,(R Z5836 u124 124),Z2748,Z2748⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3854,Z7477,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1395,(R Z5039 u124 124),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5569 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 Z2858 64),Z6314,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3237 u31 31),Z6789,(R u1 Z91 1)⟩,⟨Z1036,(R Z4442 u90 90),Z7685,Z1036⟩,⟨(R (R Z1567 u90 90) u126 126),Z5273,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5696 u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z343,Z3493,Z7082,Z343⟩,⟨Z1167,(R Z4712 u124 124),Z1167,Z1167⟩,⟨Z1837,Z5372,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z5775,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z589,Z3675,Z7260,Z589⟩,⟨Z1278,(R Z4986 u90 90),Z1278,Z1278⟩,⟨Z2020,(R Z5470 u124 124),Z2020,Z2020⟩,⟨Z2783,(R Z5857 u124 124),Z2783,Z2783⟩⟩,⟨⟨(R Z930 u90 90),Z3883,Z7520,(R Z930 u90 90)⟩,⟨Z1424,(R Z5056 u126 126),Z1424,Z1424⟩,⟨(R u43 Z2223 43),(R Z5588 u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2890 u128 128),Z6414,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(R u64 Z3276 64),Z6813,(R u8 Z152 8)⟩,⟨Z1082,Z4516,Z7736,Z1082⟩,⟨(R u95 Z1614 95),Z5293,(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u49 Z2495 49),Z5712,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3545,Z7119,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u95 Z1188 95),Z4929,(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z1869,Z5389,Z1869,Z1869⟩,⟨Z2654,Z5792,Z2654,Z2654⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3721,Z7416,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1314,Z5003,Z1314,Z1314⟩,⟨(R u8 Z2053 8),Z5498,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2817,Z5978,Z2817,Z2817⟩⟩,⟨⟨Z983,(R Z4111 u124 124),Z7571,Z983⟩,⟨Z1447,Z5215,Z1447,Z1447⟩,⟨Z2242,(R Z5620 u90 90),Z2242,Z2242⟩,⟨Z2956,Z6494,Z2956,Z2956⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u107 Z3037 107),Z6592,(R u65 Z24 65)⟩,⟨Z1004,(R Z4262 u90 90),Z7614,Z1004⟩,⟨Z1499,(R Z5240 u90 90),Z1499,Z1499⟩,⟨(R u45 Z2312 45),(R Z5646 u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3328,Z6850,(R u1 Z206 1)⟩,⟨Z1125,Z4604,Z7792,Z1125⟩,⟨(R u95 Z1656 95),Z5322,(R u95 Z1656 95),(R u95 Z1656 95)⟩,⟨Z2522,Z5746,Z2522,Z2522⟩⟩,⟨⟨(R Z484 u14 14),Z3582,Z7196,(R Z484 u14 14)⟩,⟨(R u8 Z1217 8),(R Z4950 u126 126),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 Z1918 109),(R Z5417 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2712 113),Z5819,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z3817,Z7447,(R u16 (R u8 Z782 8) 16)⟩,⟨Z1368,Z5023,Z1368,Z1368⟩,⟨Z2087,Z5542,Z2087,Z2087⟩,⟨(R u64 Z2845 64),Z6198,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z3143 109),Z6746,(R u1 Z45 1)⟩,⟨Z1024,Z4404,Z7653,Z1024⟩,⟨Z1532,Z5259,Z1532,Z1532⟩,⟨Z2329,(R Z5670 u126 126),Z2329,Z2329⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3434,Z6879,(R (R u70 Z296 70) u72 72)⟩,⟨(R u70 Z1141 70),(R Z4684 u124 124),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1774,(R Z5347 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2554 113),Z5763,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3633,Z7236,(R u107 Z551 107)⟩,⟨Z1249,Z4972,Z1249,Z1249⟩,⟨(R u70 Z1982 70),(R (R Z5441 u90 90) u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2755,Z5843,Z2755,Z2755⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3862,Z7484,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1410,(R Z5044 u124 124),Z1410,Z1410⟩,⟨Z2177,(R Z5575 u126 126),Z2177,Z2177⟩,⟨Z2869,Z6336,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3258 u128 128),Z6794,(R u65 Z116 65)⟩,⟨Z1040,(R Z4452 u90 90),Z7693,Z1040⟩,⟨(R u95 Z1602 95),Z5279,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5700 u126 126),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3500,Z7093,(R Z347 u72 72)⟩,⟨(R u95 Z1176 95),(R (R Z4722 u124 124) u126 126),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z1847,Z5377,Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z5779,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z605,Z3683,Z7288,Z605⟩,⟨Z1299,(R Z4990 u90 90),Z1299,Z1299⟩,⟨Z2029,Z5480,Z2029,Z2029⟩,⟨Z2787,(R Z5861 u124 124),Z2787,Z2787⟩⟩,⟨⟨(R Z934 u90 90),Z4054,Z7529,(R Z934 u90 90)⟩,⟨Z1428,Z5196,Z1428,Z1428⟩,⟨(R u107 Z2227 107),(R (R Z5595 u90 90) u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2902 49),Z6430,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R u64 Z3280 64),Z6820,(R u8 Z160 8)⟩,⟨Z1093,(R Z4546 u126 126),Z7759,Z1093⟩,⟨(R u95 Z1619 95),Z5297,(R u95 Z1619 95),(R u95 Z1619 95)⟩,⟨(R u113 Z2506 113),Z5716,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3551,Z7135,(R u8 (R Z376 u6 6) 8)⟩,⟨(R u95 Z1192 95),Z4933,(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z1875,(R Z5395 u126 126),Z1875,Z1875⟩,⟨Z2666,Z5798,Z2666,Z2666⟩⟩,⟨⟨(R u109 Z657 109),Z3756,Z7420,(R u109 Z657 109)⟩,⟨Z1318,Z5007,Z1318,Z1318⟩,⟨(R u8 Z2059 8),Z5502,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2821,Z6008,Z2821,Z2821⟩⟩,⟨⟨Z988,(R Z4115 u126 126),Z7575,Z988⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5219 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2248 43),(R Z5624 u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2965,Z6528,Z2965,Z2965⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40231 ok40231)
