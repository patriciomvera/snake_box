import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s27815 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 199979) (lf 17617721022526) (lf 3589)) (node (lf 31321313929) (lf 6556132301101072) (lf 31321313929) (lf 31321313929)) (node (lf 19172871) (lf 7262024408537146) (lf 19172871) (lf 19172871)) (node (lf 64869095) (lf 17615036634124) (lf 64869095) (lf 64869095))) (node (node (lf 22720877189) (lf 200035) (lf 22720877189) (lf 22720877189)) (node (lf 10703754299201576) (lf 8455815409192990) (lf 10703754299201576) (lf 10703754299201576)) (node (lf 32132931275) (lf 8459669873934412) (lf 32132931275) (lf 32132931275)) (node (lf 66969319) (lf 11427325692948) (lf 66969319) (lf 66969319))) (node (node (lf 38083720) (lf 16518884679696) (lf 38083720) (lf 38083720)) (node (lf 16255315497) (lf 8953894180286494) (lf 16255315497) (lf 16255315497)) (node (lf 6128983214411523140) (lf 32807643244) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 8953906156129462) (lf 8599302482993188) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 15889) (lf 14044996081728) (lf 15889) (lf 15889)) (node (lf 8471211551) (lf 8458016311513132) (lf 8471211551) (lf 8471211551)) (node (lf 114379) (lf 8388192490790920) (lf 114379) (lf 114379)) (node (lf 17347428929) (lf 25529711664) (lf 17347428929) (lf 17347428929)))) (node (node (node (lf 83603) (lf 220471) (lf 9023585662327912) (lf 83603)) (node (lf 8245948021818506) (lf 8949356815739920) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5912387943877872648) (lf 8953897938382906) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 6489413298765205544) (lf 16791473513484) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 44906123) (lf 211313) (lf 44906123) (lf 44906123)) (node (lf 14968341) (lf 7049402587835422) (lf 14968341) (lf 14968341)) (node (lf 13040393801) (lf 8742247048732768) (lf 13040393801) (lf 13040393801)) (node (lf 15194169905) (lf 8175438599843860) (lf 15194169905) (lf 15194169905))) (node (node (lf 55913107) (lf 14182426123294) (lf 55913107) (lf 55913107)) (node (lf 33334586536) (lf 7894103744345128) (lf 33334586536) (lf 33334586536)) (node (lf 60999) (lf 9776431897608) (lf 60999) (lf 60999)) (node (lf 33484559033) (lf 14315959656486) (lf 33484559033) (lf 33484559033))) (node (node (lf 87715) (lf 15420057501768) (lf 87715) (lf 87715)) (node (lf 50165407) (lf 8951422158153772) (lf 50165407) (lf 50165407)) (node (lf 130783) (lf 16374323223564) (lf 130783) (lf 130783)) (node (lf 67494593) (lf 34393348144) (lf 67494593) (lf 67494593)))) (node (node (node (lf 51712645) (lf 214345) (lf 51712645) (lf 51712645)) (node (lf 14645748269) (lf 8950044010512400) (lf 14645748269) (lf 14645748269)) (node (lf 8177645701662856) (lf 8458431312731200) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 8742248285573288) (lf 26335021068) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 21378702983) (lf 213919) (lf 21378702983) (lf 21378702983)) (node (lf 30702101) (lf 7190827272011806) (lf 30702101) (lf 30702101)) (node (lf 28105874121) (lf 55367692) (lf 28105874121) (lf 28105874121)) (node (lf 64349875) (lf 11704335356964) (lf 64349875) (lf 64349875))) (node (node (lf 29205) (lf 13217267744812) (lf 29205) (lf 29205)) (node (lf 25416263323) (lf 8459665042096168) (lf 25416263323) (lf 25416263323)) (node (lf 126615) (lf 11700577260552) (lf 126615) (lf 126615)) (node (lf 128747) (lf 12254912209962) (lf 128747) (lf 128747))) (node (node (lf 10347921624810502) (lf 16522781974624) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 5769115597764849712) (lf 8457467897872438) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 124645) (lf 11704333781004) (lf 124645) (lf 124645)) (node (lf 222127) (lf 16791473543218) (lf 222127) (lf 222127)))) (node (node (node (lf 43851399) (lf 213335) (lf 43851399) (lf 43851399)) (node (lf 62740111) (lf 8739899849088016) (lf 62740111) (lf 62740111)) (node (lf 5984022775292528652) (lf 8458294947518536) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 6561189211801688108) (lf 11701382566926) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 10876100109) (lf 13424763366416) (lf 10876100109) (lf 10876100109)) (node (lf 33200369319) (lf 8458289310373918) (lf 33200369319) (lf 33200369319)) (node (lf 32401363601) (lf 31999188016) (lf 32401363601) (lf 32401363601)) (node (lf 33484557013) (lf 17614231330852) (lf 33484557013) (lf 33484557013))) (node (node (lf 49362068) (lf 15419383005238) (lf 49362068) (lf 49362068)) (node (lf 50690747) (lf 7260785578898476) (lf 50690747) (lf 50690747)) (node (lf 59093705) (lf 7331012052807688) (lf 59093705) (lf 59093705)) (node (lf 6886012574028577854) (lf 23919092784) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 6587436553) (lf 7469963909544976) (lf 6587436553) (lf 6587436553)) (node (lf 11428729413) (lf 8952248134058038) (lf 11428729413) (lf 11428729413)) (node (lf 27576869) (lf 12941557517324) (lf 27576869) (lf 27576869)) (node (lf 218393) (lf 9021517635559480) (lf 218393) (lf 218393))))) (node (node (node (node (lf 34315) (lf 198961) (lf 9023168513626180) (lf 34315)) (node (lf 15967659052168) (lf 7259819748120592) (lf 15967659052168) (lf 15967659052168)) (node (lf 52792967) (lf 8950874281383994) (lf 52792967) (lf 52792967)) (node (lf 62770855) (lf 25517645836) (lf 62770855) (lf 62770855))) (node (node (lf 13763258682500) (lf 201065) (lf 13763258682500) (lf 13763258682500)) (node (lf 91699) (lf 6556134180149278) (lf 91699) (lf 91699)) (node (lf 32132404879) (lf 8953350598484044) (lf 32132404879) (lf 32132404879)) (node (lf 123505) (lf 12664262647828) (lf 123505) (lf 123505))) (node (node (lf 27955371144) (lf 17480957361168) (lf 27955371144) (lf 27955371144)) (node (lf 29225) (lf 7048716735240232) (lf 29225) (lf 29225)) (node (lf 32940337813) (lf 11288257239048) (lf 32940337813) (lf 32940337813)) (node (lf 17345866345) (lf 17614231361572) (lf 17345866345) (lf 17345866345))) (node (node (lf 25443857) (lf 15418975371328) (lf 25443857) (lf 25443857)) (node (lf 11197297584796702) (lf 7473128763594796) (lf 11197297584796702) (lf 11197297584796702)) (node (lf 104091) (lf 9023160460562440) (lf 104091) (lf 104091)) (node (lf 17343758913) (lf 26335021104) (lf 17343758913) (lf 17343758913)))) (node (node (node (lf 3412485) (lf 209815) (lf 3412485) (lf 3412485)) (node (lf 6588487181) (lf 7471888054907920) (lf 6588487181) (lf 6588487181)) (node (lf 28104298121) (lf 7895069038252096) (lf 28104298121) (lf 28104298121)) (node (lf 33481412265) (lf 14318368223244) (lf 33481412265) (lf 33481412265))) (node (node (lf 9432437527680004) (lf 218023) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 30702131) (lf 8738252460682270) (lf 30702131) (lf 30702131)) (node (lf 15187877393) (lf 14527762571272) (lf 15187877393) (lf 15187877393)) (node (lf 6633810031208865840) (lf 13076593146900) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 15895) (lf 16514593382430) (lf 15895) (lf 15895)) (node (lf 8471737907) (lf 7894516061208616) (lf 8471737907) (lf 8471737907)) (node (lf 111315) (lf 6484113215203336) (lf 111315) (lf 111315)) (node (lf 34559341241) (lf 12254897004586) (lf 34559341241) (lf 34559341241))) (node (node (lf 26497573) (lf 15420594372684) (lf 26497573) (lf 26497573)) (node (lf 34275683999) (lf 8742240069410860) (lf 34275683999) (lf 34275683999)) (node (lf 34553049809) (lf 11702186289164) (lf 34553049809) (lf 34553049809)) (node (lf 34559345345) (lf 7331017689952306) (lf 34559345345) (lf 34559345345)))) (node (node (node (lf 13491068014725) (lf 210255) (lf 13491068014725) (lf 13491068014725)) (node (lf 14641547789) (lf 7895062595801104) (lf 14641547789) (lf 14641547789)) (node (lf 20223499) (lf 8458843629594688) (lf 20223499) (lf 20223499)) (node (lf 28628523) (lf 27945639948) (lf 28628523) (lf 28628523))) (node (node (lf 54338191) (lf 215423) (lf 54338191) (lf 54338191)) (node (lf 10844765591980052) (lf 8457464676646942) (lf 10844765591980052) (lf 10844765591980052)) (node (lf 32401366729) (lf 29973569572) (lf 32401366729) (lf 32401366729)) (node (lf 16271074901) (lf 6696735035905060) (lf 16271074901) (lf 16271074901))) (node (node (lf 79387) (lf 15416273426467) (lf 79387) (lf 79387)) (node (lf 25684698795) (lf 8953345766645800) (lf 25684698795) (lf 25684698795)) (node (lf 23374409) (lf 12662652035080) (lf 23374409) (lf 23374409)) (node (lf 67499709) (lf 9020278805920810) (lf 67499709) (lf 67499709))) (node (node (lf 10351222038742022) (lf 17074693664880) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 34544646841) (lf 8739492632498230) (lf 34544646841) (lf 34544646841)) (node (lf 124647) (lf 12941289080844) (lf 124647) (lf 124647)) (node (lf 198925) (lf 8175718309591096) (lf 198925) (lf 198925)))) (node (node (node (lf 6977933276680327) (lf 221527) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 62750351) (lf 8951418400057360) (lf 62750351) (lf 62750351)) (node (lf 28105348805) (lf 8458844703336520) (lf 28105348805) (lf 28105348805)) (node (lf 15195754063) (lf 13488094208014) (lf 15195754063) (lf 15195754063))) (node (node (lf 12853775) (lf 13216054804496) (lf 12853775) (lf 12853775)) (node (lf 6697699689188502) (lf 8458426749328414) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 8459670569719952) (lf 13081418431544) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 31780467) (lf 8597240898675748) (lf 31780467) (lf 31780467))) (node (node (lf 49362068) (lf 17480967322678) (lf 49362068) (lf 49362068)) (node (lf 96955) (lf 7050091661656108) (lf 96955) (lf 96955)) (node (lf 48733) (lf 9019861925654536) (lf 48733) (lf 48733)) (node (lf 34560925375) (lf 13081412923440) (lf 34560925375) (lf 34560925375))) (node (node (lf 6587435529) (lf 8947707548285968) (lf 6587435529) (lf 6587435529)) (node (lf 28642218693) (lf 7050093540704314) (lf 28642218693) (lf 28642218693)) (node (lf 30722597) (lf 17614499761164) (lf 30722597) (lf 30722597)) (node (lf 218399) (lf 16379960416312) (lf 218399) (lf 218399))))) (node (node (node (node (lf 75397) (lf 212277) (lf 8389851421921360) (lf 75397)) (node (lf 14376786475) (lf 8737563386861584) (lf 14376786475) (lf 14376786475)) (node (lf 102985) (lf 7895892866672698) (lf 102985) (lf 102985)) (node (lf 16270021221) (lf 28336140) (lf 16270021221) (lf 16270021221))) (node (node (lf 13766481744516) (lf 199021) (lf 13766481744516) (lf 13766481744516)) (node (lf 30176819) (lf 7259821627168798) (lf 30176819) (lf 30176819)) (node (lf 8389164252632206) (lf 8459670142369870) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 15195757105) (lf 19892559892) (lf 15195757105) (lf 15195757105))) (node (node (lf 40708755) (lf 12528863702046) (lf 40708755) (lf 40708755)) (node (lf 31748649) (lf 7893141671663656) (lf 31748649) (lf 31748649)) (node (lf 16796599297172) (lf 12662652016648) (lf 16796599297172) (lf 16796599297172)) (node (lf 6777925770117427256) (lf 15965226033190) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 49729) (lf 16518487007296) (lf 49729) (lf 49729)) (node (lf 34276212411) (lf 8950872402335788) (lf 34276212411) (lf 34276212411)) (node (lf 25475661) (lf 10189546724364) (lf 25475661) (lf 25475661)) (node (lf 67501793) (lf 27945639984) (lf 67501793) (lf 67501793)))) (node (node (node (lf 5511685) (lf 220481) (lf 5511685) (lf 5511685)) (node (lf 14641550885) (lf 8949631693648912) (lf 14641550885) (lf 14641550885)) (node (lf 31325522569) (lf 7262025213843520) (lf 31325522569) (lf 31325522569)) (node (lf 33483510473) (lf 16792278822924) (lf 33483510473) (lf 33483510473))) (node (node (lf 10611335695) (lf 213369) (lf 10611335695) (lf 10611335695)) (node (lf 16020005) (lf 7190414955148318) (lf 16020005) (lf 16020005)) (node (lf 15192072781) (lf 28362950668) (lf 15192072781) (lf 15192072781)) (node (lf 17624595026128) (lf 15962811191316) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 48049811) (lf 17480961031198) (lf 48049811) (lf 48049811)) (node (lf 5658706694147429402) (lf 7191378370007080) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 111255) (lf 11288260397064) (lf 111255) (lf 111255)) (node (lf 9024343486083256) (lf 13491852304426) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 30781297317) (lf 14596229081166) (lf 30781297317) (lf 30781297317)) (node (lf 8740698673) (lf 7894105623393334) (lf 8740698673) (lf 8740698673)) (node (lf 34418834640) (lf 13488899500044) (lf 34418834640) (lf 34418834640)) (node (lf 199555) (lf 9019867562799154) (lf 199555) (lf 199555)))) (node (node (node (lf 18616839) (lf 218447) (lf 18616839) (lf 18616839)) (node (lf 49371818) (lf 7262018771392528) (lf 49371818) (lf 49371818)) (node (lf 8247326714725514) (lf 8741143242129472) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62772939) (lf 17623358165004) (lf 62772939) (lf 62772939))) (node (node (lf 27824823943) (lf 209281) (lf 27824823943) (lf 27824823943)) (node (lf 5588619561984091158) (lf 7261745772531742) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 32401366673) (lf 29975142442) (lf 32401366673) (lf 32401366673)) (node (lf 31779429) (lf 12666410131492) (lf 31779429) (lf 31779429))) (node (node (lf 81563) (lf 16515802652716) (lf 81563) (lf 81563)) (node (lf 8809175004828826) (lf 7260510700989484) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 31769177) (lf 18281947144) (lf 31769177) (lf 31769177)) (node (lf 34425399484) (lf 8389846321647658) (lf 34425399484) (lf 34425399484))) (node (node (lf 24606232199) (lf 5921851526102032) (lf 24606232199) (lf 24606232199)) (node (lf 34410428600) (lf 8950873744513078) (lf 34410428600) (lf 34410428600)) (node (lf 120483) (lf 22040037388) (lf 120483) (lf 120483)) (node (lf 200975) (lf 7331430812122168) (lf 200975) (lf 200975)))) (node (node (node (lf 10756617) (lf 207763) (lf 10756617) (lf 10756617)) (node (lf 31993711758) (lf 8742236311314448) (lf 31993711758) (lf 31993711758)) (node (lf 53843140) (lf 8953350061613128) (lf 53843140) (lf 53843140)) (node (lf 34288819947) (lf 13488104704014) (lf 34288819947) (lf 34288819947))) (node (node (lf 10876099081) (lf 13770105589776) (lf 10876099081) (lf 10876099081)) (node (lf 8668436843023510) (lf 8458839066191902) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 42563) (lf 29978843192) (lf 42563) (lf 42563)) (node (lf 65400563) (lf 8175440747327524) (lf 65400563) (lf 65400563))) (node (node (lf 16530959) (lf 14044994508858) (lf 16530959) (lf 16530959)) (node (lf 96941) (lf 7894516598079532) (lf 96941) (lf 96941)) (node (lf 47643) (lf 13074982534152) (lf 47643) (lf 47643)) (node (lf 9024755801373886) (lf 16379960389680) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 14105727497) (lf 7048438636105744) (lf 14105727497) (lf 14105727497)) (node (lf 8036632798268098) (lf 7894518477127738) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64342725) (lf 12942094390284) (lf 64342725) (lf 64342725)) (node (lf 202021) (lf 9020281221839932) (lf 202021) (lf 202021))))) (node (node (node (node (lf 83591) (lf 213303) (lf 9023582441102416) (lf 83591)) (node (lf 5372024290913567754) (lf 7471613176998928) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 10890807817) (lf 8741142436823098) (lf 10890807817) (lf 10890807817)) (node (lf 15194165801) (lf 12668289180684) (lf 15194165801) (lf 15194165801))) (node (node (lf 11279883) (lf 209261) (lf 11279883) (lf 11279883)) (node (lf 16655124874386) (lf 8737565265909790) (lf 16655124874386) (lf 16655124874386)) (node (lf 10892384841) (lf 8952252160589908) (lf 10892384841) (lf 10892384841)) (node (lf 17343765097) (lf 12251959419924) (lf 17343765097) (lf 17343765097))) (node (node (lf 76309) (lf 13426109218846) (lf 76309) (lf 76309)) (node (lf 33470902953) (lf 6767928951204904) (lf 33470902953) (lf 33470902953)) (node (lf 61017) (lf 18281928712) (lf 61017) (lf 61017)) (node (lf 33485089465) (lf 8597241167111206) (lf 33485089465) (lf 33485089465))) (node (node (lf 22051) (lf 17480549957667) (lf 22051) (lf 22051)) (node (lf 50691743) (lf 8951009841290284) (lf 50691743) (lf 50691743)) (node (lf 65119) (lf 12938336279564) (lf 65119) (lf 65119)) (node (lf 67498737) (lf 16798721298480) (lf 67498737) (lf 67498737)))) (node (node (node (lf 18098693) (lf 202053) (lf 18098693) (lf 18098693)) (node (lf 8200149541) (lf 7472300371771408) (lf 8200149541) (lf 8200149541)) (node (lf 7614145052117128) (lf 8739768852584512) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8742248285587656) (lf 25261275148) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 9505142734590982) (lf 219513) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 30700069) (lf 8457052359783454) (lf 30700069) (lf 30700069)) (node (lf 13040390673) (lf 58482700) (lf 13040390673) (lf 13040390673)) (node (lf 34423034064) (lf 17612083877908) (lf 34423034064) (lf 34423034064))) (node (node (lf 12528190825606) (lf 14182428744744) (lf 12528190825606) (lf 12528190825606)) (node (lf 5660817893911712794) (lf 8458290652551208) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 126687) (lf 11288276125704) (lf 126687) (lf 126687)) (node (lf 128635) (lf 16378081337386) (lf 128635) (lf 128635))) (node (node (lf 8033879178167428) (lf 17482447125582) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8740172337) (lf 7050093003833398) (lf 8740172337) (lf 8740172337)) (node (lf 54887) (lf 16375128533004) (lf 54887) (lf 54887)) (node (lf 206083) (lf 14317570269234) (lf 206083) (lf 206083)))) (node (node (node (lf 37556871) (lf 217429) (lf 37556871) (lf 37556871)) (node (lf 44912271) (lf 8739762410133520) (lf 44912271) (lf 44912271)) (node (lf 14651005453) (lf 8953898743689280) (lf 14651005453) (lf 14651005453)) (node (lf 15195228749) (lf 16799526607884) (lf 15195228749) (lf 15195228749))) (node (node (lf 74257) (lf 13421542128656) (lf 74257) (lf 74257)) (node (lf 25684176551) (lf 8739489411272734) (lf 25684176551) (lf 25684176551)) (node (lf 30253882001) (lf 28371355696) (lf 30253882001) (lf 30253882001)) (node (lf 33484564181) (lf 15964957597732) (lf 33484564181) (lf 33484564181))) (node (node (lf 41760403) (lf 13425310200886) (lf 41760403) (lf 41760403)) (node (lf 16021037) (lf 8738254339730476) (lf 16021037) (lf 16021037)) (node (lf 62041) (lf 7330599735944200) (lf 62041) (lf 62041)) (node (lf 130687) (lf 12668289180720) (lf 130687) (lf 130687))) (node (node (lf 6587436581) (lf 6766276462525456) (lf 6587436581) (lf 6587436581)) (node (lf 101059) (lf 8458842287417398) (lf 101059) (lf 101059)) (node (lf 117349) (lf 11704602217484) (lf 117349) (lf 117349)) (node (lf 211225) (lf 8176268065409080) (lf 211225) (lf 211225)))) (node (node (node (lf 4758337232222555140) (lf 217441) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 15179471377) (lf 6555859302240286) (lf 15179471377) (lf 15179471377)) (node (lf 6020121941324106766) (lf 7895895282591820) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288819919) (lf 7329639273875476) (lf 34288819919) (lf 34288819919))) (node (node (lf 12853769) (lf 15415078076432) (lf 12853769) (lf 12853769)) (node (lf 31748663) (lf 8741138678726686) (lf 31748663) (lf 31748663)) (node (lf 124627) (lf 31193880680) (lf 124627) (lf 124627)) (node (lf 66973427) (lf 12941301676068) (lf 66973427) (lf 66973427))) (node (node (lf 15281266963606) (lf 16518895689786) (lf 15281266963606) (lf 15281266963606)) (node (lf 17062723131) (lf 7191378906877996) (lf 17062723131) (lf 17062723131)) (node (lf 63051) (lf 8387367857063944) (lf 63051) (lf 63051)) (node (lf 17347441249) (lf 14318905096240) (lf 17347441249) (lf 17347441249))) (node (node (lf 31321313959) (lf 7892863572529168) (lf 31321313959) (lf 31321313959)) (node (lf 8036632797480068) (lf 7191380785926202) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27577895) (lf 15965762901004) (lf 27577895) (lf 27577895)) (node (lf 207143) (lf 13494547155006) (lf 207143) (lf 207143)))))) (node (node (node (node (node (lf 5637) (lf 203051) (lf 8177094309748804) (lf 5637)) (node (lf 12667110115464) (lf 6767238535206928) (lf 12667110115464) (lf 12667110115464)) (node (lf 20745735) (lf 7895343110854714) (lf 20745735) (lf 20745735)) (node (lf 61198023) (lf 23903887372) (lf 61198023) (lf 61198023))) (node (node (lf 27015844485) (lf 202083) (lf 27015844485) (lf 27015844485)) (node (lf 10703752284622864) (lf 8737290388000798) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 28105873039) (lf 8741144852742220) (lf 28105873039) (lf 28105873039)) (node (lf 62770895) (lf 11702187873300) (lf 62770895) (lf 62770895))) (node (node (lf 27955371144) (lf 17061789074960) (lf 27955371144) (lf 27955371144)) (node (lf 31748663) (lf 6415398032922664) (lf 31748663) (lf 31748663)) (node (lf 6128138514200037396) (lf 17624188387438) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 127609) (lf 15964958674980) (lf 127609) (lf 127609))) (node (node (lf 33311) (lf 14182435036224) (lf 33311) (lf 33311)) (node (lf 17062196791) (lf 8739491290320940) (lf 17062196791) (lf 17062196791)) (node (lf 114331) (lf 8599298724896776) (lf 114331) (lf 114331)) (node (lf 17345864289) (lf 16793084132400) (lf 17345864289) (lf 17345864289)))) (node (node (node (lf 99987) (lf 212283) (lf 17624968783980) (lf 99987)) (node (lf 88621) (lf 6768200607888400) (lf 88621) (lf 88621)) (node (lf 5912387943877871624) (lf 7191381591232576) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 6489413298764681256) (lf 17616110380044) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 53302923) (lf 213361) (lf 53302923) (lf 53302923)) (node (lf 30700083) (lf 7471615056047134) (lf 30700083) (lf 30700083)) (node (lf 15187877449) (lf 8953353282838624) (lf 15187877449) (lf 15187877449)) (node (lf 6633810031209926736) (lf 12664276283412) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 55913093) (lf 14594742986782) (lf 55913093) (lf 55913093)) (node (lf 17068248624296) (lf 8949634914874408) (lf 17068248624296) (lf 17068248624296)) (node (lf 36375) (lf 7328125834763272) (lf 36375) (lf 36375)) (node (lf 33484550841) (lf 15965227110438) (lf 33484550841) (lf 33484550841))) (node (node (lf 91811) (lf 16519569137736) (lf 91811) (lf 91811)) (node (lf 66944699) (lf 8459665578967084) (lf 66944699) (lf 66944699)) (node (lf 114335) (lf 16786641656844) (lf 114335) (lf 114335)) (node (lf 67486401) (lf 17624968783920) (lf 67486401) (lf 67486401)))) (node (node (node (lf 43330181) (lf 216393) (lf 43330181) (lf 43330181)) (node (lf 14642600461) (lf 7191375148781584) (lf 14642600461) (lf 14642600461)) (node (lf 104011) (lf 8739906291539008) (lf 104011) (lf 104011)) (node (lf 8742248285049000) (lf 16381571008524) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 38084231) (lf 210303) (lf 38084231) (lf 38084231)) (node (lf 30689813) (lf 7261196016713758) (lf 30689813) (lf 30689813)) (node (lf 30253883085) (lf 58513420) (lf 30253883085) (lf 30253883085)) (node (lf 64874163) (lf 6274522567693348) (lf 64874163) (lf 64874163))) (node (node (lf 14952969) (lf 13426112888876) (lf 14952969) (lf 14952969)) (node (lf 33738290867) (lf 8741140020903976) (lf 33738290867) (lf 33738290867)) (node (lf 8670640303869078) (lf 7330049980126216) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 128699) (lf 12667229073450) (lf 128699) (lf 128699))) (node (node (lf 10351222039006754) (lf 16522790363232) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 25954187961) (lf 8738942876680246) (lf 25954187961) (lf 25954187961)) (node (lf 117443) (lf 22024308748) (lf 117443) (lf 117443)) (node (lf 198921) (lf 17616110409778) (lf 198921) (lf 198921)))) (node (node (node (lf 52240007) (lf 214359) (lf 52240007) (lf 52240007)) (node (lf 50155151) (lf 7895887229528080) (lf 50155151) (lf 50155151)) (node (lf 5984585725245949964) (lf 7895482428857416) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 12814822677714988) (lf 11701398295566) (lf 12814822677714988) (lf 12814822677714988))) (node (node (lf 4464137) (lf 12801167619088) (lf 4464137) (lf 4464137)) (node (lf 25683650215) (lf 8739764289181726) (lf 25683650215) (lf 25683650215)) (node (lf 32405562001) (lf 34415116336) (lf 32405562001) (lf 32405562001)) (node (lf 64342741) (lf 6486178557617188) (lf 64342741) (lf 64342741))) (node (node (lf 78996) (lf 16517144830006) (lf 78996) (lf 78996)) (node (lf 50690747) (lf 7894104281216044) (lf 50690747) (lf 50690747)) (node (lf 65389273) (lf 8175436989231112) (lf 65389273) (lf 65389273)) (node (lf 6886012574026480702) (lf 16379155080240) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 14105727527) (lf 7892176377756688) (lf 14105727527) (lf 14105727527)) (node (lf 5840188786643076100) (lf 8742241411588150) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30726757) (lf 22308473868) (lf 30726757) (lf 30726757)) (node (lf 220441) (lf 15967643029560) (lf 220441) (lf 220441))))) (node (node (node (node (lf 4650039322884967428) (lf 201009) (lf 16381571029060) (lf 4650039322884967428)) (node (lf 15967659051144) (lf 7470925982226448) (lf 15967659051144) (lf 15967659051144)) (node (lf 60661447) (lf 7473268081597498) (lf 60661447) (lf 60661447)) (node (lf 119401) (lf 26324525068) (lf 119401) (lf 119401))) (node (node (lf 7048438653193348) (lf 207209) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 15494707) (lf 6767240414255134) (lf 15494707) (lf 15494707)) (node (lf 32132402831) (lf 8953900354302028) (lf 32132402831) (lf 32132402831)) (node (lf 15195757161) (lf 13488899514388) (lf 15195757161) (lf 15195757161))) (node (node (lf 54600328) (lf 13422887981086) (lf 54600328) (lf 54600328)) (node (lf 31748649) (lf 7189454224644136) (lf 31748649) (lf 31748649)) (node (lf 32939281045) (lf 11700575672328) (lf 32939281045) (lf 32939281045)) (node (lf 17345860153) (lf 9023988852385828) (lf 17345860153) (lf 17345860153))) (node (node (lf 25461279) (lf 15418957792832) (lf 25461279) (lf 25461279)) (node (lf 11197297584794654) (lf 7895341231806508) (lf 11197297584794654) (lf 11197297584794654)) (node (lf 128667) (lf 16373517965320) (lf 128667) (lf 128667)) (node (lf 13519679830147136) (lf 16381571008560) (lf 13519679830147136) (lf 13519679830147136)))) (node (node (node (lf 5509637) (lf 211265) (lf 5509637) (lf 5509637)) (node (lf 14642600491) (lf 7894100523119632) (lf 14642600491) (lf 14642600491)) (node (lf 31327621829) (lf 8458018995867712) (lf 31327621829) (lf 31327621829)) (node (lf 33483510501) (lf 15967641956364) (lf 33483510501) (lf 33483510501))) (node (node (lf 9434636550935556) (lf 219505) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 13388309) (lf 8949358694788126) (lf 13388309) (lf 13388309)) (node (lf 13040392777) (lf 15352396292104) (lf 13040392777) (lf 13040392777)) (node (lf 6633810030940430384) (lf 13488910010388) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 28183) (lf 16518888349726) (lf 28183) (lf 28183)) (node (lf 8202774059) (lf 8457466018824232) (lf 8202774059) (lf 8202774059)) (node (lf 114393) (lf 7328538151626760) (lf 114393) (lf 114393)) (node (lf 33481405113) (lf 12667215437866) (lf 33481405113) (lf 33481405113))) (node (node (lf 11815429) (lf 16520106008652) (lf 11815429) (lf 11815429)) (node (lf 66944671) (lf 8953346303516716) (lf 66944671) (lf 66944671)) (node (lf 17622443339984) (lf 19876816908) (lf 17622443339984) (lf 17622443339984)) (node (lf 34557248193) (lf 8175442626375730) (lf 34557248193) (lf 34557248193)))) (node (node (node (lf 69127) (lf 213327) (lf 69127) (lf 69127)) (node (lf 14645746189) (lf 8458012553416720) (lf 14645746189) (lf 14645746189)) (node (lf 28089931) (lf 8740318608402496) (lf 28089931) (lf 28089931)) (node (lf 29152811) (lf 17620136927244) (lf 29152811) (lf 29152811))) (node (node (lf 41754251) (lf 217471) (lf 41754251) (lf 41754251)) (node (lf 10844766130423828) (lf 8738939655454750) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 28105872017) (lf 15352403632164) (lf 28105872017) (lf 28105872017)) (node (lf 31779443) (lf 11704351085604) (lf 31779443) (lf 31779443))) (node (node (lf 15482395) (lf 15416291016748) (lf 15482395) (lf 15482395)) (node (lf 25145726619) (lf 6767929488075820) (lf 25145726619) (lf 25145726619)) (node (lf 31765077) (lf 13074970468360) (lf 31765077) (lf 31765077)) (node (lf 65923773) (lf 13491862800426) (lf 65923773) (lf 65923773))) (node (node (lf 48059047) (lf 17487010528368) (lf 48059047) (lf 48059047)) (node (lf 25953925304) (lf 7895342573983798) (lf 25953925304) (lf 25953925304)) (node (lf 118467) (lf 13078728558604) (lf 118467) (lf 118467)) (node (lf 199949) (lf 12943986030648) (lf 199949) (lf 199949)))) (node (node (node (lf 70153) (lf 210267) (lf 70153) (lf 70153)) (node (lf 25546017934) (lf 8459661820870672) (lf 25546017934) (lf 25546017934)) (node (lf 27971130564) (lf 8740319682144328) (lf 27971130564) (lf 27971130564)) (node (lf 17075330639) (lf 14312731074574) (lf 17075330639) (lf 17075330639))) (node (node (lf 10884489743) (lf 13213484482576) (lf 10884489743) (lf 10884489743)) (node (lf 8668436978558118) (lf 8739901728136222) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 8459670569717904) (lf 15352408875064) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 33354359) (lf 9019453366887460) (lf 33354359) (lf 33354359))) (node (node (lf 96404) (lf 13426116558906) (lf 96404) (lf 96404)) (node (lf 50690733) (lf 7190829151060012) (lf 50690733) (lf 50690733)) (node (lf 47699) (lf 7331286930716680) (lf 47699) (lf 47699)) (node (lf 9024756340350174) (lf 14318368223280) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 14105727525) (lf 6063276210278416) (lf 14105727525) (lf 14105727525)) (node (lf 30791799493) (lf 7190831030108218) (lf 30791799493) (lf 30791799493)) (node (lf 64344805) (lf 22829618188) (lf 64344805) (lf 64344805)) (node (lf 220447) (lf 16792278849592) (lf 220447) (lf 220447))))) (node (node (node (node (lf 99973) (lf 219445) (lf 8600957656027216) (lf 99973)) (node (lf 10488934528992266) (lf 8948669620967440) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 14112034373) (lf 8458842824288314) (lf 14112034373) (lf 14112034373)) (node (lf 16267921993) (lf 31972679692) (lf 16267921993) (lf 16267921993))) (node (node (lf 71179) (lf 200045) (lf 71179) (lf 71179)) (node (lf 12806297306258) (lf 7470927861274654) (lf 12806297306258) (lf 12806297306258)) (node (lf 8389164252630158) (lf 8953900622737486) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17343766121) (lf 16375128547348) (lf 17343766121) (lf 17343766121))) (node (node (lf 47000211) (lf 13424767036446) (lf 47000211) (lf 47000211)) (node (lf 25952612009) (lf 8456091629279272) (lf 25952612009) (lf 25952612009)) (node (lf 16796195850388) (lf 13074970449928) (lf 16796195850388) (lf 16796195850388)) (node (lf 6777679273082794040) (lf 22308479014) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 25461265) (lf 16518473614912) (lf 25461265) (lf 25461265)) (node (lf 50691767) (lf 7473266202549292) (lf 50691767) (lf 50691767)) (node (lf 24422989) (lf 11289062546444) (lf 24422989) (lf 24422989)) (node (lf 67501761) (lf 17620136927280) (lf 67501761) (lf 67501761)))) (node (node (node (lf 9705989) (lf 222127) (lf 9705989) (lf 9705989)) (node (lf 8199099917) (lf 7050087903559696) (lf 8199099917) (lf 8199099917)) (node (lf 31329723081) (lf 7473131447949376) (lf 31329723081) (lf 31329723081)) (node (lf 33483510441) (lf 17616915689484) (lf 33483510441) (lf 33483510441))) (node (node (lf 10611334667) (lf 214393) (lf 10611334667) (lf 10611334667)) (node (lf 16019989) (lf 7260783699850270) (lf 16019989) (lf 16019989)) (node (lf 13040392721) (lf 29973563404) (lf 13040392721) (lf 13040392721)) (node (lf 34423037160) (lf 8389843368857620) (lf 34423037160) (lf 34423037160))) (node (node (lf 41758343) (lf 13423427475496) (lf 41758343) (lf 41758343)) (node (lf 5660817894048293930) (lf 7261747114709032) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 126675) (lf 6485212726839304) (lf 126675) (lf 126675)) (node (lf 8777846451450040) (lf 14316489170986) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 30780246661) (lf 15420862808142) (lf 30780246661) (lf 30780246661)) (node (lf 8740696625) (lf 8457055581008950) (lf 8740696625) (lf 8740696625)) (node (lf 17622443339984) (lf 14313536366604) (lf 17622443339984) (lf 17622443339984)) (node (lf 199939) (lf 9020142440708146) (lf 199939) (lf 199939)))) (node (node (node (lf 10231303) (lf 203089) (lf 10231303) (lf 10231303)) (node (lf 25278370980) (lf 7473125005498384) (lf 25278370980) (lf 25278370980)) (node (lf 105037) (lf 8952249476235328) (lf 105037) (lf 105037)) (node (lf 62772907) (lf 31972710412) (lf 62772907) (lf 62772907))) (node (node (lf 54337159) (lf 26222821411) (lf 54337159) (lf 54337159)) (node (lf 5588619561984085014) (lf 7472852006637598) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 30253882057) (lf 23912539184) (lf 30253882057) (lf 30253882057)) (node (lf 31779413) (lf 12941289087012) (lf 31779413) (lf 31779413))) (node (node (lf 79507) (lf 16518892019756) (lf 79507) (lf 79507)) (node (lf 96829) (lf 7471616935095340) (lf 96829) (lf 96829)) (node (lf 49753) (lf 16373517934600) (lf 49753) (lf 49753)) (node (lf 67237052) (lf 16378081368106) (lf 67237052) (lf 67237052))) (node (node (lf 48057991) (lf 6062589015505936) (lf 48057991) (lf 48057991)) (node (lf 99907) (lf 8458429970553910) (lf 99907) (lf 99907)) (node (lf 124611) (lf 16377276024844) (lf 124611) (lf 124611)) (node (lf 203023) (lf 8175855748545592) (lf 203023) (lf 203023)))) (node (node (node (lf 19145225) (lf 211297) (lf 19145225) (lf 19145225)) (node (lf 8737020457) (lf 8953342545420304) (lf 8737020457) (lf 8737020457)) (node (lf 54631108) (lf 8953899817431112) (lf 54631108) (lf 54631108)) (node (lf 63299307) (lf 14312738430990) (lf 63299307) (lf 63299307))) (node (node (lf 12853773) (lf 14038120564240) (lf 12853773) (lf 12853773)) (node (lf 94777) (lf 8740314044999710) (lf 94777) (lf 94777)) (node (lf 42515) (lf 17622164897848) (lf 42515) (lf 42515)) (node (lf 66974455) (lf 12666423767076) (lf 66974455) (lf 66974455))) (node (node (lf 5155429569463331854) (lf 14182433463354) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 97855) (lf 8457466555695148) (lf 97855) (lf 97855)) (node (lf 42571) (lf 7331836686534664) (lf 42571) (lf 42571)) (node (lf 8989227831901374) (lf 16792278822960) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 5335924988247821320) (lf 7189176125509648) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 7473132551373956) (lf 8457468434743354) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64342693) (lf 13079533868044) (lf 64342693) (lf 64342693)) (node (lf 197927) (lf 14318912446524) (lf 197927) (lf 197927))))) (node (node (node (node (lf 99975) (lf 214327) (lf 16386402867304) (lf 99975)) (node (lf 49109675) (lf 7893825645210640) (lf 49109675) (lf 49109675)) (node (lf 14112033289) (lf 8952248670928954) (lf 14112033289) (lf 14112033289)) (node (lf 16267907625) (lf 13492926047244) (lf 16267907625) (lf 16267907625))) (node (node (lf 40705675) (lf 201071) (lf 40705675) (lf 40705675)) (node (lf 8527424342803602) (lf 8948671500015646) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 13040393805) (lf 8742245438120020) (lf 13040393805) (lf 13040393805)) (node (lf 15195230769) (lf 9019451219403796) (lf 15195230769) (lf 15195230769))) (node (node (lf 22293011) (lf 13765814292510) (lf 22293011) (lf 22293011)) (node (lf 25818393768) (lf 8456778824051752) (lf 25818393768) (lf 25818393768)) (node (lf 45591) (lf 16373517916168) (lf 45591) (lf 45591)) (node (lf 34559356649) (lf 9019865952186406) (lf 34559356649) (lf 34559356649))) (node (node (lf 26147) (lf 17480549959232) (lf 26147) (lf 26147)) (node (lf 66945727) (lf 7895890987624492) (lf 66945727) (lf 66945727)) (node (lf 48671) (lf 13488094190604) (lf 48671) (lf 48671)) (node (lf 67498721) (lf 17623358165040) (lf 67498721) (lf 67498721)))) (node (node (node (lf 18106885) (lf 206151) (lf 18106885) (lf 18106885)) (node (lf 6588484109) (lf 7894512839983120) (lf 6588484109) (lf 6588484109)) (node (lf 8177095005538440) (lf 8950875086690368) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 8742248285587624) (lf 17617452562444) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 9505144613903878) (lf 221561) (lf 9505144613903878) (lf 9505144613903878)) (node (lf 30700053) (lf 8738527338591262) (lf 30700053) (lf 30700053)) (node (lf 15187874321) (lf 29978816524) (lf 15187874321) (lf 15187874321)) (node (lf 124531) (lf 11429457447972) (lf 124531) (lf 124531))) (node (node (lf 11785) (lf 15419379335208) (lf 11785) (lf 11785)) (node (lf 25685227187) (lf 7895890450753576) (lf 25685227187) (lf 25685227187)) (node (lf 114327) (lf 11425699351560) (lf 114327) (lf 114327)) (node (lf 33355323) (lf 16790399770666) (lf 33355323) (lf 33355323))) (node (node (lf 15690632610948) (lf 15421668114516) (lf 15690632610948) (lf 15690632610948)) (node (lf 17070641) (lf 7190830493237302) (lf 17070641) (lf 17070641)) (node (lf 6381115388755739682) (lf 16787446966284) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 209815) (lf 15966837723186) (lf 209815) (lf 209815)))) (node (node (node (lf 39654023) (lf 218453) (lf 39654023) (lf 39654023)) (node (lf 62740135) (lf 8950868644239376) (lf 62740135) (lf 62740135)) (node (lf 14649952781) (lf 7262026287585352) (lf 14649952781) (lf 14649952781)) (node (lf 15195216429) (lf 17624968783884) (lf 15195216429) (lf 15195216429))) (node (node (lf 2285640201) (lf 11839088903696) (lf 2285640201) (lf 2285640201)) (node (lf 25684176535) (lf 8950595645378590) (lf 25684176535) (lf 25684176535)) (node (lf 32401365649) (lf 29981968432) (lf 32401365649) (lf 32401365649)) (node (lf 64349909) (lf 22040043556) (lf 64349909) (lf 64349909))) (node (node (lf 41760395) (lf 13426115510326) (lf 41760395) (lf 41760395)) (node (lf 17070637) (lf 8949360573836332) (lf 17070637) (lf 17070637)) (node (lf 59093717) (lf 12250348807176) (lf 59093717) (lf 59093717)) (node (lf 17347440239) (lf 13080607614000) (lf 17347440239) (lf 17347440239))) (node (node (lf 7661178405) (lf 7047751441333264) (lf 7661178405) (lf 7661178405)) (node (lf 102083) (lf 8951423500331062) (lf 102083) (lf 102083)) (node (lf 28627557) (lf 22292745228) (lf 28627557) (lf 28627557)) (node (lf 213273) (lf 9020693001832504) (lf 213273) (lf 213273)))) (node (node (node (lf 22720877191) (lf 218465) (lf 22720877191) (lf 22720877191)) (node (lf 15183667753) (lf 6766965536346142) (lf 15183667753) (lf 15183667753)) (node (lf 6020685853485732878) (lf 8458845240207436) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 66970351) (lf 11289886738452) (lf 66970351) (lf 66970351))) (node (node (lf 21242377) (lf 15412515341840) (lf 21242377) (lf 21242377)) (node (lf 17068599) (lf 8952244912832542) (lf 17068599) (lf 17068599)) (node (lf 108179) (lf 31197026408) (lf 108179) (lf 108179)) (node (lf 64874167) (lf 9020140561659940) (lf 64874167) (lf 64874167))) (node (node (lf 15281266963598) (lf 17068651507770) (lf 15281266963598) (lf 15281266963598)) (node (lf 8740695583) (lf 7261747651579948) (lf 8740695583) (lf 8740695583)) (node (lf 38427) (lf 9020686559381512) (lf 38427) (lf 38427)) (node (lf 17347441217) (lf 25261275184) (lf 17347441217) (lf 17347441217))) (node (node (lf 24874666633) (lf 8455813530144784) (lf 24874666633) (lf 24874666633)) (node (lf 101959) (lf 7472855764734010) (lf 101959) (lf 101959)) (node (lf 29150791) (lf 22845346828) (lf 29150791) (lf 29150791)) (node (lf 208167) (lf 15968448335934) (lf 208167) (lf 208167)))))) (node (node (node (node (node (lf 5639) (lf 207147) (lf 14319986188356) (lf 5639)) (node (lf 15967659052196) (lf 7048713514014736) (lf 15967659052196) (lf 15967659052196)) (node (lf 5876288089845695494) (lf 8458293068470330) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 61197991) (lf 24710766604) (lf 61197991) (lf 61197991))) (node (node (lf 27022140041) (lf 207203) (lf 27022140041) (lf 27022140041)) (node (lf 10703754299201552) (lf 8948396622106654) (lf 10703754299201552) (lf 10703754299201552)) (node (lf 32132931271) (lf 8952251086848076) (lf 32132931271) (lf 32132931271)) (node (lf 66969295) (lf 11702203601940) (lf 66969295) (lf 66969295))) (node (node (lf 27955371144) (lf 17068640497680) (lf 27955371144) (lf 27955371144)) (node (lf 33337) (lf 6556135522326568) (lf 33337) (lf 33337)) (node (lf 6128983214411523092) (lf 9776422983688) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17345867381) (lf 16377276061732) (lf 17345867381) (lf 17345867381))) (node (node (lf 49695) (lf 14594751899712) (lf 49695) (lf 49695)) (node (lf 17062196767) (lf 8950597524426796) (lf 17062196767) (lf 17062196767)) (node (lf 108187) (lf 9021511193108488) (lf 108187) (lf 108187)) (node (lf 17345864257) (lf 17617720998960) (lf 17345864257) (lf 17345864257)))) (node (node (node (lf 6836920372497540) (lf 199997) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6588487205) (lf 7049675586696208) (lf 6588487205) (lf 6588487205)) (node (lf 31325523653) (lf 7261750335934528) (lf 31325523653) (lf 31325523653)) (node (lf 33483510503) (lf 12943973445644) (lf 33483510503) (lf 33483510503))) (node (node (lf 10339228171) (lf 215409) (lf 10339228171) (lf 10339228171)) (node (lf 16016933) (lf 7893827524258846) (lf 16016933) (lf 16016933)) (node (lf 10892382737) (lf 8953903038656608) (lf 10892382737) (lf 10892382737)) (node (lf 6633282059200667696) (lf 9019863536267284) (lf 6633282059200667696) (lf 6633282059200667696))) (node (node (lf 28493292676) (lf 15415081746462) (lf 28493292676) (lf 28493292676)) (node (lf 33336423080) (lf 7050091124785192) (lf 33336423080) (lf 33336423080)) (node (lf 60951) (lf 9776447626248) (lf 60951) (lf 60951)) (node (lf 34559349465) (lf 16789862930470) (lf 34559349465) (lf 34559349465))) (node (node (lf 84517) (lf 17069324955720) (lf 84517) (lf 84517)) (node (lf 50163359) (lf 8741140557774892) (lf 50163359) (lf 50163359)) (node (lf 115297) (lf 11289867855884) (lf 115297) (lf 115297)) (node (lf 34559353569) (lf 6627330242932786) (lf 34559353569) (lf 34559353569)))) (node (node (node (lf 51718789) (lf 212301) (lf 51718789) (lf 51718789)) (node (lf 8199096845) (lf 7261743893483536) (lf 8199096845) (lf 8199096845)) (node (lf 20748875) (lf 8951012525644864) (lf 20748875) (lf 20748875)) (node (lf 120427) (lf 16793889441804) (lf 120427) (lf 120427))) (node (node (lf 41755279) (lf 211867) (lf 41755279) (lf 41755279)) (node (lf 10840917301282836) (lf 7472302250819614) (lf 10840917301282836) (lf 10840917301282836)) (node (lf 28105874065) (lf 29969375252) (lf 28105874065) (lf 28105874065)) (node (lf 65922739) (lf 6485628801799204) (lf 65922739) (lf 65922739))) (node (node (lf 29193) (lf 14041878648867) (lf 29193) (lf 29193)) (node (lf 25416259227) (lf 8952246255009832) (lf 25416259227) (lf 25416259227)) (node (lf 111193) (lf 11700592989192) (lf 111193) (lf 111193)) (node (lf 66975419) (lf 12942106982442) (lf 66975419) (lf 66975419))) (node (node (lf 10351220159693830) (lf 17072546181216) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 34544647869) (lf 8950049110786102) (lf 34544647869) (lf 34544647869)) (node (lf 117411) (lf 12254091692044) (lf 117411) (lf 117411)) (node (lf 200969) (lf 9023990731434034) (lf 200969) (lf 200969)))) (node (node (node (lf 43855495) (lf 217431) (lf 43855495) (lf 43855495)) (node (lf 62750375) (lf 8458837187143696) (lf 62750375) (lf 62750375)) (node (lf 5984586550283113484) (lf 8458432386473032) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 122479) (lf 12663457341454) (lf 122479) (lf 122479))) (node (node (lf 6581132809) (lf 13425300239376) (lf 6581132809) (lf 6581132809)) (node (lf 25683650199) (lf 8950870523287582) (lf 25683650199) (lf 25683650199)) (node (lf 8459670569720008) (lf 28366657586) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 17075377129684) (lf 6626916047021092) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 49362068) (lf 16518894641206) (lf 49362068) (lf 49362068)) (node (lf 49641133) (lf 8457054238831660) (lf 49641133) (lf 49641133)) (node (lf 65385161) (lf 12662665670664) (lf 65385161) (lf 65385161)) (node (lf 6886012573489609790) (lf 16791473513520) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 14103629321) (lf 8455126335372304) (lf 14103629321) (lf 14103629321)) (node (lf 5840189336398889988) (lf 8953347645694006) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28625477) (lf 16377544461324) (lf 28625477) (lf 28625477)) (node (lf 210207) (lf 8389848200695864) (lf 210207) (lf 210207))))) (node (node (node (node (lf 69253) (lf 203057) (lf 16793889462340) (lf 69253)) (node (lf 87595) (lf 7893138450438160) (lf 87595) (lf 87595)) (node (lf 60657287) (lf 8739905486232634) (lf 60657287) (lf 60657287)) (node (lf 16270021223) (lf 27938283532) (lf 16270021223) (lf 16270021223))) (node (node (lf 13766479907972) (lf 209257) (lf 13766479907972) (lf 13766479907972)) (node (lf 30174771) (lf 7048715393062942) (lf 30174771) (lf 30174771)) (node (lf 8389164252632262) (lf 8740320487450702) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17343766125) (lf 14313536380948) (lf 17343766125) (lf 17343766125))) (node (node (lf 13380115) (lf 11841668929566) (lf 13380115) (lf 13380115)) (node (lf 62009) (lf 7259822969346088) (lf 62009) (lf 62009)) (node (lf 16796599297220) (lf 18266200072) (lf 16796599297220) (lf 16796599297220)) (node (lf 6777925770117435480) (lf 11704603792422) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 33297) (lf 15419385626688) (lf 33297) (lf 33297)) (node (lf 25954186935) (lf 8458291189422124) (lf 25954186935) (lf 25954186935)) (node (lf 17209720673434) (lf 16785836398600) (lf 17209720673434) (lf 17209720673434)) (node (lf 67501817) (lf 16793889441840) (lf 67501817) (lf 67501817)))) (node (node (node (lf 9703941) (lf 213313) (lf 9703941) (lf 9703941)) (node (lf 8199099941) (lf 8457050480735248) (lf 8199099941) (lf 8199099941)) (node (lf 28104297097) (lf 8739493974675520) (lf 28104297097) (lf 28104297097)) (node (lf 32407669417) (lf 24724402188) (lf 32407669417) (lf 32407669417))) (node (node (lf 9434640309031940) (lf 203659) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 30696997) (lf 6768202486936606) (lf 30696997) (lf 30696997)) (node (lf 15187876425) (lf 28355647496) (lf 15187876425) (lf 15187876425)) (node (lf 34557255401) (lf 14313543737364) (lf 34557255401) (lf 34557255401))) (node (node (lf 14433815) (lf 17068644167710) (lf 14433815) (lf 14433815)) (node (lf 8471209515) (lf 8738940997632040) (lf 8471209515) (lf 8471209515)) (node (lf 111303) (lf 10188764489736) (lf 111303) (lf 111303)) (node (lf 9024343486091480) (lf 12942094393386) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 5263725831013024772) (lf 17069861826636) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8950050334534814) (lf 8953896059334700) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 30257295568) (lf 12251944200204) (lf 30257295568) (lf 30257295568)) (node (lf 9059871722946752) (lf 12668302815282) (lf 9059871722946752) (lf 9059871722946752)))) (node (node (node (lf 3936775) (lf 215375) (lf 3936775) (lf 3936775)) (node (lf 25412589221) (lf 8739487532224528) (lf 25412589221) (lf 25412589221)) (node (lf 54368971) (lf 8951424842508352) (lf 54368971) (lf 54368971)) (node (lf 6525512327493358634) (lf 31166877708) (lf 6525512327493358634) (lf 6525512327493358634))) (node (node (lf 54337163) (lf 219519) (lf 54337163) (lf 54337163)) (node (lf 93751) (lf 8950045889560606) (lf 93751) (lf 93751)) (node (lf 32405562063) (lf 28362987556) (lf 32405562063) (lf 32405562063)) (node (lf 30729813) (lf 9018903611069476) (lf 30729813) (lf 30729813))) (node (node (lf 15480339) (lf 15416273438252) (lf 15480339) (lf 15480339)) (node (lf 33737762475) (lf 7049404466883628) (lf 33737762475) (lf 33737762475)) (node (lf 45653) (lf 14311925768200) (lf 45653) (lf 45653)) (node (lf 67496637) (lf 14316496527402) (lf 67496637) (lf 67496637))) (node (node (lf 44387975) (lf 17488075881592) (lf 44387975) (lf 44387975)) (node (lf 34410429628) (lf 8458292531599414) (lf 34410429628) (lf 34410429628)) (node (lf 124651) (lf 14315683858444) (lf 124651) (lf 124651)) (node (lf 203021) (lf 8597930777802808) (lf 203021) (lf 203021)))) (node (node (node (lf 10752519) (lf 212315) (lf 10752519) (lf 10752519)) (node (lf 31993713830) (lf 8741136799678480) (lf 31993713830) (lf 31993713830)) (node (lf 27971130564) (lf 8951425916250184) (lf 27971130564) (lf 27971130564)) (node (lf 17074804303) (lf 19087253518) (lf 17074804303) (lf 17074804303))) (node (node (lf 4463113) (lf 13426105548816) (lf 4463113) (lf 4463113)) (node (lf 8668024526163094) (lf 8951007962242078) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 8459670569193616) (lf 15967641970232) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 31780407) (lf 6697697108586532) (lf 31780407) (lf 31780407))) (node (node (lf 81439) (lf 13768902611002) (lf 81439) (lf 81439)) (node (lf 50690733) (lf 7261197895761964) (lf 50690733) (lf 50690733)) (node (lf 47691) (lf 12937543579656) (lf 47691) (lf 47691)) (node (lf 9024756340341950) (lf 15967641956400) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 14103628297) (lf 6555857423192080) (lf 14103628297) (lf 14103628297)) (node (lf 28641168005) (lf 7261199774810170) (lf 28641168005) (lf 28641168005)) (node (lf 61196997) (lf 12254897001484) (lf 61196997) (lf 61196997)) (node (lf 198949) (lf 17616915716152) (lf 198949) (lf 198949))))) (node (node (node (node (lf 71303) (lf 220469) (lf 16383181641808) (lf 71303)) (node (lf 10492234943190562) (lf 6556819495873552) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 9816541705) (lf 8740317803096122) (lf 9816541705) (lf 9816541705)) (node (lf 16270021193) (lf 32779558924) (lf 16270021193) (lf 16270021193))) (node (node (lf 3938827) (lf 203117) (lf 3938827) (lf 3938827)) (node (lf 16655125669538) (lf 7893140329486366) (lf 16655125669538) (lf 16655125669538)) (node (lf 8389164117101710) (lf 8459670947676244) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 15195755057) (lf 16787446980628) (lf 15195755057) (lf 15195755057))) (node (node (lf 47001235) (lf 13425303909406) (lf 47001235) (lf 47001235)) (node (lf 33470902967) (lf 8737566608087080) (lf 33470902967) (lf 33470902967)) (node (lf 48729) (lf 13487288883208) (lf 48729) (lf 48729)) (node (lf 6777925770114281528) (lf 16789862899750) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 18979) (lf 16518897262656) (lf 18979) (lf 18979)) (node (lf 25954184863) (lf 7895478670761004) (lf 25954184863) (lf 25954184863)) (node (lf 49759) (lf 11426502024204) (lf 49759) (lf 49759)) (node (lf 34560926433) (lf 31166877744) (lf 34560926433) (lf 34560926433)))) (node (node (node (lf 18094597) (lf 198981) (lf 18094597) (lf 18094597)) (node (lf 14645746219) (lf 7190825392963600) (lf 14645746219) (lf 14645746219)) (node (lf 31327621769) (lf 7895343916161088) (lf 31327621769) (lf 31327621769)) (node (lf 32407655081) (lf 13081949796364) (lf 32407655081) (lf 32407655081))) (node (node (lf 10611334663) (lf 215971) (lf 10611334663) (lf 10611334663)) (node (lf 30702137) (lf 7471889933956126) (lf 30702137) (lf 30702137)) (node (lf 15187876369) (lf 29975139340) (lf 15187876369) (lf 15187876369)) (node (lf 32408981712) (lf 16375128578068) (lf 32408981712) (lf 32408981712))) (node (node (lf 48053911) (lf 13426111840296) (lf 48053911) (lf 48053911)) (node (lf 5660817894048293914) (lf 7472853348814888) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 108183) (lf 7329637663262728) (lf 108183) (lf 108183)) (node (lf 9024343482937528) (lf 15965762904106) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 11842341913732) (lf 16520374444110) (lf 11842341913732) (lf 11842341913732)) (node (lf 17071665) (lf 8738530559816758) (lf 17071665) (lf 17071665)) (node (lf 52837) (lf 15962810099724) (lf 52837) (lf 52837)) (node (lf 201607) (lf 13080619678770) (lf 201607) (lf 201607)))) (node (node (node (lf 18619911) (lf 211285) (lf 18619911) (lf 18619911)) (node (lf 49371812) (lf 7895337473710096) (lf 49371812) (lf 49371812)) (node (lf 14651005509) (lf 8742242753765440) (lf 14651005509) (lf 14651005509)) (node (lf 61707947) (lf 32779589644) (lf 61707947) (lf 61707947))) (node (node (lf 54345359) (lf 11222518873104) (lf 54345359) (lf 54345359)) (node (lf 25684176563) (lf 7895064474849310) (lf 25684176563) (lf 25684176563)) (node (lf 28105347729) (lf 29977240624) (lf 28105347729) (lf 28105347729)) (node (lf 30722645) (lf 13078728564772) (lf 30722645) (lf 30722645))) (node (node (lf 79499) (lf 17477875334188) (lf 79499) (lf 79499)) (node (lf 17070651) (lf 7893829403307052) (lf 17070651) (lf 17070651)) (node (lf 31765065) (lf 16785836367880) (lf 31765065) (lf 31765065)) (node (lf 65661116) (lf 16790399801386) (lf 65661116) (lf 65661116))) (node (node (lf 8104935117636742) (lf 6414432739015696) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 35395) (lf 8739904949361718) (lf 35395) (lf 35395)) (node (lf 100003) (lf 16789594458124) (lf 100003) (lf 100003)) (node (lf 206095) (lf 13081424985144) (lf 206095) (lf 206095)))) (node (node (node (lf 9808650761) (lf 213345) (lf 9808650761) (lf 9808650761)) (node (lf 15179471401) (lf 8953892301238288) (lf 15179471401) (lf 15179471401)) (node (lf 14919441935) (lf 7473270497516620) (lf 14919441935) (lf 14919441935)) (node (lf 34288819943) (lf 11289871009812) (lf 34288819943) (lf 34288819943))) (node (node (lf 21242381) (lf 14044983498768) (lf 21242381) (lf 21242381)) (node (lf 17068599) (lf 8951420279105566) (lf 17068599) (lf 17068599)) (node (lf 109267) (lf 29980416062) (lf 109267) (lf 109267)) (node (lf 65400551) (lf 9019865683750948) (lf 65400551) (lf 65400551))) (node (node (lf 25677346447) (lf 14594750326842) (lf 25677346447) (lf 25677346447)) (node (lf 8740697655) (lf 8738941534502956) (lf 8740697655) (lf 8740697655)) (node (lf 63059) (lf 8176261622958088) (lf 63059) (lf 63059)) (node (lf 131713) (lf 17616915689520) (lf 131713) (lf 131713))) (node (node (lf 24874667685) (lf 7259544870211600) (lf 24874667685) (lf 24874667685)) (node (lf 8036082504795268) (lf 8738943413551162) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 60132005) (lf 13491852301324) (lf 60132005) (lf 60132005)) (node (lf 200999) (lf 17617452587068) (lf 200999) (lf 200999))))) (node (node (node (node (lf 75403) (lf 217399) (lf 16798721300584) (lf 75403)) (node (lf 61692587) (lf 8456775602826256) (lf 61692587) (lf 61692587)) (node (lf 5912387943877872708) (lf 8742241948459066) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 6489131342348980264) (lf 15966836646924) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 44899979) (lf 203119) (lf 44899979) (lf 44899979)) (node (lf 16020019) (lf 6556821374921758) (lf 16020019) (lf 16020019)) (node (lf 15187877453) (lf 8953351672225876) (lf 15187877453) (lf 15187877453)) (node (lf 17343765041) (lf 6697694961102868) (lf 17343765041) (lf 17343765041))) (node (node (lf 22292997) (lf 13770109259806) (lf 22292997) (lf 22292997)) (node (lf 17068248624296) (lf 6768203829113896) (lf 17068248624296) (lf 17068248624296)) (node (lf 42567) (lf 16785836349448) (lf 42567) (lf 42567)) (node (lf 34559355625) (lf 13079009066022) (lf 34559355625) (lf 34559355625))) (node (node (lf 84643) (lf 17480969944128) (lf 84643) (lf 84643)) (node (lf 34276212383) (lf 8458840945240108) (lf 34276212383) (lf 34276212383)) (node (lf 115423) (lf 14312731057164) (lf 115423) (lf 115423)) (node (lf 67498689) (lf 31972710448) (lf 67498689) (lf 67498689)))) (node (node (node (lf 39129733) (lf 211273) (lf 39129733) (lf 39129733)) (node (lf 14642600485) (lf 8457462797598736) (lf 14642600485) (lf 14642600485)) (node (lf 8177644761352328) (lf 7473268886903872) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8460291869348008) (lf 25529711628) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 21378702987) (lf 199555) (lf 21378702987) (lf 21378702987)) (node (lf 16009749) (lf 8949633572697118) (lf 16009749) (lf 16009749)) (node (lf 15192072721) (lf 28369779724) (lf 15192072721) (lf 15192072721)) (node (lf 30729779) (lf 8174203796737060) (lf 30729779) (lf 30729779))) (node (node (lf 29207) (lf 16518890971176) (lf 29207) (lf 29207)) (node (lf 25685227179) (lf 8458840408369192) (lf 25685227179) (lf 25685227179)) (node (lf 126663) (lf 7329775102217224) (lf 126663) (lf 126663)) (node (lf 130811) (lf 17615036637226) (lf 130811) (lf 130811))) (node (node (lf 15691169481860) (lf 16521179750484) (lf 15691169481860) (lf 15691169481860)) (node (lf 17331155505) (lf 7472305472045110) (lf 17331155505) (lf 17331155505)) (node (lf 118501) (lf 17612083832844) (lf 118501) (lf 118501)) (node (lf 218023) (lf 8389847395389490) (lf 218023) (lf 218023)))) (node (node (node (lf 52236935) (lf 221525) (lf 52236935) (lf 52236935)) (node (lf 50157199) (lf 7473262444452880) (lf 50157199) (lf 50157199)) (node (lf 14654151181) (lf 7473132521691208) (lf 14654151181) (lf 14654151181)) (node (lf 12814822679300172) (lf 11289065703438) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 4464141) (lf 11839094937616) (lf 4464141) (lf 4464141)) (node (lf 33201943223) (lf 7473126884546590) (lf 33201943223) (lf 33201943223)) (node (lf 32405562057) (lf 55367728) (lf 32405562057) (lf 32405562057)) (node (lf 65399525) (lf 16377276031012) (lf 65399525) (lf 65399525))) (node (node (lf 49102491) (lf 14044993460278) (lf 49102491) (lf 49102491)) (node (lf 21723960603692) (lf 6768204365984812) (lf 21723960603692) (lf 21723960603692)) (node (lf 56994505) (lf 6697693350490120) (lf 56994505) (lf 56994505)) (node (lf 17347436095) (lf 13492926047280) (lf 17347436095) (lf 17347436095))) (node (node (lf 5513169417) (lf 7188488930737168) (lf 5513169417) (lf 5513169417)) (node (lf 104131) (lf 8459666921144374) (lf 104131) (lf 104131)) (node (lf 30724709) (lf 12254360128524) (lf 30724709) (lf 30724709)) (node (lf 214297) (lf 8177092699136056) (lf 214297) (lf 214297)))) (node (node (node (lf 27015844487) (lf 220075) (lf 27015844487) (lf 27015844487)) (node (lf 15179469329) (lf 7048440515153950) (lf 15179469329) (lf 15179469329)) (node (lf 6020685853485730830) (lf 8740320219015244) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 63299279) (lf 9018489146722324) (lf 63299279) (lf 63299279))) (node (node (lf 10884489737) (lf 15419373043728) (lf 10884489737) (lf 10884489737)) (node (lf 16257413687) (lf 8742238190362654) (lf 16257413687) (lf 16257413687)) (node (lf 109141) (lf 17623358165075) (lf 109141) (lf 109141)) (node (lf 66973415) (lf 13078740630564) (lf 66973415) (lf 66973415))) (node (node (lf 15281266961550) (lf 17480968371258) (lf 15281266961550) (lf 15281266961550)) (node (lf 17062723127) (lf 7472853885685804) (lf 17062723127) (lf 17062723127)) (node (lf 63003) (lf 8177086256685064) (lf 63003) (lf 63003)) (node (lf 17347437153) (lf 16380497262640) (lf 17347437153) (lf 17347437153))) (node (node (lf 31321313957) (lf 8948394743058448) (lf 31321313957) (lf 31321313957)) (node (lf 20746823) (lf 8458018190561338) (lf 20746823) (lf 20746823)) (node (lf 29150759) (lf 16378081334284) (lf 29150759) (lf 29150759)) (node (lf 216361) (lf 8600955240108094) (lf 216361) (lf 216361)))))) (node (node (node (node (node (lf 34311) (lf 208171) (lf 15969253642308) (lf 34311)) (node (lf 15965644998792) (lf 7189451003418640) (lf 15965644998792) (lf 15965644998792)) (node (lf 54366919) (lf 8739768047278138) (lf 54366919) (lf 54366919)) (node (lf 62770887) (lf 25248686092) (lf 62770887) (lf 62770887))) (node (node (lf 11564235426948) (lf 209251) (lf 11564235426948) (lf 11564235426948)) (node (lf 10703754299199504) (lf 6415396690745374) (lf 10703754299199504) (lf 10703754299199504)) (node (lf 32132931215) (lf 8742244364378188) (lf 32132931215) (lf 32132931215)) (node (lf 8953355324476622) (lf 12251944214548) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 54600334) (lf 17474107508240) (lf 54600334) (lf 54600334)) (node (lf 31752761) (lf 6767241756432424) (lf 31752761) (lf 31752761)) (node (lf 6128982939130169364) (lf 10188741416968) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 17345867369) (lf 16789594495012) (lf 17345867369) (lf 17345867369))) (node (node (lf 17055249) (lf 15418957791267) (lf 17055249) (lf 17055249)) (node (lf 17062194719) (lf 7262022529488940) (lf 17062194719) (lf 17062194719)) (node (lf 128715) (lf 8389841758244872) (lf 128715) (lf 128715)) (node (lf 17345856065) (lf 14319978842160) (lf 17345856065) (lf 17345856065)))) (node (node (node (lf 68101) (lf 197951) (lf 68101) (lf 68101)) (node (lf 8200149547) (lf 7190413076100112) (lf 8200149547) (lf 8200149547)) (node (lf 31327621831) (lf 7472856570040384) (lf 31327621831) (lf 31327621831)) (node (lf 32407670441) (lf 13081412923404) (lf 32407670441) (lf 32407670441))) (node (node (lf 10346570253) (lf 216433) (lf 10346570253) (lf 10346570253)) (node (lf 16016917) (lf 8456777481874462) (lf 16016917) (lf 16016917)) (node (lf 15192072783) (lf 8953905186140272) (lf 15192072783) (lf 15192072783)) (node (lf 6633810031209914416) (lf 9020138414176276) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 77335) (lf 15419376713758) (lf 77335) (lf 77335)) (node (lf 95803) (lf 7190828614189096) (lf 95803) (lf 95803)) (node (lf 6165082517612825622) (lf 10188748761096) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34559349433) (lf 17614499797030) (lf 34559349433) (lf 34559349433))) (node (node (lf 11817509) (lf 17481641819208) (lf 11817509) (lf 11817509)) (node (lf 66944695) (lf 8952246791880748) (lf 66944695) (lf 66944695)) (node (lf 6345578553394901072) (lf 11427307333644) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 34559353537) (lf 6697698987634738) (lf 34559353537) (lf 34559353537)))) (node (node (node (lf 51726981) (lf 216397) (lf 51726981) (lf 51726981)) (node (lf 14645746213) (lf 7472850127589392) (lf 14645746213) (lf 14645746213)) (node (lf 28088907) (lf 7895893671979072) (lf 28088907) (lf 28088907)) (node (lf 29153899) (lf 17618526308364) (lf 29153899) (lf 29153899))) (node (node (lf 27824824975) (lf 213375) (lf 27824824975) (lf 27824824975)) (node (lf 10844766130430996) (lf 7894514719031326) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 30253883081) (lf 28362956836) (lf 30253883081) (lf 30253883081)) (node (lf 125557) (lf 6626366291203108) (lf 125557) (lf 125557))) (node (node (lf 9857679020795912) (lf 14041901471788) (lf 9857679020795912) (lf 9857679020795912)) (node (lf 33738290859) (lf 8742239532539944) (lf 33738290859) (lf 33738290859)) (node (lf 25473621) (lf 12250333601800) (lf 25473621) (lf 25473621)) (node (lf 67499765) (lf 13079545936938) (lf 67499765) (lf 67499765))) (node (node (lf 5299825683971458054) (lf 17484863044704) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34544647865) (lf 8458017653690422) (lf 34544647865) (lf 34544647865)) (node (lf 120551) (lf 12666410125324) (lf 120551) (lf 120551)) (node (lf 206089) (lf 6909080904955960) (lf 206089) (lf 206089)))) (node (node (node (lf 52252295) (lf 218455) (lf 52252295) (lf 52252295)) (node (lf 62738063) (lf 8740312165951504) (lf 62738063) (lf 62738063)) (node (lf 5984586550283110412) (lf 8739907365280840) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 15195756111) (lf 12938336296974) (lf 15195756111) (lf 15195756111))) (node (node (lf 10876100105) (lf 13213483681296) (lf 10876100105) (lf 10876100105)) (node (lf 33201942195) (lf 7895476791712798) (lf 33201942195) (lf 33201942195)) (node (lf 8458639374389392) (lf 29977270322) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 126583) (lf 12254106903588) (lf 126583) (lf 126583))) (node (node (lf 96410) (lf 17068650459190) (lf 96410) (lf 96410)) (node (lf 49641133) (lf 8949635451745324) (lf 49641133) (lf 49641133)) (node (lf 17072551995592) (lf 8597649457442824) (lf 17072551995592) (lf 17072551995592)) (node (lf 6885977045520137278) (lf 17616110380080) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 7663276581) (lf 8736601314180112) (lf 7663276581) (lf 7663276581)) (node (lf 5840189336935760900) (lf 8953897401511990) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28625445) (lf 16789862894604) (lf 28625445) (lf 28625445)) (node (lf 217375) (lf 9023166903013432) (lf 217375) (lf 217375))))) (node (node (node (node (lf 71301) (lf 211253) (lf 17618526328900) (lf 71301)) (node (lf 7930664459) (lf 8456088408053776) (lf 7930664459) (lf 7930664459)) (node (lf 8106588688450694) (lf 8951011720338490) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 16267923017) (lf 31165800460) (lf 16267923017) (lf 16267923017))) (node (node (lf 13766481744518) (lf 216427) (lf 13766481744518) (lf 13766481744518)) (node (lf 15492627) (lf 7189452882466846) (lf 15492627) (lf 15492627)) (node (lf 7825252091006094) (lf 8951426721556558) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 15195757137) (lf 15962810114068) (lf 15195757137) (lf 15195757137))) (node (node (lf 39660179) (lf 13423424854046) (lf 39660179) (lf 39660179)) (node (lf 31752761) (lf 7470929203451944) (lf 31752761) (lf 31752761)) (node (lf 14872050501780) (lf 12250333583368) (lf 14872050501780) (lf 14872050501780)) (node (lf 6777925770117435448) (lf 11704619521062) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 49681) (lf 16518473613347) (lf 49681) (lf 49681)) (node (lf 50691771) (lf 8739766168229932) (lf 50691771) (lf 50691771)) (node (lf 25475669) (lf 17610473265160) (lf 25475669) (lf 25475669)) (node (lf 67501809) (lf 17618526308400) (lf 67501809) (lf 67501809)))) (node (node (node (lf 18092549) (lf 215361) (lf 18092549) (lf 18092549)) (node (lf 6051088909) (lf 8738525459543056) (lf 6051088909) (lf 6051088909)) (node (lf 31329718981) (lf 8950600208781376) (lf 31329718981) (lf 31329718981)) (node (lf 33481411241) (lf 16379960389644) (lf 33481411241) (lf 33481411241))) (node (node (lf 73231) (lf 211321) (lf 73231) (lf 73231)) (node (lf 30696981) (lf 7049677465744414) (lf 30696981) (lf 30696981)) (node (lf 10891858449) (lf 17610473258504) (lf 10891858449) (lf 10891858449)) (node (lf 34557252305) (lf 8599300335509524) (lf 34557252305) (lf 34557252305))) (node (node (lf 41758355) (lf 17476666063902) (lf 41758355) (lf 41758355)) (node (lf 7932237339) (lf 8950047231737896) (lf 7932237339) (lf 7932237339)) (node (lf 126681) (lf 5851894024521736) (lf 126681) (lf 126681)) (node (lf 9024343486091448) (lf 13079533871146) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 23264053893) (lf 17482178690124) (lf 23264053893) (lf 23264053893)) (node (lf 98881) (lf 6768205708162102) (lf 98881) (lf 98881)) (node (lf 34418834648) (lf 12664262633484) (lf 34418834648) (lf 34418834648)) (node (lf 197891) (lf 8597655094587442) (lf 197891) (lf 197891)))) (node (node (node (lf 10228231) (lf 216399) (lf 10228231) (lf 10228231)) (node (lf 25278370980) (lf 8950593766330384) (lf 25278370980) (lf 25278370980)) (node (lf 53843595) (lf 8459668263321664) (lf 53843595) (lf 53843595)) (node (lf 65920747) (lf 16798721298444) (lf 65920747) (lf 65920747))) (node (node (lf 41754247) (lf 221567) (lf 41754247) (lf 41754247)) (node (lf 8470160935) (lf 7191377027829790) (lf 8470160935) (lf 8470160935)) (node (lf 30253883025) (lf 29973600292) (lf 30253883025) (lf 30253883025)) (node (lf 16271067733) (lf 12254091698212) (lf 16271067733) (lf 16271067733))) (node (node (lf 15480331) (lf 15419380383788) (lf 15480331) (lf 15480331)) (node (lf 8809175004832922) (lf 7190141956287532) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 25473609) (lf 15961199501320) (lf 25473609) (lf 25473609)) (node (lf 67237108) (lf 15965763981354) (lf 67237108) (lf 67237108))) (node (node (lf 60641959) (lf 17488084270200) (lf 60641959) (lf 60641959)) (node (lf 34410429624) (lf 8739767510407222) (lf 34410429624) (lf 34410429624)) (node (lf 120515) (lf 15964957591564) (lf 120515) (lf 120515)) (node (lf 206093) (lf 9020143246014520) (lf 206093) (lf 206093)))) (node (node (node (lf 19141125) (lf 218459) (lf 19141125) (lf 19141125)) (node (lf 31988468878) (lf 8952243033784336) (lf 31988468878) (lf 31988468878)) (node (lf 54631114) (lf 8459669337063496) (lf 54631114) (lf 54631114)) (node (lf 12885191691914318) (lf 17611278540814) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 6581131785) (lf 13763241608720) (lf 6581131785) (lf 6581131785)) (node (lf 8668436978551958) (lf 7895889108576286) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 43603) (lf 28368230456) (lf 43603) (lf 43603)) (node (lf 33353271) (lf 7331015810904100) (lf 33353271) (lf 33353271))) (node (node (lf 8138255) (lf 13770116599866) (lf 8138255) (lf 8138255)) (node (lf 99005) (lf 7472304129867820) (lf 99005) (lf 99005)) (node (lf 63069) (lf 7331424369671176) (lf 63069) (lf 63069)) (node (lf 9024756338244798) (lf 24724402224) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 7663276553) (lf 6766963657297936) (lf 7663276553) (lf 7663276553)) (node (lf 28642216581) (lf 7472306008916026) (lf 28642216581) (lf 28642216581)) (node (lf 61196965) (lf 12667215434764) (lf 61196965) (lf 61196965)) (node (lf 199973) (lf 13081961856060) (lf 199973) (lf 199973))))) (node (node (node (node (lf 75399) (lf 210231) (lf 17620136941648) (lf 75399)) (node (lf 10492233063875594) (lf 6767925729979408) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 14112034313) (lf 8459667458015290) (lf 14112034313) (lf 14112034313)) (node (lf 16270021161) (lf 34393317388) (lf 16270021161) (lf 16270021161))) (node (node (lf 11278859) (lf 207213) (lf 11278859) (lf 11278859)) (node (lf 16654588003474) (lf 8456090287101982) (lf 16654588003474) (lf 16654588003474)) (node (lf 107089) (lf 8741145926484052) (lf 107089) (lf 107089)) (node (lf 17343766065) (lf 17612083847188) (lf 17343766065) (lf 17343766065))) (node (node (lf 47003283) (lf 13216058474526) (lf 47003283) (lf 47003283)) (node (lf 33468804777) (lf 8948672842192936) (lf 33468804777) (lf 33468804777)) (node (lf 45639) (lf 14311925749768) (lf 45639) (lf 45639)) (node (lf 6777925769845846072) (lf 12254375339046) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 20003) (lf 17068653080640) (lf 20003) (lf 20003)) (node (lf 34276212407) (lf 8739903607184428) (lf 34276212407) (lf 34276212407)) (node (lf 48719) (lf 19071507468) (lf 48719) (lf 48719)) (node (lf 34560918209) (lf 16386402865200) (lf 34560918209) (lf 34560918209)))) (node (node (node (lf 9710085) (lf 200005) (lf 9710085) (lf 9710085)) (node (lf 14641550861) (lf 7261194137665552) (lf 14641550861) (lf 14641550861)) (node (lf 8177645701663940) (lf 8458293873776704) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 33481396905) (lf 14318905096204) (lf 33481396905) (lf 33481396905))) (node (node (lf 9501844199707654) (lf 217465) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 14961173) (lf 7894102402167838) (lf 14961173) (lf 14961173)) (node (lf 15192072777) (lf 55336972) (lf 15192072777) (lf 15192072777)) (node (lf 34423037136) (lf 16787447011348) (lf 34423037136) (lf 34423037136))) (node (node (lf 48049799) (lf 13770111881256) (lf 48049799) (lf 48049799)) (node (lf 5660817894048289818) (lf 8950596987555880) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 114375) (lf 8174062599686152) (lf 114375) (lf 114375)) (node (lf 9024343214502072) (lf 22845349930) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 15691170269858) (lf 17070130262094) (lf 15691170269858) (lf 15691170269858)) (node (lf 17331158577) (lf 8949636793922614) (lf 17331158577) (lf 17331158577)) (node (lf 51779) (lf 19892545548) (lf 51779) (lf 51779)) (node (lf 203659) (lf 13492936542258) (lf 203659) (lf 203659)))) (node (node (node (lf 18632199) (lf 212309) (lf 18632199) (lf 18632199)) (node (lf 50157223) (lf 8458287431325712) (lf 50157223) (lf 50157223)) (node (lf 10891856397) (lf 8953348987871296) (lf 10891856397) (lf 10891856397)) (node (lf 15195231821) (lf 34393348108) (lf 15195231821) (lf 15195231821))) (node (node (lf 7258857692533894) (lf 10877022256144) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 24878343847) (lf 8458014432464926) (lf 24878343847) (lf 24878343847)) (node (lf 32405562061) (lf 29978816560) (lf 32405562061) (lf 32405562061)) (node (lf 65399539) (lf 14315683864612) (lf 65399539) (lf 65399539))) (node (node (lf 95899) (lf 17480964701228) (lf 95899) (lf 95899)) (node (lf 8740173357) (lf 8456779360922668) (lf 8740173357) (lf 8740173357)) (node (lf 45641) (lf 17610473234440) (lf 45641) (lf 45641)) (node (lf 67233980) (lf 17615036667946) (lf 67233980) (lf 67233980))) (node (node (lf 86569) (lf 6555170228419600) (lf 86569) (lf 86569)) (node (lf 36419) (lf 7895892329801782) (lf 36419) (lf 36419)) (node (lf 8530729332999330) (lf 17614231324684) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 208143) (lf 8598068216757304) (lf 208143) (lf 208143)))) (node (node (node (lf 19157513) (lf 215393) (lf 19157513) (lf 19157513)) (node (lf 15183667757) (lf 6063278089326622) (lf 15183667757) (lf 15183667757)) (node (lf 6020685853485732934) (lf 8458432923343948) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 63299303) (lf 6274108103346196) (lf 63299303) (lf 63299303))) (node (node (lf 10884489741) (lf 15412515325456) (lf 10884489741) (lf 10884489741)) (node (lf 29239) (lf 8459663699918878) (lf 29239) (lf 29239)) (node (lf 108227) (lf 16797537462352) (lf 108227) (lf 108227)) (node (lf 65400503) (lf 6697971986495524) (lf 65400503) (lf 65400503))) (node (node (lf 15277104901262) (lf 15419384053818) (lf 15277104901262) (lf 15277104901262)) (node (lf 8740697631) (lf 8950047768608812) (lf 8740697631) (lf 8740697631)) (node (lf 42523) (lf 13487299397640) (lf 42523) (lf 42523)) (node (lf 17347441265) (lf 13081949796400) (lf 17347441265) (lf 17347441265))) (node (node (lf 31317118629) (lf 7470651104317456) (lf 31317118629) (lf 31317118629)) (node (lf 8036632260609156) (lf 8950049647657018) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29151847) (lf 14316489167884) (lf 29151847) (lf 29151847)) (node (lf 202023) (lf 9023992073611324) (lf 202023) (lf 202023))))) (node (node (node (node (lf 99979) (lf 219447) (lf 17623358167144) (lf 99979)) (node (lf 61691531) (lf 8738250581634064) (lf 61691531) (lf 61691531)) (node (lf 5911824443228325896) (lf 8953348182564922) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 6489412817325690920) (lf 23919092748) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 53288587) (lf 209263) (lf 53288587) (lf 53288587)) (node (lf 14968357) (lf 6767927609027614) (lf 14968357) (lf 14968357)) (node (lf 10892384785) (lf 8953901428043860) (lf 10892384785) (lf 10892384785)) (node (lf 17343762993) (lf 7331013663420436) (lf 17343762993) (lf 17343762993))) (node (node (lf 43541) (lf 14044987168798) (lf 43541) (lf 43541)) (node (lf 33336423094) (lf 7049678807921704) (lf 33336423094) (lf 33336423094)) (node (lf 61011) (lf 17610473216008) (lf 61011) (lf 61011)) (node (lf 34559355577) (lf 13491325929510) (lf 34559355577) (lf 34559355577))) (node (node (lf 85667) (lf 14045667956808) (lf 85667) (lf 85667)) (node (lf 25684700831) (lf 8740315924047916) (lf 25684700831) (lf 25684700831)) (node (lf 114383) (lf 19087236108) (lf 114383) (lf 114383)) (node (lf 67494625) (lf 32779589680) (lf 67494625) (lf 67494625)))) (node (node (node (lf 43324037) (lf 213321) (lf 43324037) (lf 43324037)) (node (lf 8200149517) (lf 8738937776406544) (lf 8200149517) (lf 8200149517)) (node (lf 8177645701663880) (lf 7895481355115584) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 8741766846058664) (lf 17617720998924) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 38084235) (lf 201607) (lf 38084235) (lf 38084235)) (node (lf 30702117) (lf 7050089782607902) (lf 30702117) (lf 30702117)) (node (lf 6056784125626454032) (lf 29980392460) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 64875251) (lf 11429473176612) (lf 64875251) (lf 64875251))) (node (node (lf 10761) (lf 17480963652648) (lf 10761) (lf 10761)) (node (lf 25416263339) (lf 8951421621282856) (lf 25416263339) (lf 25416263339)) (node (lf 102039) (lf 8174200038640648) (lf 102039) (lf 102039)) (node (lf 128755) (lf 6486179362923562) (lf 128755) (lf 128755))) (node (node (lf 85543) (lf 17070935568468) (lf 85543) (lf 85543)) (node (lf 33849905) (lf 7894517940256822) (lf 33849905) (lf 33849905)) (node (lf 120549) (lf 11429454825484) (lf 120549) (lf 120549)) (node (lf 220075) (lf 16379155109938) (lf 220075) (lf 220075)))) (node (node (node (lf 39657095) (lf 210263) (lf 39657095) (lf 39657095)) (node (lf 62750379) (lf 8458424870280208) (lf 62750379) (lf 62750379)) (node (lf 5984586550283113540) (lf 7895344989902920) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12814822679300140) (lf 11289081432078) (lf 12814822679300140) (lf 12814822679300140))) (node (node (lf 6581132813) (lf 12526289710096) (lf 6581132813) (lf 6581132813)) (node (lf 24878337687) (lf 7895339352758302) (lf 24878337687) (lf 24878337687)) (node (lf 30253879953) (lf 58513456) (lf 30253879953) (lf 30253879953)) (node (lf 65399509) (lf 16789594464292) (lf 65399509) (lf 65399509))) (node (node (lf 49624725) (lf 14182432414774) (lf 49624725) (lf 49624725)) (node (lf 25953662637) (lf 7049679344792620) (lf 25953662637) (lf 25953662637)) (node (lf 65385173) (lf 6908799584595976) (lf 65385173) (lf 65385173)) (node (lf 6886012574028586078) (lf 15966836646960) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 14103629349) (lf 7258857675439120) (lf 14103629349) (lf 14103629349)) (node (lf 100933) (lf 8741141899952182) (lf 100933) (lf 100933)) (node (lf 27576901) (lf 12666678561804) (lf 27576901) (lf 27576901)) (node (lf 217369) (lf 8599305167347768) (lf 217369) (lf 217369)))) (node (node (node (lf 27022135943) (lf 197987) (lf 27022135943) (lf 27022135943)) (node (lf 10700453749739536) (lf 7892865451577374) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 28105873095) (lf 8951426453121100) (lf 28105873095) (lf 28105873095)) (node (lf 66969323) (lf 6274245542300692) (lf 66969323) (lf 66969323))) (node (node (lf 28089589385) (lf 16512031163920) (lf 28089589385) (lf 28089589385)) (node (lf 14970409) (lf 8953344424468510) (lf 14970409) (lf 14970409)) (node (lf 15725791765) (lf 32804497516) (lf 15725791765) (lf 15725791765)) (node (lf 66973367) (lf 14315691221028) (lf 66973367) (lf 66973367))) (node (node (lf 7824008685366414) (lf 13770118172736) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17062723103) (lf 7895066353897516) (lf 17062723103) (lf 17062723103)) (node (lf 6237280849675981850) (lf 14311933124616) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17347437121) (lf 13494536666160) (lf 17347437121) (lf 17347437121))) (node (node (lf 31317117577) (lf 6415394811697168) (lf 31317117577) (lf 31317117577)) (node (lf 27038279) (lf 8739493169369146) (lf 27038279) (lf 27038279)) (node (lf 62771943) (lf 16790399767564) (lf 62771943) (lf 62771943)) (node (lf 197931) (lf 16793084155966) (lf 197931) (lf 197931)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeb85c60e18fe63d88519171da9a0fe9afa6bf8d366b583ea69e8bf20eb859e6b7851a3d88fe612e838a0299a45146d012171400f83a83fa6be83ea69e8bf20b09ab20eb9a8685094fa14690023da8fea0e2800e6bf8bb61dc436783a82c26aca0e602383660219a564a3dae668b9afe23988b64a360e783a83fa6be83ea69e8bf20b09ab20ce837a2ec8bea2f99afe6b99b061ea8d7a1dc91066a160cb4068386443cf6e3fb51070ce837a2fa9ae66bf9a9a68b88e622da0ee83647731dc8c924038b763dd910d412e0e668b46bb0ce85421519a561ae9b05245c8a622d87f26b947670ce853a15085466b59a566c1849a1aec0862f983790d8c7b60318916303881d0b0da9a0ce82c2695808608983620de8b822f785326be9afe34d87661ae8456120877783d9a851aec3ae14090124058f623da8ffe41287726a1867e1ae9ad51dccc9210a47670b09a560ce80860d8837a2e0a04e1668be66c1822614c9a9a1dc9ad619f86766a19ade84e87666b0477315a87626b085aa6b743630b09a560eb833a84f9a860d89ac20fa83fa8509a7a6be859a53e8bf281390024018d763608f6a3db9b063fa91062ee838a0038b763249afd171c776140436317182c2695833a0d8a04e3609b0615a87710d8e13e6a194fa4008f6a3fa8ffe3d8906a404859a17182c269583621dcc6ca6b543636bf836211183ae6a6856a1dc9b061408d1234d8d3a8169afa6c28bfe0fb8e3a69ea08283283820e1882227e8a16000800e2da87ca6b954fb84c9a99171e13e6a184460b09a56089833a149859a8509a2e6bf812e3248432025cffe4008f623da90123fa9ac2089833a14c8d8a2e9852602183ae6a680960fb85c66be9ade34d8766140409716699526559a7a0e08096029804a53e9a45850e13a6a1613f0b09a56089833a126843684285323628ea984bcfe645e90113e4c7ba2c642c30eb9a9a08c8f926a18696111849a6b59afe15985826b09b060fe9afa34d82c21a49ade1d885024058f6a41286b90b0c33a0b0a1091a5c33a1a58b7e2e08be66c185826b5867e14c803a11046970ce837a00780221a585322e684411a5c23219f86960b460eb68b9a9a839c4866bf4f936a68f921149a2d3e4cf92166a13e8509b0615d9ac20fe9afa0fa9a7a0eb9a9a83a8bea8399afe6b988b668b60eb2fc833a0de8022013808e68b9ae684ba0e9850c33a2f98d820de802214b613f6a6844684f9ac20fe9afa6bf8c922ed8d3610aa1373ff8f624488cbd3e4c3ae6a68f9284fa1366b0613f111856615d9ad66c19a2e6bf812e32484321decffe3d890120eb9a9a3a69b0a34e877a1404f9384e9ac215d8f926c1613b0eb9a9a84dc3ea0fe9a7a6be8bf20e18fea3da900284cda2e04b84521094f936a6833a2f9837a013808e68b9ae604b84521098ffe3d88f9284bc8b66bf612b0ce8379849c7b20238bea1fa61230ce8bde0db611f00b8249056c15a44b8f9f4388f9d846caba288611710ca10f8438ffd3e6cf9a844d15a41c610f3d88f910b0c22e0b0610b3608531841c33a0da61030ce808e2fa83714a3d28e15085566b09a6a0de836e6a683fa0fa928a6be60ff32a814611060fb0898d8219f853183dc67e6b560f32f98d8214c80220de60ef305a0ed4a2da7a30583c62fc928a4a380220139a2e836a0ea6a1a0ef1309b0234a8d6a5c660eb04b8f923d88fe63ff8386109859a145864e1499ab13e4cf9205660e72ec9afe3248d3610aa0e33308ffe45e9121837c52614a80222e08379836da2e691820a06f940d835cab62d64fcb4628fc9834cb1223660cb3608dc963bda6a6b5857a69554bf83498ee832895a24c94bd834e0d2832949624e9489834e0d2630893e63260d325a895262d60cf0d182a60ab853163bc976257894a63b60cb52894ae2519485831c09e2fc8389830d62a30c970582fc60a61660bb10484062f78c7182dc2aa0518b19540ca5629494fb04d813e2c6505f459916a4174f7f54094fa56c8c2e56b4f7b45b91723de8f7e4218fc22108a460a360b345ba0af454908582acb3a2b089be2d65507060a089540e0aa5418c2a54060ab30c8c3657e4c873578c833218b7a32060a72ce89ea2ad8a8569bc3c60ec9a6d3d2cb3a2b18f4a2d760a32ce8986226891d822c2a20bb485f2cfa089212c85e2128a8565fd9b666c8a8565ed97a65f8a85827cc9e34348830ad804921dc88229688751fcc7b22858be21fc609b0ce8bea0de4c9f3288c9e2c660970a982aa012609343a8c4746090ad310cc462da8c41823c88a23050a33df90a1260cb3e203889a260891d822c80e24960872ce89a62d5468b1b882d5050c68a050844132fcc9232f60832f58c7181fc2ba0bc607b17a86ea81dc5161686073095823e0a3606f14586aa163606b2aca0671818e212b4cad2565830a6284ad30c8830657c4a2b2778a2a2b48a09818c2a20bc605f18285ee5e1605b6c09afe3489a99815cba22dfa0530218379813c22614b604b0ca8359) (ReplayFast.packedGroup 6 0x2e0852d032cc022eb40c3204804901bc7aa27f87c9004da9a0039a6a00483b269e83ae16b83460f59afa30283aa03280ce00b9952655852e3618a863958641004da9a0d1800e69a832a1dd85ae140864e0b09a8611280c21d883aa0fc8f5e6be806e35d84263f6917a3ff90fe331801204c877a6c044270039a6a0ca8b7101bc00e69a844a0d1832a8138f6a6959b0201b84ce0d69a463f6813245e8ffe10947630039a6a2e48c123029b026be8bc23da40c319380c23d89a4636087626c142c36a68776140800e69a84b612b867e6b79ad611ca05a0b04f6b0d1800e69a832a1128c9610a90064568fe20d6806e8139a553d8c5ae0d1802e14b4beb04c8cc51d8c00e69a8bd20ca844a04c8426401915a3f88b71004cc962fb8011140c77616b83460039a6a14a852636082266c1858669542c32fa87623f782c214047776a6800e69a832a1dd917a3f6904a3d78b732dc83593d7c00e69a8e5f2f39afd2fac00e69a832a1a9847215f9b066bf8bce0d698ee01380760899ae628582492dcc06668b477769e9a9a2dc8775054c12a06f81512dccffe3f9800e69a832a1668bea0e08b722fe800a0299b02691904a10b84c26a14cbf11d9a2d1ddda7a6a683460039a6a32f852614b8d826c187760039a6a193832a38e9a8619f857e6b54e3b3ff8fe610a84262dc800a0e24cbf3ff9a9a0d1800e69a82266958cbe38e852a36085866c14e3b0039a6a38e877711c844a1dd4e3b193800e69a832a10a8e3932fc00e69a82263ff8fe669e9a9a0ca8b720e2800a32f864e3318e3b6a1867e63b4cc70ca844a1094cbf0899a560d1852a3609b06003858669a4beb0039a6a0ca859a16b9a7a0ec83852f1ce4219249172ae8a851fcdae60039a6a155855a6959b0602287f11f3c33e0039a6a6b598ee152857e6ac9b0616b8d82813477b1339a451d9ce5e2978e6d004c42e0048b751aec1e668b469745f8f95160d18a457453b3d78015146cf6600544370cb83860e2859e0299ade12e9a4510cc33a814437b3e08fc50ddc33a2f783750d9c33a0dd415b32481590b0d17e405412f2f980970ce836d003c00e025844604b82c26c1412f003833a0d983760219a5668b804e02584461719ae614685826b5849a6a19afe10d812e22da10e10b436768b8096111800e0d99a866a68bde6be9afe34d84362ec85c66b9815b01a812e22d815a33040970039a9a6bf843214e400f146800e193833a025837a6b086ba6ac85226c185761de45230cea0f10dec096148833a146800e1938be60de80228429ab20219a5668b808e6a69afe121928d148db0614886966ac45230fe9afa2ee83ea69e8bf202583ae146800e0ce8522145855e69580860de8bea6bf9ae61ea87666a18c920e18b763fa917e4404767021a0ea4414697025851a003864e0ce86561d986961deda5602182260de8b8214c4767146859a0fe9afa6c18bba0fa9a7a2fc83ae6a69a860e18fe63d891226bf845634d8cbd195c33a83740971469a9a11187666a180966b083fa6be9a2e6bf812e3248bb634da13610b40970259afd159c226842409717986566ac87666a18446146800e1938c9268b812e1599b0615d9a56025842d159c7666a184461959ab21599ad668b812e324851a1de842d195c51a1d9800e6a186561b89ad51d9c35e11183ae146800e6a6849a6bf9ad668b85666ac854e1d985521459a566b09b060fa83fa2459a7a6be8bf20e18bb634d8ff63318f7644c4567146800e1aa83ae1939a9a0ce8bc60899a5616085666c19ac236083ea0fe852a69e9afa16687cd2f1c51a00386aa0eb864e6a6833a84285266c1859a15a9ac20fa83fa69e9afa1f3cbf234da0ca140477345e8fe5146c33a0cb83320cd9a7a6a19ab21dc83ea6b087ce1269ad6159856a6959b0608985191f3c32e69e87720fa9ac20cd9ab20cc9a860ce86966958086089837a2e08be614c9b0619f856a6b547730cc9a8683a83670b0853a0d99b05003da9a412800d10cc48668b400f00385c66b9833a6bf82c26c1843614e83666a184320dd804e68b812e22da11510cc00e0b09b0614e83666a184366bf8bc61719ae66a68bde6be8d3668b812e22da0e210c45c70ce808e2fa837514edafe6a6833a840836e0da9ae62f79afa68b88e634d88b65c6a0da4a284ce35a44370b09b066bf9a9a3238c926c09a860d9a1026b99a2e23984c222da0d90d9c33a1269ad615485826ac9a5602182260dd8b8210d85310b0dafe0ce8be60db8376008804e023808668b9ae669583660b08c926a1849a6b5854e6ac851b10da1090d9dafe6a68d1234d8d3a8169afa6c28bfe38e8c750b0dafe2f288b61ea8cc244a8f6e41c823e1f3400f6a683ae0b09ab20039ac214e854215187661ae9ad66959b066a184460d794fa68b9afe3ff90023248f623da90124488fea24583661408cc217a8b6a2ed83866be83ee69e43676a68d3a3a69b09003c2c26aca0ea0d9800e1269a9a0fe9afa6bf8d366b583ea69e8bf2)) (q (ReplayFast.packedGroup 6 0x183912b3698e21448c9ea8465073168866a40c9047460904540bd18a40b50371459f4d3d9ccfe37c4d8736186de3d98f2643f4583160902d3d9d072581863a58a962e44894ee096870e3d982ae5828e76196919245a90364124f673d98d85448cf6a36151071c4915d42fd18a42f8a4d37ccdf237e8bad41cd0725888b3a3ba8d861b7884a53b83024f5904258b90ff39e8ea541cceea361863a58a8ef258b90631b787361e650172ce89ba2b08b55395d0664184d875838d860c194ed361d072581863a58a960e17e8d8658890fe4058e55427d196413d15242750170a88b4618e962a5818dda82a96122aa904e0e08b5a5878a62277a08a06382565868b2e1fe8a4e42f918a4578e2a30a9015413c63a58a8aaa2d1892e271899e26c9626586961630a8b2e1fe888a38a915e462909223c88ee0578cd641382f543fcd865888b465838b5e298a08a0c6818a4f550f726d88dd41cc63a58a960e3ba8f0a3c396265888b3a2d889c6395504f1d5962d412cdda17ca0751c8c7221b18799410c63a58a8eea3bb9626406c9c62d850173cf9625401cf462d750033c88b5d3ffcaaa3fbcc2a38a471b1c686c21e54fe70a887293f8ca9e25b8b4d3f7e0960b34fd706580493f4ce7e3a84fc72ce8ac62d74fc326889253eecc562eb8f973a08e9d3e0d0663f54f7726c8b593dbcb163a84f6b0a88f671b782cd15fc57e7754f631688f5f45a90353d4d16a3ee4ee337a8ebb3788bad397ce861b48ea1395c31a4f543870e1918538ec18a8224d870c8960d35dccf22464cc72d0873a3b68b160bc4cc3063891d32fc9ea2884c93262889a2364c1327a8a192fad0fa43d44272d08425048cb421d58cf63b8411f047801a0484bcf33f8d022eb4ba308f8a092dcce7a3b646533388cea2eb463b19494ee18e865253b960e167830a5884b6f08c82d5194c652212c2a20b347f317b85a11cacb461ca826a0bc47cf09995051e4c2b605e82ed18ec31618e476f41990411cfcaca3188e6913fc4fe42b47170ab82cd167cb3a2b1859d1c4d18a46146bb2cc8dde1be8ec1196cb32377870e3b046531b7960e1708322588463b58885c32ce842516fc516163459f3d48b5d159c846158d0ae142d18241f45071cf826a81f44ff460918d133d0ae4608fb5109cac610944372ff8ed510bcdae36e8bad10ad0fa3f444273cd8b5d0f3d0f643e91710e1d18a41543832cea0d50d6caba28743531f48a1d0cac0f20b0cfe645e8f8506fcdfe3b640672e68ba208b8531001c00e69a9a9a32f8005002d0fa3f0400700186ba6a640076a680066b7876a0199a9a0019ade0049ab20039a6a0ca81be691800a69e84ce12c9b026a18c9610a900245f90168168509002c59e0ec84fe406915a002856106fda9a0019ade0049ab20039a6a0ca81be69e859e0ec80a613fa12e0e041bf0b09ac20049ab20039a6a06f9b0a1568cc61f342c30049ab2003853e69a41bf0199a9a0019ade0049ab20039a6a1569b0606f901245e8ffe4138bea6a184b66c08eba0b8871105bc13205b41bf6a6800e69a84fe14283ae0ec83d63448d2e69e9afa6c08c123908bd631d40676a680066b780126ac800e69a865a1949a866b582c212d84b26c09a4668b847606f83520f39ac281680661d787921429b0a40482e23ae917a145904e1c540670019ade0049ab21969a860b084b612c9a9a0039a6a68b847669181be81680660d6850a405917e3e581510d6c00e69a80060b09ade0049ab21969a8612c820a6a69a2e69181be0d483ae0f39ac20f59afa12d876e1bb86f26c28e4e18e9afe3029a2e654995616f85c20e19ae623988b64ee835a52d43872f6884a31f435b3b98b160bf43536a69a2e0039a6a01984760ca83526a680066b780126ac865a6a182c212c9a4668b81be0039a6a11d84b63f7917e405a05a14142c30019ade0049ab21969a866a6800e69a832a69e859e0ec82c269184c26c08bfa0e18fe645e8fda68b800e69a83b20ca8476019835339783590b0da9a0039a6a69e83b20049ab20019ade167832a02983823f98fea45e917e3f68f66412851e68b806604a835a2db8015002cb6a0ca8fee0d48385001c0060eb800e69a9a9a0f383b20f59ac269e800a6be40773938639002c0126ac800e69a800a1569b05002c5b239087ce1e18639001c00e69a832a0019a7a12b84ca1319a9a6a19b02691844a1d890064568fe23978425001c0126ac800e69a832a01d9a866bf8bce324846210d8516158915a401842e001800a0d682c20e045630ca8fe23fb835a000838110dc00e69a84622f3832a38e917a3f68b7101dc0126ac800e69a84be6a69b022fe84363f9917a4488fda32f9b020049ab20039a6a0ca9afe8168bce3238cc20d688a601d87f1004c5661b480126b0800e1589a69331ce9a6c145670049ac20039a6a15b85726959b060d185651d8cc961d84bc302f8a851dec2261ddc346149476304c842d158c5626b545030d18d8214b42c31dc8fd9033c346) (ReplayFast.packedGroup 6 0xc794060c295162d187ce0a8863a37a96960bd96d203b8c322608d636b4811a299c07a0b149835b8831e501830a54596e62608b463588a62392a08a6b181fe7ee42f75b8830a545831e5018dea5a596e626082a22a98b2a2b28a667f089aa5b58b222d390e643a918a460918642b82f65bb8de62e88e61299caca5b8830a5458dea5a58a663584deb2d19159358d6e20c295160a8831e5018aa60958f1a5bb960e0a38fb246291860bd4a675b8831e501830a54596e626082a22d18aa62ca80d629996d62c88b4e439918a4618f1a5bb9e360bdcb4683596ba06287420bd4a6726a818a08142ff2d182fd21fceea4a092862b28c622708e6a39b8a6629c8a7a37a8de221b887e2f8808203e8bae8258d617d4cb468185e375a5826a141a08a81896ba06386e639d96da3358ec5541d5065b85b070948256545836e5a54983253a05a2605a6722288bd694c07a8478119679e05220f56170c29515583c23208f960d358cc9e35855070c2831e545940618d93d72d182a209a818a0bb4c872b28f323188e592e8caa63638dbe5b789de2c78ba1288c18a286c2ba1d086532d182f50dac64a0da45274418e210dbcb42585436b5b8836e2958a5e29885262b3863a5b480ee5ba86220daa13e19496ee3bc9ad2047830a54582a21f3a15204646534a0928639e8ed61948e9d0dac63a5b480ee5ba86224a092860c2831e54594060a887ce0b3a1521e4811a3a6804a0da9a666b382421619a51149d6ea5b885262aea1425b745272ae96de5b88eea2c789de18e96ea1888aa608f8da628290ae46091623888e2e3758c2e5bb8f1e5b9436f5b88c860db863a5ba86224a092864f596de27a8a225b98f5a30b8b420c2831e54594060a887ce81f82ce854826a09786d23a69696149804a5ae8a1a145817a7d589822159f51288c9ea3ba86222a98b2a4a092863c796ee375830a0c795165018b460a887ce27082ce85486d23a696ba2889b0608c8242461804a462817a1e48fb2081824e035828d4f5d6e2321836e3ba863a5ba86222a989de2c793d65b98c2e08f8da654153d75b88b1e2778eea18e86222a98f1e5bb8dd608f8da64f5561709a8752818436f18e96ea188928285096de37e836e58596e630b8f067f39dea31d8c0a78d83b27ba56174a0a1425b78dfa0db863a1888aa62ca830a0c7951650182a267982ce85286d277a96ba585918a461a1466c1ce768358ec25a5826a6c15617188915e38a83d67ba4dfb27a8dc6585443737e8435194cdc636d8651850c63a1888aa62778b1e0c2951608f8da628290ae46091626798e263888c2e85296e5679cdd637696ee5a58e7a06f4c875b8a1425b7863a5b480ee5ba8c3618899e60c2831e54594062d182a21f3a1520469ac63218215679c63a5ba862267996d203b830a0c7951650182a21f3a152046a14e6b4615309182c5853e13e5baa14b3bca14783996ed850c63a5b480ee5ba8c361888aa62778b1e08f8da628290ae46091623ed8e26292828d84fd6ea18e96d230d96e63208f067f359e72d09a46679613b2cf880e2a161371fe888a335884281488ed1e4cb461e46133305886d845cb3a8455ad72ce8cd65b6898e2d650836b59081142c7fa823883e142908984bc56220e50874548a424218841846d4fa389418305e818201261172698b59843c986235505f417878183dce8239f8bad83ccb163aa60ef45a908183accca13660e739e875658960e32ce8f3e2d760df38a915e836d18a2cc91863b060d739d8b321c18dde3b0560f58396dd406cb3a4064fc32d08cf23b58a7a0648fc1330cb4620389963304603180a0cb3768e2981fcb461d582f1816c18e5b641bf2d1875206f605363b90797d3c89a2374a072778a056c1cb461b9818a0be5b032ce8b5d6bfcc2e30d97016b9c7c28045adf1fe88416b5d16a4525a8724b8b36405899a26b962a5b496da5b5907a05887fa222918a654562b405899a5b4962a5b64f732af960d260c96225b894e5b596d226096d9005c0164388f7169ec9c20845a573638e2d691cef25bb4d772038d7568be0ae3ef562338a8cd6588916d42dd0fa42d595718e811e0389aad654d09223c58ef462909158bcf3e40556272d09625583c9ea583435327a835158acc362aa80ea1fe894a21056273c78cf63b75623354914f454914d587ca622a08e61586cdea3128e59585c7d628656132d08f1a3798ed9583cdbe288560b2d1a07d53bd02e43953d7282928b53e8e21499cc2a21045d730a8839174c5d22a085d52dccdfe2d08f262dc504330a8d51141cb461414d872ce8f56406463b4a294ee0c296224108ab65878d860c093d682a96122ce8306583863a58a92661b78f462d889c626c9626320961630a87c280487e6581c08a0b550434a294ee0c296222ce83065814d874a294ee0c296222ce83024f583065838d863ba90422d7962e297872e2dc5607401960d541ce2e28294fb31191614a3cf421e8528b2d18d86456c26a0a8874a0bc5133))) (q (q (ReplayFast.packedGroup 6 0x1b485ee36f96ba0a38c121458fb23ef87be40ba0ae1688a4220f4ba32c78da62e85ac35b8830a5459ab306282016a1d1a239b5a6f2818c4643a8b2969acb261f0a12e2815a472bf9199455cab63b550a323b8d464289155657c23208f96de2ad8cbe6c08e9a0b552671fe9265655c25e012562b2988e6d4a1c0d620f417b093825239b9515004c0124a1817a18696e94a1d6e2004830a54585ee37a9695004c0120e096de2a6817a5ba928658aa0aa2d896d23ba8f3e3c896e65bb8c2a3758f7a38a562b004838258a550753e8a014a1c0120e096de2a6817a5ba89de09f827682a8b5a2d896d22968eea3cf8f225b996ee30a8b323758e2a45791621c490be311882a1fe8a065b68ade2c98ebe5b58cca4a0c89a246417b2b18b59004d2824a196e200496ea54199520c295160a887ce65596de05e9611655caa62c78da628290ba311837a43a828e2ca9b0669159535b882320c29612545562b08f96dd589c88a23c4d770ab86d20b24ba32caa09228240135b892824a195060c295160a887ce00496de3dc817b8548242012817a08340130c295160a88aa60bd89fa2c7823e00481020b1824a097818a0bb40130bd9ac20048ba218b855a5a58a0a1338d75584c2a20b1560f158883d541c0d608551a305788f13fbcf063fb518b0058b75461ce763b049270648925460c80a2dd513f3c8913d45fcbda1fa517b34588ed45accca0e584e1459c396177515b3638ee5454c08e826513f37f912739e8b5d447ca4220e511b33c910b39e8e39440c88a23b50fb02287e9174c39617450e333588ed437c07a0208a1d098c2620124fbb3128fb93decaae3de415b11b8159436c5ea81b4d772a6a071264c99235d47233c98721419c3c269b4b4f0f2a0c50e2c32e0e243930cb83911f1c7aa1f147cb1ea87c9283c9de28348f32cb88f1282c9de2824a032778a012cacb2a2d34ec32cc8ec10b9cb360b94ec72cc8ec53afcb323af4ecf2cc8ecd23ecb2e23e48ef2cb88ed23dcb2e23d502b41990292bfd0fa2bf500743e9005431d17e431451b45f851941bd17e41b50d745f9125326d152326508f454908d3fed1523fe507745a9075434d16a45950af46090ad422d18242250234609021430d18a430505341491a1433d05244f50cb4149119202d0e22024fab4388fa93e3d0e23e3453b45e8539326d11e3264b774428b75431d1022dd4aff4378afd430d0d62bf50af4368afd293d0ca29350934348a4d41dd0c629350074338a4d400d0c2293480b41d88093f8cbf20e3c32e0e34fb72ca8fe13ddc03a14c4ecb2cc8ec93b9cdda81a44372d084353b7cb3a3dd4edb39e96250d6c9ea0d64ed72d090011d8cb3a40143330cc87611f3cb461f34e6f2d1a0891fbc34684247e31ec87e10eac7b21fb41430d081410dcc33a0dc433f0cf83a92d8cb3a2d84b5b2ce8b59289c9ea2894a1f27a8a1d228c7ba22847e71ec87e51fac7b21fa491f2cf891d2d9cb3a2d9481f1ed881d110c34211049232cf8921246cb3e24649272cf892524acb3e24a4e632d08ee538ecb423b54de32d08edd2e8c00e69a40130049ab114cc34614c45370d1853514bc34614b452b0d185292dcc34681342fb2d182f90bbcb460bb42f32d182f12d7cb423b64b572b0a11521fce7a584472f1cb8b7113ec34283f436b2b0a0850bdc63a0bd8b3a0da8eea21f96ea13e90165b4901a5018b5e2d88a6224b962a26689ae6a1907a5b696d6545918a2cb87fa222a08a424815e23c44fb21f96ea2ac836a3ba863a5b98c2e3bb96ee39e8b5650180e213e8ba23ba8d632ce8ac22d74b572cea0aa2d78b625b48a5e2ad892e26789b203b8ed65b796da5b58cca1f08b2e1fe888a23ba052211487f0da886b3ba8fc50dacb3a18e85c25ba836a1849406038962e5b4811e3cf995e2d8892e58a899a26b907a5b696d6655918a1fe888a0749951184cb3a2718f3e2d8436b17096ea2ce863a5b98c2e0da861250180e213e99566ab9f362b0886a2d546135ba863a5b98c2e2ce92862d7a0aa2d88ab65b48c8226c96de03b9b125b587c221fa0110dac5c25ba863a5b98c2e188836a50180e213e86122e8c11e3209a9d184cab22ce8ac21cf916645a914a2d6892e3549ad6184473f38a8dd6184cf225bb436b17096ea18e96e630ba0aa320836a2968ab62d4a0aa5b486125b7863a5b480ee4a19afa1cf96d61f0a00621fc0821f9473f08380b2046807a020a0d20b1461325689465b585ff5b68192828436b18e96e62ce836a40096ed0dacb322ce8b5a24b8f7682a899e5b596d25b68aae03b8c3284d42f718e96e20da95060c2831e54594060bd861237a969617f863a21f96d203b8b465a5873e2988e391cfc2563ba8aa64a09286583828e3ed918242b8ba239887665868de23ee46130bd96e20c295160c7940618e86122d187ce0a8863a3cc8e6e1cf96d203b8d6139bcb462a08e3939ac2320b142f75b8830a54596e60bd8efa5bb898339e875658442f718e86125b996e2) (ReplayFast.packedGroup 6 0x86f465b0c295e9164c232164865a3699931196c82e08c865a8558ab239d88264648f5e1c18da685e482f36997ad164c65a8558ab2388915e1c4859239d8825164d7c2164870257d48273b0a0d61c28fb1196e1562ac9762608956e60d8da686c86590dec9de20990aa42e8c4642f837a458828e20b8e253ecd54a55195563699f8928acb262229a6a34c88bd037c0de462482b4418e29209c9de28a8a0e20a828e3ec837a42f9176209482b20a883642f915e38961bf095830a41295ea3d7919283561ab0c29569301c256145a1ae3778e761688f5e464a1aa3b0459357d98360968516412903240885be164974e0d284a9219cb26282484f219884e2a14c033018c022a161bb2c78a0916fc6b216f61b7256856564bca9a2ac8aa664b618386095ed53ecb2653e8a095aece7619648cb2c988ca5ae8a0986ccade82161ab86aa1ae3be830a57e61af0c2960186acef23c1a1a70c295fd868c30a554619f0c29531866c78e865c6de864c2ce863cb163a95fef14594357e2cef285f457f09282a60b345537e2855215f9f65154c5521569df57e2de167e29fed3aeceba2ca618b552830250d618755b830251561830c094d585fcb1e821617b5eba14f0959049852e14e85261772a5a1733698b26821616f3a1869d85ac7c228161670c094d1858c6c21c557b73758dda5ed615f0c29555856c3ce2ca61573758dda5f0614f0c7830257c614b4f3830a53661472668b617e2c54a7e261431db919d42dd02a45d502742d902584fc9ae2d860db1c190493d8e0d637787063d89191586c7da09183593aee0da4394c87321961a3ae6137181950d84bcaca318886d45ac15e45a61170078111842ca9222f4b7303b86390b4cb720b448272098e25246ccf224660ff3bb974d834c39a10160cb3c98e7a1b78ea1831ca9a2a99735826c16217f609328096ba233608f2c9a08e5ae8a0181fca0253e8e1981ad00645c606337790764645ad73e091755bbc80e24656eb83d8e9d185cc2e1858e2d5b9c2a60b156e32c488dd5b7ce9e2c582c55b6c7fa44056d72c78a8e25587c269b56d30bf819f065819e01256973c68e7a3798e39583c8fa0728d51317cc5e2eb50f341390f1545c80e27454071c090491cfcd0233f842d09ec7be3638c1105ec7520bc4013004940609e817a81f85c258b8f3e5ba96d26c08b620398ab624b89ae5b796d62c98da6583427b2a98ab25b885c25ba417b5b9a062004940681f85c25ba827a2ad9b023ba861a0c095160a8969608ca06a2ad9b0200494060c095160a8969608c838217096ea186873e5b58ed65bb8dd63baa0622639ad65b6888a824817a05788f6425909a413908a4348f524658e220a38ebe36381da2b78c121ef88c181ad6d2039a069824c24e29182f223b86e6822d04e4658ec95a5ccbe3a682c91cfdb023ba85c25baa06200494062d589865b496da0398c2a1fe873e82c884109ee07e17096ea5b9a06200494065b796965b480e630a8302545823e15996d609e8eea3bb9b022d896ee2978a622618e7a38e8e6e5b68cca05787fa824427b5b9a0625b7a07e5a596d2004940603985c25ba8c2a0c095160a8823e15996d62779f565bb8b32375827a2988e6e057a08a00189865b687fa335a093210a05223e608b02c8a67299811109ec01250180e617096ea2d69b0226196da1fe884241ea0ae42f916e09e873d7d5cf223b58e7a7d545671f08b261598a055a5c5c25baa0622d58ac25b58ed62d69b022c996ee2638eea6b596da222823e05e815e23d90963118da6282417b00494060c095160a88dd605e8e6e194826a1b996963b2860646491963d4904e0a381c623d60874a28a0981fc012501831e5b8607309585ee0a3606324b8012501897a25d96e281896d181bc8ee4278ebd81acc2a3de873d583c9ae26696d65b687c21fe960e28060632b08b59816cb0e238604f37f8752398600703588797f0c6d23a18ea52e8caa608f8ba1459c74a4595fbb2bc8ebd7d5ca5e78dc7562d75b07293a0ae2105ac32ad8b65196c65a4418ee53f6c846158c562280453b14e8fd9327ca4620f49133278912228595f181a0c9654c80e247561722788d917fc7fa23c41ff02087e5004c01224b81fe17f96d682a8b625b48f3e25696e5098c26e09845ff07f801224b8b623cf8ede2968b565b496e625185fd0bdc7d223941ff004892e0bd96e258596d625589365b496da04281fe08456175b8801224b96165b489427d396d9585c2f6004892e042821507fc18e585401300481fe26c89be271899e5b596d25b996da2ab87fa22299525ba8c2a6579a6a5b78ab63b59b025bb8eea3758cd623b909a434a0ee38a828a210595317081fd22fc7c228188be5aed08e42c41ff00496e22a9830a54582a26549ac203581fe05e8e6e194826a1b996966c196ea181828e3ec82ce40b86d241296b96c1d6e20c295160049ac207f8e6e09a96960a886521b9825e298817a0bd810a5b4810203599522a982c60b3824a)) (q (ReplayFast.packedGroup 6 0x267819224749bf1ec87b62e58b862b089be21b88720428c758bac6de8658f4641982ce0a482d608c87163c98eea8ba82520c2938a4e392ee2ac8dd61c28e763b091924668f5210a82e60578202035861a0a35fdf2cfa2d9788cdd687d5d7b26a88d969fc0d608050670c2830247e43d37f793850efc3be788906675e83d269f62ef27b87b63918e322a162eb00986de1eca08a011824a0b562e71b687a18b8c9b623562df1c987998b6c7ba27ba2d70ab8e862c648d71ec87ba23562d339e8b428b3c7ba27b82a22c662cb8b28f0e3c0939d8b2d32e3bc93398b1c7b21ee88e18b0dc0a71684566f762bf1ee87b624662b7270810d788c3be6a79db20ee9e2184bc7b21eda12d14bc52e3be8f122eba2ae8ada17a2eb8efa1ec8026011a2aa4e7a08a09262b78ad93398aec31247662b739e8b421ee89ee2c6830a0a892318acc26a177452f2eb852e4c68efe4e3931a73fce7a2d087ba27b8b1a0a89cef0c1924d14bcbae8ab938a009804600da2b218c862a14b836649d833e4b08eea1ec8026011a08a4dd824a08f9cee14592ee1b1c6c61c7879973bdd0e73b83b273f62b33ba86de1e862af3c28f063bb938e4c6a2ab1cd9ee9420d3021f093092bec9466b79082355466728583a9198c6662be8661317cc5231762a70c094198a8ccee3398bad8a7c30a48c629b3bb95ed8a5c30a5944b4f0cb8b4d8a4c39a034628f2d08b3a3938f5967ac3421108b9e012597b0c1952929bca6e29c8a7629599ea65e628b12e82018a1d9ae12199e18a0cbde0ff807e0dc59eb12499e989fc7261e5627b56287c255f62774f486ee518626f89b95995d7c70a5d7415b2f2815954ec822272550b1bf86fa1bc953953ccb422d194f22d08b4654294f61c2965d542cb422d186ee1bc950989cc70e1c19559898c09e898626f1c097ed89ac09e0e34bef34a8bee30e46931a48759899c0a6898564724d8eb953cd63a53c86fe59162632fe8389897cc3a4328ff54fcc30a0c093f13e6c06a1f18f9a055604b016a049896c73287047171b48715869cdd63bb8ebd830c56e1509d9d824e09215b8542773609377985567d6608b2af8dbe3045da71f0895a80248632188bda02083a943cca9282442232a789422ca413708881360124a2f2538cd628b8ebe28c8a422ca90f223b4a2f465919a4138bea23b8a2e2ca5d77335917a377a08969dca9e25b8eb9697dc0e76984927bd47eb0208bda21887e90f6e1a665143d7375a2210f1cbe23ab43bf0ef83d60f183e269743bf75d83da0ef9a7575ddd766985aff18e9afe8309751861c07a0465fdf4e28c2a4d05def8619fde77e848277b5fdf11c847a7f7618776a9f021239eed7d1d6aa14596c57bacf2685f5ecf861831e0c293ad770c5921905d2f7b39eea151854214f9f4674b8fb277062573718e9d894d0ba40a8595893dbaa783848676f5f0b7709bae1219e117a4c4fa32981422c65c7f7a49f0a1149c7d856e15a38a5d770f29d75892dece775847a7e162470a594061c0a245761dd868929b8a1129c05892c45e1149d9d761dbda7948476761624740c904619862432ad9b01461cdd6461623f2c88b2988ecb222588b2988dcd722438d6588cc0860238a1d88bc102085622b2ad87612bccaf223b62274348ffd3f5d1964139179099c2b25849f520a8865209182663f5622338891063af43532ae8351887c2460b5621b4348e29060c2b2060621703d81860804a4f23c904e293418306088830ac82fa1948266220621305f8186012620f0aa82a604080f6012620b26a82153d9cb5e3d98de1881d1521036203063820d87fc10a08461fb2538eb987dce763ae61f304289aa21d61ef2e68dc9847c10a84761eb096a1e7835a14283642b30ac825e0bc61e337785a1877c70209694060a5903e10a82e5876c6de409c2a20b245bf282902616f61d711d849274861d330e80f2873cf8e44561cb22288f5871d4d63bb94dd655c266655517b256888a438c7fa43848bf256888a45e88bd870c18a19461bf2678b61331cf2e6c08a5e2988cc581ae06a38a61b32b089be2d95b072cb87fa6c161af20ea0ae293611b2a5a11a28261ab26c8b61501c25a50158171fe9815868c2a62288b19866cf462d8617f1b78799164c59285ec6de0b560932c987c2824453b0288539857cda60de458f2829026163611f31a89c221d5d8f2989b01116dd8e847845a796848a6f5611f112847611c9be1116c45a1179c0d763dd8e7699b861199d81763e11e6e0847e763611f114844e6e45f8b087827145dc01a8474fb30218f632f9a129164c6de866884a1648f461e64c0757d88270c094dd196c01e00e8249164e19a1b7a16218c8626179879a3ba8f263d08592196a1a2209882f0c29575209e1ae1c18c05196d7be60c994a14582563d845931b7a19a1e68f263baa16218985e6164862685882321798fb2196a15e2a88dd620b465b2a88dda85f88261964fb32a885e636997b6196882620bc30a3ec482786a8706) (ReplayFast.packedGroup 6 0xd0849d233c6de89f48c72318ada233510744182da7b3870a301515b855915a39da30a46490d22ac8e21456c2da45697c1590d6c65908cb60d384ea76d63a71c2974e5a28cb61aca3a58f2d3f277ba3c75b196bb5d396ba5aa53f34fc870a1c097c14fcd8361c39761441c2da7b38c064fc8e7630ba30a4418e1d0e6c39a1375acb8eb9ac96b5c15e6b545db2978a6217663c318e974e39d8ab218591068c263bf4418ffd45fc85645f63bb2418b198edc4aa8df833a88580498ecc086092538337693818ebc2820a29a594fdc3024fd5fd37b79fc634a9fd18eac6068625ad72ac82523889ad60b960938249d4673d853e74c45cf17385ca2a14a572958b196b2dd4609f9ac98e9c4ea7bd53ef0c093ed8e8c93688f639f051a30f1b78f42864618346480d63d4828d21dc5c621d60672f98365448cf4285f47ff44887fd456c702096904a40b915a3015f63186a17179fe1725315e2304e84e1654c1a6012592b1b582d5648cdd685c532308f8da62194957388828221945071c2918508ec30a543414708e8f6a4c8989e4ca8b222a8814661589562ca90e640b85065e082560c7947a1f3992a08c96d662482463f781821b4992164ad61208e59231b9904a5f9414708e8f6a627932a4c882a22d18e0664897823768606584831e51e87ce18fa172624961a32c8fde37ea3061b4801210c97e61de851670c9f6277181461179e7d648c23a3da989e141c26a2c8831e1419f5239b947a5f9818e648893662059232a886e61d49e2262b5517095a1e54e0cdd65f24a070638e6d224c87a545887508ec23a627830a5644803376a0651ffe12628943db255949508ec6de08e87fe494925657b831e4f283da1cb95fe375861a85c880257843db1ff954e095871655ca1e60f6a0ca7ba8d8e1b98ee616090491ffe3a22cd823a1b7872e1c582528baa1820c283da4e0982e37582961c28e763b0918e466842a0b9815e1ffa33a64a88035868fde0e9c26e03e83a51ffc8862229952648423b8c395ee56b8ab22c889562ca90e643b8712434823a5538ee6363a0ca57fa0d61c5957108ee30e2ac95ee2c895ae2558b2a43b90d243987121b78e061cb95fe375823a55c8e763b086e61e585e61898f7e38a423b1cb95fe3758ab2381861a38aa39e3df4237281823a08da33a41d8a02223889220087fe3678d92462630f8c3a3a31c5830a094982e5eea1e6501994640b915b832915e456630f1b7872e1c5861a8ba83da8608dd62ac830a637938260b928a1c28e7664a8ec288791923f790d238a8c1630da30e5a061830c2a1818e7c6261c6630f18980f60e884111b2c2ae1b282cd489cda6489576f30a8c2e4f846f71bd86ee5db550b542a30e55e4cb309082460124caf32c8cae431639b2ac861e38a63971d3913d81fcaaa2c987c2369a07d449cf22449639322287fa895638f519a38b0c0957d8e1d53e0c0942d8e0cdda37597898dfc2aa0b3637b51b830256163771108b7e84a63731ed89ee2a141470aa81468d282c62c689ea19661a300e89f6868636f564830251e4d4f32d8d4d8dad55a0c094458d9d59a8d8c302520635f0fe885602443a706183a6034625389488657b5dc2a27f9b55798de6212184527a55e637c4846e7985ccb7b59cca23a9ee18a4c8128a4635b0258be63a763571f08c36804635337592898d3db6e6d2847a6d542cb2c58e920b2634b2c58e920b340d320480d18c3c6ee8c3634739e8cf63c78e398d0e3420c3832657763434f08316531512b2a591298cfd18e41186698cec9de2c990ad588cdd658845631588839387ce1e28c8e2d8cdc95a30a8565541d15e1c4a0f9489cb262a58c2a1f0950638b52234889226012528b2aa8b261f08da64a25d8f76382f978dce7a78d516f256916d87bcb7e87b59532659951895cdd639d8cd681b42df2cd888a1fe883a41e98ee42f82de23c516f2c987c245b4f6739ea2563d9516f2ac8ffe30a916245b8c4682b8a0609f88453dbe3061b88f6d8ccc6ae13b87818cbcac22638b5985ccab208fa1718caca5a2d6632708f9a6982cccbe2878d8e1ef8e2e82c88398c8ccd624e8d4d87fc9c287f631f2cc871242fa31b2baa3098c5c99e2d68a5a298891e2c482ed8c4cb2685a630f1ba86f255562478c186e283c4a2f3be8a2d86dc5168914fef2a4a1b52a7ca9e3fb45672a4856569aca9269a62731bea271657cab2657480b1eb880983ecef68c346672f8866505ec26a05e49932d089910d1c34683e4a1f2ad8a1d37ecaba37e630f39d86f28c2cdd63b0491727a89154a2d28a2805f8f25087fa23b49132c6813e2445c4b7e59c4a22d9f8d8c1c6e20b361c30a8a1c1896c2a289662ff1b782d60098046092a22a8aaa2c61ec86de0b58026011824a822884a1c5928e1e586e68ba8b9e2e98baa2e58b86495852e8bf63032a98a9a4dd62ff48f92564969262493922a2c889622ac9e21680d9ce667855a68062fb2af8c11843c7b21eea10d8bdcab630462f31ee87b6)))) (q (q (q (ReplayFast.packedGroup 6 0x83b904e10a988238882e622287fa3638d96059816a23b90063048cda2b589e61ef8b76230883e0148015421cdfe1d38e6108dc7c22c989de0a582522ac8b3637582353efd0863ef53173caa1454c3cdfe38e50a326783813b6cf2a4064dfb37685fa3884917222a339240cb4e02783291e3cdc63aa40df1c580aa4fe80de186825202a83065df8dda501a1de879902e0578302629915e51d8ee66578d8e1e381463ff8c2e614965204282011e3ce7a3c78e9d037c0aa03793f9147ce7a108cf1e3a940df0c180dd107c74e3b640df02a861a1e388a60378e7a37f874e8d18e620518cca3428d0261f893a59a988e10893ee1d389021074423381864a5949fa230b89ca7e98dfa31d441f37fa34639e874e24540df0948ab20a580aa38198a6375888e39da1720c0a30a6239476463919246690464348f5210a8e220b98d8e03781463d68c2e30a8f6e59498520e5961a37ea12a58140df0578d963688d8e2ac93164c3a24600486b219a866e157851e10784220a380d60268212270985230780dd1e3c78e428490339e8dfe398931a4c488a63b68e7a2d08901428c0aa4fe478f02a861a53e86e639e8dfe3988d0a3328eda2d08ab238186ee051987e222893a59a949642882460c0947658f864a5948c2e351966e17183662f7878d58fd31a4c488a6240c24627a890277b50a302a86e653e8e7a37f8e62332861a34286ee61f8eda051893a59a963e5254d4735190a24528a42886566f32d80121b884a959ac88a2aca172369823e290886623b966741390b158fc6e602a94fa3b686ee39e8dfe245ce62342987e2d081463328915581cc1630a840e0429851245c93a222931a4c489161a298520048c2a1fe8cb642854fb53e97e21bf983553ec6ee1c298a5240c2be2c68912080820e0428902272549762386ee60853fb0c197e14fdc21624382014fbc30251d491758682c60aaa0960988915255cb962e98e028dc47e32e18b9631c478f7f19c5622d9fb11c8c216080871b06489c9047ca9682140ab1e3811e02a43c716488cd047c7e22298e061c886de1d88f462b083c623385e6164a162047871a0c08e063448c822ac976e80489564fb888e1f09449255d3fa255949d4fbd48e5148c2a22353e33d1a1911c8e0aa2ac87e234488a638186de3d188ce4f68b621e6a1be1798592858892e1b98c821c693f62778b264fb87222cd963e59993e259b53f73818d123208ab24fd98da5fd966a30b888d4fdc25230a99fa4fd82522ac8b36375888e605a0694fdcc2a2ac967e64780ee6c187265ed53ef30a9ae54f6d6061f942830a0828a8cd51833759f61301c61a48947e32298e0623385921f886de1d88f468588ac21e6811e0f186e61c685921798e0653e8c068518c824fd83022559495301cdd62ac8b364f6830230189de2c99182512948a4f8c29639d888a691a309301d452301948d4f6c2524fb83022778b364f893ea4f6888a1fe829639da33a40054fb4fea166460830252753fb0c093f9460c7c203b9af5456c23e894495730d80ee6c447e3233859217988a63818d8682a86de3d1a1620f1871a1f88dd62ac895685c98266348c0730d888d255e17259e47e33818c825a498e28d599390f1c3c61f8423739d870a8c2918e4648c4608d48cf1b78f461e8488f3758e761c2a0dd02ae1621e380aa1798ab21d7a39e2238dd6233a17260848cf37585921798e761c2a30a46490d238a8c2e85c9675223c0aa1e38ab21d7a39e2238e061c99dc1223c5927ba99325a28723369823e53e86151c6c72e77040ab02a8722456878e0b6871a8eaa1560c09e7d02ad15a1e3875e0b6a39e1b787a23c980aa18188ce86240ab1e586e62ac82da3019ece37582522cd829639da30a0c0918e464919a53191ee47d8c468ce90d210a89de222888e25582e641d8d9e36480aa45b8e2a3069181456c78e1b78796456992a8c182a67e5c24a021807a8a2849d456c7161d7a39e1b787a23c9a27e186915a32d9ede7e5847e7165ffb32d9fd17e6dfaa7b49c4f1219c4d089c22614c478f1e38d8e1b79f478f58ead20acdd620aa30977be2163f753f33a08441456d6c65aaa1ea5d3482b30b88291e3e22a1e3510732d84f20539c211e3e1621e346c31b082cd1e3e2aa1d7a39e1e3915a4fc862617991054fcc78e233915b0b6861a4fc915a7b35ad72ac82520a356bb1b78795245c812245564313e8b191e3d6ba179a17a1b7875e8e78e0659093f21dea156190878e8c184aa0a49ad51e3ddee1e38eae3eca3c632da24a7fa854a7845def4fca3ca3ec83fa7ff9f0634d9ff96b5c3f66b58201590d6ba85e86de091875e8e786268f7a106590a3a68f08cb677b878e7d09fea11c9e115aee17a1d7a39e233861a1b782467d1a3de84196428f696b97d1e2fe1b78242091a3b61de861a8349f9a7b99f5e7f584827d160d30918fb28f480f683463df1b7a30612a8b168198ea98f6ccb67e59ede11c9de58f5e34a3aa63d33f7834211692958f3c33a) (ReplayFast.packedGroup 6 0xb883a22ac82520c182e21c58b36186830a5f8985230a85825df866a623823e369837a3878a42457916245c98ee311800a2828a0e6b58ada1ef80d6324966e61f466b4c4931a0948e7a2d0866a24b898a1f7987d160d406160995d1f7c74e8858f661f7823232c933603591551f7c2c60b5a0963a687de289466b4c4931a885889d0b8c3066348b4a3c882e202aa24261997d6186866a3f0e3965dd44070e58405368c3065db98d20c296666274cd3411866d236e2e24ca489f27a88da0b1889e2c6461725098810bdcf1e39e8fc1051c1460c1861a381864a34482f62d2a0aa02a86163c88da226c8ede1c583822a290f6597963a334964943dcd123818c8230b861a381864a2cd825242d888e626985e08f80ee7509a526b150b75fb97d25f78dd608fa15d368c61a6118da259398762aa80ee0948dd60378e2a5f5917235d800a08c828d185ce06320a1aa3689fcd0bdc3060bd87161858c2e8a546170c297e262985c72ac80dd0bdc3061868e061928d1239e98d25b68716004830a59497e20d38ab230b86b263682f6623823e369859642d86150bdc5c632089aa0bd45c77e49de23a697b5108cb4a1849325051c3061868e0619281460c28422184a0aa59598ae6158ab230d871622397e5108c306627965260889b643d966a1c588e613e8012171834e6e3841f779846e76241470c18e7a5db841e58c86a6108814558cd632381864639e9816636df9e1b880128d69dea0c2834e5945633188860658c58173c79815107d76e0c1841d634c3060c2982302a9869051c14661b87165f986b200496db5b689aa59a441f10798170c2989d5ede1061718246289576f0c18b4a1848f2286a9325249c99e249443710da0823a7575f26c96e20b356db8c1868a1b88b123aa88e2199c08a199567f3c8a1a9227c89e32c567b4338ff5149c60e1495677375a0dd59cc086841466b376866a501566f0808216057892e23c4c1f3758c1e83e566b5b8a3051bdc6fe1bd56673c78cf626d8d6d149cda6375852683e56633b58a5e449563f31a8f59581c3c289843a3042a209034c3a203444f730b84f63545497021a0654fec6e28df53ef1fe893220f53370a39a2e6b75333057a0a14c9c0aa61b531f2ac8606376a0694a0cb120b352278b0846e1219e55236cb1282587de2364bc303e8201031c0c62f04167256816505fc20e085817e02c8049455c17e080514b26c8381280c9b628050df226898a2374a030b1a20e08547db1f08a0241740931f690de88c8091417c9325b64bcf2f39085030c7d22ae80c203e88713b6d05e3874e2f1f4a1f1374c4020854da336898c230d9671368cc2e30a9661365c9868ca9281355c9862d6490b2428a85351cd0a4214cdb2aa8cd330a80dd309c70e5d74c1f2b59191280d6662804b771f08a032a58b262804b671d38b5d147c6e2147466b40b86692bfe0fa0e1c3868cc4ad7434912919ad15e44a456b3cf899a6b040df37582961c28e76223a30a463919241190d2386856a151866902ac0aa00580dd28ec4ee353440f0e5840d279cf2239e8ed62978d0a38e48c33cfa14522ecac22638b6520ec95e222a0990b8cf223a286d23a9427b30a995d08dcab632f40c31ed80c105acf3e3a941672c98c2a85a9a6a3118a424588ffd005c7160c18015054e0f63a9401718680160b681665fb81528da416700582da375a1725f78ab68da8dd682a86125f48b5a5f9899e3ff97da45798ee45e401718680163c8815245581660c08d6251c9226519416739e8f220b683028dba0e28518b6251c8a5e51b892e38e8cca59a415339e8f222aca0aa3b6a1be6c0a2422d88a5e24b8e3a3328152059816a59a9226612416b613987a30a888a351416732d8ea61b88011054d89259a9881005c0160a582522ac8b360b683028d991d64738dd68798e761c2888e85ca3868c294724639192465919a2ad838242290d23d4914e10aa0e224b8e220b9a36e3638d9630a8c1a30b8c1232fa38e4f787be1f58232091a32e2169ad68de809a222a25628e83962bf81528c88cae22e8fea3f89bb5054c09a3058d3610388c684a805211180f205486963e2401782a8612005816605a984e648985d05acab230a888e3019899059e0aa18480160948ab22298ab60e0899e059985e6128dd68798e761c2888e33597728c28c1630ba222464964a3638f520e58c1232fa12608c840e0359ad5059c382267892e2ada0aa18480162ac88a630a888e622888a1fea0b2059909a45288ee23c815e0b8816a20e827a355966e849a2f608d9a5509ec382267988a3348cce348827920ec2522ac8b360b68e0618fa3821d699d281a427b2ad8ab20e0892e30a899e62287fa82c82464cd933216682363ff8e2e3748d8e36890c63048fea45f83927fd9fc616c9e4508dc2320e0892e69f8f79059d0d283b8e2e09e8839005c2960948ab22cd931e4c9985662b82363758e761c2888e624a30a3098c1e2ad83824639192465919a24b899e42290d2)) (q (ReplayFast.packedGroup 6 0x20d8f9952ec2a248c922e82554a711b9d8151cda420769b2d514cdd644a42eb0baa3b9318cf3e84f487708ca1d9037caaa30a8eee03743bf2708c6221d83bd4f0d8ee1c4910225fca423af43cf3be8dd60f347d33d5a13d0e1d4520e187d251c8fe6167981e4f0438751483863ba87d251c87261b787d21e694710e1c97e4f0830a0e1548f3ce87a1514c97e4f0981e1f4947216794fa2335433145a33e835497f1f48f6a51c47d31f4897e0c193c10e1d4ce0e180aa529541724b8b6125fc97e50c948d25fc5c2533897e5328f0a0a88b562b0a32e5298b5a52e892e3b594d25148cd6465914e28ea30650554330e185c25338dea50c897e5328f0a17e8dda3ff915e1c494525348e3b0a88b3a3b58f222948a5e2988e3a39b54c71fe888a6a1497f17094ce58b948e2aa82a237a94323768b3a0e1a0e22308f3e5298a522978a6252e89327d48e6e2cb87fa22286e60578e3a09588f2534909a4138ef641d91968c6488f09a9f510e1c97e53483865338dd660894ca22394723bf861e0c894c62d5948e3ff915e1c4945383e99f90e1c97e5349822532888e51c960e50585c258586d2514838650c8dea8d043871bc8efe17a838683556171709616223c88e67ec716514488f67e9822532897e5348e763da93c20c294c61678b563d194ce5238ab22d88eee8c28c2a24b8986464888e52ea0ee0a29add67ec97e534a16251487061c293c23f99431608d8221b7947267e8f3e1f459fb60886de84f94c60c89471608df4658394160b58fb211c560f1b882d60b38b122c582a223888de58393c219989a6607c30a53156175859471586c6e28645617212a34125fc97e8aa947125fc3064f09f561f4c32253146cf3a186ce3a947c709a82f10eacbda0ea461722a88321f1435334788ea25f4137185981e6088f063bb98a503ec21608382ce0b5810603e8135030c9aa58683521f4961609080c232c59d31b5884966ccf5685159532b0876164ccede648ca62647c18a39b4e6b3118e69638c78618f4e3b39e891238e58db51a93ba0c594a9634c31a0c193a5224c0120c68322506457b6348892276454f7fb9455152d8da1529cfa1539dd5152c57a1529d35636ddf675385567d958d32b28ac6276461718598d23bf8f1265258d36508f02653582360798ae3bc989d607cef63c28f0e651461718598a11afc71e1af4e1b2a8a1590f3caa230a8fb60f38e190ddc07e0dd5817360852939ace6a4cc57ef0a5825a1c082e55f6cbbe2d387c6458d06e3fa447311c91615edde2211040932ae80915dfcb468b3576f1ac85160d39dc923dd8ee1c488f55b6cab21878e21194c49a19f964a14c803a8dd448f0298389122c2a21944473123848a11c847671c448b1239c221229a5d123c48e124847a70351635b691626e18496697516312091615b6ddb66e8847e77c4ea339e8f223a8567f1d7860e817566f37785a559ac2a28c156678a88d651afc6be1e546c30a886c123dc8fa23d8a427ee418f063a315593c23e1f2414b1ea8fea3fc906e1468f8e1f1814a03c564b008801e19f849a110963b2e6853158cc8361f1473b1ce9ee9583c6e23aa550b542870a1bb9889542d7da1bf981d53eddc218f540703fa2911bdc6f654253332a4a31122fc7fa22f42d383382d10decaae0de5327254960d28ac94628a4fbb3cc8fb9468cefa69d4fdf8878fdd3f6ca923f6450b24c850945cccca3b34e672908ecd2f8d47e3c494e1218c8623c08f1253948635208efa51e408321880820ea8be2399516f35788e5341cd0624a51631219b91455c046009824943dcbde10c439f0e78411438cfb23aa50b76ce81de7354f930408f61185d8b23be98a9160c5821859855160c96e1604cbf2af8cbd368ca8e3684f6766c8b1938bca621784e1f27b8f91368cd8e86e4d7723888e622689d5334dd9a784846e6eb4a032e18ba6372491b27c8dc9227cc16359486f31a886d066c19a654480341b91111f7c9a2246461725b861519ae2120804603334918d171ce7a42145832539849108cb120b143a336388010b8cc2e18042838e59771081c28245b414705182e20e884221c583062cd82522ac858282a89b20e085c630a861a42d888e6268da608f8e1e0de915e458917229098ee311800a2828a0e6b58ada1ef88320358c9208191a262245c761797d26138dd61c28e7617145831c58306160830a53e97e2629988e39d8dd6171e30a46490d21869129160cab21c583060c297e262980de3058c2a38b9851108c3062cd82522ac98d282a8016611987630a8dd617197d63a18d760ab82321868ffe45798ee108a15e619442382a98462ce89ea0e090a22c6892e618888643843a30b881460e887160c18b360948ab2108861282a89b23b798ae5f998560e08a5a37582961c28e76624a30a2779192466907610a87fa0b9933262044232ac82521c58306236830a4c4989e53e97e2629861a28089b639d8232085a1828c243a3634830610842e30518da20b8967e) (ReplayFast.packedGroup 6 0x497b21f5974e1d18d8e0c1952a21286d25b18b66093826a5aa8dde81e90da40890312d9c73600487d6224830664795291f9d02e81e47d70fc87371b7805a3ba87a11c3c6c60c8870e3ba87365d28de678d47371c3873a0048f0a83997451c3d52a0c186c78aa801119ccdfe2d9450b0178e610f9c03601182728dc43bf0c095290e6c7c2142437f2c282cd036c7761de96e5016c05a036839a21f874e1cd86350ccc07a092423b02287e5036ceea0368fc60e640db036805a08e8636004830637a952908ec3f2036c39a18a80da3da823a0368f6a5f180da3da831e0e6805a1798eea3be8dde0958aa618e830a1f593a61b1912254486e614585a240f800a0cca07203580ee54683be1319a790ccc23208f8f7254940db5d380da3da9529036c0da04cc7165b140db0e6862a5aa870e0958dde1d78e06016863a1798e761458296168903240f903a3d7904610a8ffa46486725fb8ece106813205783023328332402900e3ea90521378f160df8d2634b8cd60f980da05c439b0e6805a1904fbf18e971a03b871d3e5d51a5488c366c14c875c88eee5c64bd35c28eee5c04b6f5d08eee5ce471f24b8b6e159439b1c786de2db871e1cb839a321913d2d7c12e3ab439b0e68ab22f4871e3f9872e016863a1798eea2d88f9624b8da64a48b360948b5e5c28c3603b837a3ef9ad52d7c2522cd85e63ba8eee375837a2d7830250252932ac95365468dd630d80ee3de8e253e5ceea2d8892e8908ab2016863a17997425be95263bb8c3603b82525ce93362309725321c7261c74bd31c786de3f9872e0e68eea3588c863e58bd24a4929e8a989c203e52931c7839a1cb8fe63ba8d620c28bd144fd1223214bd354d8ef254a471f01686490e6c05a1928eea1c7974a0c283991c7cbd25cba1be1c74bd31cb975a1c78d862f48cd65d44bd386ca24286a97065cf85025c744cf133828d2d7d01a5c0471f50883020e6cfe654c42d33ba9019016c39a01682d2189862e004871e44f8b5e3bd888e54d4b5f22395312bbc69e14e471f0b486260c180110b4c2d221a80591a7cf0a3bf975914ed7523bd9755016c05a0e68eea39e8b5e37f887e0b4d2aa18f405b4aa80120e685e65ec862e0c880125ec83ae3ba929a4a4974e5aa87462cc8efe37786fa09597461c782d25b186aa81e851639d903240f9072408800a2bb829a0a790da162a0724018bd2016853a81242d33ba80120c1952a0ae8e861b48e5e1a78dae0b452ab0e68eea85f4f974a58ef24aa4c87321975a5d28efa5d44c873218f0683f4c875d18ef25d547d75d187870c2952d140c23e3f6439b0e685c20e6863200483f25e0839a18b863200483f25aa82563ba8b323bf8dde5d18c661c7877e0c1889254a8a220628e6e5b1820e87f8a622a0825e145a07a26896fe3968502669876e5ca87fa424471f2aba0c65bfa08a36f87d63e5871d1d1c23208f8f725cd471f4a5929e2a28aae83196fe36f8c850fcc322004439b3ba979a5ee839a00497b23c28f0e1d387561d197465aa952a5b18cf61aaa1de86d815e359841a0fc84dd0e6c6e61e1862616487321cd871e5f2929e4a596aa5d3952a5b1a156094a0da0a5a1de39d851640c8f5e057904646486723b38fde1068cca0e657cb3bc97c70c295355eed74a5ee80121cca19d5eed74a5ec87560c595315ecd7b25d68f0e5d357b33bd8f025d257a70c694215e6ceea5e880125e68ef65e9830654c57a71d2863d5e8e242164579b1d7863e1d2874e5e3c30654d57835d3875665e57671dc8b4d347cd1e2fe88ea05c8cde4338fad01cc3ca2fc88360178bca5f68b4e32da25d01bc07201b438f0278bf20f2838d310c22683382c529eca7a39648032008c411a1c686362853152dd76641285c2645504b41295ca1d783160c3990a52d861258d9911412d7820a8861e381875e59a97221ad93d60628a2287097a218f8e6e60486e6095825e145904a1dd9c3240c82c6408904608c866211785895e0c31a52d57670c8990958dcf0a0514fdb3f69331553cf421b68ea550ec17a2c5a04d4b2cf0a02a52c76558a854a1c7fa25288f93f6d0aa63b905d382ceea890473f1cf96950b7c2de38297b90b7c2de5e08fda0b797824a197ca38e8f2286a954d4a1d2861c597654a1c5c25f18dd60b797823bd8ab20a8860a4b192ca83e91920c690d283b943a5b6945282a818e36397b25e397a608da2f685483821fe82421ef892e4a18669553c31a50e4fdb0c1954d382c2de0c89781328cca222842df3da954e0b7830a5ee42df68b943a3da954e2d2859e82a97c65e38ab23d1a1aa890a1be2d8979a5ec83c65e9892e2c980aa1f089de58d8c3603b82de3828fd968bcf6a0c0954d67ecaca84e56334a088e1398cbbe58c4b0f3bd8dd63b24a7f1d581aa3988b0e2c5892a29f82fd047cda6186811d608c53e7e0581f30a8ed927cc9f214c56172c9811d583d23202a9301534d3b202a9469533dc220769aa1071c1ae13741bb07181ba68654cb))) (q (q (ReplayFast.packedGroup 6 0x3da80111dfc5c2016831a5089b020958dda2ac82d28908b62298838639b89de057877e5078c2a1fd89865048b2e1fe931d1fddb022988e6e2d88d6206a89cd1dfe2420e189de2d8892e0b488c284f94125038b2e1fe888a29347333778dda5d6456712385661cc80121df831a4ff477f17096b20b4805a184818e5ab96a21df96b61fccf2286a8e391dfc61e2518c2a2aa8cd6588876a1f5473312385663d185c233196b62cc96b237596b289096a60b48d620168da608f861a53e837a85d9d4a09d969e0a891766b4a1aa299448f12385c21598b4a016873254396b20518f4686a80aa5a74733123877e1cc86120b4882217083060048f4686fa2422d8a1aa5cb973e0f1892e5c787fa6bfa3251ccc61217082d22d2805a0518f4686fa24286a880630a825a2cd805a1fc970e5c487fa1cc47f301680a91dfc61217082d2016953254b8dda1df80123d187f11dfc5c254c8dda184952e0b4805a1df95363c887f3890a1aa5498206547477f095805a37685fa3ff915e1c498ee2aa86fa1f5883e8c78cca54887f6249448f15985c20b48b4a01698d20048f466c0a2422d88a8a1df94224e9848e4ff87f20e18dda1818b36094898630a89de81a87fa504477f3d186de1708b6224b9b022a2a2420b4882201680e60c0877e54c95265438dda277825620e99b284f8f964f6951e18e87c25e89fb520ec9de54c892e208805a54b84ca0819b065478986548443739e8435159c56637a883a004a3965e3483f1fe89463358af286945671598306004883b3d186de8b748070168805159cb3237a82d21708aae20e8ab654989de1c5951239d883e3448f3e18488c284f87f22d8952254780e624b888a2c987c24fb856641e823243082920b145673f68566332889d20fcdea20e8ab61c5951239d952617095320b4882254b84ca37582d22ab805a1868da681f83d65478cca3358d96548483b37a85c254c8dd60b4805a1d8a0e2004952e1878ffe457871283e871654448075d480aa5c647f32d293a6123a13e50747d7375861e8ef8b0d1d1e1421a74733277931d1a7c25614587f114ec23e3698379123c05a50380aa508440b83e9192434860e51442d312382d25c0840a004831a18494090b4c48e102801214e848e0b496f210280120168ede86a914a2988ac65be97061879636546818e5bd8f225c28cd61a7870f46490d2514469f2c3a0fa1b9960a5af45a71d5a1c10b4c48e10280120b4853b0c6940913dc1aa28642d312385c25c188a62d2805a02a951a38e970a123805a28893d60b4448f14e8b562b0840a0048b4a82aa32e2d6892e1708ed60c6816f016940e504942250980aa3758cd64e9816e1c488f63b2815e1b9848905bd4263758012187805a45791428e696da05b8e761c5940105bcc2230680125098cd601684f64e98dd622291ba46da1a681b91924658a462018f5e413a1ca0578e6e122826a1b993fe16985a235e816e32b8fea0e2416f335888a1238fea3fc90c63ea816e326453b102962e004a0aa0c6941d102d9522d2805a167970614e940a102951a02a96f23d1a1a9102c59e5c1805a102453b16797060168302546840b3318fe61b0970a0b4d69a54596bd016ceea1c382d2016853a3bd8eee004840a4058d8650286de21283022d9440b1c3805a0b4840a3ba8d622f4453b1c3805a1028eea3589709016c70e3baa24201682d21028b6214e97425cc899e261899a50987d65d580e608fa33514ec05a1c38eea0b48ef63bb80121cc853a85194121b7884a0c0952114ec2d23bd80123bb873250786de212830254b405b016870e3ba9415016c70e016853a1a788391ccceea1c38b6289088220b48e06102901a86a8b6e1b783c66bf8fbd14ec3021c38eea89080e61fe8b2e0b48aaa381840a1cc909a83b884220f8e0e30a8c861d18b6e14e89de00490763f982560b747471c38eea89082d2102805a1d187c22bb9741321c70e3baa24220882d2381952613287c284f951d1ccc7fa0b4840a1c3805a1cc95362bbcef620ec8ce00447333ba870e6c08a620b48e061029f5239b815e23c888a1d1873220e47470b4840a1c3805a3baa13e5c88ef61d1801120ecaee004469f0b48e06102870e1a78ef614e861250947d70b4840a32142d31f5870e3ba840a0b4869e5d4901a5e942d30048f6a0b4473709a8dee45942d31f5870e3ba95320b4a2425cf42d30b49752102975a3bf873600442d30b494220c382d2508870e3ba80126c0901666c8b622a287d25c1972e24b971e03987fa20e87c267942d30b4870d2ddd0be42a8b75398e2323d8477f84d9531102c40a1b144cb54b953230a9519102ce7a1c387d63ba8e626c0a0aa4068a5e598910a8e58d02132967e3a7805a820877e1048f92102477f0169afe1df9ed9398c70e7d598d12d9d52e58b95191f5c86a1c345632a487c224c87fa158479f1c9879d1d1c7321e7470f1f58736004870e5d38efe5d1929e4a597b20168eea1d187663ee8e7e3a747471c38736) (ReplayFast.packedGroup 6 0x1b987564ce8e763bb9675227e2d22274a1f14d91da0d9932e4f59232287933a3bb8145287d2322e78ba62ea8b962e181468e5852d254ca1e3eca2f5227c3fe0d98d1226f931a2538b9e4cba2ae2e5933a3438f5a39d8cd6869a03246689aa2faa23e4c04897344853647683664cb83fe1ec87b63058c2a4bf89be042931a8ab887a2538aba2e8930914dca4e10ac0ae2d087ba27b8e7a2c6802600d853502bc8964ca83fe0d9932e4ce8eee3358e76869919283b9196413914e1e992fe466842a254889e29180ae0a5870a05882e502bc3fe0d9932e4ce8eee3358e76869919283b9196413914e1e992fe48c977e37a8b564ad80ae4c0489f4408b564c047a72548aaa30a87fa22740af1c18eee375895246987b21e9a3924bf8d623a3a2f602b9309293c02600d889621b830252ea30600492fe06c87b2009803683888d62ad930204490820538a4d225c31e4c6422339d8eba08886e61c190e64ad87120e5a0ea3af486f1ec87b62b089ba21b45f73ca830248c81236c08a5e04845370c094b90f9cfe61df92c10d9c04617080260d98aee27e824a17085f64c6a1da8ba924d0d9c31e0f988961708cae4e3a2fe19380262e980462e1862a18c85364b4927e0d98cce4ab86de5db4ccf1b582ce0c282a24984caf2d0804600d872e832a2fe8b482728bb43e722585f64cea2c617d83e64bf83fe1ec930282296964c28c1b33285010f9caca0f94a2f1ec87ba75e43e73798b4221fa2d21d383e5225c5c217d8e76306931a4768aa632b92324f592b60958dde4c683fe009803652ea2c64c08b2e1ec888a2c88a2e4caa08a4c289de22592fe1fe8e6a4004caf17d8c1a170830a4c64c1b009804600f80368ba8c1a32ba25a488862a8bf4caf4708fe646c4c1b8ba8cae1c18dde2a98e7617083fe3478f6a2e78ba62ea8b962e192563338b1e3064d1f3d3a195333c52e87e4caf8ba85c247ea25a493479f18a879d326c7ba27b8c870af8b19308c31248c4c1b1eca08a4914bd32c58e9d23ecf824678fce4138cd61c28e6623e486b0c391f920ac6f22bc45f70c885f621a8aee2e98baa2e185f62e78b960ff882a21a852e4e182a22cb89de2a6a2d24e38bd24d087fa0c691fa8b893521408e6a3ad900209586ad2f4e12e2708b6f0c691f920ac30620a48f70c6830646c924e1849255225c9c284b45f70c185f620ac5c220a45f722585c217d919e83586af0c886ad17dc7b282283fe170a30222586f22cb8e560c6832247e8aee59a89de4a785f64d087fa2d986af37a92c117dc6ae1ec8aca23d92c217d87828cc84e64e1a11e49d4b67095a0628354b0f8358af20b7489722585c20c8938d1cdc62e1cd4af339d8cd63b14aef1eca08a4dd48970c1a2d20c88426493482b0c8924d201c0e620a43ff0ff8af24dc45670ab8e1d0ffc8064c18aee2c388064c189264b986f20ff85664af43ff2d988964578b0e20193061ec826a0ff936e1878dd62ac8e22363a2f651493610ffcdee0ff48972d98b0e20193061c48b6e49089264b98e761bca0fa8358ec24db92be3738ac622549273a189252dbc8060c193052d9c8062d993052c3c8064c18b0e2d9c3224d94b0f20193062bc93723bf8ef64da8f4a4db4af320193068b48aef0c19241235c9ae2354a4f0399a29288c2ae1d649272d182ba38748072018e865df8925286cb3a8b648074b98a224d8880628692bd201c8064dba2ea490873a4dc877e3ba8ef28909365288c0462e985324b988064db80262e58b8600d89fa3698a0228692be17c85167d7859249c833e0d99e3277483b27b24a1b3f989250ffcb3a2b1a3710ddc3fe0dd48072018046009824a8baa1da49049278ba924123dcdee225cb4609aa371041c106085480b1bb983d197cdee37f8f59168cc8e347406f2ee883601b438b126867e8dd42e308c8da102bceee46191924348a960b889de3d791964638e762cc82561818ee6657966e16890763678d9230680ae0e28fea3fc90c632b880a2258cce326865e8ce489f4c99add133ca92133933120edc0a6e3844a6f7482b1fe87c222293ee81488f1201c7b282247f739d88291d1c5ee16f473333593c1159cdde1d142d305b82d215987f21cc47471d1a0d51fcc05a1dfe0d64648f5e1c18dde1a747331c5816e0fc96c5159c16e4f583f25aa448f268a2010fce25a0fc42d35d3884a1b783f105bc05a123856605b86120b485c21fc87321df97525d592a24a987ce64c971a18682564a2a1e65ce96ca1b48fdd1dfd93217087f21cc82d206386122018f4600487f61df86fa5d647f717e8a220168ffe457902e87086e61fd869e5b348076489b011fdcaaa0168ffe30a915e59d98ee1c48e7620f96c11dfc05a5d697525cb9d765c744f730a967505bc48e159877e0b48f460048f223cf85c2016816e0c69422509941e1be87d63328cd6365941105bc5c23d182d23c88f3e2d2801217d805a2ab831a5089426507940e1be8c2a256967605b8e7613d94011dfc48e159877e)) (q (ReplayFast.packedGroup 6 0x1abcdda09590bd188c92602b831e89691c90d9c10e02b89260d9410f043862202b922a4939fc23d086070c89231043c6ae0ff86224958b9e038a2ae02b922a2e5810e4988d0e33586051abc0ae48a86220388e06043a1623d6462302b8a1a48a45673358efe3b240e3038856602b87164bb40e317080e1159c566188832202b8f6a4b546232498565181da068b6456702b87160c2922910acaca21e43670c892d5043ce8a2d08565038c0ae1c592f502bc36603880ae0438f6a496430f0c38c2a30d92790c3d34630b926d043e2ea02b40e302ba2ea03840ef2e98b86372a0c9038c0ae8aa80e22ac80ee02b83fe4988e76375810e8b88612448923e49386e62c88ef2591410f46c810e045c31e493410f46c8f421b7810e88a87d22338b6248e924648f97a2039921630d871d03bc0ae3da92560d980ae0458f4635887e203b97a223340ef3d18d6248e8c2a0098036485811a18880ee6c49ac63bb92621cb8641045c3fe038924e495894e3c18aa2045926239d8cd68699196466904e2faa3a22ca831e48f8ada46c8a2e7e39239045e2aa02b40e33da80af02b831a0d980ae0388116181842a0c383fe2018f0a1ab89be22591b247085fa1baa2d226f91c20958ab25df8e723588ac21ec87b64848b0e0b2967646482323058f520a3e0060a346af2018f0a49391fa20a893a8b4938e83e8cd6465914e28e86ad0c3c30e21b489726f8dea46c486f20192ca20a89be2d591e920ad1fa28b9351201d20226f93851abc2a226fa3064a7460702b8322201859a03880ae18183061ab924d201c11603880ae10a86064b0861e1ba831a47e89c220183064938ab21ec87b673f977e4e3991e39c9676298a131201cef673f938d181e0aa043c7b200987b600d8ac221b89ba04341170d980ae1818115191cefe20a460702b8366038962e26f86450f4db023a3977d045c3224e240e30d980ae03881161f883220f49cfe18147a72e78ba62ea8b962e1852e4e48f0e4e146072e98baa2e18b9e2e5938614b83fe4e38d0e3d68cd68104123095931d045c0e202b811604886061e983660ff934a4e78efe20a9196413917a8b193591e9c6060d987e20ff8f0a5df966a8b1816e1e994b64d38cb630aa34a80f47a713b8f0a83e8cd6465914e1e9933e24e8d4d1e9c94641046070d983fe2cb87b24d193924e587fa2aa8ef683e8dd6464919646690d2413a2c64d5888a24c88f20578dea39b82de0938dfa4018d8e277a2f64de412303880ae0488306495412302b836614d8b9e0388b960458d0e0d987e202b83fe3c2812248e92622518c2a83e8cd68e49192465a02248fa0ee413914e26c87a646c41230c180ad045c36639e8f228908a023a740e302b8d120388b4a045861218188f63ca8121181cf3e18146470c69209181cd1284f8b4a23d8aae0d983fe37a9b022d8a242298892e39b815e181935a48288064df46072ab87fa2cb860623c8ae6222935e4ae8ef62d94607413919683e831a48445370c19259045c0e2045861247841170c680ad038c0ae0d983fe03881164d293422a8830648ea2d24d3a0fa4668bea8e8933e8b883264784117045842b0c880ad0c5c3160c991b1045c1164d4a2e22db80ad045c3660ff80e204580ad088c932531411724c888a4e287fa0c1924e0458e6e05788f2413919683e8221045d38a093826a4b0a2d2879938d038c0ae0d981160388f0e3bd82238b4938d045c0ae0d9811602b8f0e73b41174e2831649640e3225938902bc3660ff87b20098b962e180364cb822249a853647686060388eea02b92fe0458c7e2528c3603a9afa6ba842a191931a225e2d28b2464726ba242420442b14d842a47640af181a2d202b410f043887102bc0e214d91da0d980ae8b2962e4c640e3038931a14d85f70c791d9038c896088926a14d91da03883664cb862200d802604386062e58b8617d836e4ca8c761918c2e6b1489714d91da088926a0d9932e1ec8b962e180ae58ba0e24bf8c7e2358f3e2ad8c36420a011181c536476830248c4537088836614d931a1818f2249a932e1ec80262e58b8600da1b286aa2424bf8c7e046908230d80ee6ba46070ff83664cb85364c6933a088926a0098b9e2e58b8600d86124ca89be31d8d0e30b8cd64bf811a03b9b0d14dc3664cb83fe227a2ca22585362368605225c94e24d8895236cb228b19301181d32e4ce8dd639da2ca2a88eba1c18605227c3668b4932e227932a2d2a2ae14d489f839a29d181d3d64ad45370519231088c53647683660ff86064ca82221849319225c8da4c042234ca88da4c0a29e2c8932e2ac87b284792fe250932e1938b9e00fa2d259a933a8b284423758221181c53647683664cb83fe2e78ba62ea8b962e18d1218192320518eea14b8eee26f933a4bf9b028908a5e86a930a4428c1a4c046070d9932e28792b6181825637688963448ab214d91da0ff8b2e22787e24bf87fa0628a46293a06a18f99d9293cb9e2e98baa2e58b863ba9d8e14b4a47) (ReplayFast.packedGroup 2 0x1ed92fa3bd87e2298824e09a9b0283892b20b292f21be86ba08c8cd659d91921f58c163d4828e4b747e304380ae0d9871e4bb80e21f492d618792fa3bd977e39c9f521b9a30a46490d21ec8ab23758e22363a2f651492e91f4cf6a043471f249810d188d09a464883d0d9c10e1888365))))) (q (ReplayFast.packedGroup 1 0x43e2ba4c640e3297910902bc0ae04380e20c192d5043e2ea038c10e5df8e7a03880ae1c787d24b5861e04383664bb977e39c8ab20ff87b2) (ReplayFast.packedGroup 0 0x93c0aa4d440af1c580ad)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,27952979976),(2,219929),(3,14315832778760),(4,25814925356),(5,7929695071148575),(22,45154860),(25,31590016667),(27,11407790846519817),(28,3842321375579657),(29,9058421083303080),(32,2301058793629967282313),(36,28641142917),(37,30646816933),(42,8812358572575),(43,105667),(48,7508385776354449),(49,8670640303840903),(50,4458087161577702562),(51,30783661714),(52,3627344474259656839),(54,48852147),(55,4476745497736735),(56,34426707161),(59,17556808238785),(62,7332188096906385),(65,27970052741),(67,7894725453447199),(69,15419376679953),(71,4511930545908244),(72,2310107477700021303),(75,32928518309),(76,15416273433644),(77,8953905211867265),(80,16105769883291),(81,13213634720287),(82,365434437400631317535345871876),(84,9023035386984610),(86,7711229236749),(89,605580976552881839960084),(90,33617724092),(91,59070508),(94,34273574554),(95,7331702754583172),(96,6838846670840452),(99,30253334161),(102,7296518382493316),(103,6836922119429764),(110,18266202639),(111,17626477194911),(113,2198879503636322391174),(127,14595962014345),(129,2310108442323622473),(136,11762526827878985),(137,32529540757),(141,32808217236),(142,14595962014357),(147,4042416295539687455),(152,6838365632402564),(153,14663336674463),(158,13238136268427831),(160,4601601873321951286),(172,49888915),(176,151305),(180,17477874295340),(183,32260022326),(184,23397544542805),(185,10066995192540174),(186,2309849608791141465743),(187,21381065870),(188,25543128214),(189,34288803473),(190,25543126158),(191,13078081645710),(195,8458019413226089),(197,13421542163009),(202,5316783586016496644),(204,28493292681),(207,15829951401606),(209,16861685962389),(212,3101056443290811899919),(214,28641167508),(216,32130567823),(218,34418825929),(219,66940575),(220,15691170269828),(221,61164169),(222,572496795310984978770964),(223,108220),(224,59091664),(225,28491950096),(226,6662170105681028),(227,20217633197577),(228,20217230544390),(230,850138490570293909512),(231,15973971219080),(232,13246177388834871),(233,27025810055),(234,16040144767620),(239,7893140329486353),(241,30254662313),(243,2292093906378340425),(244,16866527512223),(245,1182883750152165175352),(246,2217217242806245169680),(249,2069554945492241924155),(252,11841128677932),(257,12668989950088),(258,4512343263576635),(259,15967524833416),(263,3320641946521978893),(264,104084),(265,66974433),(266,8776878598490248),(267,8777776389260450),(268,30646815381),(269,9024756070339272),(272,16105367230090),(278,25277581357),(284,49367085),(290,49888910),(291,32400817809),(306,2291726769497661790238),(307,1533938094000580616),(317,605636480077699454630968),(318,27295045803),(319,196437),(320,7570571696713),(321,13449243308357151),(322,22279223282185),(326,7081983121665035268),(327,66970285),(328,16861283309733),(329,2310319751359136315),(330,32529542323),(331,2236279510273802961521),(332,32529540754),(333,17068644167745),(334,2183900446612287510),(338,9020142450190464),(339,4041782085629797904),(340,9023992086743168),(344,2093335735418264137),(345,6885976769963000382),(346,32405564111),(350,1178087050759530154631304),(351,28503517828),(352,4330717392616596032),(355,1071571583011993445396),(356,28504847017),(359,65389249),(360,1025760718144763859974),(361,66928273),(367,548644650502071925889556),(368,127713),(369,66968759),(371,4006810751191576243),(372,13081444705449),(373,3027449752200130366532),(374,14936870577318),(381,13426105565760),(383,11757088458445326),(384,6903811391202546714),(385,13426109235742),(388,63292049),(389,5840507096467247620),(392,14786179920862793),(398,23129511976),(401,13449172698825275),(404,16655527532197),(405,12806297311397),(406,55650955),(407,9059389608657079),(408,11052161512006698),(409,32935873173),(410,6836920374333572),(412,34426713271),(417,33738286738),(418,88724),(420,4582425770744174238),(421,201485),(423,21318891763255),(427,7444210364902313015),(431,25953136813),(432,50689695),(433,34270642220),(434,95917),(435,67204781),(445,8949636802314815),(451,13484427680459320),(452,211839),(453,187),(454,4331351331427132047),(456,8459669897028232),(458,25952075418),(459,66945719),(460,3811562971044455161421),(461,33468273311),(462,66945695),(463,17556951106722),(465,1071571583011858962964),(472,59093185),(473,17625670340792),(475,222007),(476,199463),(477,25012299410),(478,25012299413),(479,17213191735),(481,8456090287129132),(483,33614572220),(484,21380014731),(487,34425111223),(489,8742247068402241),(497,25549422234),(498,11406619797654020),(499,41755271),(502,2183831177381321289),(503,8988604112669841),(505,14539263310589462),(506,31326309001),(507,32932193938),(508,11836811144748),(509,605636461780104488185897),(511,16796194261652),(512,11443182326026280),(514,2347066505970300780063),(519,15833181032070),(521,8952243033784351),(523,8738527338611258),(526,6485628801800716),(527,6893260554543341129),(530,96415),(531,4439755275993715350),(535,16383207117454),(536,4584114684210496016),(537,11970669802986004),(538,7894718998413855),(541,50675221),(543,66974398),(544,6838846670838916),(547,49901215),(548,15418977755180),(552,16108059989642),(558,34418826953),(559,808097045029627167759438356),(560,63292111),(561,11688643994617868),(562,548792224456107534854156),(563,59081400),(571,11759150178276422),(572,11757088458443790),(574,1356492750570229112520206),(576,1894047872303763972),(578,2273262788112292355734),(580,4512023976262841487),(581,7516303142908893722),(582,17075373451475),(583,14321487285390),(584,16383207117966),(586,16383071587470),(596,15490522110117),(597,4584398230452530326),(607,13449243308645447),(608,66974367),(612,17555867407561),(633,66962127),(636,28368791186),(640,33350330563),(641,27824827537),(642,11970670340647444),(643,11970669802981396),(648,8950050333473947),(649,32805062804),(650,610229105593528476797972),(651,27567425169),(661,17209049584794),(665,13764602696326),(667,15349960956453),(670,9024343214502087),(671,17556546625183),(679,6777679272678298168),(692,17072545414264),(693,14821433013742136),(700,6886012572810378299),(702,605507100067750834626568),(703,605636461778523940220973),(714,12393708111573072),(723,39487557129),(725,59087561),(726,59093200),(727,17617464152229),(728,67224272),(729,1182882762717430052407),(732,11842317735945),(733,150076599910057313477031398422),(744,8812358838864),(752,27015847047),(753,16867594957480),(755,4602484373706075810),(756,67233947),(760,2291726486094651376144),(763,6489096157701104168),(768,8213862748890262),(769,4511929872980553),(772,32805857988),(775,2310319750951237176),(776,6874167928717329),(777,3465321331036290591),(784,63534259),(785,213845),(791,4494115958587740834),(792,63292109),(800,17074703667368),(801,8811376984816277),(804,27836909713),(806,17209716734613),(807,5911824443227778568),(808,16451657373322),(812,7507624615810182),(815,33484286612),(816,14252096437905),(817,34284602015),(820,9018903611071012),(822,2310319754711430687),(833,15902035250318),(849,34291162807),(853,30255718093),(856,67224265),(861,8459670031272080),(884,16039603950225),(888,17626477223102),(890,93855),(892,8989020060222626),(898,59091585),(902,1182775521852833964088),(907,8670293209736358),(910,34284607647),(917,222017),(919,67233979),(920,16865318754469),(922,28676713650761),(923,41757838),(936,34289599164),(944,13449243308649534),(945,13449243308645438),(946,13449243307596862),(947,13449173917031486),(949,66962136),(950,605581031157650915618864),(951,30255717009),(952,8777913827689634),(953,25855734900791),(978,65397473),(983,215863),(984,32928516740),(985,4511424465655597104),(986,98975),(987,67233965),(988,65383060),(989,32529540747),(990,6795092920142669832),(991,4476028846138249758),(995,207625),(998,1804118820294498826),(999,207629),(1002,207631),(1004,32928516757),(1005,12393710260369481),(1006,4494186878171710626),(1008,4601602148200906806),(1009,67236577),(1010,211743),(1012,34423826108),(1013,13484357070920265),(1014,3876132708717076),(1015,14663336150150),(1016,10351428197436934),(1017,50687647),(1019,2039292057778137096),(1023,6777925770116633144),(1025,7732335187937758230),(1030,34423030417),(1032,213813),(1033,49364628),(1034,222005),(1035,211767),(1037,3429221881669775415),(1041,213819),(1042,8950866227009601),(1043,217935),(1047,22967089928777),(1048,67239617),(1049,30115962911),(1051,201541),(1052,295535712162958065967576086),(1053,7588219999861902358),(1057,34291178679),(1058,213837),(1059,217933),(1060,7786378383466204182),(1063,196431),(1064,30254931601),(1067,7516303143849202714),(1069,7328118302055433),(1071,7444104811786046486),(1072,7444245549811274778),(1074,208745),(1075,208751),(1076,215929),(1077,201581),(1078,10844766802308628),(1079,54368913),(1080,17205147290261),(1084,2093475991198667276),(1085,31317904021),(1086,15695473642133),(1087,67239612),(1089,15186811409),(1091,203559),(1094,17626476176079),(1095,5912916810046411332),(1097,34290123454),(1098,13238136269744696),(1100,6777925770110085697),(1106,30254930577),(1108,51730597),(1109,55674517),(1110,2092772303349772324),(1112,166695),(1114,13081306783247),(1115,17693313178308),(1116,13456871170567230),(1117,55650951),(1118,11760322838567497),(1119,16039743163012),(1120,8813170436685),(1121,13449243308358715),(1122,276136600307031751799606276),(1128,1173570164832963957310),(1160,1681505132091699915806),(1161,12667229335597),(1177,3027449752200131940872),(1184,104124),(1185,11759150042456590),(1186,2310108438563426872),(1187,32397162680),(1201,595841864647958121852769412),(1202,4265087228740127),(1219,17626477223095),(1221,34288812751),(1224,23380885547597),(1228,23376050819604),(1229,491939214894156519843848),(1248,8953347644386928),(1270,14595962014396),(1272,59081404),(1276,17273598334602),(1277,32132375176),(1278,88715),(1281,13835337014407),(1292,1182883746090186468890),(1294,34288004767),(1300,13238137075837496),(1308,9776431899150),(1315,33470904504),(1317,32927468181),(1321,3068225480511735821),(1326,6766068979761182),(1327,8458432946446417),(1330,970258182476773200905),(1331,18281947153),(1332,965136501286810178060304),(1339,181047),(1340,7859334123912744),(1344,33611390603),(1345,25924320133691),(1346,4582918421183233567),(1358,8459670569719881),(1363,33617707693),(1409,20218437193225),(1411,1885087469502053269568),(1412,81556),(1413,1182775522675853127700),(1414,131245),(1415,17625670316183),(1417,11757088459230222),(1418,56966798),(1419,63292105),(1420,53840060),(1422,31590016658),(1423,2374991012459119476905),(1424,4511425014074005146),(1426,13012050987653),(1427,11406618186230276),(1432,66962110),(1433,4620217229065159842),(1434,88735),(1436,23129574037),(1437,1182883750150548782136),(1438,188199),(1439,33333740089),(1454,50691256),(1460,1792762621682012202116),(1461,4510276845343252),(1463,67233940),(1464,54631067),(1466,9023997737010338),(1467,16383207118025),(1495,30252824721),(1497,52238241289),(1503,65635999),(1512,17622435721897),(1517,4295673070035752614),(1521,8948671500042796),(1526,1894190812847936004),(1541,32932195507),(1543,310057488115128536786825264),(1544,8597234454131237),(1590,4042416093413808144),(1592,17068115456694),(1595,211791),(1607,41757841),(1610,50682516),(1611,33344825433),(1612,30252809873),(1621,6836922120737924),(1631,4439155490506180656),(1652,50682527),(1658,3356741605425482884),(1662,8777841881485974),(1664,16797529622636),(1689,5984586550283639364),(1691,1182342260393806694420),(1708,41755272),(1714,24734929004),(1728,67224280),(1810,6909080907315256),(1811,3429217140025090605),(1823,9020278805920813),(1842,4294757858114564144),(1867,9019867574370352),(1889,12254926890029),(1897,3753898806720371273),(1944,13491852302861),(1956,2310156275844569979051),(1971,15418168778810),(1973,8595168698851340),(1978,66945726),(1986,17614231329316),(2003,54632141),(2004,49888918),(2008,8812364343885),(2018,12528190827142),(2021,3825785641599575185),(2022,13081412923437),(2032,131259),(2036,8389848201484344),(2039,54363835),(2046,4295602279151857709),(2069,31586339477),(2070,65903300),(2071,17068247806009),(2075,605636479971939107771462),(2076,19253279074312),(2077,5588619562387009046),(2078,10915272985439766),(2082,65383108),(2083,1071499419523797518348),(2084,12668317542508),(2085,13353362459780),(2087,2347068377903649103002),(2089,16935246204054),(2090,59085457),(2091,217929),(2093,17209720657547),(2094,2291727826956476304520),(2095,8739493974675513),(2096,12254093533205),(2098,66971841),(2101,26268053304887),(2104,63292120),(2107,215881),(2108,64059547),(2109,17279518606498),(2110,26267917517371),(2112,26486067365),(2113,23129574020),(2114,997784500822728020500),(2115,30253357763),(2116,203589),(2117,13763259208326),(2118,1118157804029904973844),(2119,16588423123601),(2120,31317905573),(2121,27432946341),(2122,30646815364),(2127,34423030477),(2129,34423030479),(2130,17072536494200),(2131,21319294416439),(2132,55915653),(2136,99003),(2139,13081982624922),(2145,13766483055238),(2147,67205275),(2148,131260),(2149,131265),(2150,59089089),(2151,8737565265936940),(2152,8812203230206099),(2153,13449173917819502),(2154,34418825873),(2155,285798488128400087401924630),(2156,34418823825),(2159,34418826897),(2160,49888913),(2161,2347067844215687135248),(2162,11759150178277902),(2163,185097),(2164,271296174662301883736263684),(2165,10176532064269),(2168,5588936221332890646),(2169,4512343256755734),(2170,4512343256755743),(2171,33350342356),(2173,605636407174237379394619),(2177,8176335191362696),(2178,27567399560),(2179,6837403560780425),(2180,6836920374337156),(2181,44376711),(2183,55933061),(2185,7588573703043322424),(2186,59091649),(2187,27961664133),(2189,17624593440399),(2190,12393710260367437),(2191,12393708110520397),(2192,67224277),(2195,16789594462756),(2200,20218434833929),(2201,20218434833935),(2202,10351222039006729),(2203,2346201817042747686455),(2204,6768202503454263),(2205,2346092744527199895056),(2206,1958964517782580133918),(2207,25953398967),(2208,31317904009),(2209,15349154077197),(2211,9058907632533689),(2214,2217650082123950112798),(2215,13426109235776),(2216,8531211577296034),(2218,130753),(2220,8668436978551967),(2221,4348837409751108740),(2223,17555867672259),(2224,12667215436300),(2226,8953899163648609),(2228,66946719),(2229,29851489467),(2233,34410426541),(2234,51216927),(2236,30253352593),(2237,32808217284),(2238,33484286660),(2239,51217080),(2241,88730),(2243,123585),(2249,3665026610401862),(2251,59088585),(2252,2953788875111890972717),(2256,7895889121159233),(2257,66972913),(2258,131835),(2259,11289870215180),(2260,2310319750954390072),(2262,17625785651365),(2263,2152817778670259212421),(2264,8950044010512415),(2265,8950045894310976),(2267,8457464685060160),(2269,6556135953077380),(2271,96395),(2274,7050089782607889),(2277,66962103),(2278,13238136269754433),(2283,19899930681),(2284,28497488530),(2291,49371811)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27815,get4 s27815 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27815 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0cabe0b08dc239640a717b80a50bfcae241c42c32f68bd63044287127845a01641df303881d05dc26a06282fd05cc9f627c41577f780ad029c5167d2409b27a89f68ec407720d8935015c09a07280f1001ca5229540033578d5a11182c200180027089f3a7c89cda04a81c223a80567c48076029847276d868219e812713e88dd029e2828409aa20eb83ee02681de789407704a84461fa9aa202681723e9910e01d9db68408c6a84940771a084ae78983ba89940573568d5e0b080060009cda7c89f3a23a9c2207084461ef88ae45b80568a0847276d868219e84fa248820e52840577089f2222b9cda7ce88ea070820a6a894a220c885e52140030018d5a35782c211180027359c1a125846e1249ef27999dae19e84fa2f7a28210c800e24880760829d1a06d916e7c388b652883fe0fe828673240030018d5a35782c211180026cb849611b84927339cc272e867a13ea2820829a420788076734916e0f783ae0ff40030018d5a3578d121118002709849611b84927be9e7276e867a13ea2826a980567c580778408c6a1314057070812a22c8bca20c8f99000c44601580026ed84ae6f584626e18bde8a083ee84083726869c1601381ce0d4400323a88b201d81c204a88b223a817200080a60499135029cc8e3378b6a02941271a58155029c8b232e912e3e7815501dcc8e3e88fae43590ce3378b6a32e405723a8c8e0298bfa05d8cde44e910e8448392166805607085a1015c3ae11180562f7a28284083726869c160138615015c3ae11c9b861e283b601d9c09001cd5a35782c234484460cf84ae0018126120847a015847220a9b266e99b7e1e2867a0758c8e23a84fa05d892211a40573578bde8a080560039c6e10c867a6d9828671483fa0ff40578a08bde3578d5a0cb9b326ca9a0a6d0843219e83c2027960607e9b2213e8fea3fc805641b8f8e18580f26cd8822131432f357a2820828bde35681d60cb9bca68d84320f09b720ec83fa0a19c5d131c8de84943b3356a10245b9c8622a93e50cbc1d6323832e0ec435322a83510ecc8ea357a2820828d5a34481766f0878a19e84fa248946e4fa8c660fe94c21839bbd05dcbfa899967a33741271119c927299bc66cf81d623a80a6049a28268c83c25818ff21dc8faa40481760c1850d049cbfa029844611c9ba219e83b28998ff23fd8faa433817233781263228441001c33e12b8d5a35782c21118476121847e001847275f9cbe77f9e0a1e2867a029812a07088ea13e81722488fa6443a26611ac4e6083946d001cbde10c8bde001a129077c46a8994007357a28208284ae356808e45b81de0019b166bb9ada69281d622b867a23a94a213e8921077c1de0cbc3ae84841df023804e0779ce67569fe6802a02a790812a029a26659287aa0cb8fea7dc821a14641df07783de8059e3e7389606027812a23a846b3fc8faa05c43df20c88ae4f98c6a521433f3568d5e0b08446137844a3028bde8a083ee082a1020dc916e00680860cf85b22c3846a12184527989e9a6a29cc622b81d60f793e511acb760a1844a2fa9b6d0b0c44612e84c60b0844a2f7a28211a8b6e2dd8a1a2fa84326db444f1139c712fac44611584326d44b77685845668c4a1b0f08a192dbdbb21159bc5286c056112844628684566fb9bfa5818fea41b86164549be9286c09e015844a1119c9272981fa5818ff23e380f220c9152720446b11182c2112a2822f784861149e9a6a29e1e7a9809e58183c210c8ff27428f8e28688320a19e622c383fa84042c3111846a7089f3a7c89e261a09db68a09aa202791528489e620eb883289882c2286446b1118b6e1a0846e79c9d827869e662f7a28210c9a8274180561119152848846a7984b6f1119c266f59c1a6ed84626e18bde8a084326869b5601591528489c1611ac3ae185916289844671198b6e6f5846a7034b6f125846e79644677089e6e1199ef52c3d2268b084527a14aef4899edd112c44a11d84861149d95112ca7e6e8844a6fd4a7f115847a6e04a4f11d84866664a4715c982125eca1e61d497325c897a6304a3b27a8b1928aca2a25a89625244a2b521897a62f4a1f4129915286c05207880f1168c0a61684353185883284490a60d445a304a85a1032cdf6032483b7b59c15107c83a10784761179e5526fc62e14a49bb26e9f2e34c9f3926ecd1a3499f29252cf222d847cb20d87c924dc05e5f648971fe88950ffc49a1f441f707d83fd158cb2615846172f28615030ca2e030438b592838909bcf1e44640d309b80d1249e2f202b48f78af80ad236e10e02b48d72ab933522fcb2622f41672a58165227c4028d748972a48a2903fcb2684240d303f80d121bc6fe3094683124845e79b422f1a0822e1fb482b76b84866e6480777984866e347e32d18b1a29a82f11f5dcfa73a9b4a73d848601647d3025a1062df801e110471f6d79b761519b591aedf26725848680b43ff07c81da70643673428a7d0b2ce7a3c78de10a3ca962778b2e1fe8b75) (ReplayFast.packedGroup 6 0x5374f9f53a8f0253647a714b87a64ca4efb3be8f9d3eec8625354faf21283b53cad47a5388f0e5354efb3ca8efa3c194e93e7e1c65364f133e78fae3c28f125a14faf5a08f0e5a34ecb3b28fae3c48efe5a24faf5a08f025a4480320d88021424fab20889d9014c09e0144fa761d986a3bc98713e8d47e5208ef251d4f9f59596523c196593b2d6565948efa5974a2b25d8a290acc2b20ed439327a839104ac12a06d8ec93e6c02a00781193e5d15258c4f9354295853e0cb464b14f536558e6d3d3e2ca4e3931a3bd9389023c08e238405301480f13cad4d65388ef25394bef20889cd015c8360154973111a105015c05e2ef80568738bed0f6c3da259c96625c4f1711191513afc0860b543db3af89620f64ecb2ed88b65324ebf52b896e5214ebb183a0bd31ac10a8478c6a8814eb759c82d53a3ccd61404e8b25694a9399d90a02a9949398c0aa52a445f571845e5794e2356188ba55f4e1f4ed93ce30a93c937ec1462b44df70198b19379c31a4ee4de30c09469368c6f24eb480b3798de220298ad1bbcda261d86ee6044de756495fe1bc9571378c6fe1c297e5372c97a36895621bc9581368c6fe1c297d5367c0aa6504d970c195ed364d7ea0519559361ceca3b18dd639d97e935fe27a5604af359585d20b7497f2228cd624e897d119ce76119918e2bc497f2cc90ae425918e25f88ed217c4762174d7b6e8855a70f4d6f32d86150d8ccd60d84d531b6928d353cf568904cf31249f4133ad5fe13b9535213c84e31c483f2518c2a20f492322189212bacf3e3c895fd20fccd6354914263b871220f4a9325187fa17f916a23b4a7f39d8a9122ccf422ba469b1a688b124dc9361f2c48629f474b2ef87c90f1e22a0f140e33c880e105dc74a05d4ce333a8ce233c80ae2eb414b014814923ece7623e42eb2cf82e92a4c70650c48bf2a488bd1abcab21ab411f08f811d254d1522544d1f0b7979e5ea97925f38cfa5da4d0b53a8efe5384cfb3f5864524ac7b61ee8929337e2420e14ccf1be86f25da4c3302ba211248c15e2484ae73cc8b1639f82ee3ee8a372988a823964a331be86f250a47c71d287c5211c7fa24c98ee589475330c8845117c7c256c42cb28c82c90d9c9867d342fb37f87528ac42b31d582fa0ac80ae11742fb1d5836606a8a820be4a3333c80ad1f9c516436858e4078a3628c87e5269d5ae3f695d10d8c93a87241bf25d862283b8ab2039926505ec75209a8dfe2d089a605e943a0be8b0a2c5836206f8b522a1479f3ce879d21dcae621d8ef26254aeb1b6879924ac92a02b4ae73c088776268f0e64f476321d87623da95b91d8c7620c298f121dc76263c832261947631d895ba0c1986621da30e63d48771d895ba0c198663d1825233798fe2cc88760e1a1be167a1b263a9b0263e98ba33589461fe8a8a3758eee18890762ba8ae521dc7620c095b91d8ccce186876263d86120e18f6a342476333798fe3bb8dd61d88cfa0e1476333798fe3bb8dd621d98ba2b08762342c31a619487730a89760398ffe0c68f7a21d986533ec18e82a98ea62ea2261884cdf8aa98660c18e3a56e4ccf17098f92b9cae681b4af31c28af110bc42e3ab4cbb7449ee61579eb132bcd7e3804a4732b8c8a11e8a4532bc53e151a24d323c5867b24c8b6e29d9e1219dcd31ddcaa1579c3d2f5cb0e2f54a7b0278bf28744a5b2968a7930dcef21df4c2f35b84c20834c270d0891733e80ae8a844672cb8915113c4663098c2e114844d30bcc267a2847e6fd4c2712084861159be1220deb2771847a7d6445f0678881112c44a1174b2b2a88b29306c8e22724c0f01fa2823d88765286d1522864c0b0648d0d2fec4867944bdb1518b6d2f5dd0a2dddd061219b512dbde766ff84867aa4b6b1159ca92c3cb0e114846e7484b0f6d584566db4aef10c8b820894ae320c964a84a4a572c38aed286ce6230449f37da9faa1519ffd117c45e24dc93612494a524ddb861189bd523ac8ea659893611e99ce14f99e124dd9ae14f99a923ae28623a8903667848666448eb14f849267348b339f8f764fc48af22b88b274485567ac48b315b853e74348af768a0c273a45b316c9c1122acc4a10b48072019da1217c48677948332df8b823dd844120adfae74e8586776478b1e29ed11facdae36e8c66599478b7c185467ad46970fba1211a0c07e841467b14a87762e6803a110461722280fd17cc47a1219a11072c1fa07290b516cdc7a11e9b95168df0a11e847672b40e30389b01146c5f240d450f0a8a151139cade0f544c739e8f1a3a9449f2618b61117c44a76d9e6e1179c210edc3b6127831e0c0958d127c31a0ed4497050964111ac46a1259d9211b9b95125c4921189be511adc7a77e845e7a343df0f7846a7b2853e76f446b15c854676743ff701854670a43df7b99da21569eb10f0c26a1d296d10eee2f643e82350edc3b60c883064f143b751d830a4ec43b30f2805224043932af8a850d4c5b62a1433f72581da6c2432f12c8201)) (q (ReplayFast.packedGroup 6 0x11241c73cf86de1078e921b486e205b8eea0608e9a3cd863e227915241490da32d81c60b18b122388489071c6e205b8eea06086de3cd86d241490da32d84f21078f3e3a48e9a18f864a22783ea0ce8b3a08c82be10ca05619691760218aee3268b7a110826209289f62c681ea2d48dca33385ba2a188fe34381c5372c6e637285e22d58302373957e3689595414d0561c3489f192840e05b844a0d0864a43582c60aa81422df8b8e2e7806631c8ac22d58b5a227a096098940612e905232d8489414d05241590db13c94cd435c44a13e8b3a0af865a2c684423788b7e2e38cb631c8b5612250537ff9f6a1579d51378d9ba2939981333ccce07981f26894ccf70481da6a5441f1b781823ba841e3788cce3a48f361b486e20a886e628e9ab21c3d482511947e0e1870e4614a3b05b8b3a28e89524144ccf1b88cce05b4edf3b781e607c9a21378c6d210786de0608eea3cd86e205b8cce378948262c81465664de31b8816e3338de1433d8720519581378c6e205b8f361b781823ba86a637850c7534947d378c6e6295841a12e820251f93b251185060a5860339d8601333c4f23b7448b3789581107c6d2333848a7d482a23a486e205b977e1f884fa04f82a20b1841e0ce808665550835f7877e5de507721ba26e5e250573fe9481403c4fa28e4fd751f8da60e14ccf1b781823ba86d23338e063a686e205b9f9a415900e626959a36981463f59481415c6e205b8e923a68b3a27a8ab60e089522348c1208d841e372808a45f9e927fe500f3758e06307912a369915e3f59ee67f587123fe8d223648e7686948fb0a588fa0b94ffb40393b1333c6de0608f361b8816e62c95965fa870a3339faa51f8cb64079871333ccce7b44c1f562870a5f7486f21b8c1d3f5dace07c9ee53b7da920769c0939ac1da0e14da325d8c2a0398f7a3ff4d1f2aa84f5333c1f26ae4c1f89c953d2e2d5d61179a65221c30655d480b558814660346ff1bf8da11d7c3063fe466b0c195c117fc30657f45b7067833a11242134209601060c1821d78f3e3ba8e9a3a48f363c886d21b8816e08485b613b880a17f8dea81745ff1b486a620f984217f87821b986ea22397cd17fe0aa639818e64989464e6977e0a8905641698ee17f991639a993e8548236090866917fc2a23b789b20018fd6221815e17f483f063a0aa64c856641587821b9888e33345671c48dea3478cce377a0d61599819202c31a53a945e1df8dea50f45b7653904260e42131828eea3cf8f361b4835216da0aa3c8830655d960256c86f28cc901e415850e63b917a08495d516dcf363f3450f0c195c50d4c30657e4213064899e08441833078e061d78f3e3ba8b3a3a68e923c886d21b8816e20282a25df85b6187879282a87ce063883e41d89ea2ad850e2548a3a0ee84fa2de8b8a107881e060863e16e835141dccb61878e061d78b3a37a907542bcab24c850770a8863e6479aca677825e0928b1a021905313e841d20fc4ee381875e25e8afe5fc883e600479318785b60a886e21b48e061d78b3a0c6907632d879236990520e15077381875e25e8afe51350532548a3a13e900a10747934029fd516dd77e0a886e21b48e061d78b3a187905282a87ce41d850e254823628e83ba09084fa2e2804a10781821e485b618f507741d8dea82a861e4e082de42b877e7d8993942bd8264a297f941dd9124109809414c6d20c694e651690431df903737a82dd202cf3e1b886d23c88e923a68e061d78eea2ce903682a8146183880a4108cb6414907627a8ab60e0895208d8c120ee824645f8b7e125841e429c40e19250771839076420d5ea30195b541dcdd62bf955e0819569414c75e1bd863e1d69fa9202ceea1d78146183a0aa3c88e062028aea55c95c22ac8dd639d877e7d896760b795e23058f7e254840d40dc6d23c88eea2d29036187904202a831a412d3d22bf93ad410c61e381875e25e8afe0c1956140ec30640e50372d28eea40d80aa40ec31a4f250370c694ad2bfc6f22bf4c1f3c88c1d3b6cdda095a075307cf3e3ba86a63a686d21b8816e2348c1e1838b560c1831a0ea993253994620e1949e13b8da630a8eda1b986ea22394410eacb5640595b62ba95ea26c8c2a36990de5b882c623995da02283aa251a025405c3064f44c1f1b486a62d5861e0c6901664c8a330e18c1e512945a3698c2a13b8eda37a8a31405c31a0c1861e2d58ab2405901f26c8215405d3ca4eb93b61bc8e7613d48d33a48e9a2ce8ab630482362d688d20af8a390e6cb260e6501302a8de1403c70a511500b37a863d07ac1f66a681ea686500308f83793fec31a4f441ef07581ee68241e30789b2d3fad59a02a98753f6c3065804fd758a8b593f3c31a3eec3064f34f2b56180166184f0751f985a25798711d2c05e1d24be30a98b191ddcf2a1dd8f062f8477751d8f0a536422b08a8775288c2a228848633ee886251d8efe5374fa73e9897a3bd8f026414fbf00aa1153e8c0221dd4f9f3e88f9e3bd8f0e) (ReplayFast.packedGroup 6 0xde8dda8e5942d048c36a5199482375a13e51e86223bba22502ec0423f180d605e80ba3ee8f0a049880902ec17a0358fba03580ba0718386277817a09780420da81260c193b64ef8e1e2cb87fa048a3964ea417b02e80422d89b020a8817a29882f239b86e205b967e18f84ba29540bb03581be02e83ab4058ef63ee40bb1b8816e1b481262028fce18780b906fc0d6010836a2d89b020a889ae29882f239b81be1b884ba05b84ee0a28f0a342428b79e9f4208dc46e70b41bf0109b022ad86a653994e23bd861e1b486e228c941d035c04208d831a035825e071828a170897603983022ab9596561889e5628c2a369823e06f40b341e907e63b8c4602c43676178eee616428b0daa389035c31a08d8d120108b3a2d89b020a880d62948a5e2988ac60bb82f20d9828a03986e200484ba13c9a826a8846234c8d1a6989a9e6a98bde2ff884d0d9c042035831a08d828a03986e200484f26ab428b0109b0229882a20bc8ac62ad8b62261831a08d836a616984a61381621d5985d02cc0b223b425f010849d08dc236049831a8db423b1bd907508dc0420da8b626c089ae2618ab62b1823605e82de095831a62a985662098921078dda2cb853908dc0426c08ac62ad8b6226b836a0c698aa62b9856624841e3758b3208f8da60de825640d41c7010a24106fc8d63de8a4a38941631868cd63bb8289049c04284f40b32b68a09010c0b23d18b3a0498e9a3a486d21b88012010a0aa06f816227a8ab6071416382a80b23d186e200486d23c88f360588eea2d281fe08d90ce16e8d9232d823a051989661687c205d895a621899e802423b3ba823a55f8c065624237097816106fc0421b48f223cd8f3e02c8f463ba98aa62b97e6051877e40d9591010c0b23d18f223cd8e9a0498f3e0588eea2d28042431a36e16e8302122823a2278ab6304838208d8dd62168232368957d049c0b23d181be1b486e2049801106fcf3e02c8f460588eea0358f363c886d22348b560d9a36e06f830223e905106fc23a56693b256181be55f40d72d5803102ccf360c1845e82a8f3e02c81620358eea1198e9a3c886e22ba960256d8cea05b8ab230a83aa572821232d90a22be95d90eacf2206c914a0ea44671178f4605882a23a486d2119445f3c8845d202c3064f2445f11780b21d7445f3cd804305880328cb80ae3a68e92010961102ccf3e214880a82a80b205889521b48f361b8816e0d48a66428899e07f830656c95c6117895a32da009299c30628ed57656c95d633e95c5254c80a1b486e2049816d214cf361b8880a0a880b23d181623a486d237a825e817863e28e466f39d866d202c0b23cd8e923a68eb20588b3a2028c9a3f3804301e8b3a00c8ac28cb8b562d6885a2148c12092865a01089f68688f822e38b9a37a8e01202c0b23cd96123f3479329a8e6d139c49276a43bb55795624a2956902ccb3a139a0aa1b48e9a3a486e205b80b227a8ab623481c728681c60ee40b33d180b213986d21b8816e3cf8eea051860e82a8dd604987922bf95ae578928a5704793051a0aa381955e55a928a202412726c88e6049915211244e702c8eb23ba86d23cf86e205b903a183831a02ec30641240b702d80ba82940b31b48eb238182a23d1816202c8e92119c6e237a825e18f967e28e425f0a8991e0b1825e0cc40b30588eea00c962e2d58e9a3a486e21e4816d00cc2a200c803629940330a88a663ef801a00c80b23d4428b2ac8dd60478da613941c72df81c508ecf3656541c71258449060cb8a57141770a58465058cf3605886de07181823cf841d058c16282a86de07181823cf8eea2ce8b4a3a68e923cd8f221b880122bd823a27a90a208d83ba23f82be2de8a7e2d9a09e32d817508ee0aa0a2899e06390ce2278cb6051a3ae82f989608e9da50a2c8fe2ce8b4a29f8b6632da3ae0a282be1968b1a32881772548cd605d85b92d9c61a61c4af7407816129fc61a621428b0a29959058c6de07181623cd8dea23f416305886de07181823ba8b4a3cd8dca43141633cd8161223cb322d94163058861a07141631b486de0608f3e62a947e2d5985a25d81c63ba86a65fa8f220d998b26218cd61fe888e1b98d86465904e4a188ee0588af65658a7e37a9785223d47e23f888e372c3022274b53517877e50f49530a29b1523fc61a81748fb186947d227c61a565441f18698a9071cf2207141d30c09595071c6d206086de3cf81c607498ae3ba90425f941d307186de0608f3e56481821b78f3e07198ae3ba8b4a3cd86d262a97e602a850661b919223490d25149891071cf3607141bb07481ba51c41d307c81d20799a09071c1c610786de40241c71b781823ba8f361b481c62278f361b7841e3a686e218f8ab60e088d23048236254824645f90a5227cd922d28216080892e26789b205790ce16e889e5629182565489f05182521c288fa62145bb3fa98b1122c3025629596460958107ad8724049581071c6e205b86d23a48e9a2ce81c608d89520af900e))) (q (q (ReplayFast.packedGroup 6 0x10d94d9119c6d60b384661a244632588461133c2de55297c25ef97963bb80a9122e1ea39944373be8e624f143e360b83e210d446783c949612a44632c8a1f5117cf565e8443760c956e02a9805107c9aa03e43e360c8eee60d437b313869e3598f5e0de43bb2a68a090ead5f28a695f503ac0ea1d442eb02b88f60ba89290e6c9ca085437b46491710dac96e30a8e190bcc93a1cc428f3bb8afd0a0c6fe3fe41c712181c509dc1b228a425f27d8be1015c3e20154223010975d05ac04205a42130108ea107fcf321fa41eb0f28a79071cbea1f2419f06a80ae06741bf3baa19105fc7061c29549035c9c2035817d060c30656f417b12184e5041c5a27c28cf270b40ff0c8830a56640d7270810502ecabe39640b30ed80431b7804289080d61b8816e1b480ba01080b205e85c238e818206f81c635880fe51f989661698aa86f823e2568cb6185988503fc2523588b36005861a03f81ea86f8b6259880e224b86e633281fe61e984e5f7905e426a3963d78eda5de41ff1868ab20948b3608f8da642b90b282b81fe1f08c2a447837907fcb265f485be0a041eb18694660e18fd62568c2a2c9823e8c98a4284640ff186947a62480fe615a1be369837a6208e0e15841c74ec9592565958a82aa1be369957e5618c2a15841bf38e946a56098721d88b6682a8b36094823e36998460de8dda3f0418338e81820c0814e5649596562896a32d8ab208f8da623290f22228e2105ec0d61b8816e02e80b238e8b4a184931658b85c205e946651a946e4ec83864318fd651f825206f856105ec1820538302060958655f95965628d7e24f8aae05e41830c09581035c04289080d505ecda682340d70c6817a170830601080ba035843602c86e205b8e3a06095e656995e23c28c2a13b9f35060c04202c80ba38e86e205b80d61a981c6182823e2d89662038892e1b98cca07aa1be2698cb6060905a425914613b87823528f0a56c88be57541eb4f393b64f28f0a30141832c9908a31190ae06041c738e876219a84ee3f196621b9830618295c65678da63c2981d035c0ba02c8e3a01086124c5838603585c239e830627793ce4ef93b636990ae2cb87fa1f690aa1ab8cca4c393a906fce0e0a3417b0108d61049c30251941230c693b503fc23e62440bb0108fc602e40d70c193b902ec0b2010812203f86d21b780ba82a901a6c0a1be8908a62035897a64f812663940d703598963bf9935035c17a82a823e0358efe0d9889662140d782a98aa0c1991e035417b61c8efe64340bb01080b202e81221b780fe52c947e342962e5268cde342823e0ea93322d89b0242a899a29898ee08894c1049c23e653889664940ff01086a602c8122049a0aa4069b0286fa2422988b6224b86d21b886de05b80fe25e993e64998e6653823e35b40ff82a817a03f989663599366468cfa60a40ff82a817a08f81be32d81c64cc80fe42a888a62183061598a39071e0aa6168eba13b830620f8a3906fd8aa647835105ed872643850e18284ee20f412702e812253a86d21b78b5251f830637a93cd048c6de02e80b201081261b486e205b812205ea0aa406a1be89081be25e81c662698ae617988a08f8895071cf0a17f41bf3758ef63bb9592624986e61598820948da60a3417b01080b202e81261b486e205b8122890817a4f48306520417b0e18b323758ef64ec8fd623e8d62094823e0de9465048c12282a901a86fa242051817a25e821257f417b05e8f2a5628162564417b375860a0eea0fa2bf91922b595e1048cb4a534a2422ac861a0e1901608f8da6375961604841270109b020a88a620bb818a0109b0229882a20bb815e0bc86e62b080b22ad8a8a2d880ba1a983861b4812625e9482518860e2c9823e36987e637a9441049c3860498ef63bb946a519947a42b899a42a884651b412704988fa1c341270e181224608385048c52651340d728e95f902ec6de010a2420c680ba0108d6261680e606c80b23c198726258a9a1f086e2004823e05393320e690b2621908e2318cb623098a902ec0428908ab20c680b201080ba61d989a18690ae08f90b282b8d6261780e625787c232784cd02ec31a1b880ba1b480b20108dd63bb80d6358812225781265f798920c09b02851958a298987a7d48e6e22287fa1b9815e23c909a37a8f5e1a79779049c04202c86d20c680ba3bb80d61b88d62048895e0398dd62cc8ab21f0861a42b8da608f90b20dea0ae32741230048ab261397d21868da608f8b2616f97720c08dea55f40d73758b322d9876261b8da608f962e611837a09582525dd8dea56040bb0c686d206c80b201080d61b8a242048989a6c08ac202e985d048cdd61229f6237a908102ec01205380b9035c0b20108b4a25e97d637581ea6c082a22988ab60bc87621b9918646490d22d9912902ec0e61f09a3e07f9c8d02cc04286a86de0108fc603580ba010836a5198aae51f825e23e946e2cb87fa04881c60e18fd608fa13e51e894630a80e233280b22108276) (ReplayFast.packedGroup 6 0x10dc49e02b441f2e58baa2e98b862e7852e0f8ceea0f8430f3ba8b9e2e98baa2e58b860c3852e0f8c042864430f0f88eea02b93864de88ba4d187c22e18b960f38c724e48eea02b87b2009803686f920204480e66ba8e160c39abe5e8831a4ca43e33ba83ce2e78ba62ea8b962e18b4a14b81324e48ef241893950f3c3ce05586e2009804600f8b8600d80c284a99ea1124117419811646c43cf1eca08a45582d50efc0420b343ab1b880c10e9c472030436b11384a203043177679dbe1579ce90b4c2d246c832649342d30c5886905bd1da308931904ccb9e2e98baa2e58b861e940eb129845a030c3e2004c0ea0048132030831e50940c31ce80c103ac462030c0c204c83221b140c300497c604c405b10d8201004c3be3ac82d20f3801285881320c2951205b9532375921a48783ce00480ea0ea805a1b7a30e3f7952e186877e54380c25478b220da83a654640c304c830a05b953203a83aa18683ce004a30e54b921a48786de3f78dd603082d654684ca08c896e2a78f7a8858b7105bc3ce05b80110efc1320c7830a0f3801201693a60a8872a1b083be4ff40eb03a83e300483cf0c881310b8cdd644c416f1e7816d03ac45e05b80ea3f982e24e940eb05b8fe603a951a486805a1b7879e1079532460951d05bc71605b42e30c7813105bc13205b83e205b8eb211782d2543416f1fc81321b7816e5008312212951105bceb204c82d20c2951103ae16203a82e204c8b1e016816e3ed90e61c4848a83594023da83cd122c1320f8d3fe0c48f6a54340eb3f982e205b89fa117872603a863a16496b903ad3a604c8b1e0168fb643ba0ee25b8d122088a8e2d280ea1ef87c235d951d0f3c31254442e30f381322c7805a05b8fb63ac82d286786de43a8c4627e81320168f3a1c587a2164862a2d783e215482e215243cf04c8b1e016816e375836a17986de1e581322c7816e37586de0f38d8e1b991a239c8ea905be30e05b445f0c2813105bc1323da878504cc16e04c43bf1df94010e8c0422124133122952a0c1801211783a25aa805a1df81310e8c48a54a8306004879e5d283a25aa848a54a830600483be506805a02a971685896c64a586de8c3872e5d1974e336841e5bf43a3122952a0c18012016a1625b182522ac8dda1c0a1e61a7974e40ba0ca45783a1122c3be506846316982d10efc3be06c88910efc4623f983bd118d6aa1c596c6016877e5d3873a0ef445f8aa974d0fcc70a18091850f1c7ce3f743ab0ea816e5cd43ab0c295260c783f20e1437b34b8d3a80d417f785a0461249cb503ee30e05f848a05f84ce1b283c603e86da05f87a259a8f261e5837a89f83a90f1c17e3d1a2e503ec6da0f1817e8bf87a23ce86ca1e584e689f86e68f38eea59a837a0c280fa20b877e55440fb0b382a6375861a03e811e117a21e3f78436885820e3df846103ec2ce0a980fa24b8ba213f845f149845e551446324b846113fe21e3f784362f044e71b6817e1e586ca1e88f263cea27e1b98eea59a837a2a9830a58095fe55e9556572a14e53ba239133cf3a8b9448b3baa2e510dc19230c441f28b841d0f6c7b232480ad09dc2760f694923a294d50e7cc520e743e36058fd214a43c71b683e23ba83c5047cb1e04743e31b6817e523817e23384361b6884a1b6817e89f86da05f8d520f883c63c986be0de83a910dc31e10d44633758aa23868ade59d443710d817e11899d223393c5118c48a10d817e35486da89f99d21af87961e8837a4ea93ce4f293d24eb86e64ee8dda2a88461122c6da3c983c510dc6da10d8f3a0f1443705f86da89f817e23384360b6a14910dc17e233a2aa0b6817e35486da122843620984ce139961a1b2a34a1a28eaa58c97ae5d8823236387be2a5850613f8a0d10dc31210d448b10da2aa1b6817e0c480aa1b287961e8837a122980510dc6da10d8f460f144378aa817e1b687961e8837a35482da10d437b0b3a34a1a28eaa5b8963212a84a2199885a215837a52542772598275119c2ae1a8427709d98de2579901117cdda1df811e55a43e305f87950f1c17e1e8437b12b841105fc6d605f992a8c182a60de8f3a3db879a36f9f950dec17e8c18b061b5a3ce64a966a119859218983c63db8a128aaa2160de8fdd0f1c7161b58466189817e164850e0f1a30e3ba8f2659a83aa887a3060a9a3ce8dfa2163f7830a49892221df92290eac3e21588e6657d437b7e2895505fc6d621286d60ea8f425538eae39f817e3908dba1288c26359417f1b583aa5538f423ab8e72147871614e8592189845e371856617f956e57d95f2492924e5528dd605f837a83d45ff17f831e4f345ff0c793ae4f48c364ea45670c0830a1b583aa3d08eae14e8592371845e5538e7e47c91fa83d8c4e599453b0ea86421c988b1149cb222c787610eac3aa18c84650eae2aa1c584661648626143a22a149853a7b3831e57d83aa158c77e133453b4eb93d23be877e4ea45270c08435143c6d6139d6320b3868a285a0f110dc30a)) (q (ReplayFast.packedGroup 6 0x1a046571118831190c4461a6463b11190f518ac4462bb46271118695181c44630346031118a1917fc44619e4497111849517dc4461f445b711187d516cc44659c45a7111a12104bc44604b458311193f115ac44643845671118f61158c4468dd4553111a359152c4467a445231119d2d13ec4463ec4433111843112ac44613e449b1118521117c4461954443111a0550d7c35e030443b111a129050c446050441b12680c10fcc43a030409711180950f8c446110435312a80c10d0c0120f880ef00485c203b80120d0947a010830621293c90d0c01203b834262a83a20d443430108342212814682a80422ba9252564861e0fc95e212995921c5a21655c864a3df8c821aa9f910fccdd61878222570a0aa4a295ad0d0c146088a0aa0e8834256b959257095fe187a3510d0e2420e895e103bc45e004c3421b7884a57b80128658341004c01264083423ba8f3a36740375ed84d9004c34203e80121b7854a60b86b206f80ee3da9eea57b99461c2829600d8f3a65083f27bb845271a40ef0d086de03e8012152982e1ac81be1b9a1923ce8f266509946461918e411855203b841a19b82963da95ed03bc6de03e80ed154c6de03e8f95152e1620d0d89e365834203a453b8c180c10d0c3421528539146c6fa87843430d0854a21295ed0d0c3420b7982e145989e1ba85ea1a9854a57b82a2095851a6518dde81e90324089046198841a0c694d6647822a0b18232162834a761451b62782de0d0982e1ba844617a854a57b89821d5994218f851a1de981619588290d0c54a57b989e1d0a1c20d0454b0c1989d14ecdea57b43430c694d505ec5b205e8341116c4460b5a34a438426f09b86de03e8472004426f1b78459084c5560c38492084424f09b824d0f1cca6118439f0e7820a2628d0d009c0260f141530098151066c02606640d700980d514dc02616d452f0098f5114ac0262b9442f009842d149c02622a41ff00981fd147c0263b843c300983c1032c026032450f009995513fc02659944f70098bcd139c02688344cf0098cb1098c02609844cb0098c5d129c0263f742670098265128c0261cf449f009a0f5123c02637c448b009a095118c0262eb404b0098049117c0424f8445b03e8eb505fc17e893444b160985261f894662744371a584d9107c17237d440b29583e6115846e0ff43df0f78b6e04c89fe2dd43df115846e20e41c70f783e615081c674143e72fe9bd90f7cb0e115846e1509c050f6c3da29543730dc83de7d6855e7f543df0dc85761509f810f6c3d21519f3e72a84527aa43d37b09c3e1149e810f3c1e60ecc8360ec43a72c39d090dcdd6e74c8546751434377e85b211d9f010c3cc8a7b0847670f42f7875a34d0bae28665d417f05f84927cf847605f42d32c182c50b2cc860b0c90265942876638a4e658426f11d84927cf855a7b0424f05f8d7a156821311e9c0505fdcaa11e9c2905bc3de29188822179c621569b8d055de1a1219bb104cde626fa41177899f1201d9f29044c4fa12e93f21f8410f0098dbe2af80ae2a0826a58782c2396863631496e903ad66a03040af0d0833a011c0ea1b8844a030403f010902500dc1be7f840272e1802602b80fa84a8036011815600f99ea1b780ef116801102bc0ae04480ee8a740af04480ee055810e02ba2d23da92d64ce877e4ad826a28185f5044c0ee055810e044a2d205b938e4bb83e64c6411303b8112493a2ea4c6411303b811204388da045960d03bc15604480ee02b832204c92ee15a88da05b92f24b892ca48a4133044861e2ac832204380ae1ee831a0c181328b4977e39c816e47e938e330848e1bc934213d938505bc0ee1ec8ab60f4a2f504cc0ee02b924e42891b1044c0ee0f387b2044938a2ada2f6045932e0f48535044c3ce04483224cb41130f381128aa939d044c3ce05592f604c92ce3f9811104cc10e1df41138ba9259043c44e04383ce2e58baa2e98b862e7813214b939202b80261ee87b600d932e107860a1f7899209b8dfe482811218f8edd04cceea04c410f3ba810e04ce24203b411788a80ed043c3ce2e78ba62ea8b962e1852e04381324e18ef28aa9395043c0ae1ee8ba627b8baa1ed8b860a1841e39e87de33882ca0ba811503bc0ee084817e0438302476410f0c180ef084815604380ee05b83ce4969232491922a1029261084c6de00980fa0048b8684a847105fc0262e1817e03e86de8bf85920dc83a505fc3da043816e249824d043d66a00d8046055803e00999ea03082a25df816e2e98b860b382c68d28e9610c85327618cd2156817d03bc21203b816e8b4810e0f6824f0bd824d043ce7a02b8b3e27b87ba2c6a2d208480ee00980360b4810e52e42f70bd814618142f70f3830a496424f0f3938a093924d084c3ce280821103bc3ce03b416f0c38eea02ba1460a1841e8b4830e0a1841e02b82f60b4816d107c3ce3d342870558026011803e2e1803603e86de67aa12a0a1430f3ba83ce0c3841e4d5843604c844f1b781bd) (ReplayFast.packedGroup 6 0x2cc861a38283863f59001096c2ba0c282590aec2ba4758322096433b0ea83390aecf6a46b425b47d825a1709205096d1f609691d60f1920e3bd8b320d691be37685fa01089e21eb82562ac888e42491c61db851a14483060ae91ad0f1d1f60ecc0420d7cf2243f435b09691d60c18dea46b425b47d87aa27887ae09691be1678fe648191ae09b8b3647f8f46866872e358892e2ac920e47782523758c2a86b425b47d87aa27887ae167920609b91fe88a83862a5825a4838cc63cb91ae3588b622cd86ae477892e41e85d5096d1f6167920688a83862a5826e47f8dda27887ae2cc8eee0d691ae09680aa42f91e64578b5609e91dd0d6c59e481826e47f8eee88a83862a589e21eb86c222391c50d4c1da0ec40fb11680f909bcf5601087a2353859209b40cf25c809600880cd0cecf323ab8ea636e8dae3a0852613f42e33bd82e10cdceee34742df24c86150abc666181427319e8419078c48a2c641df12e8535075c1de3bd8f3e4068f4a07541df0c68f3e4068cde0c18f3e3188f4a40683a24ee91824f341d70e88fcd070c4720d441b702b865a14b409306d800e02481c269041cb0d78351071c40e18f841506dc1b6078409307781ca003408f0238092159807e13ea3ad023c1c609c8566007838a02485e604b83ae13e833a07f82ae1b7808e0fb84b607585ee1828af1023c0921798272159812e01f808d0abc27202485e6159807e04b84ae023c08e104427302482721b788fd09cc566007838a179812e17484ae09c41c702484fa2f981c612686761194273159801e0e285e61b786d20f8a1ee18085da23f408f3a68566007868e0e2809204b84fa2f9833a36b81fe13283c632a808e1b7827217b82de1cd86c509cc2ae1218d3a09c42af17985221cc8d1a670427371185426de42372d38ff64328ff23e38bf20278bbe20d807630e910603c41177899f2a045814e0ec422f41b8749086d9b63d941fb700845672b41ef2978e2d07ac4aa2c641df07281ed024c0921ac4157115815604c9bf201c9a15024c6de02481de08b8b162c18b0a04b82a20ab8e9a07a8142152a1ee359860218983fa29785da8d18a2208e9f9907ace9a0a8809207785662c4808e01f812e0108be60ce834a3638a560ed83ea0fe866e0808ad2359a236332891633d8ce61348db607a8fa607e83063c38ef657d41fb010992e1a9915a05241eb0ab8e9a0a88b162c1823671f81461da8f92560957e1409589052c876623409315986de0a881de01f8f1604b804213e809229581422e3a1ee0d6a0ba12c8739024c56613e814a0248b1202386de04b82a201f80420ed82021bda22d052c5662c4808e1b7863e166812e0fe83ea0a8822e01f804e3c5804213ea1ee0508e9a0ed81b21b183a60f48336086814a07e9a327209bc672681ea72b41fb1149e627a79eae78781ea6a2414b04b83ae159807e3c5868a6a89f127899f2a0278fe22ef883605241df1598b12023807e008801a04b833a1c8873e0fa863218b8e3238f8e460a881de1d082ae07e887e08e86c67c041df0a880423598d722c18b0a09c83b62a1871a19b81dd1d0c56601f804e3c5833a0a882ae07e887e08e8cce1b1a0026b89ff27fd9e3a07acd3e07a473f159807e04b8042295841212c86de0a8873b08083b51c8c0423198c6e1b782a21c883b51ccc6de1cc8b1a0a8873a15086c67b0473b1b786c67484733662854266a43c72ff83c51a2cf167059c222f2856601f9a1a13e9b56013812e3a69c2e1cc83fa0fa9c1e6ed883634c868a444906e593473313e9b56702854270186d2126472b36383fe15d862a6d546670fd86651c9c31e628468f1a3858107ec4a21d641d707581fa7b79ec21509d2107ec1fa1c985427498d1674747277b68d167b841fb7b18d167af41d70758d2234d9d667de85427f241d77f481d61509d6234a9d69075df7634a9f7d073cd2234d9ea1070c1d60709a1906dc1ce06d41e342d81fa07843170c58726743855a74a47271558c8d1c6cb3e24244db16b85aa136470f19d875915bc56e73c9e0215d9ddd15bc56e757857274f456f15b85867ef470301683b51bfc07a8ada1851bdc71a27646eb0c495811b9c04253f8306594444b010844a0c186e600495ae25095d11b9c0421ba86e625195a91bac96e25395a11b9c042573830661f46e301095be0c198691b6c0424f1830651d46d78d08386562831262345ff19f85fd1b1c0421b183061b546c71b1832257b8cb656f46d71b28cb61b3c30a00446cb0c298691b1d58232d95911afc32257742377d099c6125823679e46b313e82c51a8c32255b44df0e584dd1a6cf16238469719682c5119ce861b484651a2cbb62fc83ca30e41b707290b606d9c190aec2ba1d0a16d108c422238451f2db9f3e11b9c290e4c51e0e4420b01f820907acbbe20d81e91a0dc466de855e72d444712282cd00dc44600d40c34fe80c119ec4462b84113111811110dc44610d40fb03e80c119bc44631a466b1b380c1199c446)))) (q (q (q (ReplayFast.packedGroup 6 0x15c817d020c04232f856e0208c190f1ca7229d83aa3578f3231f839637483c90b0c17e0b081af16182f500dcb3e0ea865617f8e9a09c83720f18d5a3cc8c7e0e583ce0f08036138843e06b43cf29c8a760f2c00217743c72cf80428a3844a27599d6665857267b43732d182a20dc867e05c83aa3a481e90dcc0460ea863a584436718288f90d4cc6e58f422b17282290c3c37207e84860bfc36632e42cb0c388ad07ec2ca1c7407316882fe07e9cae1209c760238f1672d83ca0f19c8e10e8b822f786527289c461519c6619983ea68f80726f442ff121847e1149fea7ab808e8118352021964a0bf4353121847e7fa8f16807808e81184527ab843a25c8b822f7865280f9f861519fda19983ea6c7835279343c702183c50f2c97216c83c759286810f0c5aa1a4430f0c3a0922018c8a12185428d3430f11d847a716853e0c343bb322855e0e4e34e1219cf50d9c36615d85427b2436774a854674342df29583da0ff84562f683e50b2c2ca710854271842cb15d855e70c42bb70d9bba01c9a1d015cf1670a9caa7109b767228542718866668e80ce72780726f384b612c9cb20159b45018c14e0dc83ae0fe83ea0b280620ae9b1a80e9e4a08da0190b2dd627559a5a0f39d010aec0621579f6e7dd9e2e08d9ab5053df3e748855e7b040cf0fe85a501ac452121806901bc8362fc814e30f406b7aa806e74284322e085b201a8a561519e821b4822501acf167a5866601a9a8901bcf167a585761579e867a086666a2806a16980ce7a7859a16b806e787906a2fc83ca1dca26901ac06a0eb83fa0fa9e9e08d9e1d074c0121b3832256441131288e7a04440b302b8e963a686de02c84a2044c67218f40b302c83aa13e86de3a680420448136041411307483aa13e86de0af86d23a58dbe18b865a011817a12a8b46044879232141d302c80ae07441ff53c8a6d074c3aa13e86de1b48e9a3a58042041804612a811e0d38f121288ec9047c2860b240b31b781d204780b207f8dbe19241ff07483aa13e80463a68c2e07f820245d86fd07fc1d20ea84fa01186de3a684c22f18d6505ec23a1d68179074c3aa13e80461b480ae07f81d287b865a0f841d302b81fe1b78e9a0108dc636d824609084fe18f83c21008701028c20206e80a20c182b9047cdea18d40e709885e100fc6ca560403302b8db237083922068461002cd1204d82de00c803e62c9872088800a0e881d100fc03234481360b78efe2878222039403334481360b7803e00c40e70c68d0900fcefe0e88fd900ccd1204d82de3ba98b28908d62625836600c811e86f8e8e62140333baa24262587c26c08a62229804235893da2d88d1206c830203989ce565803e00c8e6e08c890e3fb8d266bc42df0b78d1238181360108eea86385390b7cd1238181363c28eee0ee897a32d83a2566a3623448e0604d80423c28eee3baa0aa86fa2420b58366622989a08c82dd0eece063c28d1204d8eee0e882228d942b713c84ee067c2b60ee8b4a0f493b206783c50eec3d20ed411f0fb947e0478b4a0e883b90fbd47e047819e0e893b10f1c5c2431419f0ad94823188b5651e9466170947e3758aaa0678c2a43488fa38a419f2ce82b65209192188850651b94462268d56294a2d5047ce0651d877606794820f1942e376811e0e183ee09191d20ac43ef58483b50f1c19e0f143d302888490f1c29a52043c30a883c10a0c28289d90550eec2b6431435b0c195b50adc00a52041970ad81960bb4357107849504bc12e16c96dd0bfdf861579d710b8cc766db40a302894810aec0a24f4414f20d9112445906e3e3850a05380510a7cbbe2ee8bb6806419f06783b50a6c36e0ed419f21280a31b4819e028829a1b7832250b429b0a6800a1df429b02883221b79445096d5060b8419f37a86de028819e0c893b1067c30a028c04200286d251586de1b68dea1df9435002ceb20968eea11382ba3e788620288f0247b91f206794361be829a06f86da0ea86d215385ea51581de0028385077cdbe3dc8e9e091824214a81de099400b39d8dde2a682560bf80090a6c29a1aa94550a6c6b619a419f11380a23c081be1b682a21f186d9028c44e0ae94764748eb23e78eea0288dbe3dca08a3a7808a0c28b164ec810e090819e0bb40a311391d23ac82ba2188f9e3ba80a20a687663158c4a1278e9d0a6c29a11383860ae94762c78aa63ba8d8e0a79fc20ea94460d58dea50b435708f87450a7c44e0ae83b50a6c44e0ae8fad028c44e0e1823e0ae94762c78aa63ac8f9e0288d8e0ee90ba40a81be17986a60ea86d2163859651185160d3942e18b93dd028ceea11382ba0e185e606f86a651d8b1e2a991ce0968e5e3a783aa5118e722c5830a4ec800a1f1942d002c23e2778b323778706145825616f869e41c8daa366903240f8f5e0a6829e40890460029006464858a198a0723b3835632580a22fd91890aec5c22d28eb20d682ba0d0435b1138efe3bb947d0aec1d611383a24ec825251f8dd658b9466) (ReplayFast.packedGroup 6 0x1803624d40071b482be0188e923a6862a021800619981e6026400702186d20158202014818a001405304e8561001ce921b7806201586d218a85b208584322ec8b7a11080863c582be0178e9a00080420268006180824a45d821e02786c6074806e43788e20148f1a2c0a09d027cd1284789b6268881e868809e115848665a409f29c997e65c815a668406f0008e9a018809a1b7863e0fa804219781d23d685e23b48051001ce9a01886d218a809a3a48056080821611080860af804254080063948906228a20a2b3824201b409b1028a560b78546121851d01bc0ae01640530148456073405314780527078d1670940533c5846e798805279a405f0198b0a0b1809a0a1405701980621b78e923a68002015809e01799660a1811e24d405f0008e9a3a486de0188066015805e110814202186d2079405f0008e9a3a486de018806601585b23c5809e01b845604c9bf201781aa0b7405f0eb86660fa9a166ec81f2017406f01880023a68e921b7806601585b20eb8f160279c1e70580f219983ea686806e6ed40f370a92261b48729027c0023a68e921b780620198056121846e0278f1616c84322ec80f21479e6a04c8052489854606a9e51014c3ae19983ea6a09e1a076805103cc44205080863c5848601086d212a8562238821a04e88b604586e263683261ba409f0008e9a3a486de0188066015828624d999204740570158486027828624d999207a8315027c4863c58a2602780960bf866604080f209f9aa9040c4860109d1669388b607682c610882a263640f31579eba6a389fe39a409f3c5846e12183de1479d060e185760768a561999a81015c04201d8f1628980560f796121b540571b4804f02581fa1998f1617d82c60eb83ea01582aa158804e027855e6da9b4e6d88236683409f0ae9c39025c67e09c40776ea99660a189366d2855e07a9b89019ce9a019834a09340671b4806211e84923a481720198c4265c8b9a1254067018834a24d406301880461b480660188e9201d8c4205c8b9a125998611d99bd01dce9a680807604799fe15699c9019c062667999a019811e01140671b480623a680760b18066050804501dc0760259f821559d6d025c5861569d3101dde0e73d855e773405f027883601780f25d98f85018c0963a48e9a0008076018810272a9c5a15d85466db9c3e06ac6d218a410302b81aa040843a2e086d21398c420b183da079c4aa1588006180865906ac41208086d212c8a560f6806a18a851e15d83a504fdbc67209a3201bc05e08d405320d806e0148da608b8f89018ce9a3c581e601d81b202583f60fa82020a783ae1b786d20628062166863e3818f1a08e875a78e9ae27fc806e71e40630eb8f160b8813e01a827204e8062021856104fdbc672082b268c40771b780420ed8076584808602b813e18081aa196850d06ace9a58480760a8811610c8b821b48c427d484ba0f6413f10c8b821b48c422d18e9a294811e0f64117021811501dd61202182a201d811706d82ee298860101dce9a1b780965848e922d18f160a883f6026811e2c683ea11081e60eb800204f807618f8e063c681aa22888a60a69f1270881166a8429b3c5806a0ad9c822009a3101dce922c6813e0fa83f60eb8f161b78e9a0008042166862e0a68f5a0b0890622888a60b8806a6f19c8201d9a310b8df127089aa278981da0ac42c3239891235a42b30178836027832a0e341e73a680020259c9a0b082b20799f290b0c00272699f267d8e9a7ca811e01a42b37268f16803a03a2899d6215d89fe1579fc60e19f760fd9f2a080806a04e8389025c6d20258b8216c8e9a17d8c420b8806a053422b1a89559089c6be562420b1b9830a0c894f507ac67e12a835506bc9ea246400300083a9020c0420a6863d000c00202080ce023863a0c340833a680460208002093817e0ee8315047c2be3a486d207a40830008e9a0938e921b4803712a811d006c17205f801a0898d8a321811e15c82e9006c1ae20185760e49ce9000c6de1b480020ea8e7a2d0817202080020ea8f1e0068e9a0118bde0dd80ce10e862618e85a611780220be85322e4a0ba00d8b6e14784566b240370ea8a5600d801a0d980023c7857688286c60e941ff2db851e01a8b6900dc1b200d408317f854a421403700080ae01086d20a68fa20ac402f4fd8399006cf1a000c6d200b80360008e36392837201083aa3cc80462f7837610e862616980223148c6e0ed85322e6801a10d8c0a135401b00885322e6804211783b6006862a05c822a020820a137839e1c689c9020c19220782d217340030108f5a0ea8d5a011800210d403700b83720108e4e3d683aa35680ce136823a1c3846900bc3aa00b8066050402f0ea802e020837209c84aa3a48e9a05c80422c680360d4817e0b0811e15c834e0ba83c207f402f00a802e58e83e1020cb8e2e48f760f840373a481720ea84aa2c68b3e29c800619585fe3a682720dc804200d83c63d6a28e1128c7a101808204782ea)) (q (ReplayFast.packedGroup 6 0x18483423bf85c21c5805a4b697fe051955e063802603381625fd405b014810e03c804600b81b23ac86120d08efe1708072375814683e919243480c248d861e8e6828e3058f7e14e82a6139805a00381c5030c07204380f201181b23ac86120d0802e03a860e0a3407304380f21708066040404704380f21708072011949901cc71600b80c201c8ab200b8046096838501cc10e03c8eb200b8ab683880720c6834101cc71600b8072030c31a512407301180ae04380f22ada0e20e085c200b949a01c860e0a38106030807603581a214b410f0c8802d041c02e04880670c1802d011c31a00bc05200b803655f402f01182da00b4047170805204198460e8957e61680163ba83026c0a2422d8946629789c6615810e038912612f8066011410f014810661183a255f985a0028015041c0520e8957e0888125040c03656c40fb0c880f303c803656a40f3014830661440d70e889d5033c05261280ce0c69489033c05203398c66128222170861262d98ce63292ca0e895a1033c0520c89849024c092033812e00840cf02b8339024c0ae0338cee3398091033cc66359402f014802e614406301483b5000c00201840bb00081c902cc00215a40a7000a37d009c00200940a3000878d027c0024a0409b0008151025c00283c4093000842d023c0020294087000837d020c00258c407f0009c4901dc0021294073000a21d014c002014406f2c5806b00082cd017c002131404f09b80020e8835e06781d61d74043000836900ec0021114037000884900bc30a55f402b0008ea9008c002070401f00081bd006c0023ab400f0008ebd001c2d6000c04200080ae00e807600a80361b781360ea808e3a78e7e3a0800613285a5001c00e08c802a010803a00d86de01d83aa02380023a78e7e1b48136006876600189be008400f0ea801a0078bd600a804200e80361b780760ea808e0008e9e04d82ae3c5863a28d8a5a816991e10a8276276886207d800d007c02a010803a00d86de01d83aa02380023a781360ab8f16013863a296a05a0ed842a074802e007404f0ea801a2f540370ea8e7a01d808e0008e9d00ac3aa017804e1b7803601a808200a406b01d808e00d80ce1b7804e01a82a20008d6628d84d20bb406b000806e01c405f013807600d86666ac404f000807600d80ce00686de02386663c58d1201a8e9e5b786d239e85b20eb83ea18b875a08e804e017406b006800201d80361b780420ed808e01f866600e80ae2b48da63a796de39e8086016824201a407f2db851e1148b6901ac07e052404f01d808e3c5801a01a815604f9c9900dc076023801a01381aa00d404f013807501fc30600e80425778f0257a4077006804500ec03a0ea40737d4826a18f406f28d9f5100ac02a00ec01a00080720a2402b0108f9e0c680423e7802a186872500ac3aa0a887c6006863e295401b00683a9007c9ba34f8379006c01a023801e0d1809612a8e9600a8c8602c88e900acde20a1849211e996d007c01a02386de02b800200a8b4200781120b2402b0009fc2006808e00082d2007802a16d82860b281061b7804212a8e962c6854a0a8817a00e8136359864a100827e69885f269c403b0008042390862e359820a01b81d100ac2120bd401f006867e1fb8e9612a825d006c0021b786d212a80ae0108e9e2f48e7a160864200a801e00e813a024807e041801a05f824e322855e16d809e02880ba0ed80d602680762b48e126e79e061219db102ec0ae00082661f181de63840a302b800201080a206e82020778f9d027c33206d80a101fc0921b786d20008e9e160813a007864217d807e10e8c5a35984be12d809e02e80023a78e7a2f487fe180811607b863e23f823a1e29c4e27c40bb1b480023a785822f48695027c0023c58bd28228695024c6de1b480023a7858204e803a007864239e84aa02b8042027807e10e8bde02e81360ab805a02440bb3c5800201c9c2e7d085227379f367c7866604a9aad024cf1600080420ab8a5a15e842a024891e52f88621ae409f0008e9e39e8042041801a05f824e04d8c8a15785b6196809a0ed810e065409b8be803a007802a0008e9e39e80ae083805a2168f9a01d862e02e817a2a08195025c0027f0401b006816d01fc4aa1a64077100811901bc4ea26e40670108ebe018c57e0b54053014a191008c00225c85520088685017df027049efe0569e5d015cdb63718461014c002070800203e404f023830e025808e295804e2f5400300083a9013c57607f40072f58006053806a31d40072f5804e11b8456001404f2db855e0f9403702683d9001dc0670a855e6d540033a680623a4806601780061b782d200d8f1600083de1088a2601596120108eea1b182263cc8df9000ce9a018800600086de1b48e92019805e0b4803601384860b182aa158807e015832e3c585f610483ae1088a2658481b20108eea1b18f322b4863e051859a0898da67cc9e2a7c682b26aa403724d807607a84860c540071b480660188e92) (ReplayFast.packedGroup 6 0x3a8a9a08f80be88f80465b590e61ef80ee075812205f8262001807a0048025000c5c200b800e046803601480ea08f82520018002022807a004803e0078176047806242a933205240630a58fca0b9815e034402f00f85c200d800e0148e7600780be2a9a23e0c290e6033823e1c481d65b58ec60488cca027801200b403b050830a05140330c280d5004c31e056400f020800e170831e0c0803603a400f02d808202b80a601a806e02780062c180a213380122ad8382006800e00e80c201880d22ad80b2062803100ec0ae001824601a82a606680b6034401300f8eb2002803a004833e026809206980d902dc08202b80a6006a08a00d8052001823213381723ac800a0e0a2f602d8d8e373830203c815605381d206c8162048408302b80a600184ce02080f604b408302980ae0018106133403f00d803e02080c60ec813d031c082031819e170813601480360378139031c0c60e8808204c40c7031808300d83220c1818602085c206340830c18322061861e0c6819e01483b20658082073ce7607341b701280d1052c0ee009404b0ef800604b82aa0a9804904cc31e04c40c70c08139003cc128bd800e060402f06d802d015c1820158c11020c6f20318195003c082052800d044c00e0208111030c00e02080c1024c092003403f020803d002c00a00341db25f800d037c0de00341d70bc800d074cda200341530208151073c33600340c702080c505dc17600341cb0d8800d071ca9200341c3191800d06fc27a0034167059800d06ec20600341b3335800d065c082572413f020813d04ec08204e418f02095c5061c08256f4137020813504cc08204c410b24e800d02fc962003403b25a800d004c0be003c03a004810a003803605cc31e05a410b0c6800d00ec06e042400f00880ae0038172041803905cc12e00380ae03d8039013c04e04b416b03a80ab020801e04c80aa01c415b0c080e9018c172018414f1938195052cd1207241133449539030cd1206c409334480c1004c092004410b05a8011040c64e05640cb193814d031c64e05240531c5805102fcd12040403327a80be00c80c6300848e0328cad022c08a00140c30718083020801b001801a285808b0228001013c10a013402706381b6009405303080520c88185030c5c203081120c880c206181130ec8051043c30206f40c303080520738185030c1ce04481ba004800a04383a2030410f0c08b4a00d80c202780aa070810d06ec3a23cf80c20c081b9073c01e07341bb06e8b61073c32201481ce0c68036221800602781c208c819e00d81d6004861e37583063ff95624348166188956a55981be0e041cf00d830655e418700d830a030410706180d1039cdfe1d384f60e58d82039405300d8052041404b01e80f601241c307088dd004c03600441b306c8bed072c1b23ea41c706c89d1013c21601341b706d804d042c10a01341c326c804d06fc99e01341bb271804d064c19201340f703d804d061c18601340472c78045009c87200941b72658025042c10a00941832ae802505cc81200940ef2b28025004c01203b81720c2834105cc3b205c40ef06c8181036c816341401303b80120c880d903bc3b200780da0c6832203b41ab3638029067c02682a804d065c0c22ac8e760f5418b0fc8041006c01a8d2802902cc0b20084183013903a0c080d902cc00601b80b105bcfca1c48ec63b08cca2928a3e0b9892243041632638025024cf3202440530c18051018c87a009403f00f806104bc00601a8b16008949600a40d308081ba0134063060813100fcb4a0c8803d013c71600d80620ec804e00d8061013c1620c18162067819601380364ea404f00d81aa05885c204b861e2ac8b4a0138342002816e46a93ae062a0fa39d9196467833659d904e39580261e0a32e2d58d2a35093be379a1ca096815e0e180d201d41ab05880361aa93ad068e32e00941970588196067c0361d7419700d8256170812e2d2804e0d0800a87993ad063c80e009418b0588f0a4e893d21fd93ad05fd9fa009417b2b0802504bc17a04b83a24f3412f0c1812d05ec0368524053014822905cc052074403f014803d05bc0520a04163014819d002c05200240ff01480fd056c05221b4157014889d054c05216e414f0148c1d052c0521bb40170148015051c05248b4143014931104fc05261d413b014958104dc05261c4133014986904bc05251f412b0149885049c05262241230149585047c05261f411b014988d045c052625411301497e9043c0525f5410701497e1040c0523d640fb0148ad103cc05256540eb014958d036c05256440d7014953d033c05256240c30149559023c052566407301498a1019c052629405b014863d011ca8e69b402f5bb8027009806601687165574027014864e01c8026011802e04380f2109863e03686aa023407300b80fa01180660e89541009c02e009835a016c10e0e880f1011c026011806600d95b5011e39604380f1009c05200b804606c8eb204380f2))) (q (q (ReplayFast.packedGroup 4 0xd80fd002c006004800e2cf812e002809e01b806a2c280ae0c4801606480d1005c0f601e81e1002c0120b6800e000816a2798009004c01200d80f1004c03e004801e003800200d816a0238b2202f8b2a39e90ee4348ba20338d460358ee606f8d8e060801a30440130008b4a0ec8036002400f00383a20038b4a000800a5988ed625280e205e84d203080ae06d400b0028151003c00200d816a003830a023400f00d80fa00d816a003803200f803605a80be0078b222ca90ee4348e7a06a8ee5003c00e0c280a9003c00200381260db8121003c03e007810a00d80ea03c831e00381120068146000808e1718cfe3408ba201580cd003c03e042801e03a8b222ca90e663b8002023888a1d3804e071812d000c03e3ac8b320038002002801200d806a0148006009829239d82322778b26076801603c812a1c281a24cc90aa043816d005c03e3ac8002002800e00480360098b26277806a0a4805239d81da0058dd604881ba068402700f811600580cd004c03e3ac8002002800e00480724608119004c03e3ac800200280be003992e88f90ea311803601a8006025830a08c8d8e21980cd000c03e00380a6170801e00d805239d803a0218002040870a0328dee) (ReplayFast.packedGroup 3 0x49795ea01d804a041401300481cd000c01a0ec801a00285c2580801a1708052005802205795d600f909e000401b00d800e014803200695f600280265738002465904e015803d009c00a008c192005401b04b80520088026006402302c8b4239e805e008802a2f981ae010a0b602e80ae0398059006c01a00b804d015c15e005c06a2c18b0a027806e00180ae04b8016034404b02b804900fc1ca00f40030708001013c07e00f4047059803d00ec61e00040330c8800100bc6aa00040271828001004c6f2000400f0c18001002c31a000c0020178009000c00a17080020198002)) (ReplayFast.packedGroup 1 0xd801e003801a002819e0018232014800200e80460ec8012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z519:=zu 10 0 [11,14,42] (by decide)
  have Z522:=zu 10 0 [11,26,42] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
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
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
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
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1555:=zu 29 1 [28,13,61] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1561:=zu 29 1 [31,13,61] (by decide)
  have Z1565:=zu 29 1 [21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1963:=zu 37 0 [45,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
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
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2246:=zu 43 0 [42,41,11] (by decide)
  have Z2249:=zu 43 0 [42,47,11] (by decide)
  have Z2251:=zu 43 0 [42,35,11] (by decide)
  have Z2252:=zu 43 0 [42,59,11] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  intro h12 h16 h26 h70 h76 h78 h87 h88 h90 h118 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27815 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 20 1 (by decide)),(R (zp false [30,53,63] [] 0 0 (by decide)) u118 118),bk1.1.1.1.1.2.1⟩,⟨Z1035,(zp true [7,21,28] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨bk43.1.1.2.2.1.1,(zp true [28,37,38] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z179,(zb 48 1 (by decide)),Z179,Z179⟩,⟨(R Z1223 u23 23),(zp true [14,19,55] [] 0 0 (by decide)),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2025,(zp true [37,47,55] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R u87 Z2831 87),(R (zp false [9,18,53] [] 0 0 (by decide)) u118 118),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(zp true [7,55] [32] 0 1 (by decide)),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1422,(zp true [14,59,62] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨Z2176,(R (zp false [53,57] [46] 0 1 (by decide)) u118 118),Z2176,Z2176⟩,⟨Z3047,(zp false [17,39,57] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(zp true [31,37] [32] 0 1 (by decide)),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨Z1584,(zp true [21,35,55] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.2.1.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3274,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u88 88) u118 118),Z3274,Z3274⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 26 5 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1093,(zp true [7,26,62] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1862,(zp true [28,59,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2653,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),Z2653,Z2653⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 55 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u26 Z1310 26),(zp true [14,26,35] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2054,(zp true [47,55,59] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2859,(zp false [9,27,51] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z492 78),(zp true [14,38] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1463 u76 76) u90 90),(zp true [19,28,47] [] 0 0 (by decide)),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3093,(R (zp false [18,39,53] [] 0 0 (by decide)) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [35,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u87 Z1612 87),(zp true [21,41,62] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R u126 Z3305 126),(R (R (zp false [23,53,63] [] 0 0 (by decide)) u88 88) u118 118),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 35 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1110,(zp true [7,31,62] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1889,(zp true [31,38,55] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2679,(R (R (zp false [5,33,53] [] 0 0 (by decide)) u70 70) u118 118),Z2679,Z2679⟩⟩,⟨⟨Z331,(m.conC 7 (by decide)),Z331,Z331⟩,⟨(R u26 Z1326 26),(zp true [14,31,37] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2076,(R (R (zp false [5,53] [40] 1 0 (by decide)) u70 70) u118 118),Z2076,Z2076⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(zp true [21,31] [16] 1 0 (by decide)),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1498,(zp true [19,47,55] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [20,24,53] [] 0 0 (by decide)) u118 118),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R Z957 u23 23),(zp true [47,55] [16] 1 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1647,(zp true [26,31,55] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3339,(R (zp false [24,53,57] [] 0 0 (by decide)) u118 118),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 42 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u87 Z1190 87),(zp true [7,38,59] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1965,(zp true [35,37,55] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨Z2757,(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z357,(zp true [7,26] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1395,(zp true [14,37,55] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨Z2094,(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),Z2094,Z2094⟩,⟨Z2986,(R (zp false [17,23,63] [] 0 0 (by decide)) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(zp true [26,47] [32] 0 1 (by decide)),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u78 Z1548 78),(zp true [21,28,38] [] 0 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3234,(R (R (zp false [23,24,53] [] 0 0 (by decide)) u88 88) u118 118),Z3234,Z3234⟩⟩,⟨⟨Z995,(zp true [7,14,41] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1742,(zp true [26,47,62] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3437,(zp false [27,39,63] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 23 0 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨(R Z1040 u88 88),(zp true [7,21,38] [] 0 0 (by decide)),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨bk107.1.1.2.2.1.1,(zp true [28,37,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z189 u76 76),(zb 51 1 (by decide)),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1254,(zp true [14,21,28] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2038,(zp true [37,55,62] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2840,(R (zp false [9,23,27] [] 0 0 (by decide)) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [7,62] [32] 0 1 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u26 (R u12 Z1427 12) 26),(zp true [19,21,35] [] 0 0 (by decide)),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨Z2197,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z2197,Z2197⟩,⟨Z3063,(R (zp false [17,53,63] [] 0 0 (by decide)) u118 118),Z3063,Z3063⟩⟩,⟨⟨(R u16 Z786 16),(zp true [31,47] [16] 1 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1596 u23 23),(zp true [21,37,41] [] 0 0 (by decide)),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨bk109.1.2.1.1.2,(zp false [3,51,63] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3284,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u88 88) u118 118),Z3284,Z3284⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 5 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1098,(zp true [7,28,41] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1870,(zp true [31,35,47] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2663,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),Z2663,Z2663⟩⟩,⟨⟨(R Z268 u14 14),(m.conC 9 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u26 Z1314 26),(zp true [14,26,59] [] 0 0 (by decide)),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2059,(zp false [3,39] [40] 1 0 (by decide)),Z2059,Z2059⟩,⟨Z2865,(R (zp false [9,30,53] [] 0 0 (by decide)) u118 118),Z2865,Z2865⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(zp true [14,55] [16] 1 0 (by decide)),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1467,(zp true [19,31,47] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,9,27] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3097,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u26 Z898 26),(zp true [37,47] [32] 0 1 (by decide)),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1617,(zp true [21,55,59] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨Z2478,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z2478,Z2478⟩,⟨Z3309,(zp false [24,27,39] [] 0 0 (by decide)),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 38 0 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1114,(zp true [7,35,47] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨bk45.1.1.2.2.2.1,(zp true [31,41,55] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [5,39,53] [] 0 0 (by decide)) u70 70) u118 118),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u87 Z336 87),(zb 62 2 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1331 26),(zp true [14,31,55] [] 0 0 (by decide)),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2081,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z2081,Z2081⟩,⟨Z2949,(zp false [17,20,30] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z618,(zp true [21,47] [16] 0 0 (by decide)),Z618,Z618⟩,⟨Z1503,(zp true [19,55,62] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u126 Z3188 126),(zp false [20,30,63] [] 0 0 (by decide)),(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩,⟨⟨(R Z962 u23 23),(zp true [55,59] [32] 0 1 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1664,(zp true [26,35,59] [] 0 0 (by decide)),Z1664,Z1664⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3372,(zp false [27,29,51] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z139,(zb 42 5 (by decide)),Z139,Z139⟩,⟨(R u87 Z1194 87),(zp true [7,41,62] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1970,(zp true [35,41,55] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨Z2793,(R (zp false [6,23,33] [] 0 0 (by decide)) u88 88),Z2793,Z2793⟩⟩,⟨⟨(R u16 Z361 16),(zp true [7,31] [16] 1 0 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1407,(zp true [14,38,55] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨Z2099,(zp false [27,30] [40] 0 0 (by decide)),Z2099,Z2099⟩,⟨bk43.2.2.2.2.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(zp true [26,62] [32] 0 1 (by decide)),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R u126 (R u78 Z1555 78) 126),(zp true [21,31,35] [] 0 0 (by decide)),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,27,63] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3246,(R (zp false [23,27,30] [] 0 0 (by decide)) u88 88),Z3246,Z3246⟩⟩,⟨⟨Z1001,(zp true [7,14,62] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1768,(zp true [28,31,35] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3465,(R (zp false [27,53,54] [] 0 0 (by decide)) u118 118),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 25 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1051,(zp true [7,21,59] [] 0 0 (by decide)),Z1051,Z1051⟩,⟨Z1837,(zp true [28,41,47] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2639,(R (R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u88 88) u118 118),Z2639,Z2639⟩⟩,⟨⟨(R Z193 u76 76),(zb 53 0 (by decide)),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u26 Z1261 26),(zp true [14,21,38] [] 0 0 (by decide)),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2046,(zp true [38,47,55] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2844,(R (R (zp false [9,23,53] [] 0 0 (by decide)) u88 88) u118 118),Z2844,Z2844⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [14,26] [16] 1 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u12 Z1433 12),(zp true [19,21,47] [] 0 0 (by decide)),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R Z2204 u110 110),(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3075,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(zp true [31,55] [16] 1 0 (by decide)),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1602,(zp true [21,37,62] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk45.2.2.1.1.1,(R (zp false [5,6,9] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u126 Z3293 126),(R (R (zp false [23,39,53] [] 0 0 (by decide)) u88 88) u118 118),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 31 5 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1102,(zp true [7,28,62] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1879,(zp true [31,37,38] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2671,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z2671,Z2671⟩⟩,⟨⟨Z309,(zb 59 1 (by decide)),Z309,Z309⟩,⟨(R u26 Z1318 26),(zp true [14,28,37] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2063,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z2063,Z2063⟩,⟨(R Z2887 u118 118),(R (zp false [9,51,53] [] 0 0 (by decide)) u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [14,62] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1487,(zp true [19,35,37] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3101,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z922,(zp true [38,41] [32] 0 1 (by decide)),Z922,Z922⟩,⟨Z1627,(zp true [26,28,47] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨(R (R Z2485 u80 80) u110 110),(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3318,(zp false [24,27,63] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 38 4 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R (R (R Z1145 u70 70) u88 88) u118 118),(zp true [7,37,38] [] 0 0 (by decide)),(R (R (R Z1145 u70 70) u88 88) u118 118),(R (R (R Z1145 u70 70) u88 88) u118 118)⟩,⟨Z1939,(zp true [31,47,59] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z344,(zb 63 5 (by decide)),Z344,Z344⟩,⟨Z1383,(zp true [14,35,38] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2085,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z2085,Z2085⟩,⟨(R u26 Z2961 26),(R (zp false [17,23,27] [] 0 0 (by decide)) u88 88),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [21,55] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1516,(zp true [21,26,38] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u88 88) u118 118),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u126 (R Z3207 u110 110) 126),(zp false [20,51,54] [] 0 0 (by decide)),(R u126 (R Z3207 u110 110) 126),(R u126 (R Z3207 u110 110) 126)⟩⟩,⟨⟨Z970,(zp true [7,14,19] [] 0 0 (by decide)),Z970,Z970⟩,⟨(R (R Z1677 u80 80) u88 88),(zp true [26,37,62] [] 0 0 (by decide)),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [5,17,53] [] 0 0 (by decide)) u70 70) u118 118),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3384,(zp false [27,30,39] [] 0 0 (by decide)),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(m.conC 4 (by decide)),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R u87 Z1199 87) u88 88),(zp true [7,55,59] [] 0 0 (by decide)),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R (R (R Z1994 u70 70) u110 110) u118 118),(zp true [35,55,62] [] 0 0 (by decide)),(R (R (R Z1994 u70 70) u110 110) u118 118),(R (R (R Z1994 u70 70) u110 110) u118 118)⟩,⟨Z2815,(R (zp false [6,33,53] [] 0 0 (by decide)) u118 118),Z2815,Z2815⟩⟩,⟨⟨Z366,(zp true [7,35] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1412,(zp true [14,41,55] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(R (zp false [27,53] [46] 0 1 (by decide)) u118 118),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨bk107.2.2.2.2.1.1,(zp false [17,27,51] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z732 16),(zp true [28,37] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u126 (R u78 Z1565 78) 126),(zp true [21,31,47] [] 0 0 (by decide)),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,30,53] [] 0 0 (by decide)) u118 118),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3262,(R (zp false [23,27,54] [] 0 0 (by decide)) u88 88),Z3262,Z3262⟩⟩,⟨⟨Z1008,(zp true [7,19,35] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1778,(zp true [28,31,47] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3491,(zp false [29,30,63] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 26 1 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1067,(zp true [7,26,41] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1850,(zp true [28,47,59] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2647,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),Z2647,Z2647⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 53 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1305 u90 90),(zp true [14,21,59] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2050,(zp true [41,47,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2851,(R (zp false [9,24,53] [] 0 0 (by decide)) u118 118),Z2851,Z2851⟩⟩,⟨⟨Z459,(zp true [14,31] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1457,(zp true [19,26,31] [] 0 0 (by decide)),Z1457,Z1457⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [3,5,53] [] 0 0 (by decide)) u70 70) u118 118),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3082,(zp false [18,24,57] [] 0 0 (by decide)),Z3082,Z3082⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [31,62] [16] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u87 Z1606 87),(zp true [21,38,62] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u126 Z3301 126),(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 33 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1106,(zp true [7,31,41] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1885,(zp true [31,37,59] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2675,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u118 118),Z2675,Z2675⟩⟩,⟨⟨(R Z323 u23 23),(zb 59 4 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u26 Z1322 26),(zp true [14,28,55] [] 0 0 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2067,(R (R (zp false [5,23] [46] 0 1 (by decide)) u70 70) u88 88),Z2067,Z2067⟩,⟨(R (R Z2892 u88 88) u118 118),(R (zp false [9,53,63] [] 0 0 (by decide)) u118 118),(R (R Z2892 u88 88) u118 118),(R (R Z2892 u88 88) u118 118)⟩⟩,⟨⟨(R Z559 u76 76),(zp true [19,38] [32] 0 1 (by decide)),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1492,(zp true [19,37,55] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [3,17,53] [] 0 0 (by decide)) u118 118),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3105,(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z932,(zp true [38,62] [32] 0 1 (by decide)),Z932,Z932⟩,⟨Z1636,(zp true [26,31,35] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,9,54] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3325,(R (zp false [24,39,53] [] 0 0 (by decide)) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u87 Z1186 87),(zp true [7,37,59] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1959,(zp true [31,59,62] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨Z2746,(R (zp false [5,54,57] [] 0 0 (by decide)) u70 70),Z2746,Z2746⟩⟩,⟨⟨Z353,(zp true [7,14] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1391,(zp true [14,35,59] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2090,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z2090,Z2090⟩,⟨Z2975,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2975,Z2975⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [26,28] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u26 Z1524 26),(zp true [21,26,59] [] 0 0 (by decide)),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u43 (R u12 Z2252 12) 43),(zp false [3,24,39] [] 0 0 (by decide)),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3211,(R (zp false [23,24,27] [] 0 0 (by decide)) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z990,(zp true [7,14,31] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [26,41,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2522,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),Z2522,Z2522⟩,⟨Z3432,(zp false [27,33,51] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z164,(zb 47 3 (by decide)),Z164,Z164⟩,⟨Z1217,(zp true [14,19,28] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨Z2018,(zp true [37,41,47] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2821,(zp false [9,17,39] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R u16 Z370 16),(zp true [7,47] [16] 1 0 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u26 Z1417 26),(zp true [14,47,59] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [51,53] [40] 1 0 (by decide)) u118 118),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.1.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u118 118),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z773 u80 80),(zp true [28,55] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1576,(zp true [21,35,37] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,33,54] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3270,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z3270,Z3270⟩⟩,⟨⟨Z1024,(zp true [7,19,47] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1782,(zp true [28,35,37] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3505,(R (zp false [30,33,53] [] 0 0 (by decide)) u118 118),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 20 2 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R Z1036 u88 88),(zp true [7,21,31] [] 0 0 (by decide)),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨bk43.1.1.2.2.2.1,(zp true [28,37,47] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z180,(zb 48 2 (by decide)),Z180,Z180⟩,⟨(R Z1224 u23 23),(zp true [14,19,59] [] 0 0 (by decide)),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2026,(zp true [37,47,59] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R u87 Z2832 87),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zp true [7,59] [32] 0 0 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u12 Z1423 12),(zp true [19,21,26] [] 0 0 (by decide)),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2177,(zp false [54,63] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨Z3052,(R (zp false [17,51,53] [] 0 0 (by decide)) u118 118),Z3052,Z3052⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(zp true [31,38] [32] 0 1 (by decide)),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1585,(zp true [21,35,59] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk109.2.1.1.1.2,(zp false [3,39,57] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3281,(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),Z3281,Z3281⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 28 1 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u118 118),bk65.1.2.1.1.1⟩,⟨Z1095,(zp true [7,28,31] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1863,(zp true [31,35,37] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2654,(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),Z2654,Z2654⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 55 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u26 Z1311 26),(zp true [14,26,41] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2055,(zp true [47,55,62] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2861,(R (zp false [9,27,53] [] 0 0 (by decide)) u118 118),Z2861,Z2861⟩⟩,⟨⟨(R u78 Z503 78),(zp true [14,41] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1464 u76 76),(zp true [19,28,62] [] 0 0 (by decide)),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3094,(R (zp false [18,51,53] [] 0 0 (by decide)) u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [35,55] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u87 Z1613 87),(zp true [21,47,55] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,6,57] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u126 Z3306 126),(R (zp false [23,57,63] [] 0 0 (by decide)) u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 35 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1111,(zp true [7,35,37] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1890,(zp true [31,38,59] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2680,(R (zp false [5,33,54] [] 0 0 (by decide)) u70 70),Z2680,Z2680⟩⟩,⟨⟨(R u87 Z332 87),(zb 62 0 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u26 Z1327 26),(zp true [14,31,38] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2077,(R (R (zp false [5,53] [46] 0 1 (by decide)) u70 70) u118 118),Z2077,Z2077⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,20,24] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u12 Z579 12),(zp true [21,31] [32] 0 1 (by decide)),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1499,(zp true [19,47,59] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨(R u107 Z2241 107),(zp false [3,20,39] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [20,27,53] [] 0 0 (by decide)) u118 118),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R Z958 u23 23),(zp true [47,55] [32] 0 1 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1652,(zp true [26,31,59] [] 0 0 (by decide)),Z1652,Z1652⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3351,(R (zp false [24,53,63] [] 0 0 (by decide)) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 42 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u87 Z1191 87),(zp true [7,41,47] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1966,(zp true [35,38,47] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R Z2760 u62 62),(R (zp false [6,20,53] [] 0 0 (by decide)) u118 118),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u16 Z358 16),(zp true [7,28] [32] 0 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1397,(zp true [14,37,59] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2095,(R (zp false [23,63] [40] 1 0 (by decide)) u88 88),Z2095,Z2095⟩,⟨(R u126 Z2989 126),(zp false [17,24,27] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(zp true [26,55] [16] 1 0 (by decide)),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R u126 Z1549 126),(zp true [21,28,47] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,27,51] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3235,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),Z3235,Z3235⟩⟩,⟨⟨Z996,(zp true [7,14,47] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1754,(zp true [26,55,59] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [5,18,53] [] 0 0 (by decide)) u70 70) u118 118),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3439,(R (zp false [27,51,53] [] 0 0 (by decide)) u118 118),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 23 1 (by decide)),(R (zp false [33,53,54] [] 0 0 (by decide)) u118 118),(R u1 Z18 1)⟩,⟨(R Z1041 u88 88),(zp true [7,21,41] [] 0 0 (by decide)),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨bk107.1.1.2.2.2.2,(zp true [28,38,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2628,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u70 70) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z190,(zb 51 4 (by decide)),Z190,Z190⟩,⟨(R u26 Z1255 26),(zp true [14,21,31] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2041,(zp true [37,59,62] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2841,(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [14,19] [32] 0 1 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1428 26),(zp true [19,21,37] [] 0 0 (by decide)),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2201,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z2201,Z2201⟩,⟨Z3070,(zp false [17,57,63] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨(R u16 Z787 16),(zp true [31,47] [32] 0 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1597 u23 23),(zp true [21,37,47] [] 0 0 (by decide)),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,53,54] [] 0 0 (by decide)) u118 118),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3290 u62 62),(R (zp false [23,33,54] [] 0 0 (by decide)) u88 88),(R Z3290 u62 62),(R Z3290 u62 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 31 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1099,(zp true [7,28,47] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1875,(zp true [31,35,55] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2665,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z2665,Z2665⟩⟩,⟨⟨(R Z269 u14 14),(zb 55 4 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u26 Z1315 26),(zp true [14,26,62] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2060,(zp false [3,39] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z2866,(R (zp false [9,33,53] [] 0 0 (by decide)) u118 118),Z2866,Z2866⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(zp true [14,55] [32] 0 1 (by decide)),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1471,(zp true [19,31,55] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3098,(R (zp false [20,23,27] [] 0 0 (by decide)) u88 88),Z3098,Z3098⟩⟩,⟨⟨(R u26 Z900 26),(zp true [37,55] [32] 0 1 (by decide)),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨(R u87 Z1618 87),(zp true [21,55,62] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2482 u110 110),(R (R (zp false [5,9,23] [] 0 0 (by decide)) u70 70) u88 88),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3310,(zp false [24,27,51] [] 0 0 (by decide)),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z88,(zb 38 1 (by decide)),Z88,Z88⟩,⟨Z1115,(zp true [7,35,55] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨bk45.1.2.1.1.2.1,(zp true [31,41,59] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u87 Z340 87),(zb 62 3 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1333 26),(zp true [14,31,59] [] 0 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2082,(zp false [17,39] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨(R u26 Z2950 26),(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [21,47] [16] 1 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1509,(zp true [21,26,31] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u126 Z3191 126),(R (zp false [20,33,53] [] 0 0 (by decide)) u118 118),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u87 Z967 87),(zp true [55,62] [32] 0 1 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1672 u80 80) u88 88),(zp true [26,37,47] [] 0 0 (by decide)),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3373,(R (zp false [27,29,53] [] 0 0 (by decide)) u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,(zb 44 0 (by decide)),Z141,Z141⟩,⟨(R (R u87 Z1195 87) u88 88),(zp true [7,47,55] [] 0 0 (by decide)),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R (R Z1990 u110 110) u118 118),(zp true [35,41,59] [] 0 0 (by decide)),(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,⟨Z2795,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),Z2795,Z2795⟩⟩,⟨⟨Z363,(zp true [7,31] [32] 0 0 (by decide)),Z363,Z363⟩,⟨Z1408,(zp true [14,38,59] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨Z2100,(zp false [27,39] [46] 0 1 (by decide)),Z2100,Z2100⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,24,63] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(zp true [28,31] [32] 0 1 (by decide)),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨(R u78 Z1559 78),(zp true [21,31,37] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk45.1.2.2.2.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3258,(R (zp false [23,27,39] [] 0 0 (by decide)) u88 88),Z3258,Z3258⟩⟩,⟨⟨Z1002,(zp true [7,19,21] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1771,(zp true [28,31,37] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3467,(R (zp false [27,53,57] [] 0 0 (by decide)) u118 118),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 25 4 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R Z1063 u23 23),(zp true [7,21,62] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1840,(zp true [28,41,55] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2642,(R (R (zp false [5,23,54] [] 0 0 (by decide)) u70 70) u88 88),Z2642,Z2642⟩⟩,⟨⟨Z194,(zb 53 1 (by decide)),Z194,Z194⟩,⟨(R Z1301 u90 90),(zp true [14,21,41] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2047,(zp true [38,59,62] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2845,(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),Z2845,Z2845⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [14,26] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1444,(zp true [19,21,55] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨(R Z2206 u110 110),(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3076,(R (R (zp false [18,23,53] [] 0 0 (by decide)) u88 88) u118 118),Z3076,Z3076⟩⟩,⟨⟨(R u16 Z797 16),(zp true [31,55] [32] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u87 Z1603 87),(zp true [21,38,41] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u126 Z3294 126),(R (zp false [23,39,63] [] 0 0 (by decide)) u88 88),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 11 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1103,(zp true [7,31,35] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1880,(zp true [31,37,41] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2672,(R (zp false [5,27,63] [] 0 0 (by decide)) u70 70),Z2672,Z2672⟩⟩,⟨⟨Z315,(zb 59 2 (by decide)),Z315,Z315⟩,⟨(R u26 Z1319 26),(zp true [14,28,38] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2064,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z2064,Z2064⟩,⟨(R (R Z2888 u88 88) u118 118),(zp false [9,51,54] [] 0 0 (by decide)),(R (R Z2888 u88 88) u118 118),(R (R Z2888 u88 88) u118 118)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [19,21] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1488,(zp true [19,35,38] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,17,27] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3102,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),Z3102,Z3102⟩⟩,⟨⟨Z925,(zp true [38,47] [32] 0 1 (by decide)),Z925,Z925⟩,⟨Z1630,(zp true [26,28,55] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨(R Z2486 u80 80),(R (zp false [5,9,39] [] 0 0 (by decide)) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3319,(zp false [24,29,63] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 39 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R (R Z1146 u70 70) u118 118),(zp true [7,37,41] [] 0 0 (by decide)),(R (R Z1146 u70 70) u118 118),(R (R Z1146 u70 70) u118 118)⟩,⟨Z1943,(zp true [31,47,62] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [5,53,54] [] 0 0 (by decide)) u70 70) u118 118),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u87 Z345 87),(zp true [31] [16,32] 0 1 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1385,(zp true [14,35,41] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2086,(R (zp false [23,24] [40] 0 0 (by decide)) u88 88),Z2086,Z2086⟩,⟨(R u26 Z2962 26),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [21,55] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1519,(zp true [21,26,41] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u126 (R (R Z3208 u110 110) u118 118) 126),(R (zp false [20,53,54] [] 0 0 (by decide)) u118 118),(R u126 (R (R Z3208 u110 110) u118 118) 126),(R u126 (R (R Z3208 u110 110) u118 118) 126)⟩⟩,⟨⟨(R u87 Z979 87),(zp true [7,14,21] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1678,(zp true [26,38,55] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3385,(zp false [27,30,51] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(zb 47 0 (by decide)),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1212,(zp true [7,55,62] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨(R (R (R Z1995 u70 70) u110 110) u118 118),(zp true [35,59,62] [] 0 0 (by decide)),(R (R (R Z1995 u70 70) u110 110) u118 118),(R (R (R Z1995 u70 70) u110 110) u118 118)⟩,⟨(R u87 Z2817 87),(R (zp false [6,39,53] [] 0 0 (by decide)) u118 118),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u16 Z367 16),(zp true [7,37] [32] 0 0 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1413,(zp true [14,41,59] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [27,63] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [17,27,53] [] 0 0 (by decide)) u118 118),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z750,(zp true [28,38] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1572,(zp true [21,31,55] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.1.2.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3263,(R (zp false [23,27,57] [] 0 0 (by decide)) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z1014,(zp true [7,19,37] [] 0 0 (by decide)),Z1014,Z1014⟩,⟨Z1779,(zp true [28,31,55] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3498,(R (zp false [29,39,53] [] 0 0 (by decide)) u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 26 2 (by decide)),(R (zp false [51,53,54] [] 0 0 (by decide)) u118 118),bk65.1.1.2.1.1⟩,⟨(R u87 Z1070 87),(zp true [7,26,47] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1853,(zp true [28,47,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2648,(R (zp false [5,24,33] [] 0 0 (by decide)) u70 70),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 54 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1306,(zp true [14,21,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2051,(zp true [41,55,59] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2853,(zp false [9,24,63] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R u12 Z463 12),(zp true [14,35] [16] 1 0 (by decide)),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R (R Z1460 u76 76) u90 90),(zp true [19,26,55] [] 0 0 (by decide)),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,5,54] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3083,(zp false [18,27,63] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [31,62] [32] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u87 Z1607 87),(zp true [21,41,47] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,6,33] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R u126 Z3302 126),(R (zp false [23,51,63] [] 0 0 (by decide)) u88 88),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 34 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1107,(zp true [7,31,47] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1886,(zp true [31,37,62] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2676,(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),Z2676,Z2676⟩⟩,⟨⟨(R Z325 u23 23),(zb 59 5 (by decide)),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u26 Z1323 26),(zp true [14,28,59] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2068,(R (zp false [5,27] [46] 0 1 (by decide)) u70 70),Z2068,Z2068⟩,⟨Z2893,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(zp true [19,47] [32] 0 1 (by decide)),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1493,(zp true [19,41,47] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z933 u90 90),(zp true [41,47] [32] 0 1 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u16 Z1639 16),(zp true [26,31,37] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2505 49),(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3328,(R (zp false [24,51,53] [] 0 0 (by decide)) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u87 Z1187 87),(zp true [7,37,62] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1962,(zp true [35,37,38] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2750,(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),Z2750,Z2750⟩⟩,⟨⟨Z354,(zp true [7,21] [16] 0 0 (by decide)),Z354,Z354⟩,⟨Z1392,(zp true [14,35,62] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨Z2091,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z2091,Z2091⟩,⟨(R u126 Z2978 126),(R (R (zp false [17,23,53] [] 0 0 (by decide)) u88 88) u118 118),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [26,31] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u26 Z1530 26),(zp true [21,26,62] [] 0 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [3,24,53] [] 0 0 (by decide)) u118 118),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3216,(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),Z3216,Z3216⟩⟩,⟨⟨Z991,(zp true [7,14,35] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [26,41,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u70 70) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3433,(zp false [27,33,63] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z173,(zb 47 4 (by decide)),Z173,Z173⟩,⟨Z1219,(zp true [14,19,31] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨Z2020,(zp true [37,41,55] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u87 Z2822 87),(R (zp false [9,17,53] [] 0 0 (by decide)) u118 118),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u16 Z371 16),(zp true [7,47] [32] 0 0 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u12 Z1419 12),(zp true [14,47,62] [] 0 0 (by decide)),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [51,53] [46] 0 1 (by decide)) u118 118),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,29,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z774 u80 80),(zp true [28,59] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1578,(zp true [21,35,38] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk45.1.2.1.2.1,(zp false [3,33,63] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3271,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u118 118),Z3271,Z3271⟩⟩,⟨⟨Z1029,(zp true [7,19,55] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1784,(zp true [28,35,41] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.2.1.1.1.2.2,(R (R (zp false [5,20,53] [] 0 0 (by decide)) u70 70) u118 118),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3506,(R (zp false [30,51,53] [] 0 0 (by decide)) u118 118),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 20 4 (by decide)),(R (zp false [33,39,53] [] 0 0 (by decide)) u118 118),bk1.1.1.2.1.2.1⟩,⟨(R Z1037 u88 88),(zp true [7,21,35] [] 0 0 (by decide)),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1807,(zp true [28,37,55] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z186,(zb 48 4 (by decide)),Z186,Z186⟩,⟨(R Z1225 u23 23),(zp true [14,19,62] [] 0 0 (by decide)),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2028,(zp true [37,47,62] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R u87 Z2833 87),(R (zp false [9,20,53] [] 0 0 (by decide)) u118 118),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(zp true [7,59] [32] 0 1 (by decide)),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 (R u12 Z1425 12) 26),(zp true [19,21,28] [] 0 0 (by decide)),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨Z2178,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z2178,Z2178⟩,⟨Z3053,(R (zp false [17,53,54] [] 0 0 (by decide)) u118 118),Z3053,Z3053⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(zp true [31,41] [32] 0 1 (by decide)),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1588,(zp true [21,35,62] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3282,(R (zp false [23,30,63] [] 0 0 (by decide)) u88 88),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 29 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,(zp true [7,28,35] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1866,(zp true [31,35,38] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2659,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),Z2659,Z2659⟩⟩,⟨⟨Z251,(zb 55 2 (by decide)),Z251,Z251⟩,⟨(R u26 Z1312 26),(zp true [14,26,47] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2056,(zp true [47,59,62] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z2863,(zp false [9,27,63] [] 0 0 (by decide)),Z2863,Z2863⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(zp true [14,47] [16] 1 0 (by decide)),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1465 u76 76) u90 90),(zp true [19,31,35] [] 0 0 (by decide)),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,6,53] [] 0 0 (by decide)) u118 118),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3095,(R (zp false [18,53,57] [] 0 0 (by decide)) u118 118),Z3095,Z3095⟩⟩,⟨⟨Z883,(zp true [35,59] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R u87 Z1615 87),(zp true [21,47,59] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2435,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),Z2435,Z2435⟩,⟨Z3307,(zp false [24,27,29] [] 0 0 (by decide)),Z3307,Z3307⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 37 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1112,(zp true [7,35,38] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨bk45.1.1.2.2.1,(zp true [31,38,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2681,(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u87 Z334 87),(m.conC 6 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1328 26),(zp true [14,31,41] [] 0 0 (by decide)),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2079,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z2079,Z2079⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,20,27] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(zp true [21,37] [16] 0 0 (by decide)),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨Z1500,(zp true [19,47,62] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨Z2242,(R (zp false [3,20,53] [] 0 0 (by decide)) u118 118),Z2242,Z2242⟩,⟨bk109.2.2.2.2.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u118 118),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z959 u23 23),(zp true [47,59] [32] 0 1 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1655,(zp true [26,31,62] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3352,(zp false [24,57,63] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 42 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u87 Z1192 87),(zp true [7,41,55] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1967,(zp true [35,38,55] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨Z2787,(R (zp false [6,23,27] [] 0 0 (by decide)) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z359,(zp true [7,28] [32] 0 1 (by decide)),Z359,Z359⟩,⟨Z1398,(zp true [14,37,62] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨Z2096,(R (zp false [24,53] [40] 1 0 (by decide)) u118 118),Z2096,Z2096⟩,⟨(R Z2996 u90 90),(zp false [17,24,29] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(zp true [26,55] [32] 0 1 (by decide)),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u78 Z1553 78),(zp true [21,28,55] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [3,27,53] [] 0 0 (by decide)) u118 118),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3236,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z3236,Z3236⟩⟩,⟨⟨Z999,(zp true [7,14,55] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1755,(zp true [26,55,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3460,(zp false [27,51,54] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 23 2 (by decide)),(R (zp false [33,53,57] [] 0 0 (by decide)) u118 118),bk65.1.1.1.1.2.1⟩,⟨Z1042,(zp true [7,21,47] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨bk107.1.2.1.1.1,(zp true [28,38,59] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2633,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u70 70) u88 88),Z2633,Z2633⟩⟩,⟨⟨(R Z191 u76 76),(zb 51 5 (by decide)),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u26 Z1258 26),(zp true [14,21,35] [] 0 0 (by decide)),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2043,(zp true [38,41,59] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2842,(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),Z2842,Z2842⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,21] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u26 (R u12 Z1429 12) 26),(zp true [19,21,38] [] 0 0 (by decide)),(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨(R Z2202 u110 110),(R (R (zp false [3,5,23] [] 0 0 (by decide)) u70 70) u88 88),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3073,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(zp true [31,47] [32] 0 1 (by decide)),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1599,(zp true [21,37,55] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R (R u109 Z2328 109) u110 110),(R (zp false [3,53,57] [] 0 0 (by decide)) u118 118),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u126 Z3291 126),(R (zp false [23,33,57] [] 0 0 (by decide)) u88 88),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 31 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1100,(zp true [7,28,55] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1876,(zp true [31,35,59] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2667,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u70 70) u118 118),Z2667,Z2667⟩⟩,⟨⟨(R Z272 u14 14),(m.conC 2 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1316 26),(zp true [14,28,31] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2061,(R (zp false [3,53] [40] 1 0 (by decide)) u118 118),Z2061,Z2061⟩,⟨Z2871,(R (zp false [9,39,53] [] 0 0 (by decide)) u118 118),Z2871,Z2871⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [14,59] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1477,(zp true [19,31,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,9,53] [] 0 0 (by decide)) u118 118),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3099,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z906,(zp true [37,59] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1621,(zp true [21,59,62] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R (R Z2483 u80 80) u110 110),(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3315,(R (zp false [24,27,53] [] 0 0 (by decide)) u118 118),Z3315,Z3315⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 38 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1126,(zp true [7,35,59] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨bk109.1.1.2.1.1,(zp true [31,41,62] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2705,(R (R (zp false [5,51,53] [] 0 0 (by decide)) u70 70) u118 118),Z2705,Z2705⟩⟩,⟨⟨(R u87 Z342 87),(zb 62 4 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1360,(zp true [14,31,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2083,(R (zp false [17,53] [40] 1 0 (by decide)) u118 118),Z2083,Z2083⟩,⟨(R u26 Z2956 26),(zp false [17,20,63] [] 0 0 (by decide)),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [21,47] [32] 0 0 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1510,(zp true [21,26,35] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u126 Z3197 126),(R (zp false [20,39,53] [] 0 0 (by decide)) u118 118),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u87 Z968 87),(zp true [59,62] [16] 1 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R Z1675 u80 80) u88 88),(zp true [26,37,55] [] 0 0 (by decide)),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3375,(zp false [27,29,57] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),(zb 44 1 (by decide)),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R (R u87 Z1196 87) u88 88),(zp true [7,47,59] [] 0 0 (by decide)),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R (R Z1991 u70 70) u110 110),(zp true [35,41,62] [] 0 0 (by decide)),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2801,(R (R (zp false [6,23,53] [] 0 0 (by decide)) u88 88) u118 118),Z2801,Z2801⟩⟩,⟨⟨(R u16 Z364 16),(zp true [7,31] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1410,(zp true [14,38,62] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2101,(zp false [27,51] [40] 0 0 (by decide)),Z2101,Z2101⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,27,30] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z724,(zp true [28,35] [16] 1 0 (by decide)),Z724,Z724⟩,⟨(R u126 Z1560 126),(zp true [21,31,38] [] 0 0 (by decide)),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u118 118),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3260,(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),Z3260,Z3260⟩⟩,⟨⟨Z1005,(zp true [7,19,28] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1772,(zp true [28,31,38] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3488,(R (zp false [27,53,63] [] 0 0 (by decide)) u118 118),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 25 5 (by decide)),(R (zp false [39,53,54] [] 0 0 (by decide)) u118 118),bk65.1.1.2.1.2.1⟩,⟨(R Z1064 u23 23),(zp true [7,26,28] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1841,(zp true [28,41,59] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨Z2645,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u70 70) u88 88),Z2645,Z2645⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 53 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1302 u90 90),(zp true [14,21,47] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2048,(zp true [41,47,55] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2847,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),Z2847,Z2847⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [14,28] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1446,(zp true [19,21,59] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3077,(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),Z3077,Z3077⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [31,55] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1604,(zp true [21,38,47] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3298,(R (R (zp false [23,51,53] [] 0 0 (by decide)) u88 88) u118 118),Z3298,Z3298⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 33 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1104,(zp true [7,31,37] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1882,(zp true [31,37,47] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2673,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z2673,Z2673⟩⟩,⟨⟨Z318,(m.conC 8 (by decide)),Z318,Z318⟩,⟨(R u26 Z1320 26),(zp true [14,28,41] [] 0 0 (by decide)),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2065,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z2065,Z2065⟩,⟨(R (R Z2889 u88 88) u118 118),(R (zp false [9,53,54] [] 0 0 (by decide)) u118 118),(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [19,31] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1489,(zp true [19,35,41] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk107.1.2.2.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3103,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z3103,Z3103⟩⟩,⟨⟨(R Z930 u90 90),(zp true [38,55] [32] 0 1 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u16 Z1633 16),(zp true [26,28,59] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,9,51] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3320,(R (zp false [24,30,53] [] 0 0 (by decide)) u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 41 0 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨(R (R (R Z1147 u70 70) u88 88) u118 118),(zp true [7,37,47] [] 0 0 (by decide)),(R (R (R Z1147 u70 70) u88 88) u118 118),(R (R (R Z1147 u70 70) u88 88) u118 118)⟩,⟨Z1955,(zp true [31,55,59] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [5,53,57] [] 0 0 (by decide)) u70 70) u118 118),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u87 Z346 87),(zp true [7,14] [16] 1 0 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1387,(zp true [14,35,47] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨Z2088,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z2088,Z2088⟩,⟨(R u26 Z2966 26),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [21,62] [16] 1 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1520 26),(zp true [21,26,47] [] 0 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [3,23,57] [] 0 0 (by decide)) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u126 (R (R Z3209 u110 110) u118 118) 126),(R (zp false [20,53,57] [] 0 0 (by decide)) u118 118),(R u126 (R (R Z3209 u110 110) u118 118) 126),(R u126 (R (R Z3209 u110 110) u118 118) 126)⟩⟩,⟨⟨Z986,(zp true [7,14,26] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [26,38,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.1.1,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3388,(R (zp false [27,30,53] [] 0 0 (by decide)) u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z160,(zb 47 1 (by decide)),Z160,Z160⟩,⟨Z1214,(zp true [7,59,62] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨Z2006,(zp true [37,38,41] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2818,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z368 16),(zp true [7,37] [32] 0 1 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u26 Z1414 26),(zp true [14,41,62] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [30,53] [46] 0 1 (by decide)) u118 118),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,27,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z764,(zp true [28,41] [32] 0 1 (by decide)),Z764,Z764⟩,⟨Z1573,(zp true [21,31,59] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3264,(R (zp false [23,27,63] [] 0 0 (by decide)) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z1017,(zp true [7,19,38] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1780,(zp true [28,31,59] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3500,(R (zp false [29,53,63] [] 0 0 (by decide)) u118 118),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 26 3 (by decide)),(R (zp false [51,53,57] [] 0 0 (by decide)) u118 118),bk65.1.1.2.2.2.1⟩,⟨(R u87 Z1072 87),(zp true [7,26,55] [] 0 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1858,(zp true [28,55,59] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2651,(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),Z2651,Z2651⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 54 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u26 Z1308 26),(zp true [14,26,28] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2052,(zp true [41,55,62] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2855,(zp false [9,27,30] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨(R u12 Z474 12),(zp true [14,35] [32] 0 1 (by decide)),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R Z1461 u90 90),(zp true [19,28,31] [] 0 0 (by decide)),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,5,57] [] 0 0 (by decide)) u70 70),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3089,(R (zp false [18,30,53] [] 0 0 (by decide)) u118 118),Z3089,Z3089⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [31,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1608,(zp true [21,41,55] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R u126 Z3303 126),(R (R (zp false [23,53,54] [] 0 0 (by decide)) u88 88) u118 118),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 35 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1108,(zp true [7,31,55] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1887,(zp true [31,38,41] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2677,(R (R (zp false [5,30,53] [] 0 0 (by decide)) u70 70) u118 118),Z2677,Z2677⟩⟩,⟨⟨Z328,(m.conC 0 (by decide)),Z328,Z328⟩,⟨(R u26 Z1324 26),(zp true [14,28,62] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2069,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),Z2069,Z2069⟩,⟨bk49.2.2.2.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(zp true [19,55] [32] 0 1 (by decide)),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1494,(zp true [19,41,55] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [20,23,63] [] 0 0 (by decide)) u88 88),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨(R Z934 u90 90),(zp true [41,55] [32] 0 1 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1643,(zp true [26,31,41] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3335,(zp false [24,51,54] [] 0 0 (by decide)),Z3335,Z3335⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 41 5 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u87 Z1188 87),(zp true [7,38,41] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1963,(zp true [35,37,41] [] 0 0 (by decide)),Z1963,Z1963⟩,⟨(R Z2755 u62 62),(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u16 Z355 16),(zp true [7,21] [32] 0 0 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1393,(zp true [14,37,41] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨Z2092,(R (R (zp false [23,53] [40] 1 0 (by decide)) u88 88) u118 118),Z2092,Z2092⟩,⟨(R u126 Z2983 126),(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [26,37] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R Z1543 u14 14) u62 62),(zp true [21,28,31] [] 0 0 (by decide)),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,27,30] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3220,(R (zp false [23,24,33] [] 0 0 (by decide)) u88 88),Z3220,Z3220⟩⟩,⟨⟨Z992,(zp true [7,14,37] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [26,47,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,18,24] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3434,(zp false [27,39,51] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z174,(m.conC 10 (by decide)),Z174,Z174⟩,⟨Z1220,(zp true [14,19,35] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨Z2021,(zp true [37,41,59] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u87 Z2823 87),(zp false [9,17,63] [] 0 0 (by decide)),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z372,(zp true [7,47] [32] 0 1 (by decide)),Z372,Z372⟩,⟨Z1420,(zp true [14,55,59] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨Z2155,(zp false [51,63] [40] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z775 u80 80),(zp true [28,62] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1579,(zp true [21,35,41] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3272,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z3272,Z3272⟩⟩,⟨⟨Z1030,(zp true [7,19,62] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨bk43.1.1.2.1.2.2,(zp true [28,35,55] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3512,(zp false [30,51,57] [] 0 0 (by decide)),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 20 5 (by decide)),(R (zp false [33,51,53] [] 0 0 (by decide)) u118 118),bk1.1.1.2.1.1⟩,⟨(R Z1038 u88 88),(zp true [7,21,37] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨bk107.1.1.2.1.2.2,(zp true [28,37,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z188 u76 76),(zb 48 5 (by decide)),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1226 u23 23),(zp true [14,21,26] [] 0 0 (by decide)),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2032,(zp true [37,55,59] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2834,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(zp true [7,62] [32] 0 0 (by decide)),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1426 26),(zp true [19,21,31] [] 0 0 (by decide)),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2179,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),Z2179,Z2179⟩,⟨Z3057,(R (zp false [17,53,57] [] 0 0 (by decide)) u118 118),Z3057,Z3057⟩⟩,⟨⟨(R u16 Z785 16),(zp true [31,47] [16] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1591,(zp true [21,37,38] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk109.1.2.1.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3283,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z35,(zb 30 0 (by decide)),Z35,Z35⟩,⟨Z1097,(zp true [7,28,37] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1869,(zp true [31,35,41] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2661,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),Z2661,Z2661⟩⟩,⟨⟨Z263,(zb 55 3 (by decide)),Z263,Z263⟩,⟨(R u26 Z1313 26),(zp true [14,26,55] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2057,(zp true [55,59,62] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2864,(zp false [9,29,63] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨Z512,(zp true [14,47] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1466,(zp true [19,31,37] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u43 Z2225 43),(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3096,(R (zp false [18,53,63] [] 0 0 (by decide)) u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u26 Z894 26),(zp true [35,62] [32] 0 1 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u87 Z1616 87),(zp true [21,47,62] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2456,(R (zp false [5,9,18] [] 0 0 (by decide)) u70 70),Z2456,Z2456⟩,⟨Z3308,(zp false [24,27,30] [] 0 0 (by decide)),Z3308,Z3308⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 37 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1113,(zp true [7,35,41] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨bk45.1.1.2.2.2.2,(zp true [31,41,47] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z335,(zb 62 1 (by decide)),Z335,Z335⟩,⟨(R u26 Z1330 26),(zp true [14,31,47] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2080,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z2080,Z2080⟩,⟨Z2946,(zp false [17,20,29] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z589 12),(zp true [21,37] [16] 1 0 (by decide)),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1501,(zp true [19,55,59] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,23,24] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u126 Z3185 126),(R (zp false [20,30,53] [] 0 0 (by decide)) u118 118),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z960,(zp true [47,62] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1658,(zp true [26,35,55] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3357,(zp false [27,29,33] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 42 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u87 Z1193 87),(zp true [7,41,59] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1969,(zp true [35,38,59] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨Z2790,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z2790,Z2790⟩⟩,⟨⟨Z360,(zp true [7,31] [16] 0 0 (by decide)),Z360,Z360⟩,⟨Z1399,(zp true [14,38,47] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨Z2098,(R (zp false [24,53] [46] 0 1 (by decide)) u118 118),Z2098,Z2098⟩,⟨Z2999,(R (zp false [17,24,53] [] 0 0 (by decide)) u118 118),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(zp true [26,59] [32] 0 1 (by decide)),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨(R u126 Z1554 126),(zp true [21,28,62] [] 0 0 (by decide)),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R Z2294 u76 76),(zp false [3,27,57] [] 0 0 (by decide)),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3237,(R (zp false [23,24,63] [] 0 0 (by decide)) u88 88),Z3237,Z3237⟩⟩,⟨⟨Z1000,(zp true [7,14,59] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1756,(zp true [26,59,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,18,57] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3464,(zp false [27,51,63] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 25 0 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u118 118),bk65.1.1.1.2.1⟩,⟨Z1050,(zp true [7,21,55] [] 0 0 (by decide)),Z1050,Z1050⟩,⟨Z1833,(zp true [28,38,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2636,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),Z2636,Z2636⟩⟩,⟨⟨(R Z192 u76 76),(zb 52 3 (by decide)),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u26 Z1260 26),(zp true [14,21,37] [] 0 0 (by decide)),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2044,(zp true [38,41,62] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2843,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),Z2843,Z2843⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [14,21] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u12 Z1432 12),(zp true [19,21,41] [] 0 0 (by decide)),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2203 u110 110),(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3074,(R (zp false [18,20,53] [] 0 0 (by decide)) u118 118),Z3074,Z3074⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(zp true [31,55] [16] 0 0 (by decide)),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u87 Z1600 87),(zp true [21,37,59] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u118 118),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u126 Z3292 126),(R (zp false [23,33,63] [] 0 0 (by decide)) u88 88),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 31 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1101,(zp true [7,28,59] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1877,(zp true [31,35,62] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2669,(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),Z2669,Z2669⟩⟩,⟨⟨Z300,(zb 59 0 (by decide)),Z300,Z300⟩,⟨(R u26 Z1317 26),(zp true [14,28,35] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2062,(zp false [3,63] [46] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2883,(zp false [9,39,57] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [14,62] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1483,(zp true [19,31,62] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨bk107.2.1.1.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3100,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z3100,Z3100⟩⟩,⟨⟨Z921,(zp true [37,62] [32] 0 1 (by decide)),Z921,Z921⟩,⟨Z1625,(zp true [26,28,31] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R (R Z2484 u80 80) u110 110),(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3317,(zp false [24,27,57] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 38 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R (R Z1142 u70 70) u88 88),(zp true [7,35,62] [] 0 0 (by decide)),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨bk109.1.1.2.1.2,(zp true [31,47,55] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u87 Z343 87),(zb 62 5 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1371,(zp true [14,35,37] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2084,(R (zp false [17,53] [46] 0 1 (by decide)) u118 118),Z2084,Z2084⟩,⟨Z2960,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z2960,Z2960⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(zp true [21,47] [32] 0 1 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1515,(zp true [21,26,37] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u126 (R (R Z3205 u110 110) u118 118) 126),(R (zp false [20,51,53] [] 0 0 (by decide)) u118 118),(R u126 (R (R Z3205 u110 110) u118 118) 126),(R u126 (R (R Z3205 u110 110) u118 118) 126)⟩⟩,⟨⟨(R u87 Z969 87),(zp true [59,62] [32] 0 1 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R Z1676 u80 80) u88 88),(zp true [26,37,59] [] 0 0 (by decide)),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3378,(zp false [27,29,63] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(zb 44 4 (by decide)),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R u87 Z1197 87) u88 88),(zp true [7,47,62] [] 0 0 (by decide)),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R (R (R Z1993 u70 70) u110 110) u118 118),(zp true [35,47,55] [] 0 0 (by decide)),(R (R (R Z1993 u70 70) u110 110) u118 118),(R (R (R Z1993 u70 70) u110 110) u118 118)⟩,⟨(R Z2810 u23 23),(R (zp false [6,23,63] [] 0 0 (by decide)) u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z365,(zp true [7,35] [32] 0 0 (by decide)),Z365,Z365⟩,⟨Z1411,(zp true [14,41,47] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [27,53] [40] 1 0 (by decide)) u118 118),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,27,39] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z729 16),(zp true [28,35] [32] 0 1 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u126 (R u78 Z1561 78) 126),(zp true [21,31,41] [] 0 0 (by decide)),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨bk45.2.1.1.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3261,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u118 118),Z3261,Z3261⟩⟩,⟨⟨Z1006,(zp true [7,19,31] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1775,(zp true [28,31,41] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3489,(R (zp false [29,30,53] [] 0 0 (by decide)) u118 118),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 26 0 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u118 118),bk65.1.1.2.1.2.2⟩,⟨(R Z1065 u23 23),(zp true [7,26,31] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1847,(zp true [28,47,55] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2646,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u70 70) u88 88),Z2646,Z2646⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 53 4 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1304 u90 90),(zp true [14,21,55] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2049,(zp true [41,47,59] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2849,(R (zp false [9,23,63] [] 0 0 (by decide)) u88 88),Z2849,Z2849⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [14,31] [16] 1 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1448,(zp true [19,21,62] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3078,(R (zp false [18,24,53] [] 0 0 (by decide)) u118 118),Z3078,Z3078⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [31,59] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1605,(zp true [21,38,59] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [5,6,23] [] 0 0 (by decide)) u70 70) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3300,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z3300,Z3300⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 33 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1105,(zp true [7,31,38] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1884,(zp true [31,37,55] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2674,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),Z2674,Z2674⟩⟩,⟨⟨(R Z321 u23 23),(zb 59 3 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u26 Z1321 26),(zp true [14,28,47] [] 0 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2066,(R (R (zp false [5,23] [40] 1 0 (by decide)) u70 70) u88 88),Z2066,Z2066⟩,⟨(R (R Z2890 u88 88) u118 118),(R (zp false [9,53,57] [] 0 0 (by decide)) u118 118),(R (R Z2890 u88 88) u118 118),(R (R Z2890 u88 88) u118 118)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [19,35] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1490,(zp true [19,35,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3104,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u88 88) u118 118),Z3104,Z3104⟩⟩,⟨⟨(R Z931 u90 90),(zp true [38,59] [32] 0 1 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1634,(zp true [26,28,62] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨bk49.1.1.1.1.2.1,(R (R (zp false [5,9,53] [] 0 0 (by decide)) u70 70) u118 118),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨Z3322,(R (zp false [24,33,53] [] 0 0 (by decide)) u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 41 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u87 Z1185 87),(zp true [7,37,55] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1956,(zp true [31,55,62] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2737,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u70 70) u118 118),Z2737,Z2737⟩⟩,⟨⟨Z348,(zp true [7,14] [32] 0 0 (by decide)),Z348,Z348⟩,⟨Z1388,(zp true [14,35,55] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2089,(R (zp false [23,27] [46] 0 1 (by decide)) u88 88),Z2089,Z2089⟩,⟨(R u126 Z2973 126),(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [21,62] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1521,(zp true [21,26,55] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (zp false [3,23,63] [] 0 0 (by decide)) u88 88),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u126 (R (R Z3210 u110 110) u118 118) 126),(R (zp false [20,53,63] [] 0 0 (by decide)) u118 118),(R u126 (R (R Z3210 u110 110) u118 118) 126),(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩⟩,⟨⟨Z989,(zp true [7,14,28] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [26,41,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u113 Z2521 113),(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3390,(zp false [27,30,57] [] 0 0 (by decide)),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(zb 47 2 (by decide)),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1216,(zp true [14,19,21] [] 0 0 (by decide)),Z1216,Z1216⟩,⟨Z2017,(zp true [37,38,55] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u87 Z2820 87),(zp false [9,17,24] [] 0 0 (by decide)),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z369,(zp true [7,47] [16] 0 0 (by decide)),Z369,Z369⟩,⟨(R u26 (R u12 Z1416 12) 26),(zp true [14,47,55] [] 0 0 (by decide)),(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [39,57] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,29,30] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z772 u80 80),(zp true [28,47] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1575,(zp true [21,31,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [3,33,53] [] 0 0 (by decide)) u118 118),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3269,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z3269,Z3269⟩⟩,⟨⟨Z1019,(zp true [7,19,41] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1781,(zp true [28,31,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3501,(zp false [29,57,63] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 26 4 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u118 118),bk65.1.1.2.2.1.2⟩,⟨(R u87 Z1084 87),(zp true [7,26,59] [] 0 0 (by decide)),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1859,(zp true [28,55,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2652,(R (R (zp false [5,24,53] [] 0 0 (by decide)) u70 70) u118 118),Z2652,Z2652⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 54 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u26 Z1309 26),(zp true [14,26,31] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2053,(zp true [41,59,62] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2858,(zp false [9,27,39] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(zp true [14,37] [32] 0 1 (by decide)),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R (R Z1462 u76 76) u90 90),(zp true [19,28,35] [] 0 0 (by decide)),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3091,(R (zp false [18,33,53] [] 0 0 (by decide)) u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [35,37] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1610,(zp true [21,41,59] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [5,6,53] [] 0 0 (by decide)) u70 70) u118 118),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u126 Z3304 126),(R (R (zp false [23,53,57] [] 0 0 (by decide)) u88 88) u118 118),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 35 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1109,(zp true [7,31,59] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1888,(zp true [31,38,47] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2678,(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),Z2678,Z2678⟩⟩,⟨⟨(R u87 Z329 87),(m.conC 1 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u26 Z1325 26),(zp true [14,31,35] [] 0 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2072,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),Z2072,Z2072⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [17,18,53] [] 0 0 (by decide)) u118 118),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(zp true [19,62] [32] 0 1 (by decide)),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1497,(zp true [19,41,62] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [20,24,27] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z936,(zp true [41,59] [32] 0 1 (by decide)),Z936,Z936⟩,⟨(R u16 Z1645 16),(zp true [26,31,47] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3337,(R (zp false [24,53,54] [] 0 0 (by decide)) u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 42 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u87 Z1189 87),(zp true [7,38,55] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1964,(zp true [35,37,47] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R Z2756 u62 62),(R (zp false [6,17,53] [] 0 0 (by decide)) u118 118),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z356,(zp true [7,26] [32] 0 0 (by decide)),Z356,Z356⟩,⟨Z1394,(zp true [14,37,47] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2093,(R (R (zp false [23,53] [46] 0 1 (by decide)) u88 88) u118 118),Z2093,Z2093⟩,⟨(R u126 Z2984 126),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u78 Z703 78),(zp true [26,38] [32] 0 1 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1547,(zp true [21,28,35] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,27,33] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3232,(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),Z3232,Z3232⟩⟩,⟨⟨Z993,(zp true [7,14,38] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1731,(zp true [26,47,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3436,(zp false [27,39,57] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z177,(zb 48 0 (by decide)),Z177,Z177⟩,⟨(R Z1222 u23 23),(zp true [14,19,47] [] 0 0 (by decide)),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2023,(zp true [37,41,62] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨(R u87 Z2828 87),(zp false [9,18,24] [] 0 0 (by decide)),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z386,(zp true [7,55] [32] 0 0 (by decide)),Z386,Z386⟩,⟨(R u12 Z1421 12),(zp true [14,55,62] [] 0 0 (by decide)),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2175,(R (zp false [53,57] [40] 1 0 (by decide)) u118 118),Z2175,Z2175⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [17,39,53] [] 0 0 (by decide)) u118 118),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z776,(zp true [31,35] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1582,(zp true [21,35,47] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u45 Z2312 45),(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3273,(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),Z3273,Z3273⟩⟩,⟨⟨Z1031,(zp true [7,21,26] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨bk43.1.1.2.2.1.2,(zp true [28,35,59] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3517,(R (zp false [30,53,57] [] 0 0 (by decide)) u118 118),Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
