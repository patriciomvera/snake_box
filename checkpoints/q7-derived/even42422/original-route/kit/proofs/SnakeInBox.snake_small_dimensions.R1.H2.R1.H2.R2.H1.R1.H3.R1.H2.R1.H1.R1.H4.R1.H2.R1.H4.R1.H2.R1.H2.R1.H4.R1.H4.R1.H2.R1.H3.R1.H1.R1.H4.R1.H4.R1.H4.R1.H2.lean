import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s35665 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207143) (lf 8317827504185380) (lf 3589)) (node (lf 28604965) (lf 15420057501768) (lf 28604965) (lf 28604965)) (node (lf 5912387943877872648) (lf 8738943413551162) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 8742248285587656) (lf 31193878588) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 73353) (lf 218459) (lf 16378886649904) (lf 73353)) (node (lf 64309909) (lf 8456776676568088) (lf 64309909) (lf 64309909)) (node (lf 43603) (lf 7895894745720904) (lf 43603) (lf 43603)) (node (lf 12955628752379952) (lf 11425702497288) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 7612490269927560) (lf 12802241360920) (lf 8319481066606660) (lf 7612490269927560)) (node (lf 33470902937) (lf 7049677465744414) (lf 33470902937) (lf 33470902937)) (node (lf 65385113) (lf 29972572180) (lf 65385113) (lf 65385113)) (node (lf 16271069753) (lf 11702191019028) (lf 16271069753) (lf 16271069753))) (node (node (lf 5299825683971458054) (lf 26220206134) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 21998972991536) (lf 14591099705384) (lf 21998972991536) (lf 21998972991536)) (node (lf 8530729332999330) (lf 34418281510) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 34560930497) (lf 67190844) (lf 34560930497) (lf 34560930497)))) (node (node (node (lf 3936775) (lf 212283) (lf 14315952306214) (lf 3936775)) (node (lf 50155151) (lf 16520374444110) (lf 50155151) (lf 50155151)) (node (lf 20223499) (lf 8458430507424826) (lf 20223499) (lf 20223499)) (node (lf 65918635) (lf 15352412020804) (lf 65918635) (lf 65918635))) (node (node (lf 39660179) (lf 207209) (lf 17623370747952) (lf 39660179)) (node (lf 5588619149531696150) (lf 8457463871340568) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 16796599297172) (lf 17483234322508) (lf 16796599297172) (lf 16796599297172)) (node (lf 9023792654438608) (lf 17615844040712) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 8463857167) (lf 17068642594840) (lf 8463857167) (lf 8463857167)) (node (lf 33737762475) (lf 7895064474849310) (lf 33737762475) (lf 33737762475)) (node (lf 128735) (lf 28364587050) (lf 128735) (lf 128735)) (node (lf 9024343482937528) (lf 16239850215460) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 6587436553) (lf 13768902611002) (lf 6587436553) (lf 6587436553)) (node (lf 9020487663444128) (lf 8953345766645800) (lf 9020487663444128) (lf 9020487663444128)) (node (lf 64346853) (lf 16383600024618) (lf 64346853) (lf 64346853)) (node (lf 199555) (lf 16386415975528) (lf 199555) (lf 199555)))) (node (node (node (lf 9804452357) (lf 209221) (lf 8175441552633898) (lf 9804452357)) (node (lf 50684585) (lf 17074685276272) (lf 50684585) (lf 50684585)) (node (lf 6020685853485732878) (lf 8950600208781376) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17074804303) (lf 34420663912) (lf 17074804303) (lf 17074804303))) (node (node (lf 8139287) (lf 203659) (lf 8177092699136056) (lf 8139287)) (node (lf 94777) (lf 7895475986406424) (lf 94777) (lf 94777)) (node (lf 126681) (lf 14519709476872) (lf 126681) (lf 126681)) (node (lf 65399539) (lf 7331836686534664) (lf 65399539) (lf 65399539))) (node (node (lf 42286745) (lf 16518888349726) (lf 42286745) (lf 42286745)) (node (lf 8471211551) (lf 12529513294888) (lf 8471211551) (lf 8471211551)) (node (lf 115423) (lf 31733923948) (lf 115423) (lf 115423)) (node (lf 65918651) (lf 16240655521834) (lf 65918651) (lf 65918651))) (node (node (lf 23800925861) (lf 17479744648227) (lf 23800925861) (lf 23800925861)) (node (lf 5840189336398889988) (lf 8738942876680246) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62770855) (lf 16385212210224) (lf 62770855) (lf 62770855)) (node (lf 201993) (lf 6907841270010916) (lf 201993) (lf 201993)))) (node (node (node (lf 13766483841670) (lf 218447) (lf 8317828309491754) (lf 13766483841670)) (node (lf 49114803) (lf 6766964731039768) (lf 49114803) (lf 49114803)) (node (lf 13040392777) (lf 8459668263321664) (lf 13040392777) (lf 13040392777)) (node (lf 66969295) (lf 15964429144072) (lf 66969295) (lf 66969295))) (node (node (lf 78361) (lf 219519) (lf 34420609084) (lf 78361)) (node (lf 48590489) (lf 7259546749259806) (lf 48590489) (lf 48590489)) (node (lf 23374361) (lf 15352396292104) (lf 23374361) (lf 23374361)) (node (lf 33353331) (lf 8174063404992526) (lf 33353331) (lf 33353331))) (node (node (lf 18979) (lf 16518890971176) (lf 18979) (lf 18979)) (node (lf 34275686071) (lf 7050091124785192) (lf 34275686071) (lf 34275686071)) (node (lf 54887) (lf 15352403632164) (lf 54887) (lf 54887)) (node (lf 6885977045520137278) (lf 15966851354674) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 8175442375036068) (lf 15418975371328) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 60661447) (lf 7895892329801782) (lf 60661447) (lf 60661447)) (node (lf 33483510503) (lf 14526164535352) (lf 33483510503) (lf 33483510503)) (node (lf 217369) (lf 8175440747327524) (lf 217369) (lf 217369))))) (node (node (node (node (lf 4650039322884967428) (lf 203057) (lf 17623904475172) (lf 4650039322884967428)) (node (lf 62743211) (lf 17481633430600) (lf 62743211) (lf 62743211)) (node (lf 31327621829) (lf 7472855764734010) (lf 31327621829) (lf 31327621829)) (node (lf 8742248285573288) (lf 32002333756) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 54870671) (lf 215393) (lf 8175854674803760) (lf 54870671)) (node (lf 32795871380) (lf 7049676660438040) (lf 32795871380) (lf 32795871380)) (node (lf 108227) (lf 8459669337063496) (lf 108227) (lf 108227)) (node (lf 32409246385) (lf 6204150064894984) (lf 32409246385) (lf 32409246385))) (node (node (lf 15482395) (lf 13765812719640) (lf 17623379136592) (lf 15482395)) (node (lf 8471737907) (lf 8949633572697118) (lf 8471737907) (lf 8471737907)) (node (lf 47691) (lf 15348104454164) (lf 47691) (lf 47691)) (node (lf 6777679273082794040) (lf 13076581087252) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 60641959) (lf 15417633194038) (lf 60641959) (lf 60641959)) (node (lf 34544647865) (lf 17477328738344) (lf 34544647865) (lf 34544647865)) (node (lf 27576901) (lf 14524550246442) (lf 27576901) (lf 27576901)) (node (lf 67498737) (lf 16243339876414) (lf 67498737) (lf 67498737)))) (node (node (node (lf 18619911) (lf 209815) (lf 6486041923969066) (lf 18619911)) (node (lf 13080367549582) (lf 15421668114516) (lf 13080367549582) (lf 13080367549582)) (node (lf 5984586550283113540) (lf 8951424037201978) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 15195231821) (lf 16795923703876) (lf 15195231821) (lf 15195231821))) (node (node (lf 11415071251) (lf 205711) (lf 8316180115779634) (lf 11415071251)) (node (lf 24878343847) (lf 7261744967225368) (lf 24878343847) (lf 24878343847)) (node (lf 61017) (lf 17486992433228) (lf 61017) (lf 61017)) (node (lf 9023792384942256) (lf 7331012052807688) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 10069198377856014) (lf 12528863702046) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17205419660442) (lf 14589757528094) (lf 17205419660442) (lf 17205419660442)) (node (lf 108187) (lf 29977296946) (lf 108187) (lf 108187)) (node (lf 33355371) (lf 12116950016038) (lf 33355371) (lf 33355371))) (node (node (lf 14103629321) (lf 26221254714) (lf 14103629321) (lf 14103629321)) (node (lf 36419) (lf 7260786921075766) (lf 36419) (lf 36419)) (node (lf 64342693) (lf 34415137834) (lf 64342693) (lf 64342693)) (node (lf 204035) (lf 34422210670) (lf 204035) (lf 204035)))) (node (node (node (lf 4758337233296296964) (lf 213321) (lf 13491852310570) (lf 4758337233296296964)) (node (lf 63275697) (lf 17488084270200) (lf 63275697) (lf 63275697)) (node (lf 8389164252632262) (lf 16518473619520) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 12886153900117070) (lf 34423809652) (lf 12886153900117070) (lf 12886153900117070))) (node (node (lf 8138247) (lf 215971) (lf 16243326221372) (lf 8138247)) (node (lf 7664849433) (lf 8458838260885528) (lf 7664849433) (lf 7664849433)) (node (lf 108183) (lf 14522662278152) (lf 108183) (lf 108183)) (node (lf 65399525) (lf 8317823746088968) (lf 65399525) (lf 65399525))) (node (node (lf 59064991) (lf 13424769657896) (lf 59064991) (lf 59064991)) (node (lf 25954186935) (lf 8456778824051752) (lf 25954186935) (lf 25954186935)) (node (lf 115297) (lf 67217056) (lf 115297) (lf 115297)) (node (lf 67496685) (lf 12668048011312) (lf 67496685) (lf 67496685))) (node (node (lf 24876765863) (lf 13769684058147) (lf 24876765863) (lf 24876765863)) (node (lf 15696547384002) (lf 7472855227863094) (lf 15696547384002) (lf 15696547384002)) (node (lf 16270021223) (lf 14524552343602) (lf 16270021223) (lf 16270021223)) (node (lf 197903) (lf 8385584908751908) (lf 197903) (lf 197903)))) (node (node (node (lf 10611334663) (lf 212309) (lf 6486180168229936) (lf 10611334663)) (node (lf 63796915) (lf 7470652178059288) (lf 63796915) (lf 63796915)) (node (lf 11829656495364168) (lf 8953348987871296) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 15195757137) (lf 5992631513925640) (lf 15195757137) (lf 15195757137))) (node (node (lf 9857674860046344) (lf 26220194851) (lf 34422185020) (lf 9857674860046344)) (node (lf 33470902967) (lf 8948396622106654) (lf 33470902967) (lf 33470902967)) (node (lf 31765065) (lf 16795907975176) (lf 31765065) (lf 31765065)) (node (lf 66974455) (lf 17615845613582) (lf 66974455) (lf 66974455))) (node (node (lf 84643) (lf 12806293058614) (lf 84643) (lf 84643)) (node (lf 50163359) (lf 7894516061208616) (lf 50163359) (lf 50163359)) (node (lf 120549) (lf 16385209064484) (lf 120549) (lf 120549)) (node (lf 34560929471) (lf 14318389207096) (lf 34560929471) (lf 34560929471))) (node (node (lf 87595) (lf 16518487007296) (lf 87595) (lf 87595)) (node (lf 102985) (lf 8459666921144374) (lf 102985) (lf 102985)) (node (lf 33481412265) (lf 15972897443896) (lf 33481412265) (lf 33481412265)) (node (lf 213279) (lf 13491047004196) (lf 213279) (lf 213279))))) (node (node (node (node (lf 26080781446) (lf 205107) (lf 12116923801638) (lf 26080781446)) (node (lf 50160271) (lf 28505319500) (lf 50160271) (lf 50160271)) (node (lf 7614145052117128) (lf 8950599403475002) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6525512327493358634) (lf 67223100) (lf 6525512327493358634) (lf 6525512327493358634))) (node (node (lf 90785) (lf 221537) (lf 8176266991667248) (lf 90785)) (node (lf 7664854567) (lf 7894101596861464) (lf 7664854567) (lf 7664854567)) (node (lf 15725791765) (lf 8953350061613128) (lf 15725791765) (lf 15725791765)) (node (lf 32408720081) (lf 8174474916549640) (lf 32408720081) (lf 32408720081))) (node (node (lf 41760403) (lf 14178129583128) (lf 17624190737512) (lf 41760403)) (node (lf 16524801587) (lf 7472302250819614) (lf 16524801587) (lf 16524801587)) (node (lf 63059) (lf 15352399437844) (lf 63059) (lf 63059)) (node (lf 34559356601) (lf 11704364717092) (lf 34559356601) (lf 34559356601))) (node (node (lf 60640903) (lf 16517131437622) (lf 60640903) (lf 60640903)) (node (lf 25952608929) (lf 8739903070313512) (lf 25952608929) (lf 25952608929)) (node (lf 28625445) (lf 15349989276714) (lf 28625445) (lf 28625445)) (node (lf 67494593) (lf 15969267273796) (lf 67494593) (lf 67494593)))) (node (node (node (lf 43848327) (lf 219457) (lf 7330466860392490) (lf 43848327)) (node (lf 16380783053966) (lf 17483252431956) (lf 16380783053966) (lf 16380783053966)) (node (lf 11688645605233732) (lf 8742241948459066) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 63298277) (lf 15972903735376) (lf 63298277) (lf 63298277))) (node (node (lf 18977856170500) (lf 216433) (lf 13493731358776) (lf 18977856170500)) (node (lf 33201942195) (lf 8739488605966360) (lf 33201942195) (lf 33201942195)) (node (lf 48663) (lf 8459670947676244) (lf 48663) (lf 48663)) (node (lf 64349875) (lf 13487288907784) (lf 64349875) (lf 64349875))) (node (node (lf 7824008820896918) (lf 13765814292510) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 42429610554) (lf 8458426749328414) (lf 42429610554) (lf 42429610554)) (node (lf 17209720673434) (lf 29980442686) (lf 17209720673434) (lf 17209720673434)) (node (lf 130811) (lf 12117486886954) (lf 130811) (lf 130811))) (node (node (lf 7661177353) (lf 15418170064954) (lf 7661177353) (lf 7661177353)) (node (lf 104131) (lf 8738530559816758) (lf 104131) (lf 104131)) (node (lf 27577927) (lf 29976721456) (lf 27577927) (lf 27577927)) (node (lf 208131) (lf 6485353923890212) (lf 208131) (lf 208131)))) (node (node (node (lf 44372615) (lf 212301) (lf 16378081343530) (lf 44372615)) (node (lf 63267497) (lf 6766277536267288) (lf 63267497) (lf 63267497)) (node (lf 8389164117101710) (lf 7895481355115584) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288819943) (lf 7328125834763272) (lf 34288819943) (lf 34288819943))) (node (node (lf 40185479) (lf 199555) (lf 16244131530812) (lf 40185479)) (node (lf 16257413673) (lf 8741137873420312) (lf 16257413673) (lf 16257413673)) (node (lf 126663) (lf 28355622920) (lf 126663) (lf 126663)) (node (lf 64342741) (lf 8319473013542920) (lf 64342741) (lf 64342741))) (node (node (lf 59064985) (lf 13216730873896) (lf 59064985) (lf 59064985)) (node (lf 50691767) (lf 7049678807921704) (lf 50691767) (lf 50691767)) (node (lf 24202299619408) (lf 15347303339044) (lf 24202299619408) (lf 24202299619408)) (node (lf 65661164) (lf 14317315465264) (lf 65661164) (lf 65661164))) (node (node (lf 24876765861) (lf 25812572224) (lf 24876765861) (lf 24876765861)) (node (lf 27038279) (lf 8950598866604086) (lf 27038279) (lf 27038279)) (node (lf 16270021161) (lf 15971285258290) (lf 16270021161) (lf 16270021161)) (node (lf 198933) (lf 6697147352768548) (lf 198933) (lf 198933)))) (node (node (node (lf 41754247) (lf 210263) (lf 8175442357940272) (lf 41754247)) (node (lf 48588437) (lf 8948395816800280) (lf 48588437) (lf 48588437)) (node (lf 54894281) (lf 16519547361352) (lf 54894281) (lf 54894281)) (node (lf 15195742769) (lf 6696318960945160) (lf 15195742769) (lf 15195742769))) (node (node (lf 9857679021582344) (lf 11222520970264) (lf 8177093504442430) (lf 9857679021582344)) (node (lf 50688681) (lf 12528171117598) (lf 50688681) (lf 50688681)) (node (lf 56994505) (lf 15346492262414) (lf 56994505) (lf 56994505)) (node (lf 64874167) (lf 34396993550) (lf 64874167) (lf 64874167))) (node (node (lf 84517) (lf 13218609922102) (lf 84517) (lf 84517)) (node (lf 8950050334534814) (lf 13766463885352) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 120551) (lf 15348109172774) (lf 120551) (lf 120551)) (node (lf 9024756338244798) (lf 34408054840) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 16015915) (lf 17480559688768) (lf 16015915) (lf 16015915)) (node (lf 14112034313) (lf 8953347645694006) (lf 14112034313) (lf 14112034313)) (node (lf 32407669417) (lf 34415145016) (lf 32407669417) (lf 32407669417)) (node (lf 220447) (lf 34402760740) (lf 220447) (lf 220447))))) (node (node (node (node (lf 9710085) (lf 198969) (lf 6697697377021990) (lf 9710085)) (node (lf 62740135) (lf 34134096972) (lf 62740135) (lf 62740135)) (node (lf 8177645701662856) (lf 16517668313146) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62248619) (lf 15972899016766) (lf 62248619) (lf 62248619))) (node (node (lf 54870665) (lf 209251) (lf 8317829114798128) (lf 54870665)) (node (lf 8470160935) (lf 13214560583704) (lf 8470160935) (lf 8470160935)) (node (lf 6128982939130169364) (lf 16520352668748) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 32408707761) (lf 6908249828777992) (lf 32408707761) (lf 32408707761))) (node (node (lf 79509) (lf 15415080173592) (lf 79509) (lf 79509)) (node (lf 5660817894048289818) (lf 8950045889560606) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 63003) (lf 34418272276) (lf 63003) (lf 63003)) (node (lf 9024343486091480) (lf 13078754262052) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 7661178405) (lf 17480967322678) (lf 7661178405) (lf 7661178405)) (node (lf 13288408703136) (lf 8951421621282856) (lf 13288408703136) (lf 13288408703136)) (node (lf 62247653) (lf 15352405205034) (lf 62247653) (lf 62247653)) (node (lf 34559345345) (lf 15970877886544) (lf 34559345345) (lf 34559345345)))) (node (node (node (lf 52252295) (lf 200005) (lf 8597104265027626) (lf 52252295)) (node (lf 29647401) (lf 17484844941347) (lf 29647401) (lf 29647401)) (node (lf 14918915599) (lf 7472856570040384) (lf 14918915599) (lf 14918915599)) (node (lf 15195756111) (lf 34415157328) (lf 15195756111) (lf 15195756111))) (node (node (lf 78485) (lf 200053) (lf 34408003640) (lf 78485)) (node (lf 8668436978558102) (lf 15413589088280) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 6165082517612825622) (lf 8953351672225876) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 16271067733) (lf 16373517940744) (lf 16271067733) (lf 16271067733))) (node (node (lf 42286745) (lf 14594742986782) (lf 42286745) (lf 42286745)) (node (lf 17062723131) (lf 8953344424468510) (lf 17062723131) (lf 17062723131)) (node (lf 49759) (lf 28374548560) (lf 49759) (lf 49759)) (node (lf 66975475) (lf 13079559568426) (lf 66975475) (lf 66975475))) (node (node (lf 14107828777) (lf 16517681700922) (lf 14107828777) (lf 14107828777)) (node (lf 10353936901) (lf 7261199237939254) (lf 10353936901) (lf 10353936901)) (node (lf 62771943) (lf 15352406777904) (lf 62771943) (lf 62771943)) (node (lf 220075) (lf 6204153822991396) (lf 220075) (lf 220075)))) (node (node (node (lf 44380809) (lf 210255) (lf 7331841249937450) (lf 44380809)) (node (lf 10770410849977362) (lf 8455127409114136) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 15187877453) (lf 7895893671979072) (lf 15187877453) (lf 15187877453)) (node (lf 66970351) (lf 12116138418184) (lf 66970351) (lf 66970351))) (node (node (lf 41758343) (lf 211867) (lf 16245742149692) (lf 41758343)) (node (lf 10985779033828392) (lf 6415121812836382) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 111193) (lf 15350785673224) (lf 111193) (lf 111193)) (node (lf 31780467) (lf 21512091662) (lf 31780467) (lf 31780467))) (node (node (lf 50676377) (lf 26216536104) (lf 50676377) (lf 50676377)) (node (lf 66945727) (lf 7894103744345128) (lf 66945727) (lf 66945727)) (node (lf 15491735330976) (lf 28362962980) (lf 15491735330976) (lf 15491735330976)) (node (lf 13449173917031518) (lf 16791216646192) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 31321313957) (lf 14182435036224) (lf 31321313957) (lf 31321313957)) (node (lf 5876288089845695494) (lf 17066889353270) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 6489131342348980264) (lf 34418287666) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 208149) (lf 8315628480913444) (lf 208149) (lf 208149)))) (node (node (node (lf 54345359) (lf 218455) (lf 13492657616944) (lf 54345359)) (node (lf 64317077) (lf 12527365811224) (lf 64317077) (lf 64317077)) (node (lf 59089609) (lf 7895482428857416) (lf 59089609) (lf 59089609)) (node (lf 15194169905) (lf 8314800089090056) (lf 15194169905) (lf 15194169905))) (node (node (lf 7610840062175368) (lf 12528862129176) (lf 8177094309748804) (lf 7610840062175368)) (node (lf 65368745) (lf 8456777481874462) (lf 65368745) (lf 65368745)) (node (lf 65389273) (lf 15349176627214) (lf 65389273) (lf 65389273)) (node (lf 127609) (lf 12116141563924) (lf 127609) (lf 127609))) (node (node (lf 85543) (lf 13768365740086) (lf 85543) (lf 85543)) (node (lf 8740696625) (lf 8458015774642216) (lf 8740696625) (lf 8740696625)) (node (lf 120515) (lf 15971282112550) (lf 120515) (lf 120515)) (node (lf 67501809) (lf 31180509244) (lf 67501809) (lf 67501809))) (node (node (lf 28604971) (lf 14183106911304) (lf 28604971) (lf 28604971)) (node (lf 14112033289) (lf 7261199774810170) (lf 14112033289) (lf 14112033289)) (node (lf 33483510473) (lf 29981968444) (lf 33483510473) (lf 33483510473)) (node (lf 208165) (lf 8176265381054500) (lf 208165) (lf 208165)))))) (node (node (node (node (node (lf 9733) (lf 208167) (lf 8319476771639332) (lf 9733)) (node (lf 46487207) (lf 16519569137736) (lf 46487207) (lf 46487207)) (node (lf 5912387943877871624) (lf 8950049647657018) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 8742248285587624) (lf 31197024316) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 82575) (lf 207763) (lf 16791205083184) (lf 82575)) (node (lf 24742807700) (lf 8738251655375896) (lf 24742807700) (lf 24742807700)) (node (lf 58963) (lf 8458844703336520) (lf 58963) (lf 58963)) (node (lf 32409246441) (lf 7329775102217224) (lf 32409246441) (lf 32409246441))) (node (node (lf 79387) (lf 13425302336536) (lf 17623375990852) (lf 79387)) (node (lf 33468797593) (lf 7894102402167838) (lf 33468797593) (lf 33468797593)) (node (lf 8741146621743256) (lf 14522128550932) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 13237654830239832) (lf 8315214016566292) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 10351222038742022) (lf 14182432414774) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 21998972989488) (lf 15415736571944) (lf 21998972989488) (lf 21998972989488)) (node (lf 117349) (lf 14523476500522) (lf 117349) (lf 117349)) (node (lf 34560926433) (lf 13494560786494) (lf 34560926433) (lf 34560926433)))) (node (node (node (lf 10228231) (lf 219451) (lf 16240104994854) (lf 10228231)) (node (lf 62750375) (lf 17070130262094) (lf 62750375) (lf 62750375)) (node (lf 20747787) (lf 8951011720338490) (lf 20747787) (lf 20747787)) (node (lf 61707947) (lf 15971289976900) (lf 61707947) (lf 61707947))) (node (node (lf 47000211) (lf 209257) (lf 8601228238968880) (lf 47000211)) (node (lf 5588619561984085014) (lf 8738938850148376) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 16796195850388) (lf 16522768597068) (lf 16796195850388) (lf 16796195850388)) (node (lf 8495820645179568) (lf 7330599735944200) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 10069194215795726) (lf 17476664491032) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 13081846043802) (lf 8458014432464926) (lf 13081846043802) (lf 13081846043802)) (node (lf 114331) (lf 29975199786) (lf 114331) (lf 114331)) (node (lf 9024343214502072) (lf 16789606033444) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 14105727527) (lf 13768878753338) (lf 14105727527) (lf 14105727527)) (node (lf 17618138390688) (lf 6768205708162102) (lf 17618138390688) (lf 17618138390688)) (node (lf 62245573) (lf 16385210637354) (lf 62245573) (lf 62245573)) (node (lf 199939) (lf 34420637800) (lf 199939) (lf 199939)))) (node (node (node (lf 9808654857) (lf 197959) (lf 8316179042037802) (lf 9808654857)) (node (lf 90793) (lf 17074693664880) (lf 90793) (lf 90793)) (node (lf 6020685853485730830) (lf 14182002497600) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17074802255) (lf 34420670056) (lf 17074802255) (lf 17074802255))) (node (node (lf 6565383) (lf 211321) (lf 8317830188539960) (lf 6565383)) (node (lf 8739122729) (lf 8458425944022040) (lf 8739122729) (lf 8739122729)) (node (lf 111255) (lf 15346490689544) (lf 111255) (lf 111255)) (node (lf 65399539) (lf 8176261622958088) (lf 65399539) (lf 65399539))) (node (node (lf 25946308249) (lf 17068644167710) (lf 25946308249) (lf 25946308249)) (node (lf 17062196791) (lf 7260510164118568) (lf 17062196791) (lf 17062196791)) (node (lf 114383) (lf 32002359406) (lf 114383) (lf 114383)) (node (lf 67499765) (lf 16790411339818) (lf 67499765) (lf 67499765))) (node (node (lf 24874667685) (lf 17479754382394) (lf 24874667685) (lf 24874667685)) (node (lf 5840189336935760900) (lf 8950049110786102) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 60657319) (lf 16797529073712) (lf 60657319) (lf 60657319)) (node (lf 204041) (lf 7330053738222628) (lf 204041) (lf 204041)))) (node (node (node (lf 11279883) (lf 203089) (lf 8319477576945706) (lf 11279883)) (node (lf 48064147) (lf 7048439709847576) (lf 48064147) (lf 48064147)) (node (lf 15187876425) (lf 8741143242129472) (lf 15187876425) (lf 15187876425)) (node (lf 8953355324476622) (lf 16239307053064) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 3361483273) (lf 221567) (lf 16386939738172) (lf 3361483273)) (node (lf 65368759) (lf 7892865451577374) (lf 65368759) (lf 65368759)) (node (lf 25473609) (lf 15971274248200) (lf 25473609) (lf 25473609)) (node (lf 31254071) (lf 17614234994702) (lf 31254071) (lf 31254071))) (node (node (lf 20003) (lf 17068646789160) (lf 20003) (lf 20003)) (node (lf 50165407) (lf 13216708067368) (lf 50165407) (lf 50165407)) (node (lf 58983) (lf 15972892200996) (lf 58983) (lf 58983)) (node (lf 34560931575) (lf 24738035768) (lf 34560931575) (lf 34560931575))) (node (node (lf 8174891678910600) (lf 15418957792832) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 54365831) (lf 8458842287417398) (lf 54365831) (lf 54365831)) (node (lf 32407670473) (lf 14527775154232) (lf 32407670473) (lf 32407670473)) (node (lf 218393) (lf 8316178236731428) (lf 218393) (lf 218393))))) (node (node (node (node (lf 75399) (lf 207153) (lf 17624172911652) (lf 75399)) (node (lf 50160295) (lf 17481641819208) (lf 50160295) (lf 50160295)) (node (lf 31329718981) (lf 7895068232945722) (lf 31329718981) (lf 31329718981)) (node (lf 8742248285049000) (lf 32804497468) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 82569) (lf 217441) (lf 8316592164207664) (lf 82569)) (node (lf 32797444244) (lf 12802243720216) (lf 32797444244) (lf 32797444244)) (node (lf 124627) (lf 8741144315871304) (lf 124627) (lf 124627)) (node (lf 34557255401) (lf 11700580406280) (lf 34557255401) (lf 34557255401))) (node (node (lf 81563) (lf 13770107686936) (lf 8601232533936208) (lf 81563)) (node (lf 8471737899) (lf 7050089782607902) (lf 8471737899) (lf 8471737899)) (node (lf 63069) (lf 28358768660) (lf 63069) (lf 63069)) (node (lf 13237654827085880) (lf 16237689075732) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 24606232199) (lf 15419383005238) (lf 24606232199) (lf 24606232199)) (node (lf 25954181793) (lf 7473265665678376) (lf 25954181793) (lf 25954181793)) (node (lf 27576869) (lf 28364535850) (lf 27576869) (lf 27576869)) (node (lf 67498721) (lf 16380778830910) (lf 67498721) (lf 67498721)))) (node (node (node (lf 18632199) (lf 211265) (lf 12117460672554) (lf 18632199)) (node (lf 16380783056038) (lf 16521171361876) (lf 16380783056038) (lf 16380783056038)) (node (lf 11687544482993220) (lf 8459667458015290) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 15195228749) (lf 16797534316612) (lf 15195228749) (lf 15195228749))) (node (node (lf 11415071237) (lf 209263) (lf 16241715607602) (lf 11415071237)) (node (lf 25684176551) (lf 7472851201331224) (lf 25684176551) (lf 25684176551)) (node (lf 45591) (lf 8458845508642894) (lf 45591) (lf 45591)) (node (lf 31255155) (lf 8175436989231112) (lf 31255155) (lf 31255155))) (node (node (lf 5155429569463331854) (lf 13424767036446) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17205014647962) (lf 16513910216734) (lf 17205014647962) (lf 17205014647962)) (node (lf 128715) (lf 29978869816) (lf 128715) (lf 128715)) (node (lf 33355323) (lf 22322116646) (lf 33355323) (lf 33355323))) (node (node (lf 7663276581) (lf 14182433463354) (lf 7663276581) (lf 7663276581)) (node (lf 38467) (lf 7471893155181622) (lf 38467) (lf 38467)) (node (lf 60132005) (lf 34418283562) (lf 60132005) (lf 60132005)) (node (lf 205711) (lf 34423783540) (lf 205711) (lf 205711)))) (node (node (node (lf 9293627408781830) (lf 214345) (lf 14316489177130) (lf 9293627408781830)) (node (lf 123569) (lf 5921852599843864) (lf 123569) (lf 123569)) (node (lf 7825252091006094) (lf 17068231530560) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 12886153764588622) (lf 34423815796) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 14433815) (lf 217465) (lf 16793084132412) (lf 14433815)) (node (lf 16255315497) (lf 8740313239693336) (lf 16255315497) (lf 16255315497)) (node (lf 114375) (lf 15348101308424) (lf 114375) (lf 114375)) (node (lf 65399509) (lf 8388192490790920) (lf 65399509) (lf 65399509))) (node (node (lf 30249665183) (lf 12804386476067) (lf 30249665183) (lf 30249665183)) (node (lf 50691771) (lf 8738253802859560) (lf 50691771) (lf 50691771)) (node (lf 12391577405141072) (lf 67223200) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 34425399532) (lf 23664293936) (lf 34425399532) (lf 34425399532))) (node (node (lf 31319216807) (lf 13769707917376) (lf 31319216807) (lf 31319216807)) (node (lf 30657317570) (lf 7895067696074806) (lf 30657317570) (lf 30657317570)) (node (lf 16267923017) (lf 28366633010) (lf 16267923017) (lf 16267923017)) (node (lf 200975) (lf 17615046071332) (lf 200975) (lf 200975)))) (node (node (node (lf 18558289187846) (lf 214357) (lf 12668021796912) (lf 18558289187846)) (node (lf 32664022707) (lf 7892864646271000) (lf 32664022707) (lf 32664022707)) (node (lf 11829658509417544) (lf 14183076239432) (lf 11829658509417544) (lf 11829658509417544)) (node (lf 15195757105) (lf 6203737748031496) (lf 15195757105) (lf 15195757105))) (node (node (lf 9857679021583380) (lf 26221245475) (lf 34423760956) (lf 9857679021583380)) (node (lf 24878338713) (lf 6556821374921758) (lf 24878338713) (lf 24878338713)) (node (lf 23368217) (lf 34415120392) (lf 23368217) (lf 23368217)) (node (lf 65400551) (lf 7331012858114062) (lf 65400551) (lf 65400551))) (node (node (lf 85667) (lf 12806267892790) (lf 85667) (lf 85667)) (node (lf 66944695) (lf 8457466018824232) (lf 66944695) (lf 66944695)) (node (lf 124645) (lf 34415134756) (lf 124645) (lf 124645)) (node (lf 34560925375) (lf 15967656661048) (lf 34560925375) (lf 34560925375))) (node (node (lf 61699755) (lf 16518473614912) (lf 61699755) (lf 61699755)) (node (lf 14112034373) (lf 8741141899952182) (lf 14112034373) (lf 14112034373)) (node (lf 31333388969) (lf 16246164740152) (lf 31333388969) (lf 31333388969)) (node (lf 215327) (lf 14315683870756) (lf 215327) (lf 215327))))) (node (node (node (node (lf 5509637) (lf 210231) (lf 8174891259944998) (lf 5509637)) (node (lf 62750385) (lf 30115938380) (lf 62750385) (lf 62750385)) (node (lf 8177095005538440) (lf 14181197191226) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62773995) (lf 15350799829054) (lf 62773995) (lf 62773995))) (node (node (lf 107169) (lf 197987) (lf 8317004481071152) (lf 107169)) (node (lf 8470687271) (lf 8457051554477080) (lf 8470687271) (lf 8470687271)) (node (lf 6128983214411523140) (lf 8953899817431112) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32408720049) (lf 8315212405953544) (lf 32408720049) (lf 32408720049))) (node (node (lf 49102491) (lf 14182424550424) (lf 49102491) (lf 49102491)) (node (lf 8471209515) (lf 7894514719031326) (lf 8471209515) (lf 8471209515)) (node (lf 42523) (lf 15971277393940) (lf 42523) (lf 42523)) (node (lf 34559355625) (lf 12116681580580) (lf 34559355625) (lf 34559355625))) (node (node (lf 8104935117636742) (lf 16518894641206) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 34544644785) (lf 7895890450753576) (lf 34544644785) (lf 34544644785)) (node (lf 30722629) (lf 14526160865322) (lf 30722629) (lf 30722629)) (node (lf 67486401) (lf 16244145182788) (lf 67486401) (lf 67486401)))) (node (node (node (lf 52236935) (lf 220481) (lf 8174891796815914) (lf 52236935)) (node (lf 16380781481102) (lf 16522781974624) (lf 16380781481102) (lf 16380781481102)) (node (lf 11688645606021700) (lf 8953348182564922) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 32274502884) (lf 16246171031632) (lf 32274502884) (lf 32274502884))) (node (node (lf 40184467) (lf 218023) (lf 15967641958456) (lf 40184467)) (node (lf 33201942183) (lf 8950594840072216) (lf 33201942183) (lf 33201942183)) (node (lf 60999) (lf 8741145926484052) (lf 60999) (lf 60999)) (node (lf 8813030826419378) (lf 14311925774344) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 7824008820896910) (lf 13770109259806) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 97855) (lf 8458839066191902) (lf 97855) (lf 97855)) (node (lf 25475669) (lf 26348660292) (lf 25475669) (lf 25475669)) (node (lf 128755) (lf 12254925841450) (lf 128755) (lf 128755))) (node (node (lf 14107824677) (lf 15418152486458) (lf 14107824677) (lf 14107824677)) (node (lf 100933) (lf 8949636793922614) (lf 100933) (lf 100933)) (node (lf 27577895) (lf 15349990849584) (lf 27577895) (lf 27577895)) (node (lf 209815) (lf 11429460593700) (lf 209815) (lf 209815)))) (node (node (node (lf 52761223) (lf 215373) (lf 16790399776810) (lf 52761223)) (node (lf 63275697) (lf 7047752515075096) (lf 63275697) (lf 63275697)) (node (lf 107089) (lf 8458431312731200) (lf 107089) (lf 107089)) (node (lf 32409243343) (lf 7328538151626760) (lf 32409243343) (lf 32409243343))) (node (node (lf 48050839) (lf 201607) (lf 16381571008572) (lf 48050839)) (node (lf 16257413657) (lf 8952244107526168) (lf 16257413657) (lf 16257413657)) (node (lf 102039) (lf 29966235656) (lf 102039) (lf 102039)) (node (lf 125669) (lf 8389841758244872) (lf 125669) (lf 125669))) (node (node (lf 98977) (lf 13426111840296) (lf 98977) (lf 98977)) (node (lf 25954184863) (lf 12804391203880) (lf 25954184863) (lf 25954184863)) (node (lf 24202299617360) (lf 14523474927652) (lf 24202299617360) (lf 24202299617360)) (node (lf 67234028) (lf 15966582919216) (lf 67234028) (lf 67234028))) (node (node (lf 23800924809) (lf 26222827584) (lf 23800924809) (lf 23800924809)) (node (lf 19172871) (lf 14592978753590) (lf 19172871) (lf 19172871)) (node (lf 15194165801) (lf 16246163167282) (lf 15194165801) (lf 15194165801)) (node (lf 199957) (lf 6908253586874404) (lf 199957) (lf 199957)))) (node (node (node (lf 73351) (lf 213335) (lf 8316179847344176) (lf 73351)) (node (lf 64320179) (lf 6556820569615384) (lf 64320179) (lf 64320179)) (node (lf 59089615) (lf 17069305272392) (lf 59089615) (lf 59089615)) (node (lf 15195230801) (lf 6907425195051016) (lf 15195230801) (lf 15195230801))) (node (node (lf 24872563337) (lf 13421544225816) (lf 8388199738548286) (lf 24872563337)) (node (lf 50688665) (lf 7260508821941278) (lf 50688665) (lf 50688665)) (node (lf 65385173) (lf 14522663851022) (lf 65385173) (lf 65385173)) (node (lf 66973415) (lf 7331837491841038) (lf 66973415) (lf 66973415))) (node (node (lf 10280713976038404) (lf 13218584756278) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 98881) (lf 7261747114709032) (lf 98881) (lf 98881)) (node (lf 118467) (lf 15349182918694) (lf 118467) (lf 118467)) (node (lf 9024755801373886) (lf 25543343164) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 28598827) (lf 17480969944128) (lf 28598827) (lf 28598827)) (node (lf 14114132549) (lf 8953897401511990) (lf 14114132549) (lf 14114132549)) (node (lf 33481411273) (lf 34418290744) (lf 33481411273) (lf 33481411273)) (node (lf 198949) (lf 8175853064191012) (lf 198949) (lf 198949))))) (node (node (node (node (lf 18098693) (lf 201017) (lf 8175441015762982) (lf 18098693)) (node (lf 50157199) (lf 34142485580) (lf 50157199) (lf 50157199)) (node (lf 104011) (lf 17479744657466) (lf 104011) (lf 104011)) (node (lf 65920747) (lf 16247776925758) (lf 65920747) (lf 65920747))) (node (node (lf 54878881) (lf 199017) (lf 8599304093605936) (lf 54878881)) (node (lf 5586648824694721558) (lf 7261195211407384) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 32939281045) (lf 15421642156108) (lf 32939281045) (lf 32939281045)) (node (lf 34557252305) (lf 7330462296989704) (lf 34557252305) (lf 34557252305))) (node (node (lf 82581) (lf 15419375140888) (lf 82581) (lf 82581)) (node (lf 5660817893911712794) (lf 13765121708062) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 6237280849675981850) (lf 28363014180) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 9024343486091448) (lf 13491071125540) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 5513169417) (lf 13219146793018) (lf 5513169417) (lf 5513169417)) (node (lf 17618139967664) (lf 8459665042096168) (lf 17618139967664) (lf 17618139967664)) (node (lf 64344805) (lf 15971283161130) (lf 64344805) (lf 64344805)) (node (lf 34557248193) (lf 16245755795536) (lf 34557248193) (lf 34557248193)))) (node (node (node (lf 6977933276680327) (lf 202053) (lf 17615852953642) (lf 6977933276680327)) (node (lf 29655601) (lf 17484854656096) (lf 29655601) (lf 29655601)) (node (lf 14918913551) (lf 7895069038252096) (lf 14918913551) (lf 14918913551)) (node (lf 17075330663) (lf 16248990390376) (lf 17075330663) (lf 17075330663))) (node (node (lf 55915157) (lf 202101) (lf 7331430812122168) (lf 55915157)) (node (lf 8668024526163094) (lf 16513104910360) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 111315) (lf 8742247048732768) (lf 111315) (lf 111315)) (node (lf 25579782202468) (lf 34395420680) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 82591) (lf 15415081746462) (lf 82591) (lf 82591)) (node (lf 8740695583) (lf 6556822717099048) (lf 8740695583) (lf 8740695583)) (node (lf 48719) (lf 29985161296) (lf 48719) (lf 48719)) (node (lf 66975467) (lf 13491876431914) (lf 66975467) (lf 66975467))) (node (node (lf 14105727497) (lf 16517668308538) (lf 14105727497) (lf 14105727497)) (node (lf 13578312261) (lf 7472305472045110) (lf 13578312261) (lf 13578312261)) (node (lf 64869095) (lf 15972895346736) (lf 64869095) (lf 64869095)) (node (lf 222127) (lf 6485628801799204) (lf 222127) (lf 222127)))) (node (node (node (lf 52769417) (lf 213327) (lf 8176266186360874) (lf 52769417)) (node (lf 10774259678340642) (lf 8947708622027800) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 13040393801) (lf 8458843629594688) (lf 13040393801) (lf 13040393801)) (node (lf 63299279) (lf 21510518792) (lf 63299279) (lf 63299279))) (node (node (lf 48053911) (lf 213375) (lf 16383181627452) (lf 48053911)) (node (lf 10985779033821208) (lf 6555859302240286) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 25473621) (lf 14311926571016) (lf 25473621) (lf 25473621)) (node (lf 33354359) (lf 16239308625934) (lf 33354359) (lf 33354359))) (node (node (lf 59064985) (lf 14182428744744) (lf 59064985) (lf 59064985)) (node (lf 34276212383) (lf 8457053701960744) (lf 34276212383) (lf 34276212383)) (node (lf 17622443339936) (lf 29973575716) (lf 17622443339936) (lf 17622443339936)) (node (lf 13449173917023294) (lf 34405957680) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 31317117577) (lf 14594341644352) (lf 31317117577) (lf 31317117577)) (node (lf 54366919) (lf 17479207786550) (lf 54366919) (lf 54366919)) (node (lf 6489412817325690920) (lf 28368205880) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 211225) (lf 8385997225615396) (lf 211225) (lf 211225)))) (node (node (node (lf 106127) (lf 210267) (lf 14317294483504) (lf 106127)) (node (lf 48581269) (lf 7260508016634904) (lf 48581269) (lf 48581269)) (node (lf 63283913) (lf 8458432386473032) (lf 63283913) (lf 63283913)) (node (lf 12955629021876304) (lf 17614233421832) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 7612490269928596) (lf 13424765463576) (lf 8317831799152708) (lf 7612490269928596)) (node (lf 65368729) (lf 8738252460682270) (lf 65368729) (lf 65368729)) (node (lf 59093657) (lf 29967808526) (lf 59093657) (lf 59093657)) (node (lf 16271600233) (lf 21513664532) (lf 16271600233) (lf 16271600233))) (node (node (lf 10347921624810502) (lf 13768341882422) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 8740172337) (lf 8739490753450024) (lf 8740172337) (lf 8740172337)) (node (lf 120483) (lf 15972892725286) (lf 120483) (lf 120483)) (node (lf 67501793) (lf 31717382204) (lf 67501793) (lf 67501793))) (node (node (lf 16015909) (lf 14595415386184) (lf 16015909) (lf 16015909)) (node (lf 14114132489) (lf 7472306008916026) (lf 14114132489) (lf 14114132489)) (node (lf 33483510441) (lf 28374507580) (lf 33483510441) (lf 33483510441)) (node (lf 197927) (lf 8317002870458404) (lf 197927) (lf 197927)))))) (node (node (node (node (node (lf 17925) (lf 216361) (lf 8389845516341284) (lf 17925)) (node (lf 50160299) (lf 17069316567112) (lf 50160299) (lf 50160299)) (node (lf 31325523653) (lf 13768879804474) (lf 31325523653) (lf 31325523653)) (node (lf 8460291869348008) (lf 31730751548) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 90767) (lf 211297) (lf 34405906480) (lf 90767)) (node (lf 32797451428) (lf 8949357889481752) (lf 32797451428) (lf 32797451428)) (node (lf 42515) (lf 8740319682144328) (lf 42515) (lf 42515)) (node (lf 34557255405) (lf 8174200038640648) (lf 34557255405) (lf 34557255405))) (node (node (lf 8140307) (lf 13216056901656) (lf 8319482677219408) (lf 8140307)) (node (lf 8738943295639704) (lf 8457052359783454) (lf 8738943295639704) (lf 8738943295639704)) (node (lf 48733) (lf 14522665423892) (lf 48733) (lf 48733)) (node (lf 13237654830239800) (lf 12114507882516) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 48059047) (lf 14592999467062) (lf 48059047) (lf 48059047)) (node (lf 21998972465200) (lf 16515252394024) (lf 21998972465200) (lf 21998972465200)) (node (lf 28627557) (lf 15348110221354) (lf 28627557) (lf 28627557)) (node (lf 34560926401) (lf 14319194513470) (lf 34560926401) (lf 34560926401)))) (node (node (node (lf 18616839) (lf 198973) (lf 16377544472614) (lf 18616839)) (node (lf 62738063) (lf 17482447125582) (lf 62738063) (lf 62738063)) (node (lf 31461054146) (lf 7895892866672698) (lf 31461054146) (lf 31461054146)) (node (lf 8812479994762410) (lf 15972900589636) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7400970914441363) (lf 212331) (lf 17623907620912) (lf 7400970914441363)) (node (lf 5588619561848556566) (lf 8950045084254232) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 48729) (lf 17484844941388) (lf 48729) (lf 48729)) (node (lf 9023792654426288) (lf 12662653087752) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 10069198377858070) (lf 17480959458328) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17205419664554) (lf 8739489411272734) (lf 17205419664554) (lf 17205419664554)) (node (lf 108235) (lf 28366159920) (lf 108235) (lf 108235)) (node (lf 128635) (lf 34402811940) (lf 128635) (lf 128635))) (node (node (lf 7661178377) (lf 13770116599866) (lf 7661178377) (lf 7661178377)) (node (lf 99907) (lf 7049680686969910) (lf 99907) (lf 99907)) (node (lf 62245541) (lf 16795916888106) (lf 62245541) (lf 62245541)) (node (lf 201607) (lf 16386952846444) (lf 201607) (lf 201607)))) (node (node (node (lf 9291426234108932) (lf 209223) (lf 8386547786739754) (lf 9291426234108932)) (node (lf 63267497) (lf 17487002139760) (lf 63267497) (lf 63267497)) (node (lf 32132931275) (lf 14594320930880) (lf 32132931275) (lf 32132931275)) (node (lf 12885191691914318) (lf 34421718636) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 14430743) (lf 213369) (lf 8390123078604856) (lf 14430743)) (node (lf 8739122713) (lf 8951007156935704) (lf 8739122713) (lf 8739122713)) (node (lf 108231) (lf 14522125405192) (lf 108231) (lf 108231)) (node (lf 64349909) (lf 8316999112361992) (lf 64349909) (lf 64349909))) (node (node (lf 30241275545) (lf 17480961031198) (lf 30241275545) (lf 30241275545)) (node (lf 17062196767) (lf 7471616398224424) (lf 17062196767) (lf 17062196767)) (node (lf 130783) (lf 32807665780) (lf 130783) (lf 130783)) (node (lf 67499757) (lf 34404384810) (lf 67499757) (lf 67499757))) (node (node (lf 22726658697) (lf 17479744652858) (lf 22726658697) (lf 22726658697)) (node (lf 28506688194) (lf 13768342933558) (lf 28506688194) (lf 28506688194)) (node (lf 8671741968485542) (lf 34415140912) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 206089) (lf 8174478674646052) (lf 206089) (lf 206089)))) (node (node (node (lf 73231) (lf 209233) (lf 8601227433662506) (lf 73231)) (node (lf 63794867) (lf 11565293129752) (lf 63794867) (lf 63794867)) (node (lf 15192072781) (lf 8952249476235328) (lf 15192072781) (lf 15192072781)) (node (lf 123505) (lf 34401751048) (lf 123505) (lf 123505))) (node (node (lf 7656974857) (lf 26213893662) (lf 16799258171452) (lf 7656974857)) (node (lf 25952612009) (lf 8455815409192990) (lf 25952612009) (lf 25952612009)) (node (lf 31769177) (lf 15972884860936) (lf 31769177) (lf 31769177)) (node (lf 33353271) (lf 11701385712654) (lf 33353271) (lf 33353271))) (node (node (lf 22051) (lf 17480963652648) (lf 22051) (lf 22051)) (node (lf 66944699) (lf 7261197358891048) (lf 66944699) (lf 66944699)) (node (lf 6381115388755739682) (lf 16246159497252) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34560931567) (lf 13081438616632) (lf 34560931567) (lf 34560931567))) (node (node (lf 8175442375036040) (lf 15419385626688) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 60657287) (lf 8740317266225206) (lf 60657287) (lf 60657287)) (node (lf 32407670441) (lf 15352408875064) (lf 32407670441) (lf 32407670441)) (node (lf 220441) (lf 17616925126692) (lf 220441) (lf 220441))))) (node (node (node (node (lf 99975) (lf 197939) (lf 6204154091426854) (lf 99975)) (node (lf 46485135) (lf 27700010060) (lf 46485135) (lf 46485135)) (node (lf 31325522569) (lf 8458018190561338) (lf 31325522569) (lf 31325522569)) (node (lf 120427) (lf 32807643196) (lf 120427) (lf 120427))) (node (node (lf 90761) (lf 218465) (lf 17617733581872) (lf 90761)) (node (lf 93751) (lf 7260782894543896) (lf 93751) (lf 93751)) (node (lf 108179) (lf 8952250549977160) (lf 108179) (lf 108179)) (node (lf 34557255377) (lf 6907837511914504) (lf 34557255377) (lf 34557255377))) (node (node (lf 79507) (lf 21917374488) (lf 17623916009552) (lf 79507)) (node (lf 8202774059) (lf 13215365890078) (lf 8202774059) (lf 8202774059)) (node (lf 47643) (lf 29969381396) (lf 47643) (lf 47643)) (node (lf 13237654558650424) (lf 34398566420) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 48057991) (lf 16517131430947) (lf 48057991) (lf 48057991)) (node (lf 34544647857) (lf 7895478133890088) (lf 34544647857) (lf 34544647857)) (node (lf 30726757) (lf 29975148586) (lf 30726757) (lf 30726757)) (node (lf 67498689) (lf 34409627710) (lf 67498689) (lf 67498689)))) (node (node (node (lf 37556871) (lf 215361) (lf 6697148158074922) (lf 37556871)) (node (lf 16378902432910) (lf 16521179750484) (lf 16378902432910) (lf 16378902432910)) (node (lf 11688643994620996) (lf 8741142436823098) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 29678157) (lf 34415151172) (lf 29678157) (lf 29678157))) (node (node (lf 18969802318852) (lf 211313) (lf 34406430770) (lf 18969802318852)) (node (lf 24878337687) (lf 7895063669542936) (lf 24878337687) (lf 24878337687)) (node (lf 42567) (lf 8951426721556558) (lf 42567) (lf 42567)) (node (lf 32303731) (lf 17616917786632) (lf 32303731) (lf 32303731))) (node (node (lf 25677344399) (lf 13425303909406) (lf 25677344399) (lf 25677344399)) (node (lf 8809174868251802) (lf 17475986561054) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 104091) (lf 55394364) (lf 104091) (lf 104091)) (node (lf 32302651) (lf 14315973287974) (lf 32302651) (lf 32302651))) (node (node (lf 6587435529) (lf 14594750326842) (lf 6587435529) (lf 6587435529)) (node (lf 101059) (lf 7894105623393334) (lf 101059) (lf 101059)) (node (lf 29151847) (lf 15349185540144) (lf 29151847) (lf 29151847)) (node (lf 206083) (lf 5992772710976548) (lf 206083) (lf 206083)))) (node (node (node (lf 9293627408781828) (lf 216393) (lf 15965762910250) (lf 9293627408781828)) (node (lf 50684585) (lf 6414433812757528) (lf 50684585) (lf 50684585)) (node (lf 8389164252632206) (lf 17480549963840) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34288819947) (lf 9776435043336) (lf 34288819947) (lf 34288819947))) (node (node (lf 40185491) (lf 219513) (lf 14319978842172) (lf 40185491)) (node (lf 16255315481) (lf 8951419473799192) (lf 16255315481) (lf 16255315481)) (node (lf 126687) (lf 14524541333512) (lf 126687) (lf 126687)) (node (lf 127733) (lf 8599298724896776) (lf 127733) (lf 127733))) (node (node (lf 82585) (lf 12804388844584) (lf 82585) (lf 82585)) (node (lf 25954186911) (lf 8949360036965416) (lf 25954186911) (lf 25954186911)) (node (lf 12391577405141072) (lf 15346766466084) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 67237108) (lf 13080364874800) (lf 67237108) (lf 67237108))) (node (node (lf 31321313959) (lf 13769684059712) (lf 31321313959) (lf 31321313959)) (node (lf 101959) (lf 8458017653690422) (lf 101959) (lf 101959)) (node (lf 16270021221) (lf 29977245746) (lf 16270021221) (lf 16270021221)) (node (lf 203023) (lf 6486041118662692) (lf 203023) (lf 203023)))) (node (node (node (lf 18564731638790) (lf 217429) (lf 6908804953305136) (lf 18564731638790)) (node (lf 8527424342803602) (lf 8455814603886616) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 30253883081) (lf 14595394672712) (lf 30253883081) (lf 30253883081)) (node (lf 15195755089) (lf 6485212726839304) (lf 15195755089) (lf 15195755089))) (node (node (lf 5047131659050690568) (lf 33337176099) (lf 8176268870715454) (lf 5047131659050690568)) (node (lf 33468804777) (lf 6767927609027614) (lf 33468804777) (lf 33468804777)) (node (lf 31765017) (lf 34418266120) (lf 31765017) (lf 31765017)) (node (lf 65400503) (lf 13488094214158) (lf 65400503) (lf 65400503))) (node (node (lf 87715) (lf 13425310200886) (lf 87715) (lf 87715)) (node (lf 34275683999) (lf 8738940997632040) (lf 34275683999) (lf 34275683999)) (node (lf 117443) (lf 34418280484) (lf 117443) (lf 117443)) (node (lf 9024756340350174) (lf 16242534570040) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 31455794850) (lf 16518897262656) (lf 31455794850) (lf 31455794850)) (node (lf 9816541705) (lf 8952248134058038) (lf 9816541705) (lf 9816541705)) (node (lf 33483510501) (lf 16385214307384) (lf 33483510501) (lf 33483510501)) (node (lf 217375) (lf 15964957603876) (lf 217375) (lf 217375))))) (node (node (node (node (lf 9703941) (lf 214327) (lf 8315628749348902) (lf 9703941)) (node (lf 50157223) (lf 32263430220) (lf 50157223) (lf 50157223)) (node (lf 8177644761352328) (lf 14593515624506) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65919723) (lf 15352410447934) (lf 65919723) (lf 65919723))) (node (node (lf 107185) (lf 200035) (lf 17618538891312) (lf 107185)) (node (lf 7664848407) (lf 8949632767390744) (lf 7664848407) (lf 7664848407)) (node (lf 6128138514200037396) (lf 14596199980108) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34557254353) (lf 6486037360566280) (lf 34557254353) (lf 34557254353))) (node (node (lf 42284693) (lf 14590446446616) (lf 42284693) (lf 42284693)) (node (lf 7932237339) (lf 8457464676646942) (lf 7932237339) (lf 7932237339)) (node (lf 63051) (lf 16246155302932) (lf 63051) (lf 63051)) (node (lf 33484559033) (lf 12666437398564) (lf 33484559033) (lf 33484559033))) (node (node (lf 86569) (lf 17066900647990) (lf 86569) (lf 86569)) (node (lf 34544644769) (lf 8458840408369192) (lf 34544644769) (lf 34544644769)) (node (lf 30722597) (lf 15350794586154) (lf 30722597) (lf 30722597)) (node (lf 34559353569) (lf 16381584137284) (lf 34559353569) (lf 34559353569)))) (node (node (node (lf 43851399) (lf 222127) (lf 8315629286219818) (lf 43851399)) (node (lf 90673) (lf 16522790363232) (lf 90673) (lf 90673)) (node (lf 106063) (lf 13769685110848) (lf 106063) (lf 106063)) (node (lf 122479) (lf 16385220598864) (lf 122479) (lf 122479))) (node (node (lf 76435) (lf 219505) (lf 16242520913976) (lf 76435)) (node (lf 6697699689188502) (lf 14176633788440) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 36375) (lf 8952252160589908) (lf 36375) (lf 36375)) (node (lf 125557) (lf 15961199507464) (lf 125557) (lf 125557))) (node (node (lf 7824008820894862) (lf 26213914654) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8740697655) (lf 8459663699918878) (lf 8740697655) (lf 8740697655)) (node (lf 25475661) (lf 28371402820) (lf 25475661) (lf 25475661)) (node (lf 128747) (lf 12667242704938) (lf 128747) (lf 128747))) (node (node (lf 14103628297) (lf 15419384053818) (lf 14103628297) (lf 14103628297)) (node (lf 11428729413) (lf 7050093003833398) (lf 11428729413) (lf 11428729413)) (node (lf 29150791) (lf 15350796159024) (lf 29150791) (lf 29150791)) (node (lf 215971) (lf 8174203796737060) (lf 215971) (lf 215971)))) (node (node (node (lf 27017941639) (lf 216397) (lf 34404333610) (lf 27017941639)) (node (lf 91699) (lf 7258858749180952) (lf 91699) (lf 91699)) (node (lf 10892384841) (lf 8739906291539008) (lf 10892384841) (lf 10892384841)) (node (lf 63299303) (lf 11291504691208) (lf 63299303) (lf 63299303))) (node (node (lf 41758355) (lf 213919) (lf 34411153468) (lf 41758355)) (node (lf 16255308313) (lf 8742237385056280) (lf 16255308313) (lf 16255308313)) (node (lf 126615) (lf 15349980363784) (lf 126615) (lf 126615)) (node (lf 125653) (lf 17623360262152) (lf 125653) (lf 125653))) (node (node (lf 115361) (lf 13766486691880) (lf 115361) (lf 115361)) (node (lf 34276212407) (lf 7260785042027560) (lf 34276212407) (lf 34276212407)) (node (lf 34553045665) (lf 15348108648484) (lf 34553045665) (lf 34553045665)) (node (lf 130687) (lf 16241460828208) (lf 130687) (lf 130687))) (node (node (lf 31319216805) (lf 14182002491427) (lf 31319216805) (lf 31319216805)) (node (lf 27041351) (lf 15417615620150) (lf 27041351) (lf 27041351)) (node (lf 16267907625) (lf 16795918985266) (lf 16267907625) (lf 16267907625)) (node (lf 205077) (lf 7330466055086116) (lf 205077) (lf 205077)))) (node (node (node (lf 54337159) (lf 214359) (lf 17616928272432) (lf 54337159)) (node (lf 47008405) (lf 6767926803721240) (lf 47008405) (lf 47008405)) (node (lf 63283919) (lf 17481623705672) (lf 63283919) (lf 63283919)) (node (lf 15195230769) (lf 7329637663262728) (lf 15195230769) (lf 15195230769))) (node (node (lf 29173822089) (lf 11566789447704) (lf 17623374417982) (lf 29173822089)) (node (lf 65372857) (lf 7471615056047134) (lf 65372857) (lf 65372857)) (node (lf 56994457) (lf 15347297571854) (lf 56994457) (lf 56994457)) (node (lf 66973367) (lf 8177087061991438) (lf 66973367) (lf 66973367))) (node (node (lf 60117669) (lf 13426115510326) (lf 60117669) (lf 60117669)) (node (lf 8740698681) (lf 7472853348814888) (lf 8740698681) (lf 8740698681)) (node (lf 118435) (lf 28363487270) (lf 118435) (lf 118435)) (node (lf 8989227831901374) (lf 26348652604) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 16012837) (lf 26894702664) (lf 16012837) (lf 16012837)) (node (lf 10890807817) (lf 7050093540704314) (lf 10890807817) (lf 10890807817)) (node (lf 33481411241) (lf 29980392508) (lf 33481411241) (lf 33481411241)) (node (lf 199973) (lf 8316590553594916) (lf 199973) (lf 199973))))) (node (node (node (node (lf 18106885) (lf 205113) (lf 17616925650982) (lf 18106885)) (node (lf 62750379) (lf 14596229081166) (lf 62750379) (lf 62750379)) (node (lf 20748875) (lf 7473268081597498) (lf 20748875) (lf 20748875)) (node (lf 62772939) (lf 14319979634756) (lf 62772939) (lf 62772939))) (node (node (lf 14317315497096) (lf 201065) (lf 17620149510192) (lf 14317315497096)) (node (lf 5588619561984091174) (lf 7472301445513240) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 16796599297220) (lf 16521157978188) (lf 16796599297220) (lf 16796599297220)) (node (lf 34557252273) (lf 8174887233413128) (lf 34557252273) (lf 34557252273))) (node (node (lf 42022036) (lf 16514591809560) (lf 42022036) (lf 42022036)) (node (lf 25684698795) (lf 7261745772531742) (lf 25684698795) (lf 25684698795)) (node (lf 114387) (lf 29973626916) (lf 114387) (lf 114387)) (node (lf 9024343486083256) (lf 14315704852516) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 14103629349) (lf 13426116558906) (lf 14103629349) (lf 14103629349)) (node (lf 17618139967648) (lf 8741140020903976) (lf 17618139967648) (lf 17618139967648)) (node (lf 61196997) (lf 16246161070122) (lf 61196997) (lf 61196997)) (node (lf 9059871722946752) (lf 34414346320) (lf 9059871722946752) (lf 9059871722946752)))) (node (node (node (lf 70153) (lf 204101) (lf 8315766725174314) (lf 70153)) (node (lf 15183667753) (lf 17484844941379) (lf 15183667753) (lf 15183667753)) (node (lf 6020685853485732934) (lf 8458018995867712) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 15195754063) (lf 16798746208360) (lf 15195754063) (lf 15195754063))) (node (node (lf 109205) (lf 205173) (lf 8175855748545592) (lf 109205)) (node (lf 8668436978551958) (lf 17475181254680) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 114393) (lf 8953353282838624) (lf 114393) (lf 114393)) (node (lf 25579378755668) (lf 7331424369671176) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 50676383) (lf 15419376713758) (lf 50676383) (lf 50676383)) (node (lf 17062723127) (lf 6767928951204904) (lf 17062723127) (lf 17062723127)) (node (lf 65119) (lf 31197053032) (lf 65119) (lf 65119)) (node (lf 66975419) (lf 14316510158890) (lf 66975419) (lf 66975419))) (node (node (lf 14107824649) (lf 16518895689786) (lf 14107824649) (lf 14107824649)) (node (lf 11428727301) (lf 7894517940256822) (lf 11428727301) (lf 11428727301)) (node (lf 61198023) (lf 16246162642992) (lf 61198023) (lf 61198023)) (node (lf 198921) (lf 11704338502692) (lf 198921) (lf 198921)))) (node (node (node (lf 52777609) (lf 215375) (lf 8317003675764778) (lf 52777609)) (node (lf 10774259140674578) (lf 6415121007530008) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 15187877449) (lf 8740318608402496) (lf 15187877449) (lf 15187877449)) (node (lf 66969323) (lf 13078211099656) (lf 66969323) (lf 66969323))) (node (node (lf 48049799) (lf 215423) (lf 34414305340) (lf 48049799)) (node (lf 50688695) (lf 6766965536346142) (lf 50688695) (lf 50688695)) (node (lf 23374409) (lf 14527762571272) (lf 23374409) (lf 23374409)) (node (lf 31780455) (lf 5992632319232014) (lf 31780455) (lf 31780455))) (node (node (lf 30249665177) (lf 15415754145832) (lf 30249665177) (lf 30249665177)) (node (lf 50165431) (lf 8738528680768552) (lf 50165431) (lf 50165431)) (node (lf 17622443335840) (lf 15349987703844) (lf 17622443335840) (lf 17622443335840)) (node (lf 13449173914926142) (lf 23932729394) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 31321318057) (lf 14594751899712) (lf 31321318057) (lf 31321318057)) (node (lf 60658375) (lf 7473267544726582) (lf 60658375) (lf 60658375)) (node (lf 6489413298765205544) (lf 29978818616) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 213273) (lf 17615851380772) (lf 213273) (lf 213273)))) (node (node (node (lf 41754247) (lf 212315) (lf 15966568216624) (lf 41754247)) (node (lf 64320165) (lf 7471614250740760) (lf 64320165) (lf 64320165)) (node (lf 63292113) (lf 8739907365280840) (lf 63292113) (lf 63292113)) (node (lf 12955629021863984) (lf 6203875186985992) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 7612489329617032) (lf 12802238989848) (lf 8388200543854660) (lf 7612489329617032)) (node (lf 25952604825) (lf 8949358694788126) (lf 25952604825) (lf 25952604825)) (node (lf 65385161) (lf 16247764342798) (lf 65385161) (lf 65385161)) (node (lf 16271600185) (lf 16239310198804) (lf 16271600185) (lf 16271600185))) (node (node (lf 10351222039006754) (lf 13770115551286) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 11263474171670576) (lf 8950596987555880) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 124611) (lf 16795915839526) (lf 124611) (lf 124611)) (node (lf 67501761) (lf 31985818684) (lf 67501761) (lf 67501761))) (node (node (lf 28598821) (lf 14595423774792) (lf 28598821) (lf 28598821)) (node (lf 5912387943877872708) (lf 7894518477127738) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 32407655081) (lf 29985120316) (lf 32407655081) (lf 32407655081)) (node (lf 200999) (lf 17618535745572) (lf 200999) (lf 200999)))))) (node (node (node (node (node (lf 9735) (lf 198961) (lf 17623367602212) (lf 9735)) (node (lf 46487183) (lf 17069324955720) (lf 46487183) (lf 46487183)) (node (lf 27030030985) (lf 7261749530628154) (lf 27030030985) (lf 27030030985)) (node (lf 8741766846058664) (lf 31733897276) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 107151) (lf 213345) (lf 7331429738380336) (lf 107151)) (node (lf 32797451412) (lf 6768201681630232) (lf 32797451412) (lf 32797451412)) (node (lf 109267) (lf 8951425916250184) (lf 109267) (lf 109267)) (node (lf 32409246417) (lf 17614501858312) (lf 32409246417) (lf 32409246417))) (node (node (lf 8140299) (lf 13426107645976) (lf 8389851421921360) (lf 8140299)) (node (lf 95803) (lf 8738527338591262) (lf 95803) (lf 95803)) (node (lf 47699) (lf 15347299144724) (lf 47699) (lf 47699)) (node (lf 13237654830231608) (lf 8315626333429780) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 44387975) (lf 14594749278262) (lf 44387975) (lf 44387975)) (node (lf 25954185889) (lf 17065010305064) (lf 25954185889) (lf 25954185889)) (node (lf 30724709) (lf 14523744937002) (lf 30724709) (lf 30724709)) (node (lf 34560918209) (lf 15968461967422) (lf 34560918209) (lf 34560918209)))) (node (node (node (lf 10231303) (lf 203069) (lf 34403285030) (lf 10231303)) (node (lf 62750351) (lf 15421659725908) (lf 62750351) (lf 62750351)) (node (lf 14651005509) (lf 8458842824288314) (lf 14651005509) (lf 14651005509)) (node (lf 121453) (lf 16246167885892) (lf 121453) (lf 121453))) (node (node (lf 76309) (lf 197999) (lf 17624176057392) (lf 76309)) (node (lf 25684176563) (lf 13764316401688) (lf 25684176563) (lf 25684176563)) (node (lf 45639) (lf 17074673999948) (lf 45639) (lf 45639)) (node (lf 9023792653377712) (lf 6697693350490120) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 10069198377858062) (lf 13422887981086) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 17205419664538) (lf 8950595645378590) (lf 17205419664538) (lf 17205419664538)) (node (lf 128723) (lf 29976772656) (lf 128723) (lf 128723)) (node (lf 33355379) (lf 11704633152550) (lf 33355379) (lf 33355379))) (node (node (lf 14107824679) (lf 25007265850) (lf 14107824679) (lf 14107824679)) (node (lf 35395) (lf 12806270252086) (lf 35395) (lf 35395)) (node (lf 64342725) (lf 16797527500842) (lf 64342725) (lf 64342725)) (node (lf 203659) (lf 16799269709932) (lf 203659) (lf 203659)))) (node (node (node (lf 9293627404848132) (lf 211273) (lf 13079533877290) (lf 9293627404848132)) (node (lf 98993) (lf 17487010528368) (lf 98993) (lf 98993)) (node (lf 32132404879) (lf 15418957797440) (lf 32132404879) (lf 32132404879)) (node (lf 12886153900119118) (lf 34422242926) (lf 12886153900119118) (lf 12886153900119118))) (node (node (lf 8138259) (lf 214393) (lf 13494536666172) (lf 8138259)) (node (lf 16257413687) (lf 7895888303269912) (lf 16257413687) (lf 16257413687)) (node (lf 126675) (lf 15346759126024) (lf 126675) (lf 126675)) (node (lf 125683) (lf 8177086256685064) (lf 125683) (lf 125683))) (node (node (lf 50676383) (lf 12529536101416) (lf 50676383) (lf 50676383)) (node (lf 17062194719) (lf 7893828866436136) (lf 17062194719) (lf 17062194719)) (node (lf 114335) (lf 67190867) (lf 114335) (lf 114335)) (node (lf 65923821) (lf 12255731147824) (lf 65923821) (lf 65923821))) (node (node (lf 31317118629) (lf 17480968371258) (lf 31317118629) (lf 31317118629)) (node (lf 30654171842) (lf 7261748993757238) (lf 30654171842) (lf 30654171842)) (node (lf 119401) (lf 34418286640) (lf 119401) (lf 119401)) (node (lf 208137) (lf 8315216164049956) (lf 208137) (lf 208137)))) (node (node (node (lf 10611334667) (lf 211285) (lf 17623906048042) (lf 10611334667)) (node (lf 49112723) (lf 7259545943953432) (lf 49112723) (lf 49112723)) (node (lf 15192072777) (lf 8742242753765440) (lf 15192072777) (lf 15192072777)) (node (lf 15195757161) (lf 5851894024521736) (lf 15195757161) (lf 15195757161))) (node (node (lf 9855475836790792) (lf 26216517667) (lf 34421659708) (lf 9855475836790792)) (node (lf 25952611993) (lf 8737290388000798) (lf 25952611993) (lf 25952611993)) (node (lf 25473561) (lf 16246152157192) (lf 25473561) (lf 25473561)) (node (lf 65400563) (lf 12113702576142) (lf 65400563) (lf 65400563))) (node (node (lf 26147) (lf 12806265531427) (lf 26147) (lf 26147)) (node (lf 34275686047) (lf 7472303592996904) (lf 34275686047) (lf 34275686047)) (node (lf 118501) (lf 16247770109988) (lf 118501) (lf 118501)) (node (lf 34560929519) (lf 13493755480120) (lf 34560929519) (lf 34560929519))) (node (node (lf 8175442375035016) (lf 16518473613347) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 8106588688450694) (lf 8951423500331062) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 33481412297) (lf 15971286831160) (lf 33481412297) (lf 33481412297)) (node (lf 210207) (lf 13078728570916) (lf 210207) (lf 210207))))) (node (node (node (node (lf 99987) (lf 199987) (lf 11704606938150) (lf 99987)) (node (lf 62743207) (lf 28496930892) (lf 62743207) (lf 62743207)) (node (lf 8177645701663940) (lf 8739493169369146) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29153899) (lf 67216956) (lf 29153899) (lf 29153899))) (node (node (lf 107145) (lf 220075) (lf 7331842055243824) (lf 107145)) (node (lf 8470687283) (lf 7471889128649752) (lf 8470687283) (lf 8470687283)) (node (lf 109141) (lf 8742243827507272) (lf 109141) (lf 109141)) (node (lf 34557254377) (lf 7330049980126216) (lf 34557254377) (lf 34557254377))) (node (node (lf 95899) (lf 26212341784) (lf 17624184446032) (lf 95899)) (node (lf 8202774043) (lf 7261196016713758) (lf 8202774043) (lf 8202774043)) (node (lf 42571) (lf 14526155098132) (lf 42571) (lf 42571)) (node (lf 34559356649) (lf 8317825356701716) (lf 34559356649) (lf 34559356649))) (node (node (lf 60649127) (lf 16517144830006) (lf 60649127) (lf 60649127)) (node (lf 34544647841) (lf 8458428091505704) (lf 34544647841) (lf 34544647841)) (node (lf 28625477) (lf 14525355555882) (lf 28625477) (lf 28625477)) (node (lf 67494625) (lf 14319999819844) (lf 67494625) (lf 67494625)))) (node (node (node (lf 39654023) (lf 217409) (lf 6908254392180778) (lf 39654023)) (node (lf 16380783056014) (lf 17070935568468) (lf 16380783056014) (lf 16380783056014)) (node (lf 11688645606021706) (lf 8952248670928954) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 63298283) (lf 15971293122640) (lf 63298283) (lf 63298283))) (node (node (lf 18977855382532) (lf 215409) (lf 8316592432643122) (lf 18977855382532)) (node (lf 25683650215) (lf 8458013627158552) (lf 25683650215) (lf 25683650215)) (node (lf 48711) (lf 8459670142369870) (lf 48711) (lf 48711)) (node (lf 30729779) (lf 13074970474504) (lf 30729779) (lf 30729779))) (node (node (lf 7821947101064334) (lf 13426109218846) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 17070651) (lf 7473264323501086) (lf 17070651) (lf 17070651)) (node (lf 128667) (lf 58540092) (lf 128667) (lf 128667)) (node (lf 32298555) (lf 16240118650918) (lf 32298555) (lf 32298555))) (node (node (lf 14105727525) (lf 15418152481827) (lf 14105727525) (lf 14105727525)) (node (lf 102083) (lf 8457055581008950) (lf 102083) (lf 102083)) (node (lf 31248999) (lf 28366108720) (lf 31248999) (lf 31248999)) (node (lf 207763) (lf 6203878945082404) (lf 207763) (lf 207763)))) (node (node (node (lf 40178311) (lf 211277) (lf 16240641865770) (lf 40178311)) (node (lf 32397157033) (lf 6555171302161432) (lf 32397157033) (lf 32397157033)) (node (lf 8389164252630158) (lf 7473268886903872) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 63299307) (lf 6905913366551560) (lf 63299307) (lf 63299307))) (node (node (lf 41759383) (lf 221561) (lf 15969252575292) (lf 41759383)) (node (lf 8739115545) (lf 8459662894612504) (lf 8739115545) (lf 8739115545)) (node (lf 114327) (lf 15349175054344) (lf 114327) (lf 114327)) (node (lf 65399525) (lf 17620139024392) (lf 65399525) (lf 65399525))) (node (node (lf 50676377) (lf 13425306530856) (lf 50676377) (lf 50676377)) (node (lf 34276212411) (lf 6768203829113896) (lf 34276212411) (lf 34276212411)) (node (lf 24202299619416) (lf 14522669618212) (lf 24202299619416) (lf 24202299619416)) (node (lf 67237100) (lf 13492681738288) (lf 67237100) (lf 67237100))) (node (node (lf 31317118601) (lf 13770118172736) (lf 31317118601) (lf 31317118601)) (node (lf 20746823) (lf 8739492632498230) (lf 20746823) (lf 20746823)) (node (lf 16270021193) (lf 15966836663858) (lf 16270021193) (lf 16270021193)) (node (lf 206095) (lf 12116655366180) (lf 206095) (lf 206095)))) (node (node (node (lf 18564735573510) (lf 221525) (lf 7331017421516848) (lf 18564735573510)) (node (lf 48588453) (lf 8737289582694424) (lf 48588453) (lf 48588453)) (node (lf 32401366729) (lf 15420031539272) (lf 32401366729) (lf 32401366729)) (node (lf 15195755057) (lf 11288263542792) (lf 15195755057) (lf 15195755057))) (node (node (lf 9857679021583368) (lf 34142485539) (lf 17618542561342) (lf 9857679021583368)) (node (lf 33468804761) (lf 7049402587835422) (lf 33468804761) (lf 33468804761)) (node (lf 59093717) (lf 29972569102) (lf 59093717) (lf 59093717)) (node (lf 66973427) (lf 16236883769358) (lf 66973427) (lf 66973427))) (node (node (lf 91811) (lf 13218583964707) (lf 91811) (lf 91811)) (node (lf 66944671) (lf 8950047231737896) (lf 66944671) (lf 66944671)) (node (lf 117411) (lf 14522670142502) (lf 117411) (lf 117411)) (node (lf 9024756340341950) (lf 16792290388024) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 12867109) (lf 17068653080640) (lf 12867109) (lf 12867109)) (node (lf 14114132551) (lf 8742241411588150) (lf 14114132551) (lf 14114132551)) (node (lf 32407669449) (lf 16795920558136) (lf 32407669449) (lf 32407669449)) (node (lf 218399) (lf 16239836559396) (lf 218399) (lf 218399))))) (node (node (node (node (lf 18092549) (lf 219447) (lf 17615851905062) (lf 18092549)) (node (lf 44912271) (lf 33337176140) (lf 44912271) (lf 44912271)) (node (lf 8177645701663880) (lf 15418152491066) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62248651) (lf 15968447276606) (lf 62248651) (lf 62248651))) (node (node (lf 46482057) (lf 207203) (lf 8177091625394224) (lf 46482057)) (node (lf 15986880039) (lf 7050088977301528) (lf 15986880039) (lf 15986880039)) (node (lf 6128983214411523092) (lf 15420836846668) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34557254321) (lf 12112897269768) (lf 34557254321) (lf 34557254321))) (node (node (lf 82587) (lf 14594741413912) (lf 82587) (lf 82587)) (node (lf 5660817894048293914) (lf 8738939655454750) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 38427) (lf 34415126548) (lf 38427) (lf 38427)) (node (lf 34559349433) (lf 22053681188) (lf 34559349433) (lf 34559349433))) (node (node (lf 6587436581) (lf 17068650459190) (lf 6587436581) (lf 6587436581)) (node (lf 34544640673) (lf 8740315387177000) (lf 34544640673) (lf 34544640673)) (node (lf 26511909) (lf 14527771484202) (lf 26511909) (lf 26511909)) (node (lf 34559353537) (lf 34411200580) (lf 34559353537) (lf 34559353537)))) (node (node (node (lf 43855495) (lf 198981) (lf 8385998030921770) (lf 43855495)) (node (lf 17064489) (lf 17072546181216) (lf 17064489) (lf 17064489)) (node (lf 14919441935) (lf 7261750335934528) (lf 14919441935) (lf 14919441935)) (node (lf 17075330667) (lf 16797537462352) (lf 17075330667) (lf 17075330667))) (node (node (lf 55913107) (lf 199029) (lf 16379960391736) (lf 55913107)) (node (lf 8668436978558118) (lf 14588952221720) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 60951) (lf 8742245438120020) (lf 60951) (lf 60951)) (node (lf 16271074901) (lf 16236078462984) (lf 16271074901) (lf 16271074901))) (node (node (lf 7824008685366414) (lf 14182426123294) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740697631) (lf 8742238190362654) (lf 8740697631) (lf 8740697631)) (node (lf 24422989) (lf 29982015556) (lf 24422989) (lf 24422989)) (node (lf 128699) (lf 22858987562) (lf 128699) (lf 128699))) (node (node (lf 7663276553) (lf 16517668303907) (lf 7663276553) (lf 7663276553)) (node (lf 13576213061) (lf 13218587115574) (lf 13576213061) (lf 13576213061)) (node (lf 29150759) (lf 14527773057072) (lf 29150759) (lf 29150759)) (node (lf 218023) (lf 17614509198372) (lf 218023) (lf 218023)))) (node (node (node (lf 27022135943) (lf 218445) (lf 8316591358901290) (lf 27022135943)) (node (lf 15450533427) (lf 7469964983286808) (lf 15450533427) (lf 15450533427)) (node (lf 13040393805) (lf 8951012525644864) (lf 13040393805) (lf 13040393805)) (node (lf 34288819919) (lf 11703821554696) (lf 34288819919) (lf 34288819919))) (node (node (lf 48049811) (lf 210303) (lf 15970863194172) (lf 48049811)) (node (lf 10981929802813464) (lf 8953343619162136) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 8670640303869078) (lf 14526151952392) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 126583) (lf 11703823127566) (lf 126583) (lf 126583))) (node (node (lf 59081377) (lf 13770111881256) (lf 59081377) (lf 59081377)) (node (lf 50691743) (lf 7471891276133416) (lf 50691743) (lf 50691743)) (node (lf 17622443339984) (lf 15349182394404) (lf 17622443339984) (lf 17622443339984)) (node (lf 17077956207) (lf 16378899782704) (lf 17077956207) (lf 17077956207))) (node (node (lf 24874666633) (lf 14182024780864) (lf 24874666633) (lf 24874666633)) (node (lf 20745735) (lf 16517131442230) (lf 20745735) (lf 20745735)) (node (lf 6489413298765219880) (lf 34415141938) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 206101) (lf 8174890991509540) (lf 206101) (lf 206101)))) (node (node (node (lf 81551) (lf 217431) (lf 13080339183664) (lf 81551)) (node (lf 64317093) (lf 7049401782529048) (lf 64317093) (lf 64317093)) (node (lf 32405562057) (lf 7473269960645704) (lf 32405562057) (lf 32405562057)) (node (lf 15195218481) (lf 8174062599686152) (lf 15195218481) (lf 15195218481))) (node (node (lf 6484940155332744) (lf 13422886408216) (lf 17624179727422) (lf 6484940155332744)) (node (lf 48583321) (lf 7893827524258846) (lf 48583321) (lf 48583321)) (node (lf 59093705) (lf 15348102881294) (lf 59093705) (lf 59093705)) (node (lf 8953906156129462) (lf 11703824700436) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 30645766818) (lf 13768341875747) (lf 30645766818) (lf 30645766818)) (node (lf 8740698673) (lf 7895065817026600) (lf 8740698673) (lf 8740698673)) (node (lf 124651) (lf 29974100006) (lf 124651) (lf 124651)) (node (lf 67501817) (lf 27959271484) (lf 67501817) (lf 67501817))) (node (node (lf 28595749) (lf 14183098522696) (lf 28595749) (lf 28595749)) (node (lf 14116229701) (lf 13219123986490) (lf 14116229701) (lf 14116229701)) (node (lf 31332864681) (lf 28371355708) (lf 31332864681) (lf 31332864681)) (node (lf 207141) (lf 7331840444631076) (lf 207141) (lf 207141))))) (node (node (node (node (lf 69127) (lf 210235) (lf 13491315439654) (lf 69127)) (node (lf 62740111) (lf 15420862808142) (lf 62740111) (lf 62740111)) (node (lf 28088907) (lf 7895480549809210) (lf 28088907) (lf 28088907)) (node (lf 62772907) (lf 14527778299972) (lf 62772907) (lf 62772907))) (node (node (lf 13380115) (lf 202089) (lf 8319478382252080) (lf 13380115)) (node (lf 5588619561984091158) (lf 7894513913724952) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 14872050501780) (lf 17070915889228) (lf 14872050501780) (lf 14872050501780)) (node (lf 34557239985) (lf 8315624722817032) (lf 34557239985) (lf 34557239985))) (node (node (lf 81439) (lf 16518886776856) (lf 81439) (lf 81439)) (node (lf 25145726619) (lf 7472852006637598) (lf 25145726619) (lf 25145726619)) (node (lf 114379) (lf 29974151206) (lf 114379) (lf 114379)) (node (lf 8777846451450040) (lf 15964972306468) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 7663276583) (lf 13768878748707) (lf 7663276583) (lf 7663276583)) (node (lf 17618139963552) (lf 8952246255009832) (lf 17618139963552) (lf 17618139963552)) (node (lf 61196965) (lf 16247771682858) (lf 61196965) (lf 61196965)) (node (lf 197891) (lf 16248977021032) (lf 197891) (lf 197891)))) (node (node (node (lf 9804452359) (lf 206149) (lf 12667216490538) (lf 9804452359)) (node (lf 20905770115624) (lf 17484863044704) (lf 20905770115624) (lf 20905770115624)) (node (lf 6020121941324106766) (lf 8739493974675520) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17075330639) (lf 34420609107) (lf 17075330639) (lf 17075330639))) (node (node (lf 77335) (lf 207221) (lf 7331843128985656) (lf 77335)) (node (lf 8668436843023510) (lf 7473263518194712) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111303) (lf 8953905186140272) (lf 111303) (lf 111303)) (node (lf 25579782195284) (lf 8175849306094600) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 59064991) (lf 16514593382430) (lf 59064991) (lf 59064991)) (node (lf 17062723103) (lf 7049403930012712) (lf 17062723103) (lf 17062723103)) (node (lf 48671) (lf 31730778220) (lf 48671) (lf 48671)) (node (lf 65922747) (lf 15965777612842) (lf 65922747) (lf 65922747))) (node (node (lf 5335924988247821320) (lf 17068651507770) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 5840188786643076100) (lf 8457467897872438) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61197991) (lf 16247773255728) (lf 61197991) (lf 61197991)) (node (lf 200969) (lf 6696735035905060) (lf 200969) (lf 200969)))) (node (node (node (lf 27022144137) (lf 216399) (lf 8177090820087850) (lf 27022144137)) (node (lf 10774259677545490) (lf 6555858496933912) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 15192072783) (lf 8951424842508352) (lf 15192072783) (lf 15192072783)) (node (lf 66969319) (lf 14315161690120) (lf 66969319) (lf 66969319))) (node (node (lf 6414433838244998) (lf 217471) (lf 16248963387452) (lf 6414433838244998)) (node (lf 48590505) (lf 7048440515153950) (lf 48590505) (lf 48590505)) (node (lf 31765077) (lf 14311929716744) (lf 31765077) (lf 31765077)) (node (lf 31780407) (lf 11289068849166) (lf 31780407) (lf 31780407))) (node (node (lf 59081377) (lf 15419379335208) (lf 59081377) (lf 59081377)) (node (lf 25684700831) (lf 8949634914874408) (lf 25684700831) (lf 25684700831)) (node (lf 52837) (lf 14527769911332) (lf 52837) (lf 52837)) (node (lf 13449173378055230) (lf 13080633310258) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 6486041818646664) (lf 15418957791267) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 52792967) (lf 7895480012938294) (lf 52792967) (lf 52792967)) (node (lf 6489413298764681256) (lf 15349992946744) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 214297) (lf 12666411184164) (lf 214297) (lf 214297)))) (node (node (node (lf 54345359) (lf 215387) (lf 16241447172144) (lf 54345359)) (node (lf 64320149) (lf 7893826718952472) (lf 64320149) (lf 64320149)) (node (lf 16522794081480) (lf 8951013599386696) (lf 16522794081480) (lf 16522794081480)) (node (lf 12955629020815408) (lf 6485350165793800) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 7612490269928584) (lf 12803740038168) (lf 17620154753092) (lf 7612490269928584)) (node (lf 33470902953) (lf 6768202486936606) (lf 33470902953) (lf 33470902953)) (node (lf 56988313) (lf 34418269198) (lf 56988313) (lf 56988313)) (node (lf 16271594041) (lf 6204151675507732) (lf 16271594041) (lf 16271594041))) (node (node (lf 10351220159693830) (lf 24470394934) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 21998972991544) (lf 14178781272104) (lf 21998972991544) (lf 21998972991544)) (node (lf 124579) (lf 34415135782) (lf 124579) (lf 124579)) (node (lf 34560930545) (lf 32791128124) (lf 34560930545) (lf 34560930545))) (node (node (lf 28604977) (lf 15420049113160) (lf 28604977) (lf 28604977)) (node (lf 5911824443228325896) (lf 8457468434743354) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33481396905) (lf 31165818428) (lf 33481396905) (lf 33481396905)) (node (lf 204071) (lf 8177090014781476) (lf 204071) (lf 204071)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fbd01e30c8f460029cea0b08406104840e7419d967288b6e01387ee3198b062d18b327609d8e00e833a0b982fe408d04e3f9501f0029cea74783ea759501b2d98bb5403c7be0084f4b1d389221e04f4774d800a73a83f67594f4327889ad391c0720c94e3738d89823914f3f404863f460913d14acf3e00444b30b1852212d42fb3d18011002c52a74da2e68bc832a14a9d360b49d660f883fe7479d9230c83da183800a766850213e84ee7299d5275186f60b3813e0be9d060e3842a10c9d8e75e9d961478cde12c901a3d0900e11f42fb0b3a2f20ca852212c901e3d28ffa8c282fa75e8b6e767400b759852a74d83fe76483e27478c320b483da18399ba1e59d82002a2f218f9d520e183b213784f674188267519ca60b1a2fa8b7463f66e8c320b483da183a2f20ca99c24088f423fd901a8bf9d46190863e133863a75ea30a741830e008a30f1d88a618c2c2c614982fa0bd8b6e0139d9610f9ca18bfc2ce357a30a12d502314a9d361bd8c320b483da1839021002e2f20ca8002001800a00d9ca614084ea13d9d9a7519d522c98d5e12f901a4078f423d2916e3fe8d763809d8e0e39d0614882f51e5c75a1e5817a36aa2fd8c2c51e1489d7a10a9d058c1cc42298630345c91a644e483320c847d1e1c74e2c989221e162ff1d687968b38c958b7cd5e04fa2dd8bcc2d20bb852a74da2e72d29d920ff9d658b7c15e12f8fa28b2d1a24064fcb0778f773dd8fc9767c43a7654f5f35e815e3d7917d72fc75a1e559bf1d3878645ecd7a45dd07a44cd15245e504f4688ff5412c44a3514f672b28f6644c4f4f30a8d5b30b8a6120ccff6468900d198c1ba15e452b14a9cbe14a86623568616759466320c852a0e0a2c6760904a766a2ca75482d20bb8b3e7638e027599ca62488b2675486ea35f91763d3904e198504b14a83823dac2d22d482ed356c406747452b14a9d6514bc13e12c452b3569d7a14a9d9a3da861214b4f6b7418d5a75e8f6a747a2ca75486ea14982c6104840e7659ca22db804e0c18ff63d0902341286613d5cf5640859b7087864d3dae2ca7548d5a75e9d06149852a7668b520b1883272982d218582ee0ca83aa13b9d8e7518b6604f8f69356cd5a7594f6b12c901e3d28ffa0be4d5b14a9d9a2d482d21029d1e0bb832a14a9d9a0b48b5213b9d461869d060b1a2ca754852220c9ca604f84b24078f4a3fe82ee0ea9d8e2d9a2fd1fbcd2e767452f13b9d4514add060b4a2e614a9d8e0eaa2dd14ae2ca754834e2d98e022c38832729a2f22ed87d28be8d7e45b8f423fda2ca7548e022c38832729834e2d9a2f22ed87d28be8d7e45e8f5641e8bae14b852a1498c961fb9d81325c75a2d5878d1fbc83272987d28bea2ca754834e2c399be66d874e00d87ee1f5878625c90ea3da90ba46e8c963169d91325d14e4498cca2d98b0e0b199be2d28c663068c2630c8aca7659d1e356a2ba3ad8c9620e887d8bfe2ba1089ca18bec91e2489d828bdc75a2d587918bce2ca7548e022c38832729913a3d2917235f891e2489d828bbc75a2d587958bacc320f662e774182c620c9ca68b29d528ba832a0ea9d8e2c38e022d9a2ee2478922760875a2d587921f48bb68b991358bbdd068ba83aa8b2832a7419d8e2d99d5238082c68b98b0e45b8d7d8bac832729a2ca754a2c67608b26248a2e27638e028ba8d7d3ebc2c60be4f5f3d78fad8bac34e2d982c645ba2e73d08ff60be62e30b4a2df2cf82ed8b6cffa8b5d1a64075cbf1059d79003c2ce0d38522003483308d9cbd003c83200384b98b4c98615e62cf278894141dd18241d62cb0e8a2c676082d20bb84f613784fa2c19ca67519d9a759813e24882ce3578d7a45b8f4240684be1868612747840a75e62c70b48b560bb62c331183d98afc9de2ac62bb0b2804e0bf62b746c8fcd8accb7230062af168858e16994b98aac59616a94e98a9c8c62e7a2098a8c0462d982fd8a7c3ca0ef8b3e300629b2c08ca6319629736d8e16573c706426d18e46490593dcd5ce56f964a2e896453dbd1964668f6e3dc909a3f1880225a81d98a4d166426628f2a089ee23c8ab1038c0e289a55cf8a395ce2e795c98a3cba62ea966d305cd36304cc162b38c118a2c3460cb9ced8a1ca8227c8f2a2ad626b085825d205ca8689a480b205880a26b62833a08e7e2c06253894802120ccb660c0482720c897e20949371d689362d3879530dcc3a30d8a6189fc21a008627b4438bbf46a90d12eecbbe2af8bb989dc83a21550c33dc90c189cc6c61b7982189bc6c6605496325b89623ad626b1ed889d899ce7a3b8626339b8ea1897c43e194625b3f391b23ed62571778a0207f464b29f8212395824e080ceb63f7911e47041ef080898607b46471928a5e191625306a822209b624f2cd8c01892cae22b38c65891c2260986243276859a383623f09ca22d88ec67688a623726a898202f8172282c5ee07e494b240894a282892d88cca7226d8a662a7622f085826188ac19609262272738a95) (ReplayFast.packedGroup 6 0x2c0a2be3738e31965cc62965659f31a8455955e5561fe659b95381dd965cc5e2c06593067828202d81f1924ca7a92463873bc8e628e1658f39886de93d6493395a4912adca823c78ab5962ce1646191af46c8a7a46b8eb58e1ca8a8e165877668e15960cf123988a8a374a3858e8cdda366a3a195fce5629e86863728eb58dae36a95ec956254820195dcdda1778e4195ccd9a17d8e3595bca820a4a42995aca8a32b8eda26880f690065672728e561a2a369958c596957cdbe385655b3138e9d949c9ea949655742c908d24ac90224a65532a389f60a28ab5923ca7e9234fcf29f8706415905a46c91923f3918e092a54f25b8e15952cc2691665471688705950c76a881653f1e7880194ecd02463919245764ff279a4fd94dc58611e870594cc2d2142652f3bb8dd238e652b1da87f9936c2ee14264bb19f8db61688a7e06089da936a4b93d6c0124418f59944ce6e94463eb29fa3e9949cdaa8ea65232cc8b01947c1820756517125a515946cd1e3a8651723d8139944c6ca93d622b29f868e88a4e472a28e45943c6ba92a650b26981f193cce1631fa4f246565073049f4542cd1b242c41e339b8d9a3a641cf078895607348ef3c788ed93dca8a93d6503409905593fc90e25064fb44890661c264f73bc8cb23b864f333f9163459916193bc98626a8e3993acdd62f08e31939ca8a3bb8dd23b764e37c686ee7c049433658941937d0561c163ab243a3a9936d1b241591863ed870638583760775d8f29f9d8d760c66e06086fe760a319931ce7a93164d71a2820329e820192cc9da92c64d39208e0d8cbca7a8cb64cf35a8e99932cf221248735931c21e8df64c320d8a6192fc21e92a64bb3f391ae0928a323ad63678d9850e2d4850592dc5ba1ce64b3075913e383456f1308646101856b15a89aa15b4203080824992bcdea90f64a705da4a592ace6e8df64a706989ea07d643f2a28efa90f64a336a8941927cb9e33f649b0398139391c6c2391649727da3ff06985c28ff649336d86728cb648f0929d821c1648b75e8701921ca823cda429920cbbe462647f027802191ecf2212987458b3c90e8b3504346a9041409d1b24096477087a3d691cc4fe08e646f05c85e690c811a07b646b05ca4670878239918e352461645f1e790e346c90e225c645b3778de62c064572d08c65914e3d63a68e621b8644f28ca339912c90e05d89ea250506b35a8e0d23bca8223b89ee2ab506741a9065911cfb68d281d5910d1be42fd16642f643f3988edd90ecdaa3a6643717981ed90cc5e61d1642f29c8dbe39586863ada3562a7642b23e8ab9909cf262ad62472a386ce89164233bd8ab5907c9d2906cb9e385640f2a0827e90344d78a084d5905c6921cc636f085a36d2a5c9c62338a95904c91629844d71ae864e19484d68cd640f06d86d288b640b1a887398fccbc28fca4073998e99900c8ea22763ff05c81f58fccbda8fc8b018fec96a07463f71da9f1d8fccc5e39a8e958fbca8e1a6a2458e3d05641891b24478fce446a38e09263eb8cc8182448824a3f8d06a3f863e71308dda1ae857140ad19240a63e3444a3df4648fbd8f6cdd63738b018bfd1b28bf416f05b8021763dd8e09263d739b8e998f4d05641891b24478fce446824a2868a9d8cac67a8caa34d75edd7a46b623f2a3819e1b1a23d751ca8e1b19d458f3ca8a1ad82622978edd8f2ca8a1ada22d8dce3723f34e7339d8e722c063c72458e7235963c32a28e7a1b38ee98efc90e25063bb7b286f67a663b701e81dd8ecc1b68e4493b24389398ebd11e44663ab05d89418e9c2aa2ad63a31718e398e7cc2634183d98e6e25a0756397060a3198e4c27688b638f2558a9d8e2ccba32f8b018e1ccb23b6638313086458dfc4c2193637b3268ca22c0637728081f58daca7a8da637346c91098bfca7a8bf636f2a386a606d82618daca9e44291b28bfcfce46ba2fd8b7ca028b740e306c80e18d9c2ee141636388c86fe446911e4185d9f2a082a2767635f27e8bf23904f332a089f23cc635b1a587398d5d10a8d4d1b246b634f29e8dca19e8eb58d2c14e08e6347442a2318d0c17208e633f05d82398ceca7a372868e3ad63370f58b013ccc2ae3cc63332738a9d8cbceb68cad1ae46c90561bf632705980218c8ca82767631f2a08ab58c6ca7e19b82120924f333cc8ab5434d0d28c5d1aa42450d746490d58c4c90226d892e89ea2318c2d0d246a8fb98bfc24a25b8eb58bec6ca3b762f339e8dd22a28f021a78edd767c9f276762e72dc8ed98b7c1a607d62bf3608d922c04fdf4478fdd767cf162ad5d9b446911e4665d8f1bf9d833f39d7b46c9055754c6761639ec9751c19e8915d072a0a2bd729c9e224f59c316989da07759bb0238ff73fd91a23de4e4739e8dea3b74b870b58b86391513f4668fc74478fc541fcb32301480b2ce880a30343db2cc8c650b9c2da0f642c30b082e50e5cd262cc8b7e0e58c05407c9fa2ff8e3d1fbc00a73a87ee76484027594f47441907d)) (q (ReplayFast.packedGroup 6 0x38d66d736da6d59b9ce7a3b766e33a78e9a2988b4230b8c659b7cc4e21966db25b8e0d9b5cc7e3ac66d31b4a6299b3c87a9b2ca2a3ac66c728c8eb59b0e2b68d4a44f913a2299afc9de92866bb25ca29220066b73bd8e629accdea1b58edd943c21e94366af2778aad9aacdb63ac66a78cea46289066a39a1913e957669f089826d993c1ae993669b395a69736d8eb596ecd6a96e488f30d888e212655f166a55d9a4c7b6225668f278a4a193ae4ea9a2e5aa3a66687062859a07766832eb90f644e625306ea25199fc9f23c58aad99ec0f604e667772f8b462d38ea199cd10a2a7627b89e892597fc0ba97f666f8d58a9d97fc9fa2ffa5fd99ac76a24a885242a90d9997c0e2043a65d999c92a2efa6634438a99434ca6e1da90d224a50f343c91c1430c87a33d90c245a665f89981ab06a8021996c6de92b6657261a265994e3a620a664f1318149992cb4e1e364839208925991ce561a08201990ca9a89e892d98fc1aa052630b2518c961454623188905143ec76a8c24f5b3d690f998ec0f622766371f890e198ccb3a1e3662f0c2846198ac30a15e46630c58661980e602381646f43ba46e97e876635a89453e8c30a0f2452b14a8fa1989cc3e0b966077668aa5980c9661fe65fb2e78e19959e2b64428aa591bd09643b8b9e1fe8966385642f3988ed9900c83a21e63f313a838e15d63d313085698e9c9a238f630b8c289298e3c30a15a631331f88798aacb3a1e462a30ba9cbd3dfc026054808e0be8f7d8a6c59297e628b01989ad894c1ae00859bf214887a42c909d46cca7698051ab309a299469cf128fc51a309da605464ca728f4518f29ca38d460cb2666f4f6f2758f6d45cca8e8945167084a565455c2b291b5153299a311453c9ca90b464b1a28649452ca8690051472a0a3a544bc5a28aa512b0d0a28914bc2ce14b511f0d4a2a1093ca7e09342f70b182f52a9ca722a944bb0b384b912dc2ce12d44bf0b384bd0bfc2c60bf43070b183051dfc74e1df47831d3878124cc90224c487f29d887d24bc90224b492724089252a8ca722a84eb729e8eb5095ca7e095424729f8245094ca7e0944ebb29e8eb93acca7a3ac4ec329e8ec1221ca76221487b29d8879220ca7622050f344790f1422d11e4224f834608f8143dd1a643d42fb46982f9449d1a645c507346990713e9d1a63e94feb4698fe942ad16642a500b4599009439d19243950ef464918d308d1aa30850eb46a90e9428d1aa428505346c90ed40fd1b240f4f634148f61441d05245551034149145432d052432508341490813e7d1063e74f8b4418f8940ed15240e4fab4548fa92b2d1a22b247b346887b114ad1a214a50ff468914d3e4d1a23e44c234528c212b2d1262b250fb44b8ac943dd12a2b24a3743f8a3543cd10228d50ef43d8a3543ad0fa28d497343b8971439d0ea25c508b43c8971421d0e625c47b342187b13d8d08a1ec40133d880113d4cf52004662336da4d73958212935661f2d983030b183012a5ca722a5661b065824b29f8249964c9ce2a6ca722a66577085827206782613afca7a3af624336fa24188eca7e88e4de72a28de595bca0295d64f73c7a56d939c9fe9646497398a4f5921c2a292564270afa4858f2c27a8f262df177a2dd729c90e72964232a2a42189aca82909478700d8785038ca8e03862672a3a26973aca8a89947931d68791359c916359414b24681490bbc2d20bb43270b583252aeca822ae4ab32a08ab12abca822ab4947243894524fc90e24f484b1d888491e2c75a1e2478f1d6878d225ca8622547cf1d787cd226ca8622648932a18891227ca8622748a32a188a13baca8a3ba4edb2a28ed93b8ca8a3b8400b0029ce9136c2de1366257069a25509aca8e09a622f2a3a22d097ca8e09742632a38261099ca8e0994edf2a28edd3b9ca8a3b9636f09ea36d92bce6293963c71aaa4ad377cdde8f162eb0b6a2e98b0c2da8b066170a6a613008a32606681f190aca820aaa42909bca8e09b63f3366a3f238d63932a381b61b4a391250c9e6250660f27e8d9a38e8e363a68dd62f9a5a9982c6669724943243817a25066072a380e2040802206aa269980c24628b887d97fc7b6238882d97ec18a889c9ce29c81de8f8a22597dc9ce88c8fcb3f2912197cc0ee08986c62a3827609965ef3c48d9a93a8e9a975a5a98ecca8a1b6a3b18b9c18a1514de7379a2e597acda2362a379979e5d69768e9d978cd8e8de65df05b8239928c90e05ea4a1976cc5e91665d73188da63a9659b08e816a00850af44790ad8c5c79e89d87fe8c590a18f9c9221fe63333748efe44662fb17d81a68f9511b2a28e7a8be50d343487f93efca728cc911a444911e464919a3ef89da16a80862eaa5992a7ca722a765d31658dbe38365cf27685aa0218baa077913e38565cb29f818209265c722da53d970cd9a38e65bf75e870596ec14e8ef65b72558fcd96ccbaa38565af415870196ace6a3998b01969ca5e3a850974649095073e3e207365a3) (ReplayFast.packedGroup 6 0xa81d2d24b6a459a80c33a0d19f9da7fce623a769fb0ba8da614269f751b8b9e50069f32e792ad7e8dfa2a7c9fea0ff9fcda7cc3f60fea1917e8dfa2845840283b69ef2d282eda7ae9e6a7a940623293e9a7ac8ce2309429a79d46a50088ba50f664326da641a22c9b6a2269e3165a5850aec2ba89a686b3be8e62a1a69df0d49f5d961c9ca2e8a5862a769db277a31da75c9ca2a769d3341a9c5a26cbfaa26691b261a919a73ca6a2a669cb29a88ca2a669c70b582d20f168a70658dbe272868ea16e8a614ae85a2a7415f009a5ca0948a26083820a01090e6057875214a65bb43ba3de96e660727288ce981a419a70c2c60b38541a6fd16233e68cba32910da6ecbcaa6dccaa35369b33ea815da6bc79e43969ab27681d596ec9da96ea241a69ca2a21e69a343ba41d96ee5ba07550af20e8c7e21790ae3ac699f227889a2698a5a09b699b062a3de40a81d614f814e12a8149a65cc2e2126993278882da63cae2300497342f8971a62cb320f163070b9a2c28c165df89fa5dda61c0e600869830288021a5fc9ce2a751a34688139a5ec0ba04e69770b08bb24408ff1a5cc8bea24696f0a3a919998c76a299a276428a661a5ace56a246967028a27da58c13a23d8789a57c226099695b26189a620a6957a0ea619a54c7c603a8895a53c49aa5168f302ea8f198fc27aa524223088a63da52c21608e69470a9873da50c2a6919693f2eca93b023a9373e29141a4cc83a220692f39b864da4aca563b8692731f8ebda2ac18aa2a41ab06c81a98c4c8c620e879e8c4692303b8265a47c8e62ae63cf26f89d25554f0f3c3a3cda46c6ae88b63cf8c78982261a3cd9f4e7d2385691731a8ed9917ca7691766bb29d879e9ae69132e79f45a43d0ee38561eb8aaa1e9a42c76a7cb69071e79839a40caee31968ff2128a61991cdca99168fb1ac873d8e6c1968e6a619a3dc2e610f8e763ba68f32fe88f620968ef0f783fa0fda09da39c3ea0fba0fd252c9caa3947d724087d643390de2ef90e23dd918a07687e23844933060a39a97247db9188e151f5c90225289321f681da3ed8f76438919e1f547db1f687f2438918638468eb2858a9d3b0c8763b068e726f89da563492f29b892d2ddcb7a2dd89ada38ccc611668cfa338895a37ca6624b68db316a2a5a35c9b627089ba55668d356589ce65968cf11388919a9ce569a968cb428885da1dcb36a1d68c70fa83f681d6853a1481d9a30cdcaa24e8922a668bf06281d5a2ec76a24a68b736d8dbe5f35d9b3839d9a2a668b336d8dbe5f668af27690ee8f78e1625b81d5a2ac18257d68a72868a1608068a327ba31da27c7f27cb689b1ed88de20b689719d819646486fd9fdc21e9fd51ab3a68ea62958e6646a689346b9109a23cbc238d688b8dca83d46ad1aa22468878f7911288c688327e8bf220768373c989f2a0d687f4208011a1ecbd62fba335a1dcb323a968731f690e1a1bcdeaa13686b32c8ee1a19c5baa18c6a2932685f35a90ee890685b9b09109a15c69619365e39788ed98dee5da8de8ed990fe8063be8e623a78b422a2821e1a79cea194a43e30982da263a30e916685301e8825a13ccb23b947d71f58e11a12ccb273a6847766a231a10c4921a58735a0fca662a6683b8dca231a0dce62374a4ae3b6870e94b8e423a78d923608b729ff68332f4a5a9a0bc76a866682b8ada74139ccb7239c682726a826da08e2321a08212442a2b6986681f40b902a3f7a81b46ea44d92ac22692a6817084868a395a369a04cbd62fb8b01a03c21e1a4a4a93d8cf62004680b0c383bd952e8063988efa3a78b4290fa54a3b868073be8e623a66803139864d9ffcc262c067fb33084619fdce7a19367f316a8ba238667ef3308ee99fac3d619467e7444a3de442902606281d6077814e01e850e0f284aa0bc85419c8c2129c867e31a887359f7c35a83a67db2fd8e359f5cb461e366ef065a6ed42bd0ae47066cf42e91ba9b367ab43b90964398e16200817e160a7a99f4d08a46667cf372a7cb43991b99f1cfe246767c3466a7bf8eb8a9d9eec5ee07b67b7318878d9ecce7a3ba67af268882d9eac07a07f67a71ed88919e8d0ee425a6019e7e3ae2a8679b0a680b607b65db318a5d99e5cdce359679326089aa07c678f26a81f59e2cb4e1e467871e7a4019e0ca6626d88c21daa6659dfc0ea00840fb03e80219dece027b6677796982399dccbaa958676f32d91499dac30e01d676702c81ed9d8c0e28c9675f3bb8e629d6cdd23b667572fa8b019d4cd6a8f5674f42f91159d2c8ae900674735a8ea19d0c6829cfc2129866613068a6119ceccbe32ea2bd9cdcc2631967331daa3159cbc666198672b26888a19acce621b6cef29ac42631b682619c9d0be46f8ebd934e4d224b67231a2a5c99c7cd6a24b671b42888659c5ccb6224671321ea4423ac670f085a70b06da7071b482619c0d0961ff63fb2018802248a3f99bfcd6a24966fb25a81dd9bdc07a20a66f30878e6e9b866ef084a6459bacd9a))) (q (q (ReplayFast.packedGroup 6 0x3498b32046ab3a319ab872bc802170dc6e666aaac6ae19c35ae3dc226d583ea6b66b871b98a427228e9a13cab130489ce32918239722c99a2a28a8225e8d2ead95c371b98a423a78496aaf5bbf7089b560fc9c896b9c6e666a8a4270daadaab184166b99bbe0bb84ee2d28ea16b9d9aa1b99c36ab6aac6199a2e2ae1599fac4811a6b99aae0cd999d70dc12270ca2e20458c4970cdce26f4c2ee2d28b52ad45bbf6ef9bd26b183326bd5bd30d383666a65bbf6b99bd20ce9aad66adbbeae39c326ee99aa1ba812269559ab66a9a6170ceb8e6ef832aae49c3566ac32a045812266a9b6670c835a8b89ab970deb9a70da2ea6c883eaa7b9ab9ae6c3f21009b226aeab970b98ad20bb6b93ae386e62908a8a2a0aade1bb85c6ae49a4e6a58f3a34b9a823a8840213e9a39ae4c6e6ab785c6ae386ee2a28a8204181226e38f3aac3a2ea342845dac3ca426df8ea2100ab0dae3dbbe11b9b620489a5d6efc6e6266899e6ef9beaab795d2ae2eb2298a5bbf6efab8aabbeaee6986b8b6ef86e6ac89a616efc6e66efab226fa81226d99a330ff83e268c6b23ab785be5745bbf0489bbb6ee9bbd715eb2268e4b072c18b2e2ca9cbe7156b5bad682c1ac8da4e0f79a45ac4eb22046ab120d883326636b872a28a8e6989a3a69586e20cc855e68f64fb93ea231725c67e19b95290e5c396aa8810a1195bb301d802168cdc368ba9b2167fda326ec9c966c099fe723813e357804e2db84ba8b6830567cd9f267d86f667b6b830b9845dadfc5c21b86b7b2a7a23229a9421addd2be4aea47dadcc2129726b6f22d8e59adac9d29986b1f2cfab1dad9cf3a3a48e3dac7c3b60bb439f0e7ab1dad8ca42291843a1956b5f1028655ab1c99a2a2899e2a3aac56efdb666ef86f66fa6b5b3e28fedad5cae23196b532908ea1ad3c4fa3a66b4b669835a6ad6b17ac599ca0d69ac5ac5c35eac56b472e08325abdeb1eabd5a7b0ca9a3a0cb835e68fab1e69e5b5b347907d312cc4a6d69aaa0d899956d6c36e0d59985312db5a6ab835a6674a3f2908a3e3278c49ad0ca8a2a08a8e4ce93e64f2925eab493b9acfeaa2345aabdacec996267831a0398075acdcae60c88021accdaaa665836a6dd6b2b2df83256f9dbe67086adf2a28a8eab7ab2a57fab2fab29631acaeade2a28a8e5769786ac9c68a5d16b23ac89b5a6aa83326b86b23ac89a9a0d59ae5ac8c33e0cb9aadac7cb7eac6c0620c96b170dd9985ac4d9860d29a99ac3c4fa6aa6b0b137864d70cd9aa0dd9c31ac1eb066b899960cd9aa9ac1eb060cb83426616b07663835a6a6637f2918a428df6b03ac0ab066a6835e6bd6b070d1832e6b16b036aa9b760ce9ae1abfdb7234a9b8d04cc1323536a6b17aaa699bbcdca9bb6afb25e84ea13ba3bdabdeaa21186af3408aaad6eedbba6d886ea6d66aef1ba9a5571acc7e22f9a8604d9c69188c61e1886aeb2719871ab9cd5e35d6adf2a3aadeab8c67e19e86725756adf2a28a8eab7976619b95f9ab7ca8a2a3866a19d96116f9dbe61bd9b8dab6da5e69386f66956ad77049b821bd9bd9ab4ca66a0555d32a28a8eaaa8a8a2a395d256e868a5b755d32a28a8e19b867257455ff1a3868657f6acf011aa99ab2c6826016ac71b8841615d6ac30118301aafca422a28a823ce8d9a3a86abb08d85056eec6ee1bc9bb9aadccdeaaccb5a2ec6aaf013aa99aaad69e56daaa719f96bdaa8cb722a18a8a3098d063316a9f3ce9ad9aa6cb6e0bf6a975bb96e622b96e1aa4c04e2d982fdaa3d10aa0f6a872918a42aa16a8b2f0a2bda0fc9b6a0f6a871308655aa0cf824046a7f0bfaa7b2ec9fe74409005738dce26f49b5a0d79aad75fc9f68c7454b065868ea078549738dce26dd83666aa5ce30d583726b1453b14e83660d89d7d14edfe60de9ce114dc53a25b8535a9dc07201a8895a9ccf22a8e6a6f02390823e36a571abaa55a9acf1a9706a671e788b621f6a63508941e0086a570a3a92164cea5663888b664c6a5b232aa59a97c8b222e98dda96c8be23398d5a95c8ae23098f5a94c9e63658939206c81a8aa665327ea651a93c9c622d8a99396c9c62a9495f253896a2a6a372092495b256895e3968212414426b06d86a60a38269a92c8be31faa463ac89522598a9a9d38879a91d1be47090be8eb887a2538a999c9cc7e8c48dca9c96a4305d89ea24fa3be2d3878ea8fc0b698481f12facbea38f6a3b30caa372d28c65a8cdf4a7ab8cea7d0654b3bea54aa7f6a2b05d893da1acd12319654ba8aa54aa1aa0372bc8ada3195d577559fc27da834a73b5d5775583320d89d09755dd560cda035a6fc9caa6f8aa5a8bd16244569bfa6f9115a8ae86a2bd8ade3be8e623198e9da51c4a6a516a271f48c01a88cb462d38ea5a77c82a04c881d998c8c29985cfb73e835e0d183767335cfba77836a0ce9cf9a77e9de7356a1fa87a09a7f683de83e6a1fa8783e20fd9f89a87dfae0faa065a86c516a85c1461366a132d28ea5a83c10a04a8895a82c9ca2329d99) (ReplayFast.packedGroup 6 0x15281160419a236e38021152c10631a8a862a28a8e67c845a21b82f24c1944a49b8dca1524a3f68881e60489be61558a862918a422a28a822a38d1e2fd8be22f28ea23639a9a195aa8628f82de2c0810669e5a9b07981226f98a426888d1e3a88d8e2f28be22fd9bba1558a862668a8a2a0899e2a382da18e8236141838e15d83d610d8b0269ed9f221b9306511943e512a8a649b5a2307981226ee9be615586e6290899a2a28a8225eab923ceaabe2fa8e3e2f48bfeaa8aad6049810667c9ae66889a7a0b6863a30c8d662c05a7b1b981e60489be6ae4897a2668a822a28f3a38faabeaa88106116838eab15a232a18a8221ba9e651088ce4fc511f4479b1a0fb9c0d447c3ea1009b3d2c1da4e69783f668e41e769e8b066f281e62c19a9a16f86e62a384fa9144b07079897a928911e2c184de13d84fa0ec83ae8a89b9a6869c1a70199a66fc8d5e04f89222c3802e3d74b07447897a1b981e617c8a822a2a4a23ce8cca0ca9ab66888d0a3478e9234a8c627049c062c19bfa72f8b5a6fc87e600ea975688da7aa16511f25e86e607985f22a08a8a9288f3a69e9a22ac38cca0ca8d0a3478e92318aafe6e09b766e19cbe2d68b0e6da87e62ec913644e904e3fa911e6aa803a0b0511f0e183ae6b899960b1c2c64475a2325e86e607985f22a08a8a9288f3a69e8a462908996266899e6b18d0a3478e9234a8c62317aa960b4838613784f60eb8b8a0528d662c0801a6885ac72908ea213ea859688c99625e8d1e3a48c6220ba9c61e3802268899ca7189c4a1fa9ac56e3c996267a769688db8e6889c6e71089221fb87f24fe5c5704f80263578f5d6e3d9b26b15b03291899e6bdc4ce0525ac72a18a824fc93ea22b94016a6c55669e81e617c86e62918a422658a8a2a0897a19382de13884e613784ce08e811604981066a68f3a3a88d0a3478c62118882e1e3830e0089af6aa5899625e882e2a19c0667d9bfa6b19c116bdc99625e882e2a19b826dc99ee6dd9ac721b99b24fc5a9b2908e9969ec48607959ab6699ab60cd9aed079c1e604899a9676ca4629084de66359ab15581e62918a4208e84e2663eb5e19359871578d3a6c09ada0cd99d9157c55e6a69ac60d49985157c55e663833a672455f0cd836a6bd41e716081e617d85c6715855eae999aa07985c6155ab9e1339a7aaea8e2e6e35a7b0b58062acd832566ac1e6171855eae999aa6b69a3a38b8116ac559ab0d699aa0459a7966aebaa38b99d9079c55eae999aa15586e6ae784e6130860aaeb81e669e9a4daebca42aea8b7e3a68a426d68ea1aeaeb16acc6b9f2918a42ae76ba71558a4629084deae7c64e10a865566ad9aa6f26b3b6dc83f66fe59b31fd87e666c685b70dab3aac35bcb6e39ada0fd9c21157dbcaa16855e6f2a85a15586e62918a42265899e38bab020b484de13d82ee19386560528ada2d2843a10d8022aaf8d460478075a16c5c617d8582715dc5638b8f122a28a822a3ab9e11d96925369736572974206289ce19f8dcaa166b9f2a18a8a2a08a8eae7aba65a3971a571973e19f8dca31f870675e8ebdae9da4e2a1899625e81260459b7220baa59ae7ca8a2a08a8e5a494da5cd95ca5d0818a273867e721d1921c15c5707885556f2dbca66a85561b98a4629089962a28a822678a8e3a69a9613f84e6052864e19582da1ae843618281e601d80224b292be4939292a2992c566ac6e62a28a823ce99aa7219c5670dab3b0ff83f66b35c572a189962a0897a3478e9234a8c62aa59c066fea4a272f9c566fc6a9715586ee0f883f66a89a3a6ae863a08d8511721ca862658a8225e9b62ac38d1e34a8c62abf9b769289cbe6da9c5720787e6aa55bcb1b98a8a2a0846e1578f3a6d899aaac38d1eac059ab13784f613eab9d157db026e3832e0d083466b699daac79c85155c6e62918a8a2a399aa1b8855e15585be1539bca71581060458496ace8236993ab86ae99c226e383e26d56ba71168d0aae784faae96b870b6ab860b96ba770dab0e0ff83e20fd9f8dae7ca423a8851231882ed715c55e2918a42ae7823a91c84f63a8a2ea7156ba30f79ab5ae7c55e6a59bca2918a4234ba4723a85bcb2a38a8a1b999aa1b8855e1718a823ce9bca0489a956f2ca8e2a286e666a86e21578a821718f3a1559a960418a423a78e9a369a2ea3198c26116455f15784866f26b9b6979a460fa9a39ae4ce92aaf636713bab516f2eada6f99bca2a38a8a1b999aa1b8855e0c28106045845aacf83c96f2ca8e2a286e666a86e2267899a157830a15d84c60b7899610284360b9aada2bc9bb30459bb1157c55e6f25c377039b620fe9ab56f2dc36ab68a8e2a286e666a86e2266899e15d82d608da3656b9db726fe86f66f2455f66a8a8e2a286e61b8855e13182de70daada6b989962a0899e041811601d80224b292be493929e4ac8a6aa056b672668a8a2a0897a342ab65ab1c2361455c371b999aa1029c36ab19bbe34eaabdab1dc362a38a8a1b999aa1b8aac613182de)) (q (ReplayFast.packedGroup 6 0x28e9acd312c12e07d83f60f79c366c68a3b8ba86ba8df439704b81f60e5855f2a28a8e1b8aade5744397079812e07d8a3a34b855e0b78a862a284ce447863a00893b24f98d120f383be1118c4a31f93da2fd8395447c55e1338d2e0b781f6079812e574802234cca8a2a393e6497868e4ba4d2f28e81f604b8797028a809157ca3a07d812e1e5855e10a83be344c1162c14a3b07d812e2c185f217b858207d81e604b8236049839612c8d2e34c911e28e8d11574daba6fa83f66d9511f2a18a825dc977a22b976d34cca862a08a8e587962622b961934bca862a28a8263298ae22b9899344c1e62a18a462a0899e372868e34493c254f98c600889daa669b023f5ab725fe4d13a2998aa22b989512ceb3a6b043972a28a822a38d2d07dc1e629189962a28a822678a8e0b49bd207d839616f85f213784f60e183ae052810601d8d310e5c1f66f482ea0b481e604b84b2344879613baafa4479b0228e962272f839657456230b499866d39a0e72f96226ca59870b483e26849b8672f9b6a588c922574d3ba008511f6f48d121e5aafa12c812e574911eab79bea6c883e26d9511f0b481e6291899a198911d574dbd23448796abe81f612c82d20798a462a28a8e1b88a3a447e64ead08021327ccaa3278b01344dbd207d84b22918a8a2a38d1244786e228ea64eae1511f344a2ea04ba3661574d136f481f612c82ea0b481e62918a42265897a6c08d12193a37eabe8116041812672f88226888a8a2a393e649792ea4ee93a64e7868e1da9c2534cc02234bd3e64f2925e4baa8a64f74d136f481f612c82d218e850e6c081e62a28a822a38a3a00893e64f2925e1ae92eaa298d9a4f74a3b04581066e347972908a46195812e2668a8a2678a8e1578d1215d86e112cc23607ddbd20ba832a04b8a3a6939a5e0f883fe6919a828ba879618381f66959ce213a8502694855e6a2842a10e84363579a3e6a199de12ca2daaab41f769b81e625e85be17c84f613e9a0224f9a8a24881f5157ca46290864e1574d1304b8a462908a8a2a3865615787170c286e1157c99a2678572ab79b6668c9be90e5da1a70689226fc41f72a28a822a398be62c96225dda8a662e412f2a28a822a381f61058422109812e125848e0e599da13784f613e86e214685c63ce99fd0e5c48e12581f6102848604b8a8a2a0a2e20e582ee3ce8b4a6ef412f07d840a04b8716ae6412f12181f6109842210281e6312812e1578d1234b812a15f4d2f2a08a8621b98a262988ca6214d1307d840a04b911e34bab8d15fdb320fa9bf9157d9f667a412f07d840a10981e6312848610884162a19aa26ad99e20fc9ace3448d323499ac221b96ca157812e15f4d1307981f61028422678842631284861058a862a28a8204a811a6b69ac23ce886e5b2855e38b999d312dc126d183ea6b44397266897a390ab9238f41f707d839515fda460fc83ea31243970489a6107dc1e612381f62a28a8662b8a82632849663488be048812a69d41f7123839619981e62a18a462908a8e07d841e106840619499ea6d199fa6a6868a6d5961e34f886e6cc41f712386660798a862918a422a38d12587857eab795da193865210495d207d94a2121849656e962a1648c7e6f641f705c899e25e81fa04b81f515fc666266899e15e857e574c4e2ac44d131238666079899a2a0899e25e868a344a37e15e857e5fe8582ac885c617084de13884e6600950e8ef8db606097f6299a5f6961807a66197fd344c68e1998a46290aade194841234484965df4d132a0868e5de8a8671a97710e5c48e0e54c4b68ea9ee6a043972918a4219983d219499f2266899eab795d2312857a15f85c61378d12119839604099a90e5c3d20fa83f26b38396040855d344c3d22a28a826ab83ea0fc9ace344aa9d6abdaee6ad911e0ceaaa27014c4b0798a4629086660f4865267c841e10699f667e86167048a862a284966a68c4a62b5a9b2a18a8e1a2961e31f962967eca862a28a8260197fa5fc849671a97fd67dd9f60fa83f2678a9ee67e59f3199899a267832a120ab8aab74c4b21b9a5e04d9bf9152cf3a3a641e7079854a5bf8c4aab6840aae656ffabb9a5d312cc4a079854a6a5aada1b983aa5bf9c8aad456ff31281e6152aada6a586e6122ab91312c1e61529a96ab686e63128d2e722a2e22cc8c6630cab99312c54aad48f6a6979a821009a39155ce92145454b07981226abaad61529be62a189962a0897a04581260419ae667c886e312971a6cf882e1558d1e5c788ca5bf45571528116049899625e81220799ae604199f26abaad621b8c4a6cf882e8b89bba1559a9a18eaab9312cc4a8b89c316cfca862a0971a5b988c25bf5aaf07981226ee9be615586e6ad8ab3ead9863a6abab51152c1e60489bba6f986e604581266b9854aab5ab3e6b1c4460f25aaf13b9a9b70d911e6ab86f66aa5a7b2918a4228fc2de0b68655152c1e60489bba28f854a10a81160f2454b1558a42291865613384aa0b781e6048aa86) (ReplayFast.packedGroup 6 0x31fa71187ae1ea877666319784761be48db27b88da2ac665f02987be209882a2388976a3f664329ba41e1daa71a46265fb03d8cc2227655f23da97994bc65e1be65232398ab225f89862258a5a09741b329ba8b9050c1b20508021931cba22e794c592ac66a19c95f9914c476197a0ed906cdeaa8163ef0a6aa418facdbea7863cf049a65d8eec2769d8637f276a7f18d9c9c69066027276a6a1434c9ba4345f6b271a5f9384c9da3845d7f0b5ab3557fc67a57f5933a969931742c8bea975cfb299a641738c3dea395c8b252a8d171bc9da9575c6b276a6851ecc7521ec5b572a29b5570dc9da8f35c331b0a4c5098c1b609846bf1afa4a9709c9b6299a6650a1c19e0a15c1b277893d704c2a275f42bb27d82b93c3c2963c340e309d80e1701ce5619ca6956fcce6e90e5beb1348ddd6a6e8368c8504718b90464108fde46d9a996f9c89e1f180216f4c21609c82396efca962339b9b44591623405b871278f0a1cd42870a1a3ed3d0c90e3d0488f22d879e21e480f2238a611f3c2aa8a34067019880e1f359bf20e99bd384cdbe1668e116dfc75a05e893d6dac83aa995b57244875e2808dd226b5b3f395aa496c8e3ba1ba86ee7a45adb09d8216a485ad3085aa55694c6b295250af22888fd113c2a61138f262ae812a1d1444f0a9a47a80d9b766cf8e623929aba6c88d2e1d68ae62b69ad208f90ae229844ea7a9a520849b561cc849a0468c062095a534d69a526e19351113c7621d7aa0e2248896113873142bc23e91e90ae6d187621d79b6aa8387321999b5628682124df936a6b6938d6dac23e2bc82e691e9b7e04a87321999b566da82124d69a526e1d36a4d59b8331699f56dfde7a7bb83f27cd5b773c69b633668ea56b4c2a66ca9b3e3988a5e0a9a47a80d9b2234b9b621cc8666a959ad16dad42250d942e509921e2708a666b65b631d68ae62b6849a1c6811a042812a3018266209926a6d892816cfc2a691ea0366ae9b2234b8ea23a78d9a3c98efa6cf82060859b566d9c48e1cc5b634a1a8da4995b571999ad242ba5ca8ad9b4644286a2ade936a6d3d47e9bb93156d1c9ce27094516b4d26a4a092864a2927a49691e629a88ca2769ad16cfc762244823a6cf8a616c8c2a61239b216cfc50204b5b2b123874534bc2a691e8af22b691563c98f1a3be8c6634b5b231a587316c6cae62b68c0e67a8c056c2c1728b7493b27789396c0c7621d788e66bbc0f62255ae71d6875e2b98ada27b88f2207882202e8c056b8c75a6805adb36da8916aec17a36aa77542bd24a4818e566ae4d2f6b6947e51b8db61d69a02514946a1d78ae62b6942629b8c5a6b889fe02d99f220a88a62388c0650f85fa34b90ae6868e564da5ae31d68ae62b68c025009aaa1daa2016b6c75a68087622bc8afa007875e2b98ada05c85e6919a79a07ba766300807a047810204682ee225850633193f2136a3fe26c9ada517942e5039446299a7316b6d3f26b6945a50a940699894416b6dada2e8a9f16b6e20a84b8cd68835ad336da9696b3c3a60bb5abb490923648f9206487924a2728a6a2328db61a2a8916adca5e08e5aaf29aaa096aae9f651a59eb23d99f144adcfa67a912a7da835a7425aa31d6875e27f88296a6c2126a2c68a69eceb669dc96e0925a632fd83c9694d37a691c2a691e5a3f29782a608e5a3b28e873d68cce6e3a75a232a289121d7999737a9995686c7622449a130878e6e2985a0f22999e24fcda0e22b88c24fc5a0f50688b64fa5a0327aaa2967fce622a299fb1d889120858a6167dca6a22b883aa32a83d67cc75a1d780b627f882167bc8aaa0b59eb73e9d3a7eb833680959e31d6875ea2059df280a3a1676c3aa8b859ab279893d667ca02244875e376999706989ad661e88a09258c728e865562acd9a28085f694b58974e9876a4ee562750d94161da9461588c5a6a6a561b3bfa759574c8e60aa8ab9447cbd29d54d3327da42134bc99e25e80ba0ac81fd344ca1628ca3e9157eac61cc412f04b81f60e58a4228e855e1cd87323a4aac5291cf221cd4a432908a466c683f66a84a470f8aba1290db626aa83ea6c24a3b1a5a2e9157c55e04b9bc9157c1f604b872a2c144b32cd8e26303439770d83960fd84026df43976aa83fe6b341f704b81f628e855e0e59a7a29084b22c18116ac1abaaad2ab9e2df83e20fd83fe13483266a89ace00683d694844b304b81e607d8a3a0e58a825b48a865b28a4612c88ae5b14a4704b81f60498b05290c12e07981f628e83962a18a8a6d89aaa0fa84026c29b7e290842a10d843a6b899ee6e08b6e0138a46665ab0600a96de5b282fe31f886e3fe96d612c8fea34882c22c59b75291c12e07d8d11290c12e07981f66aa9b620fa9b0a1009b7e28e855e0f59a7a0e58a46290864e57484ce1348d3234b8022039911eabd8062ac0511fac1ab32acda52134bca8a2a396de56e868e59e4c4b2d19cbd28ec12e07d8c4a6d89aaa0fa84026c28a3a6df4c4b07d8c4a6ad83e20ff9aa2)))) (q (q (q (ReplayFast.packedGroup 6 0x50a22d1e9c0e296640131e998c200487aa9e68d6a39787a663080121eaa79a35a89ca29a987a2308a9a44390a21daa782053829a308495f25787f99e6c9ca29a987a89e89ea62d47ab1e998c258a80121ea8172170a799397e44a62d47ab5df89ca05c8a6a2a7910a8ada7425ff829a91940131e998c258a9542acc977eac1910a8d490b28ad910e29a87aa6348e6237a9c325ffab721998eea31a8cc2629883a004888e62da68e61e40133988dea8ad9c325ffab721998eea33098a6272801235a8ea2256cc4e67d40132ef8a6a24b892605481561dd80111eacdb6459ab0e5ff866692f401342ca2b60608a6a29c93ce4f58e6237a9c325ff8212adc82461998eea31a8cc2629883a22b80ce034a402386895a00487aa3978f65accc7a6550962a630ab06444a3de43b910e428910a8ad81822728a6a1669c6a8909c6e14aa742947807a35a8b8e63497fe0538e629198ea23138126acc987a2098c4a278a5b9accca6a230ab31acee68e312882590dc29e05ca435acdc11a1cc627b230876a89e8a99ac5ca6230d8cc22126b0316eaae18c2e3be278a309a0acc9625147a71e9a829abfc0aa985685b27f80b602aa85a07c64a70868172027a47e93c82d214147a71e9a4a60a785ce4a0927e455c172455a341929c29e173a3c692981a605ca46a8d0a3fe9e381ee08689fe865878a9b7aafe51aa47dabfca6aac0a816648aafe65c6b03613981aabfc8c28fd47a71e9928249faafd1e9c7a6519946aabfc29e05ca342179915707b821a91f47a729a89ca2a7910a8ad829e91a87a6ac58efa4556afb145a9ee9dd6ae31a89b65a15e27e966682ba0a94b259a8a6a2768a9e444a3dea15960aab895f28f1967236d910a8d48e563ad866616e9b65abdc7bea026ae32768a9e44490ee890914e35aa80659c6857a15a80e57c6857062859aabd682bab8a8565678a6a56789ca540aafa2a7a43e442a82a5496857ab88182ac0a43ea15997a5f8ab0616691128f7aaf7abfa9a9a15eb0239b821e0608db6abd97d2166a81e1a3853e12aa855abdcdb6ac1910a8d4ab0e199821e39b864ea5084e26d96ae3a03aae2060a3c6abda3c6ac1910a8ada35216eab3a36dab36ac36b3f27681de385807a2e383c9acec5ba619ab72acdc6666d9c2a66d96ae3a03a3c6ab86b331fc8865ac0eb0261597d29bba74265eab233f5a85ea016b0329aab06442a2b61e9ab16a01a54a35a8666ac06b17619a7425f847a7459a8a65d747a324a81560548e1a439892620f88421e987a235c8d6e3d66b1305e8daa8c26b0f3448eb5ac1ca6aa5f6b0344291128ad90eeadca2425d76aff053a941abed59e56ba8a65406af765ea622615696b1a2a969abbe3e2a5f688b028a8899d1cc4e9d16ae356795ae5498a6a4596adf20d883a2988a8656166432318b9e99089664346adb5e8aad719daac711d8705aafc1829356abb5669566538876a1219eea1bd9e9d9eacb9e9ea6aa319d866e5d95613ab8a4aa5846a9f3a8aa3a1426a9794386098a5c67e46b89568a565b7084866e96daa41aa1ca823bda6e594ee53a385650312a8706940853da8ae2b68d4aa29a97c67e7638a328cb639b8e28ed98cec18a075a39a3ed8a328d4a339a92c65e7606a43084866e92362178859e1e248a1f59b9c6ca9bc898e9b951af36d867e1c1a48e4158a3246b6a2b19faa0b9a58a3297265bf19ca5be7016a0719b8182adca25a67069f78ada3520938a329a569f31aea3d1a79c9da1698e15999c83a1e7a66581adfb2738a069854e16a821861a85468e336f8db65e14c5305c8c51857caea0b68af6a38607b81ea0ae857861a864607ba79a09e184a079a79c626185a155a78e086380a0c9a71c75e24489ad33ecc5a33e699b2b78aea300a9c5a5eca6a2a569231e2812a87c68e78a883cd920c9be92068db41f8b32ad568d3a34a142348a149a34cd3634aa13d8eac41e1058ee927ada0227aa3a9984c986984688b03984860c3813a01d87c623f6127039831aa0b5fa783c9fa6100a1259e3c9829e3688306880759dac0e61efa769a16db1a27f80b69858ade2ba9cbe301a959a0dc49623aa679881c76a2eaa205865c2de0b58575784de128638922865650b25fa509a0bc7be01d5b1b02d9b1a6a864ab19ba4a9a02c82e208a7f32ce9cbd93cc21a0b784da2bea27d386c90229b90e9026cdb693c409702580020264c572318c561db8851382ce0a2548e19910cdb631f8ebe910a9319d8ca6e26f8b9e1daa4839208e19175c1a602c85d607f662b1b58dea06985d698a675b17ba7659d5d252495802102ac1a202a81f18eae64a8ea66df05c811e07b4c5302fa7b9308e6de9dd405736d89be3838d6ea708546015853d18ac6c6a57405736d8a7a24089be29b908a3858e0e1d48b620158b0e3958a7a2e882fe3fe90f63148c6e20f8c2218a90e99ccc21e9c6c17a08e66a320d883a56080f69a4c8e29a454ab23094a622988ca22b94b252a80f69a1ccb6205666736d8e56) (ReplayFast.packedGroup 6 0x216c85a2848865525e84e5258daa6ae872a3a954976918daa5256b23039830e1166b03890a9479f1a741a33ce92a26da4652568632e896e9918e4629076853204a631862c4e21956187839a18a338a185a10c4821cc641736d8182973456f1a4856e90564b3060a4b1a0ac30e0f1681b2a082329f0e4c2217671f566876a559664f9939ed999cc9be2769591993ddfa0729cc5933c31a15e64832d39cbd8edd6925ada6ee5d0637b0fda011896c4fa68f5b87548859a5d6497b25e8a6139dca8a8b08a6239d82e5691cb422d1894552ac9be274990146ae19691f4f631ef882d29ccd6a24b44ff278a899127c07a04e43230049166004832212784fe05388de2728a6a6e188de2728a6aa018d6a29c4f0b22ba9cd237c196ac1859a8f8a9a913fc49e0c880122378f228ed8a7e54882125488dbe691858213f95a6395a57e17891b646e817a53590ee252958e3858e1a2eaa6a255644ff13fa805237c0120c8849e0658dbe053859a8de849e16689da0c8814e3d888de3c24f63166819636f94aa92c4f0b1668196617a742896a9a9237c68e8ce449f0c88012237849e3c28f62459cf225974f6329a94e6459ab525424f0ba198011291c0ea04e469f0298139127c9ca29a814eac1910a44391128d48bbe8f7a51e16085aa3c2a80e05eab56127869e5f3a71eacc449f952969a1278a453c2c9ca053ab06444a3de947910a8d4a2b629a8f0a3d88666344ab729a586b25d94f639528f22ad24f0bac189ca05391128f7a51e160a861237c3220048f6253f8f0a237a80e54848df48c923629f814e084868a395a69646d8bbe05e894a5638a6e386892ea2e883a35a955a3c8a5d656088de1ed91a93d8c0120c88f623c8a3b7acc84fea10637bad0a4b13d8da523d8506b16e97d93d8cf62a1997593d8d06a36d84a606089da0538f62395a69646e90ee8f79a4616085ba13d85e238581da5a383760da8f227ee527720da69141ae8665f64f6319987533c8a9450c8c0121d48f62a50927a49d83213d8d06a1d48012a508f6168fe2cea0a565f1a5a9453d8cf6248d92323c8a5d668f95229bb95a53d8cf625975a3fa018e628de565f4d8936a0c854b73f5a8193d8e6ee3d8ab229d054af1668dbe43b902a890853e35a84aa143549f82aa0760fd9f953d8d47e51d83231248f2297582a668f8f6208e8e9e363a27e317a2ea32780e62c0832211654978b3a9e13c2cf0a56952576058baa5ac506b1d4801241aab025e59a4668f8f6216085e29938d6a5a397c2478cbaa29b876a920506b1d48012a1993164c48f2297582a623d9a3e3d8823a3a78d8e89f8c5e0298b022f1ab391d4d256004875241a89ca36f965e5298a6a2308a9a44490ee525910a8d48f22ac491e252b94b689ea4ce95f8e6e527549716085e2525565f27284a60a9a3b6a7388a623088ae498926699c963941ac9ca59784a60a9906aa7388a623088ae4859212554a6733c8823a89f873e29687c6a33506b36f911243b9a4641a8f61597eb9eac154ab35aa8051d4d25636f89ca29a80121d4965e12982a6ae294b63c8a4661cf949e1998e5652aa891478d1e24798cb2ad763b744490ee8eda24196cc766248a851597c18a16689ca29aa5b271ba2422e38d6a8b38f223a98c4e3128a9e4439112428a3de71aa9aa01e882622988de219885e248883a59765b329aa7c11d4c7528edcd6a3d8cf2268f8e991d4cdbe27287524618e0e1609a451d4c75212982a6ae2a9422728a6a3d85b8799c8f638ad852a9d0952929cca9e36f89ca44291128ad90ee383a5d2160a7426e194bd1d4c1961f48dbe2728a6a29cab06166910a443911240990a243ba3dea709c6e71aa51e2e3807a00984a60a988f68ed88262898a2e082820e1d9885643888ae1d48b620128f61525e5b252569e31e389459a1c8de9a1684f36aa309495d256004664f3c8a4398edc182ac1910a444a2b68f7a5ca0918666032873204e85828ed62d3260a2d1982c21a993647b1aca84d495e60aa7892563aa82a691e95de230ab91495e86649595f9982eb7a0a9a4660a989ca29a8a9ea05910a8ada60a91ec5ba91e660b98294e5ad5cdb6ad56b7ba788a6a69185ba178ab7a5e8950a3ef9699adec9ca29a8a9e442ab9aad469e3a19ab79a1be9e2831669b1a2a6993c2c6aa3c2a86dadeeb8e22b82a623d84a629aaba6ae8ab52ade9509ae9d5e61ed8f2208e873e296a8cdae8ca6a2728a9eae7d10aae6e2b6982c2a61298f2208e873e081a609ae3c8f60a9ab8dae4c9ca29a8a9a44490ee0a995fa36d8f2268fa47a3a6906b1609069ae3cf227ce6b8b3c2a8f9adee81691994e5ad9c666ad8c4921cf6b5f398a5e63b66b57ac386669325b871ac9b85ad2c58216a873612795b25a6916659d52573c29252495ab49ad4cf0a47c91f6ad2e806398a5d68decd8e8de8e9dad0cd6aacccf228f564e709c82168d063bb8eea4e5004c0126b493da4f487a708582761e9679b0858e5f09d82391eac17a98f4143)) (q (ReplayFast.packedGroup 6 0x99798752e6ce6e08786ca19483d69fd84ce13481f6944a6e6943a466048812604580222e6a262a8e8c661458b32a0a86092e6cda63a484e68e2a1852e4cdbe06089da1a3947a52da81e8ceaba604f90ee8f7854662c8e1638381de0b18d6e3fea2d612f44af2cca65d0bac0524f293c64ef93c206089da37c97faaeda622adc98ca3f58fda398abbe43ba3de40a90be00481d6077814e628977a36fab0271b854614f94ae35a8b922e88b9a01182fe12a84ae1828ea23fe85120ba90f63068c65628d3c24f2abbe0048e621b58deaad78eea3858c6a330896662888b29006bc3039830e121a2ea1166bbf398a5e73bca5e68e16bbb03a87c626ba69228165e33988ef2975a5e23a66bb701497fa4f293c2199ab561a0a496398977a0048dea3ba8c6a33098a220e88b2ad7a90e3138ea2aeccda6aebcd8e8e26b5f3988dea3ba8cc26288c6a92580124f293c22e896d20c285be15a84ca8e282eaad7650319384769406bab1ae8461ae9cdb606089daa8291863ed8e0e0758d6a053a89a3a86a0b8ada352a824e473bc8e45ae8cda23188ea1ae7c30a1218451ae6c8e220550f339590f2701645356786d6121a451ae3c052ae36b93894831602880ea1f18075ae3e6226326b8b02e882dad7c48622c883a316ab5ea43ccf6430915e259a90daded0be4366b5f2e38b9e0f180ba61d6b57ad597fa19f985dad5c66e1a298c9ad4c6765d66b4b54f866e5486b432b68ae63016a9f0b6aa1da85cae62be8deea71615f0b5a15d2b7cade2ba8c01a41cada2b98c01014c052a3ec29e9aee34291a8a36929e4361798d2e929654305ca75928dc172179829e8d0821a90da78e069a19628d65072b78aea0b582d230083c1850c9be934595b2288d1a22554970e98f6928dcd2e91f4053525805228d995a3c982ae89a89ee3328df2126a4c6941449b178849a0155dab2e7906971fe3523af595b12387ce28d8cca0ab8df289a8f26015878a2608aba1cf95d216085e21c388a61998c12a3e995a2408a6e9509c7e2e884728505c7f29f96a25b99daa5be595b37c8cca30489da656990e60496ea2e89069656c1822e79c7e9ae9959a3ee8063988da6a36ce9ea2de7363b666bb06089da29f8db641aa9069f4595b2e789da5cc995a021a6ba1a8a8b5950cb9e95068032e7a2071da9f2125ce3121e7897128dc48e28da20599ec76a547620737ca4261f395925578f2601587a217894da304a20576ac212395883a43ca69563dc08676a4a3701585e2160818227682ae29f8df290987ce3048f261c395d21e8a8fa99e8db616e8a36a00a206606979a63d8212395a57e20e8e1a46d4a3729f96b65ca971e5bc8212395890229b883a1e790e628d680361399069a9cbaa41a667b37c8c125d0992288199711e8ea221e44323395868a9a591b646e8bbe1e840570ab8f261d1405352586e608f8322252805216085e201594d61c38ba2548906a69495a541acdb6395868a962405712380551c3c21e39b906a1ca870ea00a3d5015c0520a9805641ac21e91984e269140575258052178858225286e608f832241a8db601596b22e88e1616e90ee52d9759015cdb606085e21608e561a2a69646d91ba47090ee40a8e162e8972601585ba5a3506b014949625286e608f832299ea54a41a985d99ec5e237c87121ac973e2e8973e3328c5a11ca67941ad06a08481821788582952973e2e885baa2c97da38591868ad9026095854603282f29a8c452989846141ac6661a0a54a41a667b850a8da85264db2b48ae230161533168d01834cc5a94e40531238051822e6ee53f40530a987321a5805252586e608f83220a987463be95a636d8732199958e29b894a29f95220848e569a591b646e90a22ef8e1a43ba6a25568b9e231876aa2e8e067b7c14e6e1cd6a308547ba07868e14f547338391868ada3529b1a5c9014c2a61cc869652586e608f83220a987463be87321999ede35aaae2014a7763a8816a3998e6a13682e651c9b86316a0e685a83e28215473a2c818293597da1668f67316a151014cd6a332894a3a28ad6a40ab32053aa16aa7850a2d28c669368c1a309832a0149b865d6a33a6174637238a679014e8b2060894a18d890235c8d6e9358212a2c947251e97da16680529a9a0d6186a0d1014c59a0608a7e8228cde71ba7d24618b6a8ad90263d98256151900601482fd822e08a0f8a16daccc23a143821a1364637a2c996a5f08e569a5859a46e90ee40a9c6e90785462e38ba264082f25c980ba0f242cf0b282ce18d66a78baa0517b7d4961b9823e0c882a61d18efa113894aab8a8b29a98a6e7b78e92acc93626e1a7629348c5a605814e08ea64e029a27daccca6ea2c8182316a4d6a2c94765f6859a934a0e6053847208ea64ea59973d7b7eb326e19eddacce8b2060a4d6ac097d99a9d96a612a6a65f06a1ba868509a40cade2bd8c658c2c17a8c25c1b277a3be9929c19a13c232298549705e9495691ce6e195864e28e87123a74ad72b5a901) (ReplayFast.packedGroup 6 0x1f5c7ce96d87d525cca6e2e7a8ba4348bbe259918a90747d71f5832208790de2a082aa1e2823a0538c5a39b8972166a5029978a6e27688c61daa66a69aa4c125cc32208782aa08e816a37c87d63328c5a39b8a3e2a09a1a008814e43781822768a7e25c8a6e990988236da4d235aa262892a50e5da868e0398b9a3dbaa965b08ba211ca17a838a53a04a842622c9be661b4f6f02884860c3a29e13d83c525ccc5a05389da61c98be2e788c636d8e1694e91864628f6e11c90a201e96ce25c830e0398992a06c98a01d47d71f58321997e50e5da65039439775706c5be0c2a9f1437c17a70647d71f5859a914a50e5df47d708782aa08e814e9cc81822768a7e914987a63498b636d8a6e1da87d624a8d6a43690de2efa26242a8f764628c4e0768e161fd8865198c5be1984973a06885a283a8710c8c32225c87ce997a8b63bd8e623a68e9e2d08cca94068b799785a606082aa9af878aa2d847646b68b7332823e37c98226148b9e1da9f227b38c1216f86e2aa89f05997c7ce997641b317a41a8e1665f169823e0aaa452606a6be1e2984e1da9f2e7b38ef6619867e92e9f065ad85be1b8497352b83230608a7e0c8a4525ffa6be5fd890227687ce0aaa5b65fa98062e788c61da8db648c88e625c97f1976cb462cc881d4f5d18642ca3110c8e5b60c853af39898a64eb93b297943234f5a6be06089da1f382aa914878a0c8a62262f988229b876a2e788c67c788e662b879e43481ca8c553d796d93d560fd39e4e5983e61e65b73bd8e623a68da63a78256940d146260a8b54f5e6be06089da29f8df21f382aa914878a0c8a62262f9882240876a2e788c648c9ece7c888e630498ae16f879ea38a7d1424d0924f3d0a230843234f393d663498b60c89879914cf1e90a5d8f169818236f8676560d3be416870551ccdea1b58ee94d9c5a62768db619f947148cdf1e8aa9f310c8c76a29b890208481822768a7e36d8321457cdea3b6505f239a9513f1c8e6741479b0f79fe1095cf0690a415f057805254f825694394fe06586761638dbe39b821e48c92361e695a697986ca940959d1e6c15e014953e095a50e53f81961638dbe39b821e29f947a52d91ae12a90d611a846e11d864e19594d6567843610e8fc608d90ee0498116417894a5638e162408b8e4398d461e6ab3a452955a1e79581417e68e36aaba2a784fc7919a732957814e252958e06c95593eecdbe1638e0d2e6cb32300462f11e8ba296d425705795220848052ad2953e197825653f858e0659d8d095c15e014953e548ab4a095923648c8e62979862e168a452535462f0958dea014815e54f9522ad2923648c8e62979959e11da66241791621b58eea31a8cc233e88b25604257014815e54f95225699c0647190664708fde46e902a46d90423958db6084ab4a08f865e18c83d218b94fe1b8858e06585461be82560bc846a032845118bc15e548805254f95a670191b60849042395ab4a19786320f4862e12a91c641991c23f78db648c92368c6a492192870205f858216880ca11a8476535959e0c2a9fa15d845a3788c9d0bac83a386415f0ba81e60579a1a39b821e183915e16981820148df24d9a5121b2864e12a8fba36f86764ef853e3f590a640b90269728fc64618a1a28b9622890814e35aa262313a89a2188b9a24899613eec6ca39b821e19483d619384ce9448a3e68689da37c97d23168b9a053817a13ca9aa5f080228988fba29b8c662ef8b322d1a8ba99797952e6ce6e0878a3e2e65367060a8b24d7a90e4d9a5da4ef94b611d9979a43d35ea2c85a606091ae1c197da4ef9059976d35ea2c85a606093664ef8fd641690a652da5ca1bf8a1a28b83fe11b8862217973e1d9a5daa3c9919976c7e61faa0254efc5a643ba3de40a9c6e8909622670853e1518d5e04f93bd4d9d35ea2c85a606089da5f6aa0aa97aba64618fb642783fe5f08e0e5888a6e248886228b8a2a080535f19f86765f6415f0ba915e86185a601498a28cea18616981822768a7e52b975a4d9935e6158dbe11da48e1c1820e415905a8ad902643ba3de0948546385a41e58899c201083523df815d8cece622768ef28e18e9a36b8d6a38391868adab724da9362aef618719bab51628c5a606089daad5a8b2a92975a617aa0a51ea81e8ce91863ed813e1518e0e38599c235793bd60fe5da978515f0ba805294381824f18e621b5a6b237a8eea31a8cc245794af169aa49457c5a6276985660f8476316883a22c8cfaa43915a45a915e2e890b23f190ee5ac887a16f830a1218966acf53c71698182ad5aa4a6178db692e91aea8296b211a91863ed85be0c2ab3d4efc4be8b682c543dc3421c142eb06080520ba858216a859a5b4977a014a50e5fe830a4f293c2ae386d637a8c1b89485792e4eb9200842eb06080520ba860e39ba50e5de8b92632a5120048e6e08786ca19483d69fd84ce316a51207d93ca4f089da37c8b9a053817a13ca9aa62c80228988fba29b8c662efa8ba2d18b32))) (q (q (ReplayFast.packedGroup 5 0x43cd57e1da878a7cb50b7561959220e879e29b876a21e99be42d8c4e2efa6fe3a550931f3832243c9092559955236d867e22c8c7e3af91be47190be419a40225aa6225449b02ab150930c890f20aa87ce2e788c69af90922318b9e274923216893d670d951a547879e8c4876a9555c372318b9e274a666701a62255f91ba25a876aa1253d71e2aab9434c47633e5093919814e424858e94394f653e879e43450932318b9e274909225c957e11d809948ccb9e2749232424c8c62e789d2566958a9c78a6e25ca7621e787fa0538d6a424523336d906a90793d654650f3914958656b90f28ada352701a44e549a50e54050f391487ce55788aa20e89d20aa909e433a6be5648a6e1daa8ba21489260538c4e35aa7753f1cd6a38147db0c887ce0aa8fc6239a63a43c87da1639b022e788c648c876a94394f943cc32298e82aa2398ab225f95d23bd8fc61f39c3619b90f27c280f6227842611d9ea143cd0f270dd5125478b9e231a6416c0c58e6bbe50e53b47db0aaa466053832298e95d23bd87ce3f19c361f68b9e23189725668db63dbcc5a11da5391f6c2aa919814e0878e6e28f832298e88e691495d23bd9b021f38fc670d8df2555956629b8db619fa4d235a8ea2966816a89280ea6f98b9a31a8f6e3afa4c61f650f30848a7e2319556559890229b90f220d9aed98ec2aa2398ab225f95d23bd87ce3f19c36914955e56495ae29b876a36d867ea459526919814e24a90ce8d48ebe31aa639a45e4521f3955e3f1959229b89025748ef656b923a0aa88e62ac89766c09c3629f821270190f246d88362ef905ea2e814e6ada27eab7690f014815e0c887ce0aaa45254b95422e788c6a4395363f188e69909539a43c7ce54ba45255088c62e782aa20e879ea43954a3988ef69088c5a260a916430690f1f3952e1e7883a2318b9e31f8c5a43066030538515462c9264368bbe8a4918a98055cf5738e0da2dce7a194a8733118849a12d0961fe66431da92313f1c2aa3f147d72e39c6d0c8c7d60c89d8f39e821e28f8a82686a5e6aa150fb2e79c6d437cf061b2a8491f5c7ce1f5500f1d7900d1f5c3221f585a60878182276997243e83221f5821e43785a618381823168476a1c814e588a3de4168706763866692faada99097cda1cc2aa08e50fb0c887d6169821e06089da43e9973a8a82aa91150fb08790de06089da0aaa45208e992265c814e29b90f999ad3be52d617b1f890e543ed0fa5885a6b39b86520f58c65) (ReplayFast.packedGroup 3 0x865a27e225936a500943e19799ed5fec29a5139452170a60a91f81ed51dc29a08f947e51d996a64681728d0a46a1da878a086a47ead5985e07b865e17086e286353d705780524f093ca632829a94998b226f81728d0a46a9d681f6294821a91f97fa5b481ee942a792984858226b906a27f8baa61d52331b89f1943ccda63638b01430ce6247c91f697950b7313a261424c9d229b876a2498e021fe47db35a8e09057c052057a90e1f683221f382aa91490923988ef6908a9da2ae898226c88a63b68c6a42d92124858e623a68e9e2d0abad42dd0b62e790f220e879e95690c1)) (q (ReplayFast.packedGroup 2 0x27a855495c15e0a6a466014a52651d867e52a823e37c98ca1b8a75a1e2984a65a981649596b21daa1da11ba1ea304a2e23478d3a7e9596b19f8db670191ba43b8e0e35a865e784584b52a9902612a6a65c958cb057829a91981a65fea342170a3fe1e28a5a9b781ee9e3897e0278102) (ReplayFast.packedGroup 0 0x12570578172057829a495947716085a207ba7664af92ba)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14311925762056),(3,5522757997423781415),(4,8459658733853248),(20,13279124560415),(21,30249676976),(25,15833180768905),(37,18151616032777),(38,600858610633168710823984),(42,7613658501032071),(56,81543),(62,13353363514511),(75,114340),(76,4620181838520992393),(80,6838846671109781),(82,12252775786643),(87,10461626014239),(91,14663329327750),(106,26080788119),(108,11968745252885012),(115,24265498044424),(120,67236539),(121,114241),(123,12665898739848),(125,114368),(128,2292129221326943254),(136,23932512403),(145,19657937923086),(146,19662099985430),(147,19662099985422),(148,19662099983374),(149,66970337),(151,11016497343630),(152,17548070436506),(153,13078217176206),(154,25952075406),(155,13078081645710),(161,25953123993),(174,59081369),(176,20079519484420),(177,39487557129),(179,11056284949038618),(185,61437099),(186,7516303142908893722),(187,59855013),(189,20210784423430),(190,7081983121665035268),(191,20217226874374),(192,10351222039006726),(193,20217230544390),(200,4060005525695512089),(201,15829951401606),(229,31733932196),(231,31320526473),(246,32274502889),(275,51217080),(294,59081385),(295,14317315496969),(299,1182781783331901065475207),(300,9059251231756456),(301,21043475934259),(302,21043474884114),(303,21043475932690),(309,4151347050742367386),(310,16655125669522),(319,8494098757800584),(330,4475093415652895),(331,21035958691349),(333,10911423485731878),(334,4186036773160776233),(338,4584470389673017536),(341,17692763441300),(343,8598275198378148),(346,13081444705446),(347,13288006053536),(351,15352405205029),(373,14868013203609),(392,3810949247288091113011),(394,25140739726),(395,2183722528392892959),(397,14251955667080),(399,203625),(401,25550480554),(402,8743226719758),(408,16930540704391),(423,7332185673636999),(431,49114783),(438,34291180215),(451,50689721),(453,4582425771278421662),(468,63275710),(479,11406618723912196),(480,11406619797654020),(481,22280833894933),(482,55677125),(483,59871429),(484,30657319109),(485,12668050425991),(486,17614213505579),(488,34415415493),(489,50939039),(490,55935647),(492,13693740617076230),(499,115401),(501,25869827730969),(502,25871438368824),(507,27952979976),(514,1173420042735280538865814),(515,8812546828612751),(517,16383207117454),(518,31328406153),(521,15970888681608),(524,20287294825000),(530,61447371),(534,22829382801988),(542,11759150178276422),(543,11757088458443790),(544,11759150178276366),(545,11759150178274318),(547,11759152459977801),(548,16383207118022),(549,14321487285390),(550,16383207117966),(551,16383207115918),(552,16383071587470),(566,30253355680),(567,2183160402529759764),(571,63292105),(585,11970670340647492),(586,11969020535539732),(587,11970669802986004),(588,1587452352362197524),(589,64326293),(590,32808217284),(591,29046966420),(592,127701),(593,32805062804),(594,15421656855129),(598,16299557428813),(599,406296248375771725625743130138),(600,26267917777943),(604,572450173730640034557972),(606,17209049584794),(634,55939225),(642,7611458537465992),(653,50687641),(654,31860293291),(655,33603536538),(656,29976777892),(657,7332597990494343),(668,11979534615484948),(677,24204447889481),(678,24202299093072),(679,47270115416),(680,47270115408),(681,47270113360),(683,34418831568),(684,30255718560),(685,32405565600),(686,34418827424),(690,7011619336587609122),(693,63824109),(695,17074703667363),(705,29976774816),(733,8213862748890262),(737,26757124263),(740,7296521207104658),(742,8742248823246024),(750,12674635349135400),(751,213845),(762,4494257382739767465),(772,17074703667368),(773,9059457384681640),(774,4438380882962500770),(776,3066560669154484984388),(781,16455554409626),(786,62236869),(788,27022147737),(789,5984763092229461065),(805,52529829),(807,8531211577296034),(830,12955629014522416),(836,8465531026969),(843,26223145113),(844,34284585113),(854,8812411137664154),(857,17212950832818),(887,34289608370),(889,17626477220583),(898,25854794059832),(900,13237654558633497),(902,7516303142908367898),(909,17625670340792),(913,34288793271),(918,47270109257),(919,41759892),(924,4602519352599741602),(925,17551701137050),(940,26267917806702),(941,26267917806654),(942,26267917802558),(943,26267916753982),(944,3525620247302143507471),(950,17626477227246),(951,17626477227198),(952,17626477223102),(953,17626476174526),(954,17557085609150),(962,24202298039885),(963,34284602015),(972,65389249),(975,185137),(976,8670639898856598),(977,207685),(978,5840788570236004868),(979,16318115456154),(980,7172055114212445188),(981,204595),(982,276136600307031751799606276),(983,2111702527254995972),(984,8177645701632135),(985,2180036724539201451576),(986,64311461),(987,572496741619840274694712),(988,4476028846138249758),(989,221977),(991,205858009185581936409055750),(992,203529),(994,207625),(996,199439),(999,207631),(1000,8175443316396680),(1001,201493),(1002,204565),(1003,20217230544935),(1006,13237654554444343),(1007,4263987179180569),(1009,13246176448532568),(1010,12426138184068104),(1011,572367162677381124079130),(1015,219935),(1016,221983),(1018,201509),(1021,151305),(1026,217897),(1027,27030013074),(1030,6489412817049899047),(1031,8777846443307177),(1032,151333),(1033,211767),(1034,215863),(1038,204601),(1039,211771),(1040,213819),(1041,1173568190860883410458),(1042,4349789523480235663),(1043,199463),(1044,7444245549811274778),(1047,30253356167),(1049,222017),(1050,2292093078379196447),(1052,201541),(1053,203589),(1055,8742248823245992),(1056,208709),(1057,7498148007314492438),(1058,7732335187937758230),(1060,1608632052942166926068793),(1061,215881),(1062,193345),(1064,213837),(1066,217933),(1067,2217904611379285953678),(1068,211791),(1069,64058989),(1071,217935),(1072,8988600744045592),(1074,208721),(1076,12955629014522433),(1077,215893),(1079,34288812731),(1080,7444104811786046486),(1081,7588219999861902358),(1082,7516303143849202714),(1083,215929),(1084,16867739141282),(1085,5766898775354527241),(1086,13237654147853849),(1087,199535),(1088,208745),(1089,208751),(1094,34426711227),(1095,4494115958587740834),(1097,201589),(1098,8174891275718697),(1099,6767926818665001),(1100,204661),(1103,193305),(1105,67224280),(1106,16593392077966),(1107,4476743355233847),(1108,15594727956),(1109,13356317098137),(1111,17626477223095),(1112,217969),(1113,63275707),(1116,6838846670838918),(1117,191301),(1118,22349563349076),(1120,4124416848988676),(1122,572478132323968186618436),(1123,11300861594058266),(1124,11300861057187350),(1128,3753832774570688142),(1129,17143547130018),(1130,2272450800897817650313),(1131,2292090394021740054),(1132,3085761198471216114702),(1144,2183829458319077417),(1164,2365765666861964409918),(1173,2346778767829616591391),(1181,27835833419),(1239,4583551040603061791),(1241,4476745898278425),(1259,8986196894063680),(1263,1989234445294856774103574),(1265,615193900700950688210107929),(1267,3850547292287140928068),(1269,4583546848718127135),(1276,14183106921041),(1308,34291178679),(1309,2068923033412664590905),(1310,2291984222296489494),(1317,32929827465),(1319,17615853013034),(1322,7895894752280665),(1323,8323796319769),(1325,56404766239),(1376,293117888229838530828841494),(1395,1118157802926763438128),(1396,67224271),(1407,6768202503454263),(1412,4582214042785185310),(1414,17557086397166),(1416,9859947972275220),(1417,8951425934359621),(1431,34423014075),(1471,15349992996929),(1534,4042696949245198420),(1551,4602024085797507136),(1573,7472512969771584),(1576,615193900700915503838019097),(1578,66974361),(1585,4511951612099257498),(1597,4619858152578634265),(1612,16520375747153),(1622,9058972856847502),(1628,544745036816036653218673174),(1633,1750392832935080982),(1635,17205014651546),(1637,4601497422166322841),(1639,17140997254809),(1642,33476151444),(1644,7859602274427465),(1645,33604335282),(1646,10384342939601924),(1648,9859947972275208),(1654,61170341),(1655,34425106073),(1656,17143550808771),(1658,32399263385),(1660,27970078361),(1661,7434744929869),(1662,33612727967),(1663,66946719),(1664,55937177),(1667,8777497744032337),(1668,29851489467),(1670,58295995),(1672,17552508808857),(1676,67229883),(1678,9023511720973984),(1679,32805046932),(1681,13288006313114),(1684,130753),(1688,4494077330584849544),(1690,8460566468851354),(1693,19669758524954),(1694,6891571704803900954),(1698,6891571704803114522),(1702,8989156282303138),(1704,15969947562632),(1706,4476030499710358112),(1707,2183901962205174328),(1709,65880212),(1710,61975200),(1713,4313617168253145736),(1715,30648126089),(1716,98975),(1718,97439),(1720,55936665),(1721,17074701570755),(1723,7049745379912728),(1725,12871251077267),(1730,33468268697),(1734,17069459198105),(1736,6697698744894013),(1738,34410426528),(1743,2291811122908271675),(1745,15421668110873),(1747,4583551945507108383),(1749,17556937978518),(1750,9059457927859368),(1752,67236588),(1753,50691256),(1754,11758256690336270),(1757,65394881),(1759,56732355),(1760,7778342313549),(1761,3065047035336919652932),(1763,15347163402375),(1766,12427863171047472),(1772,1829728308368055542926),(1774,15349993005121),(1775,2039434103625912880),(1778,34418286756),(1780,41759380),(1785,4294759445663655054),(1786,34289608379),(1788,67218107),(1793,26267917517371),(1796,67224217),(1798,49114793),(1801,6677218756628),(1804,66942647),(1813,4123454769736201),(1818,19257708261896),(1819,25854790888985),(1823,28398220532798),(1825,896254645896069791254),(1826,8741145934869076),(1829,4582211968718093848),(1833,28641167508),(1839,59877573),(1848,31721543205),(1850,17626474052795),(1854,7984500744212),(1857,30254932128),(1858,15420035998287),(1873,25140739737),(1876,3429220652639612447),(1877,4185825808144715817),(1886,196417),(1887,60640914),(1888,2291115287920153),(1891,66962107),(1894,1118157803548869435448),(1895,65389209),(1898,1173551972791377227807),(1975,3065045942901786576917),(2010,6777679135239344696),(2024,16243344099390),(2025,8317004495751216),(2041,185127),(2057,8329029759496),(2061,63036099),(2074,8315629300930608),(2078,8316592448919611),(2082,2069319313549026934296),(2100,572496741619840274690096),(2121,13837216059527),(2128,2183901959383445524),(2132,12955628209216048),(2135,8953350880052878),(2142,1989206542013702309424137),(2145,4041782079179226655),(2146,8808968439280789),(2149,16929735394966),(2177,4186247600226474569),(2181,2254761506879107541584),(2185,1750639122732821512),(2186,19670830431770),(2187,25543392918),(2188,92324437),(2189,33204556441),(2190,19662508932634),(2191,49102489),(2192,25854794034713),(2193,17548607307414),(2194,63036135),(2195,8742592823282888),(2196,26086294679),(2197,17135753573000),(2198,28636957332),(2199,8812542527616143),(2200,64084155),(2201,21516594318),(2202,30255710880),(2203,4042275287327608890),(2204,7050021211508794),(2205,11687544483519044),(2206,2093089445217868361),(2207,26080786054),(2208,8847113526539938),(2209,33483506336),(2210,4439367835568378503),(2211,59085472),(2212,217929),(2213,2292093075291398175),(2214,1750639122602799624),(2215,1173364647401716808240264),(2216,28505887397),(2217,2180902467831573027401),(2218,31328407749),(2219,6415121025106489),(2220,8742249091680456),(2221,211743),(2222,10351220562611727),(2223,8777776389260450),(2224,53310635),(2225,51728549),(2226,199475),(2227,32805065364),(2228,14937676148390),(2229,201523),(2230,157479),(2231,17135753573012),(2232,61165733),(2233,5588619561984085017),(2234,62223531),(2235,55675557),(2236,34290893499),(2237,28506688165),(2238,33469329049),(2239,14539889437064730),(2240,191337),(2241,15283958404762),(2242,64072376),(2243,17209720669850),(2244,11760322838567497),(2245,850138314648433494024),(2246,19662509981206),(2247,34418831520),(2248,65389216),(2249,13353361943174),(2250,4476807771353143),(2251,2292129221737740344),(2252,34290918075),(2253,4367592539003115170),(2254,617692327716110756258790937),(2255,28630398105),(2256,42022041),(2257,108053077),(2258,42021909),(2259,26267917779511),(2260,211839),(2261,196449),(2262,17618139181216),(2263,9024343485289144),(2264,3418733988575288),(2265,6777679272678298168),(2266,2292127782252592666),(2267,50687647),(2268,181023),(2269,8773574548860052),(2270,9023439091300913),(2271,13237654560985625),(2272,25550483114),(2273,66972913),(2274,8988677133927586),(2275,13081444705449),(2276,93855),(2277,19662509981209),(2278,2365785726085294556322),(2279,62773993),(2280,34425122999),(2281,8777707397680824),(2282,17557085577895),(2283,220001),(2284,66940575),(2285,2347066509826119979039),(2286,13838695612057),(2287,32805857940),(2288,17556546614943),(2289,66945719),(2290,34276195990),(2291,28102444191),(2292,13081847623334),(2293,67233979),(2294,8777913827689634),(2295,215833),(2296,181017),(2297,1550017217509077280918549),(2298,4265087366884905),(2299,28639315097),(2300,2273153362441838865557),(2301,3753902033447459401),(2302,794378681293528072917889544),(2304,11759150178277958),(2305,67234035),(2306,17618138394272),(2307,59076255),(2308,17212542391450),(2309,4476740120624665),(2310,4602167370757731382),(2311,13237654829437496),(2312,34284613792),(2313,63292097),(2314,67232481),(2315,34426711278),(2316,17618136285337),(2317,50672264),(2318,67237077),(2319,66945723),(2320,1173551972242431441934),(2321,7427572280066060822),(2322,64072345),(2323,26289259703839),(2324,123617),(2325,32946379498),(2326,8989020060222626),(2327,7444104398663094806),(2328,13483945434059320),(2329,49102996),(2330,49103001),(2331,1990083537928036261335608),(2332,32931922074),(2333,34408854176),(2334,17626476176065),(2335,13353361941641),(2336,64334021),(2337,59076249),(2338,26328300025904),(2339,1173121188927124502),(2340,4476739051877944),(2341,66970302),(2342,14317315494023),(2343,6633563740597948976),(2344,110805),(2345,13287871297177),(2346,8949358678801979),(2347,66974398),(2348,2183901954537435668),(2349,17618139967136),(2350,4476739046882841),(2351,49903287),(2352,17209720648779),(2353,3608801138037805592),(2354,32397163704),(2355,8668436978543751),(2357,8743226719766),(2358,17074704208552),(2359,28321164849200),(2360,17617729389105),(2361,81561),(2362,2365677428242525553826),(2363,17625670316183),(2364,12806297302662),(2365,63292063),(2366,3418733988048944),(2367,65383060),(2368,7472306143133750),(2369,4476028848290484899),(2370,13696690890888),(2371,95927),(2372,66970299),(2373,16588413672584),(2374,17694524039913),(2375,9857679023157780),(2376,15489707359886),(2377,109209),(2378,3027142627610009571910),(2379,11263474171408432),(2380,32797451427),(2381,11266773109730857),(2383,5912387943879447048),(2384,44384409),(2385,11267322865541161),(2386,66945726),(2387,13237652943826967),(2388,34418802329),(2391,8493269954936974),(2392,13237652943826473),(2393,38545961040),(2394,17626477224655),(2395,17625667169945),(2396,34425131161),(2397,49888921),(2398,4476810993090074),(2399,51304494647),(2400,66974449),(2401,2183901753897938985),(2402,1173570270730616077368),(2403,66970271),(2404,24202299088921),(2405,8531211309384866),(2406,13353363780742),(2407,13080367549551),(2408,1211226662799667695289506),(2409,64084123),(2410,17279518606498),(2411,28321164851248),(2412,347185136688444667903617282582),(2413,130785),(2414,3886938240187750953494),(2415,4476739051614256),(2416,17625670856888),(2417,5912388563428479496),(2418,19662099985433),(2419,4265427729658390),(2420,13237654554439209),(2421,67232485),(2422,8354461990884038),(2423,14663329333382),(2424,17556547404962),(2425,17557084275874),(2426,4602308384607536290),(2427,17143552902306),(2428,95903),(2429,3418732770896904),(2430,34280152774),(2431,33474581161),(2432,32797444117),(2433,4265433113072184),(2434,48048275),(2435,9024337433161890),(2436,6836922255486600),(2437,7613177733124230),(2438,19662106279450),(2439,10351428197436934),(2440,8743629372950),(2441,62747819),(2442,34273579673),(2443,8386961865790094),(2444,61182149),(2445,1951427610150745147714569),(2447,50675348),(2449,4472477094523926),(2450,64327877),(2451,4257882987718301721),(2452,4494186185598529672),(2453,29167271566),(2454,66974367),(2455,7050093674922038),(2456,11266773109732920),(2457,1173551972242431447611),(2458,307639654057564713615372822),(2459,51430864984),(2460,8458838263259225),(2461,65644741),(2462,1958710903261749343256),(2463,65389264),(2464,290681581417453893118873634),(2465,32400839310),(2466,9023997737010338),(2467,109257),(2468,27836125838),(2469,26267917808190),(2470,26267917514271),(2471,13081841052814),(2472,13081711299726),(2474,26267917808238),(2475,34418830032),(2476,66970295),(2477,66962103),(2478,50675865),(2479,115413),(2480,55465242143),(2481,26267916729371),(2482,26267916753995),(2483,7570523912920931910),(2484,8668024523800214),(2485,13449173917819471),(2486,13237654554439703),(2487,28099821721),(2488,9024411394483354),(2489,17626474593467),(2490,34425131192),(2491,17061146143),(2492,17624456602811),(2493,8177644761352201),(2494,9857681042977288),(2496,7587163504610150408),(2497,12597180839062),(2498,24603868826),(2499,48054431),(2500,1173570164624520418374),(2501,16589365548230),(2502,55918746),(2504,19670831480345),(2505,2291809883942845495),(2506,17005708940430),(2507,8668024523787839),(2508,55932576),(2509,32275028708),(2510,8989158978454690),(2511,19662107340319),(2512,38401764895),(2513,65596013),(2514,11759152459979334),(2515,181071),(2516,67204725),(2517,6414433028434974),(2518,22724817556),(2519,66974446),(2521,12667108536980),(2522,13835337011335),(2523,32400837774),(2524,13237650792410665),(2525,32811073684),(2526,4257882984089442409),(2527,14251012465807),(2528,6677217972756),(2529,11759150178277961),(2530,32939020485),(2531,16998448837268),(2532,16995225774216),(2533,17213353486002),(2534,81556),(2535,57604880464),(2536,3885223458281327989316),(2537,16383207118025),(2538,136759415795932383955258836751782470),(2539,8706511870202504),(2540,17556546616507),(2541,32408703173),(2542,11635106588808),(2543,57604880472),(2544,1570135521917720467644493),(2545,193311),(2546,6903672856501586966),(2547,3534842632115397881366),(2548,572496579138410235064342),(2549,62230725),(2550,9024343216844969),(2551,4618172045046598153),(2552,17618138394288),(2553,437583886957012145032891756057),(2554,17211460253338),(2555,17557085593278),(2556,61188293),(2557,34275423922),(2558,8986265361927310),(2559,4367909821669803170),(2560,2143358772487946279497),(2561,66971841),(2562,7614420870335624),(2563,50689719),(2564,4367733621030212258),(2565,8740416812575),(2566,7435330113835143),(2567,41775033887),(2568,6677213244959),(2569,16999253881998),(2570,8174891678371975),(2571,7083486392946823),(2572,4530390976820761250),(2573,32400818312),(2574,75285077),(2575,47270111824),(2576,13288408699552),(2577,98878037),(2579,17209720673429),(2580,61186757),(2581,26080788614),(2582,2291727193704348332692),(2583,28963814796825),(2584,1958963670819870648392),(2585,63275703),(2586,16455826000049),(2587,2254762350482360162346),(2588,54105771),(2589,67228389),(2590,2236260473187077018274),(2591,5857004023020260356),(2592,6977933679333511),(2593,73712213),(2594,4331350708243737735),(2595,9024343216869048),(2596,1173570163732780195902),(2597,1750497354997329439),(2598,32811362964),(2599,9020689774580233),(2600,34418823840),(2601,8743639346719),(2602,8738252460667415),(2603,14820949679419924),(2604,8952248132759136),(2605,8986198390961818),(2607,9857679029449236),(2608,1173569424516829969463),(2609,17615852960293),(2610,12427517419887178),(2611,34556193428),(2612,8493819694731312),(2613,15420046226005),(2614,9024756340351204),(2615,11970671011736084),(2616,8950049109503552),(2617,4186813103561855624),(2618,47276933720),(2619,31719973413),(2620,32399263913),(2621,8988945424144015),(2622,98969),(2623,8812203231255706),(2624,63036067),(2625,17074703667395),(2626,9020689769339465),(2628,9023163679957577),(2630,29175922847),(2631,34418826912),(2632,4186813308761841732),(2633,13449173378833982),(2634,17626474059454),(2635,25550480538),(2636,11759150178277902),(2637,185097),(2638,12706511497464836),(2639,529875341137308364835844),(2640,50689684),(2641,50615578143),(2642,42024596),(2643,34410429609),(2644,27971654791),(2645,3418733584072218),(2646,15969947823752),(2647,13081841319566),(2648,4348942689069243528),(2649,13354303829641),(2650,1173497366922792039967),(2651,50675350),(2652,600867924394477550083646),(2653,1034912775658805414404),(2654,24204447881801),(2655,47270115353),(2656,13354303825033),(2657,26080781455),(2658,4277481785309874312),(2659,8742248554809544),(2660,8177439543233672),(2661,62233803),(2662,4476028847214904968),(2663,8388202041261710),(2664,14820951573434936),(2665,11760047558270534),(2666,9859946764315668),(2667,3885168639929296392726),(2668,27430351021060),(2669,9023791847809200),(2670,9023791707545769),(2671,2183725627356782640),(2672,10915271776421398),(2673,16934844335766),(2674,24204447887437),(2675,24202298040397),(2676,4349895415897081480),(2677,47276409436),(2678,34418829984),(2679,8177644761352353),(2681,13237654827074073),(2682,8459670165489233),(2683,62214309),(2684,25147043494),(2685,14539889302846990),(2687,67239660),(2688,6203733590430247),(2689,4261783715721736),(2690,14539889302847001),(2691,27836124337),(2692,34423818917),(2693,4584398230452530326),(2694,8601641915870372),(2695,15966585571432),(2696,67226309),(2697,8742248285587529),(2698,14539889303633433),(2699,189281),(2700,4295746323652600430),(2701,32274502821),(2702,32274470565),(2703,3898195490201744020),(2704,2291046163693078),(2705,6903391588219657802),(2706,4474699529753),(2707,24202299088457),(2708,65383108),(2709,50675354),(2710,14183085425233),(2712,14588160026700),(2713,11758256689549838),(2714,33484812481),(2715,11439874102266884),(2716,17692765804197),(2717,14321487269511),(2718,5318195439232651304),(2719,1034912775658805415430),(2720,156425),(2722,4494221992884798626),(2723,55323175504),(2724,20217629527567),(2726,20218434833926),(2727,15966583998056),(2728,4582214038490218015),(2729,2346093090933624557599),(2730,2346201817734237156392),(2731,20218434833935),(2732,6489131755068493864),(2733,6489096157701104168),(2735,8743226719769),(2736,10351222039006729),(2737,22005416229944),(2738,2346201814835402665503),(2739,20218434833929),(2740,8740414977567),(2741,11266773108157983),(2744,50688183),(2745,25579782195251),(2746,3826102565609973824),(2747,37740656665),(2748,20149715357199),(2749,7614420870303879),(2750,16792292507796),(2751,1995876090983292938376),(2752,4265288415329817),(2753,47270107673),(2754,8809174870084250),(2755,6885976767811042841),(2756,55939256),(2757,8989226888176794),(2758,15829951401609),(2759,61164169),(2760,16378902434439),(2761,1774244521490580794399),(2762,16036109831814),(2763,2346201817042747686455),(2764,4404040660925628564),(2765,13288408694921),(2766,16317709128328),(2768,17074703664808),(2769,16448426692230),(2771,34425369253),(2774,18224093612548),(2776,17624583208096),(2777,17624583192639),(2778,4263986241247817),(2779,47270108745),(2780,19662107328025),(2781,4041146774346580008),(2782,174927),(2783,4582425771282611353),(2784,8389986464915598),(2785,25009398918),(2786,8177645701663913),(2789,25009410213),(2790,31998186126),(2791,13081307075214),(2794,8386755707358350),(2796,17556412662946),(2798,307604981107531916165458766983),(2799,34288796834),(2800,16387093910151)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35665,get4 s35665 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35665 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5396a9748191fe08e8206086a23a00894e6aa1c0a6849c1ba849693322f8a662728182444a3de077a51e44290b29d2a932259804a033a5863df4f6f2378f6e94285a6272a9e1a97ea2272f69e39cca466053a51e3eda3de8ad9112a5fab0688c8a1a650a23a70c97a5a48d7568449839a16d47211daa5d3dbe50a16981822729aba52ba85a4e1938e614a23297d911201ea3de947814e3db823aa489765a16dabaa16ab0688c9829a16e85a1698182272910a44491168ada3de458a51e077814e01e823a081a23aa788476272a51e053823a29681820818246032a692077807a3989abaaa588caaa197566e09751aa5d3524d3a9225d36a8751caa5f31a8cf9a78d37a4dc975ea48e27e894a125a16c8f694285a6272a662a92849f6ae985288c910a444a2b68f7a51e053823a081849612766633bc8e623a69ee27c08e9e13e8c5e79282e60fa9e89237c8dea9d57fb199866e3ba8cc2a1648dfa48a9e2237955e9989212485a7320879556966954e299a23211d88ca316910ea6f99f64288c6a554885e03a87c65fe6663544821219b9aba5558a6688ca816463910a559a2b68c6a74205f94ee998858294ba915237c5a6a9788de88c91128f7a3ef8fba51d237ea5e942a732919990e05398da70c88de5e46a5f1698182a97a2324429112445a2b68f791628c6a51e606934a4d0814e08e8206086847688e980a008974a2328c5a06ea88a75e8d01a97c5a66aeaa4a6046923a78a922a97aa7701498dda97e232442a2b6299aa5ea9daa5e39b9212485a5e6559a8a66bb6a77544a742a0594ee9ac9565a97e232444a3de442a2b606085a6942a51e8c6814e919a9fb4d29342aef9821127c18212769e327289da55669236ae955664093fa4fda50aaef990da45c5a216994c56aec17a36aa89a6ae676f03da76da43c7723d668e70108f7da2ec05262468b726889822feab8943ed76e43e9891a25cdbe981688337c8c127d18b9e2ea96d5a18d5323ef96c5a16e85a23388b6610685b60388be6065957a1688ce22d9955a16d90622f98eda12e60a46ac5c206981ee9e391a961bd86e4e7802291f80ea1f1aa76a20683b02e8bfaa3c84a2a3967875daa7425fa677306097ee98898999d9c5be94b49732318971016c05a0086763274a7719c7c9daa8aa4459c0c02a0b066ffa3aa6959b6c676065a48d9a9cd7a8c08bb1990d0ee953a31998ee83aadc62db19786fd0bfc4be8b682fd2e5cb963d64f6f0608f6d127c24607780ca12765d311d8701956e7325646557053a8ad522c76a522a53b22aa78594bc30a37a86d615e650b272867e36d8182a8a8d12876d10a876820193ce4f26388baa5c264f32e88b9e5b864d31b2a7f5760c5a676061eb9c0911140bcdbe065853e40ba3ae3f7a1e98ffcfba461919a8ada3ae87ae23a876ca1a2a75d9b2729d99255c9569b6611333094715b0c8f6354518b23191893dbcdbe19d93bd247c6661c1415f272858ea254053057a526068891e3db815e27d82a2014a48691a97765fd8d322ad98be62da57e950a28e46e96ce305987243b89d29584c2304a9ea5305cb9ea18491f0578f6e27d82a22ac891e160a6dd247c0520688f6e057a4860a8a46a87aa3fe70489f62ac8f1e2478df21e281729508c168769fa2a38823e1b8a1123958eb646e90ee46d90a229b89be229906a3838d6a308876a5b09879844d7fe84497e9876c23e1b8978662098d26018682844c76a2e7a1d97e8c68eac956c32e896c1522eb7a70d41a387a815e3db89f60a88ab2704805208f8172921a46a1b8948a19fa75a08ea6de047812a07c81a293ca11213e8e927e861134aea775522e3fe87a8f6e057a486014823e0a8a46a1b8aaa20a8a46a05c89f62ac9c1237c88fa9d68c16047812a07c948a11da11283b8b9e1979d79522d48a523a6118ffc15e3db82a28a363ef053a46587ac15e3dba0d33bd9c11165d76a16596c1462ca6e1da8b9e4625e130a8a46975ed6a22e8981970dc9be29b89256c0e8b629859631ae830a122846152dd0ee52d57fb20d88a11b0cdea1b0a7b1495cb461e4518b27491893dbd2560578df23db97fa05c98b394980b60a6a7928e1a8595fec15e3db829a3145477680875a8fb4f6f05781723db544f11b86f93dbd8b2057829a51d815e94994aa0a6a46662ca3429d6821a5fe944e5c98d6a3db98165e596ee11b93d6426a5d13dbd1e23db57279198e629dd8e9a3bc8ad613692bba7b85113dbce624af92ba5a3a5e636f97362e788c63db544f52a8e62513945264097c25c9a5e62ea846e36f9962231a0d15fec29a8d0821a9d681a637a85c25fe81ee865aafaadda47e35a91e250058b3057805262c817202d89fe4f293c20a6aafd62cc052057817261d93ca4f08e620a68df2949a75a979878a62c96d20048c121da8baa2318472a48a12167bc1729d953d719ba52d495d2564f559bf11ea545495c15e495817202d89fe949829a37c996b942a75aa1698cb23da809612dc0675ea661) (ReplayFast.packedGroup 6 0x3088e469259699391c8de1f48e465cfa46627a814e5cca7825c44c2392596bd092d10a444a2b643ba54e09246db02687d237c91ea30486da2ea83067d18f3a27d8ab211b8c2147ac30691a91ea1b6809a08f86e265a8baa7c69f0e34e846e7a651eb02691ea0c154e3014994947ac5a2170a20546ac172982942646a500b9ef90613f3cdb69624db335a9725130cef239884c11b6c09a2ea87d237c86da36c83053f0c8ce3f38e5936ec6669fb4db31688baa1f48df23049ed67d185c205ca3420869ef25c984fa3a49e3e1009f3d1b6ce623bc9f46130cde63038c622cd8e950dfc05255e430747a83060df8a9201494c90dfcdf202687d247a88de30485a22ea9ed6182830694385a21f48df22378c129afa6790c1c306169818247a86da02689d20dfaa2a5358206911437f0c897110c1c5a6060809a1f48df247a88de30486da2748baa92e80869739ed6a8181de809896636e8db21828fc2402a2922009cc21f494e21309ec212d8f563ff846e0df80c200f8305538c8de61988c660d54d716981822748a7e36daa2a19f82024618fb69728a2238599c285e8fd547ac6da02687d237c91ea3ce8c127d18b9e2ea97425cda50a53651eb1b691ea16885a68ab94e25359aba7b394d147ac6da02691ea5ca62077b88baa7b58d3a11b9e915cad72a53894d66aea8a653494ba7b3ca66a05a50e52f572b2748baa4f593c62ea9aba919814e5ac846e8a556b3566a78255e53d76ae93d6569906a54853d74f58db641a8e16a11951d4f5d59a54aa232aa5a64244451eb1b6809a06089d247a93d65ac973e087a71d5ace50aa7853d706093d6942a6225ac53d7a9296bd47ac1822748baa92e8086973aa06077a0262598fc28a48802229849e47aa50e5f651eb274a4baa78449f127985d1b6c09a1b688de3bd87d237c8c127d187d22e78baa93c832253646db1b691ea4f59c328ab53d702687d237c8c126ae9c321e2860a7b39ed62e78baa93c876a5ca51eb39893d616085a2169a2ae47a91ee52fa85619b81baabf53d702686da4f555731b59f0d4f5d3d60149572535aa4a5ac557355c84f260b53d76ae87d237c8c12398878a4f5ab5ea9294da53494ca931a205ad7c7d237c8c125adab5e2e79f21ad7d6ae1da96a54f5c7d237c8c122eaa67a021a0264f5667b2ea87d21e29f2299e862e564876a55d667b99e95154f5cfbe0218a66a8193d51b6cdf21b6ab5716885a68ab91ea47b8dea97846db3bc8e627b886da1824c173bc9ee113cc086a81409b13ca54230584f227d8ab223988a68a388de34c8a9201489ea63698e25b8a4f263a98d611b89be1688099ad4df021bd84867ad66ff2729056418a3528eba6fd8faca668fa6b3f3fa82c1305cc1691a84f1305cdf213c98b23056aa31b89f1a65ac67eaa858b327f80b6949817265a53d727296aea48984e5d588be51c8aa631a8fcf3f391154aac17231498b1305c4f24f584f23059d7a37c823e4aa8f3a7c6ab7e7b852ab13c8c1612592a975ec66e19f98214aac4f208fab3ea9d9d7a4aa86e21979ee54aac5c27a4846e4aa5d7b05c934aa7ea84aa299749305cc164f5c58216892ab05ca3429d681ee08692aa4aba47d3f3d16233f4c1794981728d0a75a081ab3ea9d89ca9989d7a4f584761c18fce4638a6630553d764196f2299846e46393d575ed6a275e846e3f36b3f05c866e19d934aa129749237cf1e23e8ab913cc8de13ca28e2a4a33b014954d237c4f223785a6060821e9c7a28e2a4805276398e9237c4f2169a28e2a48052a9298091a7cbfa3ce44f323784f21a758a30d0aacd4d8c47611b97351a7c69e23793624f1c05255c536316981820149362ad4a33a4f198a18cec5a68ceab3dad4ea4260b6b3f11da187a9298554d8c66e861936a4d8aa87aa1a8551a7c69e13c88ddaaec6ea1bc9e95945c8be33f44f30798df26868e6e0878a3e96680a6919a73203984ae9458f3a6a4a6f112bc21e39ba5121b2a7f619484f20f5a26269a8c4a12b62cf94b910a05fa2b68c64f6f05ba2cd1a7c8de3db869daa5e2b63f8910a471a2327019599957c4a2957682f02e824a0948206032a59a8948316a0b557f0c28cba15a83ca132a81133fcba211e8cfd1a7c9ca6ae957e1a785a2aae910aaa56abb8d4aade05faaba7019246492ab3e5386abb48191feacf94bd1a7d57e6ae89ca1a7aa9788c8a9e29a956d1a7dc9644890661bf865e7259122419870611a910a8ad920654a91feaa5aabaa7d816a23d80ca1a78021ab7e3528ada31a54a867e9a58a32092557f6ae957e160858e168aade8ad910a88c951e53e94d219b86d6121ab4b6c89ee5ab7c5a21638582398aade19ba31a05faafe8ab91f647cab3f02eab279daa855abfcdea1b594727b9857a1079b21ab7d20647f94e652fa25294b6ad739886da430557f6ae89ca998aad688c8aa656488a622f957eab6c7b697e6ad79989122419aaba19ba2d9aaed122419910a8ad920654991feaa5816a00880a6849aad6)) (q (ReplayFast.packedGroup 6 0x1828ed23058066424c0126244de744b94c21669679377c052623479337a8ed20198dde37981821e4a6b25b59aba02185aa97d98b51e4c0669ac87913b4c0663a5ca92237a8b9379d3ca4f0a5e26304ddf483920a978954125cc8ae7ce47934f493daaa198791c5c76a509449f0c2aba90ebcde62e6a24e3a5409b16385a653f4067019a542026437f36da925068eb06014409b1c5809a068858e1699aba919814e94394fa25c94f1068c7160eb81a2019809a919814e1e48dde2e7849e0df84768a5449f274849e36da605377e55a55d89739e080511e4e46605389d2455a51e1278f76014919e654a41e36f9c1a5ed47170eb81a21c587911f2c65e97447171699c961638582019809a1f48df208fab523ce8a920148486941ab4a48794f21c5a85689480a2039a29e1f280751e4c3ae06880660268df21e48f3a2a4805225c89d255e951676a957525cca924558052a9298351e4c23e7b885beaa8464b418a3ae39643af01984860eb43bf2338aa50ebc1a20ebaaba160ab4a1b2864aaae8582ad28ed637c809a1f4806694185a616383be3b491f6a1580e60c3845a8a78ae20b943bfaae85821b5ab490ebc1a2019809a27483ae01483be9199c32763814e4f197aa651a51e36f913e90743bf01483be1e4814e25c867636f80522748dde55d9516a51a41d377c052398893292c821235a982e308cef63a6497301486ed1e4c23a08186ee36fa23a3f590ee9079576a9298311bbd4f2a92974d0ebc09a27486ee19d902e12aa4d202689d21bb867640b84aa8ff8d6a3778dbe981851a6ae806625c91060538512acc83ae1e44973549a822564479337c806602687d2a668e6227486ee8ff8d6a3a88e9a19d851a6ae8a92281823e08e8206296821a3128c221e446ef6ae8eaa02689d21bba46670ca9e205389711bbc06602683be1bb8ed301e80a23b4a85647daa064b64ed347caa064b446ef3b4814e6ae89d21bb910625cd50253e897253c46ef6ae86ed3b4cdf2019809a1f4a99a0ef9aba2a48a06398823e08e8206296821a1e286ee1e48c227328e9a3a79f2e2d0a24a1fc8c027d14c232a28ed23b58c2206fa9c6a154c23a2280e626990ae04e47932749cba7c187ea1fc91e91bbc66e5d5975e5d38a662e784763169bbd0efc5be7b186d66c841a301981a216099ee237806612881a216385a6ab58582aae864a4f19aba02683be919814e94391a90efc066128ab4a6ae823e1b883be02886ee1e4a856481aad248b479348aaad247f46ef491924aa1543bf1bb8db60ef464b7ad86f67c043bf128830a0f283be34d82d204e80ca039864a481a8551bbdaba128952a491924a084aa96a15824e0c580ca0f2813a1978d367c041a3068a46a01981a202c84a208f85ee9d69ee27a48ef21bb9eca1b881a6175830a26083ca8fc83bd068c8de02689d229f879230881a2538935e4f1a8b2060aa2a53591863ed8a2628ca9e6670a6961f8a7c9068c1a230887920269092942a8a69199aba05391ab53ea78253c5093274849fa78a4666ae814e5ac41a33088792237849e42491aa060a622068982d46ae08a548515706094d6081a71d424d85ea9295a5127cc22127a50aa2994e66aea81629994f9127cc221e4823e1b88066026996a7b984a27a69eca7c6849e4249f0a34a83fe7c4449f7c688de27493d67c38d361274c230199c1a308510724ca51e286aaed308c0661288c21424c4a27a687d21f987f67c19cba0eba7b678c83fa7c44c2316f9e927b183fe0f89eda8ba9e691bbc6ee7b1493f4419005127ea4a127479301984a202687d23bc9ee27ada6626fc87a27c09f2e24f9f461fc9cca0eb879124fc3b21e4c3f679246db19baaa5130c93e992a3bd0c1c8c242440670c1a46a1b683061e48c2246a83061b68792026806630885821f48df230484c2396910a8d4915619b9c065c196be2e795715afd2c25af51571f48df230496b62e7a6de7cc479301986da0c1809a1e4915602687d237c8c121b6830608f80525a9821219b97128ed86e22e79f0d5c4cd325cd968e11da6d9455c7925c4866e1308e5a442a2b69d091565a457135ada89659d47931e491ab92191a947ac24a39647931308791455d122419aac51e4c5c29b79ed1130c8ce2309709019c30691a83061b6806630884c21e44c23160858e4a4928e455479323781e9130c06602683061b68c221308e5a44291228d490661bf879299891e91e4e8a67019675130e66202683061b68791019c30691a830623786da02680665c191aa1308e5a442a352701929e5af44c31f488c213057074b296bf05ca84947ac65e5af51ab01491a91e4c7d22309712130d6a627aa8162999701019c306069809a37c8a8a3988ef237aa56a3b68ca21309f460198582380a1967d587929b79f39391c79e396910a42ca7491e4cef21f487e67cb875a2d3a5ea1e440670699ee20199f3a3438e9d07ac0525c140676a487f61f99cca7cb81ea01989ad130c7d21304c23199866e19d867e) (ReplayFast.packedGroup 6 0x61a989a0198b9e20097ee332a50e43e94b65db480336d80664e893a6276818229f906a1a28e56166a6966aea8565db91ba62280162e48902a6b9885068ccca37c8f3a6a49a969bc8066377a7722328df23328f3a27681820ca9aba068886620080ba73281ca73e8d6a3808e9a3a99f4639a83d903ac3061e48ed20198dde4249aba2528a72483920a552953254ea85629a890203a950e39ba46699d814ea3ca78254b4a736ae806642484a206880baa3ca55e2fe88f68a88c4a41283c5068c06637789da0609aba29c81a2919814e455a50e166a5029e0976d068cdde27681829dc8a6a06888c244390a2200a7824d7a27929cc0666208662a29a65d200d8be98897f5198d88298897e912bc8ce23298690c1c7920c18e6201984ae2a48ef690880523a689824e993a23698d8e8e644af6ae80663778662160880212b95324e993a26228182166a85688c976e442a2b646a44af20086620198dde6ae894a398a676232a9ce442910e44491168ad8bbe43b916229c920e482a8562a58b8e2b794ea36f8e0635a8ea23138cf631a9aba2a2abc212ba4652b7c0ba8494a731608a8a166919a29c918a2b751ab0068dea9cba82d462c0ba12186368499b825dc4adf060a8560079a1a4ce92ea084ab72091866603284860c2ab861144a730b782d2141850a0538a71200c66216080663779aba2528e6299d8ade54c93a64e8859aa1588025db4adf1609aba0198a6a232a9ce44390a22ef918a16692764668b9e2b791aa48aa855462d52e54e918a06c935f1da9edd49dc8caa7391128f7909643b910e2ef85820199c6e4668ade46aa85648a918a06c81ca8fe522b200976946accca37c939ea41a8012b7ccca37c93962b7a801466daba4ee93b65dda856200c1ba94b46630199aba398a6760ca880219880ba2e3a95a46693a64e8ab25466c0663779aba252832a219920e482a8562a5c0baa56a769219c8caa73910e428910a8ad8a6a1f49aba0198182455a226053823a0818a5a3168246219885e03280421d3883a210a69262793aa3df46630198dde6ae894a46695324e993a2622a85688c910a444a2b643b8a963859c6e1998dae198976d466c32a20080ba0198dde6ae894a39888caa73910a44491168ad90ee4588e0a3858d6a36b8dbe3a88c4e33d8c6a3ba86662a5920e48294ea849a8552a5e5ca45582068d248032a58b9e2004f83466a3aea5e8dffa0f98892a5c0663779aba2528e6261a939e4e4939a4e5987254b8a6a232a85606081a200fa226455910a0538f7e8ada46608397ea9e18dea3e048030198dde6ae894a2009532622986a29988ce2a5a606455911225990ee425a3e638248036ae8e6201988caa73911244590ee42591623828e1635a8dae2598dbe3a88c4e33d8c6a3ba86d65daa52a5dd43076ae8ed22528e621e4806629f8dde42484a23bc913e46a8e9e4eb8582a0e983e1e788b6adb910a44391122ef90962008dfe47a89020c190e2060953147ace624ee93b6979480342590ee3988ef23a68d6a3a788029e88e0601e989636ba5e2a748ed946ac0663b48dde6ae894a39887923bca5d63a68e9e72f8d6aa3c983e44f93ae22dab6e44490ee3838dae3b68d0e7ce513f3bc8e6295a4e970878a3d1e4c79233280663a58a921f3805261a913e3bda88144fd89a61a96c690595313a5daba0198df22528e961828de63e6814e377915643ad4c253aa3ea54e4f9b919823aabe821a3698d8e0bb84da1414e97332806637c8e963ce9a8e9438dde6ae894a01990ea54c920e482954a5438a6a03aa8553a5c0663a58f9a54f85aa5b44f9b3a58dea70c9aba0198f9a530953a2e8a232445916254c88ca441c4728544f9b1609aba01985aa5b392a64a8969e88ca856894910a8adab72199a4cd3a5c0663778dea70c8e626ae894a0198e96530953a5438ba2299a232084824a961910a199896642c8eea31a8cc254d88be90095313a5c18237a8e626ae894a0198df2455814e08e82062948a5a3a58f824e993a2622a856299a5f6a18807a84998693e0c18229a88caac18c5a889910a4439116009a2b64289162adc82462178666010883a2108eea0368c6a3e6a9be33d8f8211c8b9e0234e9737a9c3207d9aba4ce93365fd97eea15a252316abba67d97f11e4c0664418de637c860a1e4806644f80666aea4660538e96467c94a3779156461d54aa2994e9455e51e8f79112068a232622513f08f86e27b29fa2ab29785441c7920199aba44195425b598d299c818236da5ce61e87ce43a51076ae8066237894a37790ea552953229aa816943950d43ac0663779aba43a85aa42b96ce5b7a4be88c8666a82910943ac06637790ea919a4be053866644150eb0608066377a77229aab06444a3de077807a43aa6224f893e65b7a8563efa12662050eb019933a4cd969ea158fbe84997e903acdb629f82121a28e56a24a696230952e22b91b654d90ea03a927542bc18216a96de988969d305c3ee79b479301987923798df2))) (q (q (ReplayFast.packedGroup 6 0x40b911243b87e237781f637c879699d8b624f180222da8662209900ea0289762fb8f3a9b84bef2e3a8f22fb8d6a9468e992fbce063828db642b95492dac9ca29a8a9e44390a2230ab6a1da83062158836a544acb9dc95311f8d3e2461ab06442a2b61f89fa2a8247e3601a7425e147972b78daaa338ea1012c29a012454b230876a2159c3e930404b0878e6e28f82a607d9a1a2a48796053817a1529c329799092012952254c90ea9e088ca54b9cfa35aa2621ecc0ba08786ca121a7f669a84e213a8bee0f3404b2728a7e06091564e4912e4b992de5dd976e240a2329e088ca44291124459c2673ea3de458877a1dd8d6a35b8dfa38081d289890e2313804a33d808e2da8f7a1ec8c722b2454b05e814e39ba50e15247972a482a60878e6e28f81f668681260418122045953e99d87e2979909237987951f5d76e6228dbe166a232981911261a90ee1f58825379dc320878a3e1b2a7f619484ce13483d60088de654c953a43a8c5a67d830e9fe9535379cde629a88ca316ab06443911242890ee217885a20d883aa54989e5dc89228904de75db988a36f859a299a606961986a4e696c51e5ca9239b81f6686821e28fa5e64249c3254fa6761b2a7f619484ce008879654c953a2328c5a9e09e1e54b9a6a2ccab391e5ca9242489ca45593921608de65dd976e1e588ca31684eea8ea2151f8ce6e99da50e152918652d93e22a487e216081ca46787ee23290911f8ca7e240a232442a8e22728182438911243ba5f63858b8e1f888264f5519f4f881ca37987eea0e88c24f5454b52da2324438bbe4f889ca37c8a92467a782a37858237993d635aa83a152553f2b78daaa33a261548c17205e9539543c46e95153d30488e764f48021538d18e1c154d72f18b0152dd776a2998bd4f8d89aa29976d4f5d76aa2998814f4c31a11453c7244a30d4f0c182169aa414eddc7e4424a0f272a50a28390490c1d5360608305198d52e06086614eadbf60fa9b2d4cde1ca82983e6841502f4f8a69a4cd4b6362fa69a5fd4a0f3a88d6a478479337c8eaa36d8f3a1e442ff0bf858e272819619d87df464aac50bfc9ca8ff858e19d902e3578196464870636f8a7e0bf8a9e88c8aa62868a0e88e8fd643b902a4398e1615187de2c38b620d1a6a50bfc58e19d870636f819644291128ad902643ba74288e82521518e16082804e11b8b660bf539ba0488254e4e8a636f89ca166a51e981a3de444a2322a998be61c88a622faada627535f8dc83bd4aae23271552a3272a2322a983be53e88a622f979294297baab697cd49dc182588522b54097c6060a886588520b1f28a664634fab3ea9079478ca6624951ab19b87c9466c9e2207518b4d4934e97950fb2728b9e0ef88ce444a55691b508f53ea8a6566506b36aa309412d51e9a695993f1e2b6a82ab725d94f8326880750c7c31e1184ed32ec877e37fd07244e45ab16aa585377c16a9824db32e3a7e5115cdea0c28462a3d845534ccb8eace4b932c0a28290446ab37a86aa3b947c31f091492b7cdaa05ea89a3a94a971eda76d24bcbc620948e72e89105219c8b687aaa4d201c48692645972e79bbd12bc0ea0198a7e1659aba12b89d2201988e62289f634c88de2ac8902626989222988e636d98861e78c7e9eaa6cd12bc59601984ae8a3805261a480701485972a484af0198dde12b859603a8066201809e21980ea20180662748a6a2308a9a44390a2027a52605c892e1da9b8689e492f4ee93b6a15480727480ea019892e62688065db868e05ca75a07ba46a5b185825fb8baa29cce563f3492f27480ea01988c229a8a9a44490ee24b8dbe9d8a5425b7a96a91a969d24bc9d229a88c22a6911243b80ea949806624ba78205381ee16085c2a388e162eaa75a59e492f5dd8807170817207b44af0198dde16589d203a806605ca75a2018dbe12b809e21988c2a73911243ba7624a892a6a1548674e993a2a1544af94981721f481ee9e485828e1909212b8f828d9480705ca75a2198f9a949817207b809e01ea78e27487d2069a19624b909212b8b9e20193a6a154807a7391124258806625a85524bce622748cca3bc913e3b68c6a4eb88b61e7892e1ff9896979492f22d908e42590b2444a53a37f48679d6a52616085c25dd976e59ea342478821a36c48032e8a561165c0ea91a806637c80ea20089be165892e36d8a71165c066219909237c80ea4aa986a61d939e95081728d0821aa12976a5c9859636f8d6a6ab486737c806603a880226f886624b8db691a880229cd8b261a98764e597ea8d08a6ea5a8a5a08688a622b986d219c06621980e924bd8b26204867949a38626089a221980b66324867398939e4e5a5e5200e52662c98711e4cfc63a6430762ba6225fc41a302e85be12186d655f947103ac7920c180ea332806637c81a2483920a552953236d805229a88ca2a489caa5aa9ce3ce950e44391128f5a4662ef90ee35a8936053892e381953a2e38b9e9778a9654b41a301981a21f38322) (ReplayFast.packedGroup 6 0x19b82fe1dd8dea39881f62728df22a48ef244f8ade3b68a0631a879229a8a9e442a2b642ca31aadc817e25aa9c69d29222979479352b8e62486921e97943070bf877637a89ca0c187961f58a6a2a79122419883e1e4858216f870611d95263ef96b51e4c8c22728a6a2a79112425910e2ef90a2442a2b63988a92ac488422e788e61da87921b648e754785a61b5947233088fe85d48432308a6a549984e972876a28b86d920fd51260687df169aac51f5c9ca545983206085a61f747973988eaa3bc913ea7e8ade3a68eda35a8c6a1e58a6a2308e4689e98391e5ce6246243070bf877637a8e6227286663ba8ede31a8ef20c1879629a8a9e442911642c91621f588c294e87da33f8cc25aa47db36e98411f5c6663ba8c6a5a8981a5fe8cfd1e5d80a5a98fc260c43070bf877637a8e621998ede3bc8eea31a89ca16fab120c18a6a2a7910a42c879694ea92289ea78235a8ea2309aa36980479731a95124cf9346604981a169a932330980d0c1ce6237c8a92545980a4d3935260c85a60c18cc232f88ce2e78ea223f8b9a860477739889ca1dd821219b879629a8a9e442910e444a2b640f90a22ef90968c6ab7225a896e064818e43094ee0b3950253e87b39818582ac44797398978a4bf930253ca5e6adc935e5eb477739889ca539974a5d392d24b685a6ac188c297991125d790962e7a60643e896694a97551d5c5a22ea82490b3c8c229a89ca1daa27a1b68d6e28a875620f88420b387751e4ca2e257477b0bf974d198c29a198477729989ca478892a1ff87fa35c80262e546631e4854a01289ca29f87961ec8a6a2a7910a44491228ada3528f7906619887d223987d62408776392a6961de8212adc824e41480ca2564777012854a1e4879627287b229a8a9e442a2b68d4866223987d61f4912241991128f78dde1dd877aadc87d9256c83620ea69256247db492924604587d91ded52a4e2938206085a649da5ca97d82521c1820e010846e3df47772728a6a2a7910e2ef90a2442a3529428db6a05a6963afa9f63938e52ab791fa4808a2a31a80ca064818eae6951a22b86da1de87760338c863d648e7377866e19f9c964e393866148182169a5f601e87db84980211b6dc369d18851198c9ca012854a0a987921e587b229a8a9e44390a2442a3528ad866239286da1f5a69623988c21da8126048878a216a19a0ffa11d1b6c04a15287921e587b229a866e19f9c9675e98521698fbe230876a1b681261e285be85f466327287b229a8a9e44390a2442a3528ad86621f587da23988c21daa27a35a8ea23138859239d566adc98211f6c9ca29a8a9e442a2b68d487d64438bbe428a50aa05a6965448a2a230876a2148c4e28347d7412a50aadc9851198c9ca1ec8a6a2a7910e2ef8df22a4866e19f9c9675e9852230876a89e8fbe35a86da3a68ea216f8f3a4958d2a34786611ecc7d6299a232442a2b61ec87da60dab7255e47db942a81654547b319b867e60d4797377817a9a3a4a236aab1225f898668f8946144875a0b785520419bb11e4c54a012829a65a89ca0bf879629a8a9e442a3523f194e67019509152c29a1524597268889d152c7e20878e6e28f82a607d9a1a01289ca0bf879270ca5e6152814e48a92a244391124458bbe8f7916249d94fa53ca782a3788ca53b8d6a8989c3253c87b223994b9152ce6e0878a3e0a981f668687929799c3201282fe1f889ca0498122045a6762568a6a2a7910e444911642890ee45885961528aca20987da0878a3e1b2a7f619484d2a1e4acb29a979a31684762329b6e9f0459729a97c63168476232859684c8d0234c9791256dc320bf821e28f97a653c97ae88c85a611d911243ba3de49d86ca9fd865213483d6256978a209a8121f6495b2339f6a248a11d1f8c17a54f479394387911f5d56e94299411e4c236272804a2a482a60bf879629a8a9e44490ee44390a239b821e07d8df20498122045953e99d87d615287e22098b8e1f6a8f23ce87929bc9b8a11d97e11f6cb8e37ca2e2182a2ae1f68515152ca6a15247e35e8a50a53b47d75f3a50a42347975eda50a53c404b0a680490c1ce62aec9471012c30601282a61f589ca29a8a9e44390a239881f62a4812608d812208b87961f890923bc913e47a8e9e25693ad1f8ca6a2328c5a21788362989bf67199b6e0f8a2ea6cb47d70a995322a482a60c18e624e993a2979909201297ee0498236041822e0458796622a67688c87d64428dde894a2b6008ab7219993d20c6a8190c1c29a0c1466370da17e380a1f10c1c2a601289ca2a48aca29a8a9e442a35240b910e4288a7e0498236041822e04587e23928a5639a8e660b98b6a2d88902198a6920c188ae20e99f689d905231687660849092209933a2f794d5198c9ca2b28a6a2a7910a8d48b6244390a2198878a230876a216a19a0fca0b12dac9ca2a48aca29a8a9e44390a237c8ade9a3a4a236a8f3a198897e25188c2656876689d83051f8c9ca2a48aca29a8a9e442a352)) (q (ReplayFast.packedGroup 6 0x7de53af179ab3690d53a32c08c068a08d86134a79537fc0262c387f2248878237f8bb5203ce620858a8e09fa4223bd897626089863b6880e899539b0aa8ab14e4c8ca2a8538b1abab614e1c6ae40b504739582121a29045402d00a1c053833c581e14ddd162434537327c8f1609fa31d4dbc6de95d535f27d8ab14d3c19e05c85f68dd52ff2209109469c5c6469518f272a66e70147574158756463a352254a6c54b9cf1207852df27c92d73c5a3a14b3c58a8ca52a336d85a68cb529b8739fe20fba0a92dacb6a21091094a5e8263ba4a0b26489762824867271879e21952573678b3238d5247ad29b22aae9ec548ac6960b94ee73748ee545dcb2645d522321387ea1df51772488f4a45d8d7d234ccd221b88d13d7cd5e04f8f5d156c98615689ad189d2027b986121899e6d486def60fa9e81480c6121869e7126bcb860c9806e26b51ff1009ea947eeaf20b051eb35784b9478cb160b050531489051467c3320b04aab8799f162aaa1ed462ebb23085187162a8bd45ac292a28515b23c89ee2ab46b71ada549455d0a221550eb09da265430cdca51e415b04f815942bc3360d6a02d424dd761fca1a9423c8b29105073aa08095291c8e22914dab0a4a28d35bcd6e36a5053413a2caab08ac612e504b1ab8741215c76a215503f0aaa9d940bc2360504fc72c28b661fd8ce62ec4fc32c482c61df90723fe4fa32cbab3d3c0c6ce0898e5339e8a8a6c04e4f0898e7a897a3c138ecc420b94e0f08798c5382ca8e67e4e0785a85228554dfb379a3567014de72728aa5220d0b28d488811a9c6a692d41a33758dce2c0a2be0684caf32b8e625864dbb2808e39018c0620e280c136ade2678a837278f4d73085826535bcd6e0d783567b54d6f7a983667a44c233988c21253cdca151487b456916a42ca3ae2a88aa6284894e21e48871b984ad220c88622089669b24a0f03c8a0d34cc9a60974cf7442a352701911236d818a19e93bd32fc2ae8c74cbb09fa22d2fbce7a3b64bdb8d0a46a9294b9b19f824d2e5c1a637685de8654b6b0848e5695e8aa52d8ca0297b424f8d4a2b60934acb2b2868a19b98ad2b2d7f219f984529fe566adc4a3f65a9611283c292948496b26d91e1257c9ca52a41b326e81b102ac9fe02a495b166a5b9255c8aa8c5491f3748f0291e48e79ca8ee5210c2128d4a2b63959a8920fc67e31f87751f7c6ca92b47db05da4fd1f5cdd21de47b333087791b6e6c21b6479719fa2fd093c24e0948a32258479327189b663b477b1b2a7b11dde2b68d48eba3af8a3269d475719f905641891928d4a3aea3a89611bbcba66ef46db4428aa1198c3120f2462f8f881d1152cbf63e844d73eda3de8ad911213544f38eb8fde135e97e286a5c9080c9ce060868e372852a3448a1a08043072c9802e3d6424b2fc8825091e79e4704243021a299068cbda38d41931ae831e135418f34481822728db6a82a1d9012c2a6272804a15286620a6818e9a38192084866e09081a20918a6a2a7918e442a2b6adc87ca54394d9091c66e091883e18b94ca98e9701068c66e084a68e0bf8e62272824a29a8a9e463910a8adab721f2950248e923e068424b19b82fe091824a88c92a25079422068424b19b910a8adab7253c921a48781a1091d93a98e9575090c18e0bf8e622728ef23a68d6a090ab560918a6a2a7910a444a2b643b89568c642479ac86ed090c8f6a2da385064c2a6012854a198829a063a68e39889ca064824a29a8a9e448906609082460c187de66f94bd0c1d5265ad85a60b3c46e1c142470bfa68e398824a0c189ca29a8a9e4489066444a3de442a2b61f4832a0b387de09142cf27295264dd936e6138182169a51e670a5ca094820ea394243198804a152829a0bf82a6063a68e0648e62092830637a89ca29a8a9e44591621f486663ba8c6a09084f22328cfe52f929a4a596ae169a9320b396a913cce621998eea31a89ca29a8a9e444a3de43b910e2ef90a244290b2549984e1f685a694788ae20ea4021b689662488e0d090c04a15286620a682fe0a9818e9a38192398824a0c189ca29a8a9e442a2b613c88ca090824748191fe068424319985be06085a609082460328dea3ba8cba0b9ab9d13cd3724de81a10c1c9ca29a8a9e4489066444a3de43b910e2ef90a21f48e625d594e64b392d65d785a694788ca0b3975220ea9321b68c6a2488e0e3828dae337891e3ba42cf238aad9090c2420498106775424b1de934e4d4983260aa232445916251c81a231a8cc25a9a51660941930bf8e623bc8e9e975a419063c2fe39889ca1dd8306084866e1e484f229a8a9e442910e444a2b640f90a22ef90968c6ab7205f896a25b8192063824a0b3a7661d594da1ec94d1092c9ca0bf877613c8a6a2a7910a8ada31a05f866eadc82125578796a45a4c609247970bfa7661dd44f319b821227287961f5a4f220f824a0ef957613c970920fc5a616894c91f5c79627285beac4a2ce88c83be64e479755398e211d93c11e4c306) (ReplayFast.packedGroup 6 0x35ed07a44c8d75003cc1678896b61f48faa79d800e79a9e6e0ff9e620e88d7a13d9ded003cc1678896b61f48faa79d8b1e37f8f6a7a1a2e20bb9e7e2b38e0235e9dee13a9e663578d7645b917e413a2ca3d1800e793901a1df800600b91ea72b851aac6501b3ea9e7679b83fe798884e04a9e7935ee2e279f803635e4dff3ea9e765ad87d23059e220ca9e6e0ff9e620e9838272b9e4e00b80465b48c167889e6e0ff9e620ea9e7e0e09e4e2d98faa79d83a672b832a37f9e853d2c0363d24fab3059e222d5901a72b9ace3ea501b5a99e6a3059e228b1832a5ad87d24069e8614084ee77b9e6e799802607283fe04f9e620e09e4e01191255a9cc16788a2c60e88fa9406cc16788a2c64069e4e0e08fa9406cb1a3059e228b1832a5ad87d201196a677b802607280923e3910279b83fe79883aa79f8e02406505304f90515a9cb1a3059e228b1832a5ad87d213a9e6e79983fe1489e620ea9e7e3808b665a9a61d5adcc1678896b63259e755b1d04e45b56b73ea8c1678896b60ea9e7e0e09e4e2d996c672b80460e89e6a0ca802e1fc8dfe7a196d314084ee77b9e66072813e449c0924148f7937fc7f22c28e0237f8bb677b913a13a9126ab99e655adcc1678896b68b89e7d5add6c672b8c16788a2c679d802e2c78faa1fc96d213d9e6a0de96b55b4d6c672b8c16788a2c679d87f200b8d7a77b56cf0118b660d4830135ee2c679d8b1e3da9e862488f4a41e913235f8d7a3808d5e79a84de79956c70468fab79883fe79b47871e180362488fa95afc33a2d9804ea9f56b7042812a76b9e7a010aa6e48856b37889e420fc9e2d5abca822a28f39486d21a305c4023054d2734983d95aacb66ab056a77f98bb55a7c17a68f56937d3a77a7cf4fab3ea8161596c50208e4f5f3d7965a7a083e27bd565b0ff83e679b4f5f7989eaa0fc9e9528ac92200d8f5d02cc0b228a56230aaa3214efcdbe4ef55f350c965a1b995f212b561b0ad84ad50cd43650c87a5584c0e200855f301282aa652477719f8775569dd961fca1f94d7c2a24d7559b46d8fd239589628c6558b19f8776937557f25481dd55ec16e93f55730a6806528aca0228a52ff4bfa83d28ac60607f4a1327288b6284aa6642c90be44291be2a68a169a54a132728db628a8a12a24464b1928705540ca8e9c3aa154d9c0a6008488f9b2888d061c04206181d1239e92a239482f2ff882d4c9cf262ae531f0a5a269462ca0217d81f9388cf1a8d64d5b9cea75d266c21e3569a3103ec7a203e89824d995f226697d20aaa421266c0fa1e88dd246297dd1e8d7e203e8dae1e8977e4c793264d995f219f957255e97de25097c6299a232a05910a5d7a352ac3950239b821e266898e0a6a6e2388819955ed18a55cd7d21e8977e0aa88868c897dd54fc0ee43a40fb03e95f24d9d31e4c987a54c8c76a8474f9709c934d38dcd9a3a98e9a495a83238d41433668e623bb8e9903ecf964c897c603e97e2398a43903ec0fa5f493225f1a52654087a25dfa50a05097dd4c8cf9603e97d246297de29981e2366975e3a68e62a0597e13e5c0fa5f487a23e597e23bb97de4c6c04a12b518b01287a212b4f9703e97d21e8977e3aa867e3ce814254087da5f1a232299910aa058b9a1dd975e0328c6a2808d9a05c85f6898851638faa3a8b883aa0e38459050c7a25df867e03e97d2344894236697c688c8a66442910ea05a36a2e690a25d78a2e082820e8988c4e05085821679692407979a5f497ae230885d050d7d2135818227393224c6a51e077815601082fa5eb8f9667d80d903ec7a25df953e36697de03e95020a881726f4806657c40fb4c793264d9918a57c821608e814220397e21b180fa5d7518b54f8d9a5f78d6a1e8977e4c79326462536754f8d9a5f78d6a1e8977e4c7932609f95f2462d3665f88e623bd918a3b651af06085a646b553f2a4953e29782163a695f23c597de01497ad54fcc225f8953e5d782aa03ee6be5f1957254089c21e8977e4c7932608ea32205a97de70185a6470a3523f7a72257c80fa899817e91155730a8a34154fcc225f8931e4c9821e8f59e123c595025f7957254f95f155cc21e09f823a1b1902d54fc7a25df85a6276818265c553730e884940fc29a950462b03b86291e8c2a61e897de3c685ea6ca47a31e886e600497ad1e8c2a63cca28e5f7979a3c9903e5eb87a25f1849a1da96923048baa7c8419b2809536027a47e8c9819a8dd553798481fd268c9a2208482f27e882d15ac2de0b5856954cc22639e86ce194552b09ca265547d51e77a552336d8ebd547dca21fc9de5546e0b21fc9d1d545c04a014550f1b780fe3ba8a5629788a2269826d53cdb564f941cf0738a9d536cf2690254d736685f29f653af0a793ad534c67619b9761532ca6e8504263085826107cc17207c54bb06790e952dc1729ee54ab2a2999551ecb2a9c053e30b582da1164ecb2a28ecaac553d727d82b617553d3048810a09753c34f0a8ee738a0554f0df9e7f783e6)))) (q (q (q (ReplayFast.packedGroup 6 0x167a6812fdc75a02192922fd8276a279f4549bd2b6506875aa9481d64dc9b4629d926e50089021e7943a50fe3924c5543b062a7ce95f541b3dd90661d6aa524dc9b4619c89fa5ee941a4c5858a8b6541b1d6aa5219c8e5607581424ec87a2470a3ae88c8aa64f1c8be51647a395f92be1e853b327e875a1d78f126838bf22a9882a442807a8d48eb62588dae07785828d752b70a181421d6875e4a292b6a9489c24dc947e88c9112448a3de41993b25238f124f18bf227e882a5ee807a4cc818a16281dd4f1c75a09d96267cb53b31f286666b64287075814219ba3968ad8fe244291c625096220a192be51fa23251852bf3958c7e3ae4287050866e8e5a2b6442894258882866d192be4d5e2322a99a0e51652bf51a8d9a1718f129f692be4d3c59ea92428708493069bb82864c3530751f9462a5593314adc75aa94946149bc75aa949451489c212a55428788c9315075c1d6512828605094450a1c1d65128286506516f2a08e5f08793c50a1d34e48982864ec85a65d7aa4a4d541d70758a824d39226397926e060916e511a6224ad516f0758a824ad81d63c589f2397926e9bba3a24c14e5f0758e5e4dc9445397d34e48982864ec81d645b9306162818a39789da09f8216911516f90381d5397c1d60a193b28d48e5e49b82264d58e5619c9c0695f8eb6511930636b89f25eb422739b8225397c1d62a088424ad41d70a193b25d793564d3922650f96fe51297c650e8a664639446a05926e395867288c910a8d4a57e4c18962444a3de17181d6167916d075c2164d3922627381d60538e5d5f1c2864ec96fe512975e4d58672395934e489875aa9494464a8c65e4a8575f0a193b2079c1e668656ff67f8142511943e49b934e0a1950301280e94adda1a4d5516f45b92b5506d9fe49b534f506943e0a8934d536c21e1b8534f54093064d3926e5bf944a9bb94d9540d41a921943d4d3d6fe506943e27d8a820a2819ea71934e4c18dda540534f5bf941a50f828a27d819e2a0851a4d3aa155bfd41a834943d506c2864ec941a51196fe51299fe55c926d5bfd41a511875a680943a299a4e649b804aa0594db91a9355510c1e6667541b280875a680943a29989b6506a83e442a2b6510944a536926e2a3a576382999e1998e4aa309305536ca021d69a0250e941aa0f910a8ad9442512a3520a193b2913884219f93064d585de66786ba6ee96fe04d9c29510c2864ec89121d78a8a67f94aa39893c649b9306081a239089ca8e08993c51eaca8268642870a1922651093065ac944616687aa686870e0a99a55510e80e1ea42871eaa43e51296b251182860ae926e50fa8a64c193af1a493ad453c5e20bb47ab1ea9a5251247ab51093064d587aa50f8f2632f89865d7a6ee49b47ab51093064d596b251194da512a8a6453926e29987aa50e54db51093064d586b69528e623be926e199a43a084a95650e544351092264d596b2511a36e49b8182988a3c65125443510943e4d5a5268f1943a5128a668dba81649b544316e82ae536541b683944223294195acc5ea113521b48696b15eecdda5ebca8e06da9c5180c60234b4c9322999f24fc4c8f271a5c52b0cc8e2b08c915e6c66e6194f4b2c387f23d249e7279875aa94508722a879e2408a6e1da9086428a2753f1cc7e7d449e72798fc55dfc4faa8482ed26bc28e2a380ee18aaa56a5b848e5df8a5226189aa26b8ae22e0ab815dfc28e03b862a123a6a15dcc35680b5767261975f1ab8cb95d5cdbe19d81965d553bf4ef90595d5e6ee99a5583166818a36f867a96f95810ebce620eb5753a6184595d3c79e22e8c7ea69a6a9548cdb6169a46254857430aa84ad5cfc18a36f9c6e98d9c695ccc6de6b6572b1dda3453cdc9f63cd8cbd5c9ce4e9a7571303c90e95c1c67a9b0858a93756df210a5ad5b4c5d2ab856b79228eb95a9d0220b1517f1ab8d7115bc5ba15b51770a4a28545bc1b6376a6d1450ca264395133a1d8c09390cdd62f08e41449c4a641ec2a61d1504b12490493b9e3361174e732cd8e7106fc01a00781bea714e733748ee639c8edd255c76a255501b341a73524cc21224c4fc7a948d96a88a4e93f0c2bea474fab01087f2023a9362ee4c17309a869003cc160038c4e5ac4f4707280260224d7b3de8089003cd7a00d800e0f983f27ba9e967b18b568b19ace0ca83aa0e09cb67bc9e562d9804604a9eee1fd8fc644d91424138f8a0c085227ae84ea77d81ca009809135ec03600383e60fc8c1631396b27ba9e960e8a2c535dcb662ec9fe68ae403700383e60fc8c1631396b27a580360ca83a60ea838272d9ef27958b661fc802e2c78fc20b18c5aa9e40373138c165ac800e0fc83e67a5a2e23da9ef27bf8d7677d8f467b184de7ae813e00d89222c78d7a3d2a9b241e4f477bf8e0235e8dff00d917535dc3f20f99e963da9efe8b89ef213d84ea7b19eba35d8d7b1fc8d7935dcd5e0fc83e67a58d7635ec11a72d4d773808b1e00b837a35e877e3168d768c08bb9) (ReplayFast.packedGroup 6 0x8ad8a6a03a81a600d895a4cb866a95f949267fa73e4a1495b256928606d90e9256e8169ac949100dc9c63c2910a8d49c0642c9b6a0329112443883a22d803643a94ba261817e06d8a6a67f91565189332256924900dc9c63c2910a8d49c0642ca53a31a9122419910e428883a22d8a6a183875a2bc8eb2019928a3bc9f2e0b980362174eb30a695164a291e61698e623bc8ee2199a2d9277c1d60a480ea06989dd29ce0aa84283e687349df22d942e3798dfa44295f28ad99fe925a6b249a86669cf9301122c17a251429350981a6075946e014927a54f946e2748a76261817e06d931636f90866df945103ac0ea069848a4f289de0a4925e5d093dd0a4d2a64f781d60a48a723c193da6b9a70e2e8939e4ba89d21e788ba9d891968a4a53e1fe80864839ae26254a730a492a64f7875a2b98ada0069c1245aa9da483939e30380c26258baa0219d85277c1a64f7848a4f293e62778a8229c819e27da40ea854a7307581a64f7848a4f293e627780ea4a98af22b98ada006920e93d93da6b98c063318ba231f939e030808676949df36d925e586aabe483448b06993de075848a3ca89de3ac8a713cac8ae4e94eb329a93a529cd3de4f98db639589ca1838af2a248a9a199910a8d480ee3ac8c6a31f93da125ab81122c1a63ca93dd0a0c9e26df40eb06993de03a920e122925e0a0a541122c29a12b40eb06981d61d680ea4f6a8f24e7848a4f293a64f788aa29ca4f64974a7323e875a060a6224f98f069ab989687f448b4f693de07093a61229502497448b29a93de276875aa3c939e22d93de1838af267f93e60b98db612240eb06993de3dd80ea4ba8a72497a94671b4a7306993de03a92ea166818a36f860e0078afa1368f7633289da0758a763f4a9064e7879e29ca7d270b9b9e1849bfd29cc6661b78a724f94fd367f8fd103ac1a64f7a39249781c203a925e01282aa4f24fd307581a63329ae64f288be4f793e63958c7e9aa91c28eba9ce4e94f7733281a64f781d61d6875e2e38b9e4e79ae602e93ca20a89e24ee93a6299883a6cf93e63cad9fe277d31a49746872779b7d122ce56a24aa4e199868644292ea8d4848a0c2a59e3ac4aab26da2791d0dee64809ebd0a1d45a1e893f9069d6b2069828605093e5069c1a6588828639587424f2920e2738aaa497a3924ba8dca1a193ca07593a629aa9724f687a24fc8f75323d10a3c24aab06982861d0920e5888aaa4f24743007801a32387426b4a756174844d1d0cc8e1d08f2a27381d61a18dca3959ad249a8f9722b8f7729aa8913cacc8e5889ad249e4c8f1d0821206096d299196224c58aab1a28212273a5ca8ad8fe244291c607592be3dd47433aa81a62bc8ae612387423318f2e6b491e62aa91f6174a7e11d0c1a61d091f62aa9ad24794aab1a181a6588923608481961d68c8ea94998648b474312381a607585d21a88aaa31f923e3cb82a61d04aab069a36e479868a1a88f1a87b4247091a57d02fc0be2ff9aa1069d6220a181d618081a5258c75aa949271069c75a4f2aa524ee8a66069939e67a93a64f6883a6cf98aa4f941a74f2875aa9493ba29989628ada3522aa81a64974aab28097ba06792ea95f94f1258d3ca22daa8e4ee41a79d0a8164ba81a653c46d320e821229da7223f48fda38690be516a3124fe42870a186d227c89622aa92d647d4aab76786d1258c6d22aa89620a19d9e14689f22a081be374a6ee49246d31b4828648d8aaa258944262a9b4d2aac6d20a18f964dc92351bec58611e86f9258c1d61b4927a0a191e62589282006801e2a0999e9d5866a1b9860e2bc8ae64d7a0d2229928a33186e231f8aa9258cf2a70446d307586d2472875a258aa5249ca232442a352474928249b98aa4a2526f19c92bd474c01e0068f12960928a95f99de9d5496307591ca1d689624748dd26d5817e8c6a2b6442a23249b8aa2a94a3864f1526f1d68a6a6809421258c66e0758b6aa0588be6838a6625851d3084866e2a4875aa9494424c151cb0a186d2479821219b875a323aa522da922e492998692b81961b591f51b4e65a0a181d61d6aa523e5924a48b8e5619c89b62998c8ea0fa8c244291f68d497ba4af89fa48f92163c486d2877876a4874c8f07588be683923d258c75aa9494591e8c8f667842874ad867239582860758df21d6874a007801aa9487a247292722708c8e49ea23244291128d490968f78eba3ada57e4af89623218c82370a7564a093b24998bf601e8086493854b176848a1524c8f395801e00692de9d5858a197a3291e8c75aa9492b619c81d64dc9b461e891c6448a57e4af8c8e3dd931650089fa5ee4f771d6aa524d54c8f1d6aa524dc9b460758c8e22d8aa5323d37250f47a33dd875aa9492b6506926e1e893fa88c910a8d4a57e8e492f91e8c1d6050a3921e84bf71e788b632347a319c8e561d6aa524dc9b4622d8aa6442a3523ad8dc23ae8c8232189624afa57e44490961e78df21d287a24748f122fd8c8f32381de1ff8b12)) (q (ReplayFast.packedGroup 6 0x49e80ea4a288463c887ad211c8ae49a47af1d69a0249c8f3649e8a6626f829e3958db6ad9a8911c5c036694862247989da0268036075928a3958db6914875249a927a1998f95188c28202645fb828a06e0fd9f9117be09681883f67e1428300d8f2209e9389026c03602682ae0a085d75d9a2690a0d282069803602682ae3c9a8a2a41849a0ab8f26a2892662e782ba479801a49380c263d426322f89ca1d6801e0069a0249ca83e44490ee200a756096c5ce34b41db17e8d2d026c1d6026927a4a089ca03a928a3958c7e9aa91c28eb8f0a49a40eb6948035026d9fe183801e2be80368db84da09e82160698ae62b6801a0268c060c980ea98f8e0a91c84f607687123a2872635c8102ae1912a81e92c231692b1076e0363a940eb1138035026c036178a36e0698a8e026aa1609e80ea096a84103ac27a45f409b00d827aa4640679bd81d900dc0ea098809a019803606981d62bc8ae617582826b9927a8ec8276331947e3ce8fc503ac262026806600d81a603a82830149ae650940eb098809a00d81a603a9ae64c540eb06980ea00d8066026826217582826b992790a0c282415a3527019ae667f947d175dae651a428319a87c9098c26201989ca03a809a00d81a6075931a17582823798f0a22f94290a0c7d2442a35270186220a085ed188d10a8d49c061d2801e0068716188a75667f9331188c5a629989024489066444a3de43b910a40989ca29d8dbe19a9c6e0629c6a46190e28d88706a70853e0dd87ae18888463df45ef49c99fe51845d702d829a52d9b19098c06627280ea0268036075931a21f826209d92824a2926a22f8e62a729116458a859098c1d603a8036019887e4c689ca026826222f8aa64459162175a3b249a8e62a1645d79c39289098d282098948d0a4c9fe1759b19026c06600d80ea075809a0a499ea21fa6b227285ee57c8f0a442a2b68e5a3924a2487f37e918e22b8a669a3942117bd21e49288ae37e4293026806600d82921f3923650985ee51fa3b2014927917bcdb6aafa39249e409b019803603a81d617b99ea026461f2a3819e95d86dea85409b1f3931648d809a29d942620e818a19a8dbe014927a67f8e0a51f8e4a701a49246d91ba40aa68e14f94521878e1917bc06600d80ea075801e00689ca0a485ee47d887e2a98dfa44293328ada39667fa75521fc8ae4c0471747999fe49245ef1638dbe272875a007875e00688f617b905a41890ee8eb8e1688c8f0a2e3919aa9845ef19a858e8b6429367a8035019c1a603a806651b81d600d82924908282517a232442a2b68e592868d485ee5248e568d3a3924cb45ef06980ea019946e07580360a492420a0945e88c910a8ada39617b42930a0945e27f829267a94850a4d46e22fa83e442a35249b9492688932e0a485ef67f92850a4c66a4894067069803623b9ae500dc0ea06981d600d829201985ee1c5946e50389c66b892420ef910a8ada3528e5926e4a199fe52447170199ae203a80360a4806622c81d606985ee27288be2a981d606985ee44291128ada35243b9c061c59216492887e05f896e8d9858216385a247da52e47b487f8c699fe4794717169a39643e893a49945ef501948651a89d222d9ae248f8dfa2a9948e442a2b68e599fe4a040670a48036a7a88fe03a887e25781a6a4181d629d875a019940651a945a50a879e240a83e299a7821daa27a442911287c8df638090962ea90e285f87fe4b081c617b923d019c29200da9ea23f80ea21f895e069a9062568e622778c6a1c5940201999fe49947171d68b9e87c87163aca9ca1da911243b947233f930d3acc01e006aa62a0f9472444930243b8cff36f858e8d949df06989dea7a88fe257a906075875a007801a3ac8b9e87ca20e3b58ece878866e19a87163b8926aa989302a0f97ae4458a06458a62a33f92b13b8e9ca9d3a5391c5c7165144eb3a7a94024fe93ea33ee83e4dd9115277e9ea23fa9068849aaa2e793fa4faa83e4459162434a2122bc8ada3338c66886495ba7a88fe075875a2bc8ae63318f3a887a1fe31f962524ed9fe50548b30a481a600da90603a9aaa22c99fe49e957252b923522ccaf22b9946a075947e3318f3a31fa22121fc1a6075946e521945e22fa83e44291228d4906649b949267f91aa4a1429300d80ea0a4895a21f88b206989de07548b321f81a6a4181d62bc8ada319847622c94325058c5a2e7a2a604aa13d22cc4767018c7e46f916224e93ea22c8cf924ec8ba927487f06981d629d875a5019486523879e2749c0636d91ba46f91c243b90be50a883a22a887e032a40e43a80fa05f8fba4228d6a240893a516495b2a48036069895a4a094860149429256c29203a81a6075895a277d40e524926e46f90be8c4942d256c2920759742499928a22ea66649a429300d82aa2b68e623bda31e260a8d900de45203a81a607580365039402272806649999fe5059c06470a3ae3c293e9019c04a01940370a489de07589c63c2910a42c9b6a032a352) (ReplayFast.packedGroup 6 0xbe8f523fe8f56aa684be14d41db50589c650d8a6a2a6910e428875a680962689d40c301f87a24fc80c24fa92fa29a86d9030c1d61e893f21d68e5a442910e2e6a6c242888724c08a6aa9488564c3408309a87a2332824e273818203080821138aa644281da2e6444f50d94163c2879e442a2b642c91b2076c0ca6584083060808250d94164b28a6a021859e889408306089ce1d28c86320867e3448aa646484f2135910a44391124708b9a1e590a2425ab0e03480ce21d8872286820a37083724ac92ae47381da2fd80823d6876e1fe437316782cd030c18227381c22b6801a4e793a61e78a6a3c2910a444a2b642c909612591b203299624a980c20bb808694fa2260dc8366735424f093a2fa483424f09a87a22b6801a51092164928e5a19f910a09384961ae80ca12791ee03082ee11b864a846a10e34d85390adc7a24d4934a4ce8a6a2718f0a44291128d490968f78496960938e3218c8214a92da0ad944248142b719f89c64758cca1d28182ac38dc22fd807a021929e0c285da69842af2478f2e1e882ae59793490abca761e789c60ab93524e38f0a442a2b642c9b6a032860248181820ad86661a8a5ca4b68a2637290e10adc4a62bcab81096c7a20a0826a124916609693ea505939e29a82b62a8425b391825a11393a5124c7a212442871e893f200d81d631a82820a1849349a8e4649942871e882864fa8c6a4fc8036096844e0ab93a5113ce5a0adc77644242871e893f207582860abcf2e59742872508c6a1e88cca0ab82b642c910a3c2a83e27182850adcc6a1e88cca94e828632c972a50542af4e793ba94ea74ea0f42834d4934a271a53a42c8c8d09acdd23bf8bed096d3528cc9435076e6822c48b0a21441a731f888d055cdca4979282258867a31f93b6a0f415304da21d026ce7a2a28e5d01fc0364df807e88f9286026940e6c681da03a409b02681d601f942e00d937e05486ca92580364df81d650b807e02681521b28e7a51b89c61e787d229a8c9220e91da29d875a1d2948623fa9ca3b8910a443911231a8c7a31c90b242886c23baaa66315932e36b80d203381964398906242a90e70e415351b89c652481525218c7e3b84153125829a52489c61e787d220e8a763c2910a44491228ad90b2419aa6694e80ca31a81524cb8196372914288a41535248ae62b699624b18c0e0bb8d6e16085ce4f7867e0b3409b01f942e00d937e075875a2b98ada0ad809a751940e4a188aa8349492054932e4f592c6303815623e9d068fd945d055d4920758af22b994863318c7e2e99f41054c09a503868e9c9948623e935d026d9ea6b9407f50b81d600d937e1ea946e22b9242273807e503809a0a982763c293de4a1910a6868a8a524820219f883e4cb94861ae88f670a409b49080364df809a03ac1f6686409b07589ce3c291128f780364df862a4a1848e1a58732160a3ed01fc07e517a73201f945e1e787d250b87aa51b88ae29a924227391da1d282a609d8f0a4f792864429112060a2b642ca3528f791b294e80d20338c6a02687721db80ea4cb86c25248c82321867eac38dc23aba36a0828f5903ad42e29a89ce19d918688e814e28c84c2a3089821de9491026d2422738f0a44390a222b8a6a89d407f1e7942e1ea946e22b8a6a49089ce20e91da29d874a240876a02682767098f0a21992860558152442910e444807e071a2b642c90a22ef909643991b294e885225a87fa3558b5e0338c1e2c68f59026d42e1da875a69b9a1900dc1d6069809a09694860a0946e22f803603a92861ad949231f85e649089ce2a9910a8d4888295f80ca09a932d0a0c1d6069809a096948600d80ea4a186b65248c7e2bc8ae63318f264c7829627b940ea76945e1d69f2a1da942d03ac1a6026825a00d81d603a946e0ab86860ae8f26a289242694949239586d250b40eb069809a08480ea5248e561a2a36a29a942d096c09a06981d600d82820969242124946e1139a52524444f273a7228ad910a3c2942d096c2ba51b844e172825a4cb45cb0ae946e084875a1a081966619a02517428302681a60a09285124e42600d444f22d99ea503409b124844e02680363c8805290a9425124c44e02680360128f227c0860e2bc82e67a283e21249eb5113c5e60268036172844e48f81829888efa523444f075862222f809a1728036379910a8ada742210844e3be9331113c5ba113462318885ca02685e648d818200da6223be947d172c622179809a00d81a607587161eb85ca48d8182988947ea01a3c635aab024c545cb01285ca7d1832aad047af48f8182988948ea01a3c635a80fa9d0a7c6384471718885e6026803607587162e885ca0149425172c21201288be379910a8ad88429d085ca199a5ca47da3c649245cb952873a4b285ca4cc471748f81829889a52523462300d8f26694803602682ae069a8a2a419f4617981d62bc8ae63319f52188948e2e79415188cdb631faabe48f45e700d85e634b409b00d81d602686221c58f36))) (q (q (ReplayFast.packedGroup 5 0x33809a4a0927a22f875a6809272a0f910a8d490b237c928a3ce974e098829e4998c5249340cf00d925a07580824a0807e37c80ce026928a3ce8c7ea039a1a479801e006a756166870e6f640cf2bc80364968ae60268cc5020c0361ea925901fc07e588808102fc9f223e9399020c08202f93ca01f80823c68036078936902fc08200d81e64da408302080be97c8036030d7324e340bf075807e02080be00d875a03381520308c7e4de87a24d28276a948f12a429359030c8ae29a883aa9180c23af867a4b697ba27e8e464d24153075803622b8a6a20e875a4ce828e054aa460308ebe199aa524d692fe0328d71054c28e2a389122b98c6a31f937a1ab84a63cb80eea5b904a11889aa17f8559033e5f202040c322b8a6a25489662a6a74e90040bf00da5f24d4408301f81d602080ce02f942a22f815250d81564e980c2442a6c25b49301030caa627380c1055cc7e1d6972aa949421054c0361f7935102fc07e0208036075815205581da22b8a6a2a891224198dd22a29a529d7a4ae4ce8c6a19986d60a092da27ea53606f80be4a741db01f80821f78151055c15207580ce00d937a8bc93da22b8a6a2a891224198dd22a286ca1de911a31a8e4650189fa0559c3206f415727e875a244875e2b9801a52a80b602f80fa20a92c20c9867638b858680c90f6753415307580ce00d8af22b98cc6054937a52381564f681da180923d076c1564f688ae29a8a762738182964910a8ada3525b480fa1a3a22a37282522898a323b090e1055c8ae29a867e2a887564428b9a9b080ca03e944248f83724b08486127415331681d622b8a6a2a8910e428883a21740cf00d81d62bc8ae64969282033a2f2331928a31f8f1a03440cf007801a033a75600d925a49a81d605481561f59289055c8ae05541532bc8ae600d925a1f78cc5033d282075926a22b803649680ce497815231a887a434415322b86c24a28c7e33e8961034dc8e68640cf2bc8ae64a081d622b803649685d21a4a2f2331928a31f8f1a1cd81521ce408301f81d61e893f2020926a499883a2718f0a44390a21e8926629a885625840c34e986024874083075803601f87a24fc82860968a760ab82b609a8082030939e4e993e64ba879e27181961a38dca3c2910a8ad90e2289a619030c07e1e893f200d81d629d874a030943647794164cc8a6a1e789c606586762a6910a444a2b640990b28f791b298680d20338a2608290e237181da492824216291860778026) (ReplayFast.packedGroup 4 0x29d875a3c28e46442911231a90ee8f79a8e03390e64b68db61aa938d030e426020c07e00d80c20a98081030c0364de807e07580c24da89ca0a993523c2910a8d4848e694873e4e386660df40c327b8cbd020d37a37c934aa41a911019c0823828e6201f815600d819e48181be4ce85a602080c24da8e0a392827e27681d61d6875e4e381da261817e06d8ab64b69ab64de867a8d3814e31f8fce46e95222e3a3de0199349076c036067807e4e3808208580c24da827e0758cba097866603281da3c7937a4239351076c0820858036030819e4da827e097810e2ae41bf0208036030819e4da827e175419f0898081055c0820559d4609c8081055c08203080364daa0d22b9807e37c819e2a389f6a718afa37b8216067828a9c1415342e91ba5d340c30209ad202080c208980364ce920601f89ca0548a9e67f938e33da3924b6415329a9351033dc6a71b973e1fc9a65030c036020822601f81d6067a57654a866603280ce4d28a1203040cf02089fe09c807e37ca70e187408302081d601f803649680ce49e88460548f2203a415349e89ca68c8c4e49a883a29aa8ca3c240cf03381d64a08af200d925a2b9809a4a28cc631f80d1033c1d6020807e00d925a)) (q (ReplayFast.packedGroup 3 0x2bc8ae633180820a9803601f81d60308c7e1ea947d030c0d237c96ae6864083019804a01f403703082a601f8036033938e36d80c2020806637c81d62bc8ae605592da3c98f224da937a33189ca22f8c7e2a9910a42ca35222086a2123a6d606980ca285934a11882920c2920616a929d055d38ea298f264da40cf0308efa02040c3019807e00d84ae0aa84ae0129369020c0360308082019807e5d09369030c082019931a01f40830a9808200d80c24da81d6033934a23d89724d440cf01f8036030936a01981d603392061d69f2e4d4876a6809359033d35206088b61e789ca) (ReplayFast.packedGroup 2 0x19c6de33080fe239950e3b1929500dc0ce026808200d806601f91664c693c9026c6e603a8035020c0360268082019807e22180ce034807e0049429034c08200d9a1a0758af22b98cc66a18c7e80d94363169a81033c7aa00d40c3260a42d020c036026808200d8e6e030916e51a40c3))))) (ReplayFast.packedGroup 1 0xcf7f083527d8409ba8c809a3358cde7cf409b7aa8cce7a9408303b846101fe24626aa3c1))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(3,44646509),(13,105667),(18,21640823327),(20,16265550367),(22,13353360105097),(24,13766353039497),(25,34279866010),(31,17555459489951),(32,16380783053983),(38,8390129538383985),(42,13834129844359),(44,17133874524822),(47,65397473),(48,34426707161),(51,2143142813759340562441),(62,32260022326),(80,130809),(84,14786179920862793),(86,18973426985476),(87,4263983551901215),(97,9857674859519495),(99,4476743347355161),(100,1126029653132766198969486),(102,8774264967217305),(104,2365677533796441354402),(108,23376050819604),(115,1750639672488634376),(122,7892860485521439),(124,14864921996424),(128,8740407098905),(145,4475093413557815),(146,8777498014091400),(179,21998972989481),(191,8328092872223),(193,145115121196138077561203200518),(199,8389780305698958),(235,9024756070339272),(239,24204447887433),(277,4602058582188187817),(290,64072388),(299,25811808799),(309,19323208351257),(316,29493690908185),(338,17143544238728),(346,25549696675),(347,25953136288),(357,17005709205134),(362,2183901753897931289),(379,7330466882428970),(382,8385998045109290),(393,13079559566899),(394,49103007),(395,12426134022531080),(408,8178673266021000),(423,2374991012459119476905),(425,17618138120351),(429,66945695),(432,34288006839),(443,2039433621913493545),(446,5768587832183516713),(464,6697285622725691),(469,5787097014953344031),(477,28398218412575),(481,8050397425685),(484,7473269964059214),(485,14539889437851162),(492,34290114235),(496,16593398374030),(498,22005416229947),(502,65383065),(503,66974395),(504,109243),(512,13237654151786025),(513,14316375969927),(515,66962079),(523,8775229331034760),(527,14539888233579039),(528,55465244191),(545,21506589215),(564,6056750865802366991),(567,63292064),(587,8495335842613384),(588,1587452561877381652),(591,188199),(595,5588936221332884502),(597,1660426739395105288),(614,9024410723394747),(616,8705411282995336),(619,13288408174751),(633,17625669544610),(642,14522532571272),(643,59088543),(650,8053618664981),(655,8949636802314815),(657,7297001301545095),(668,17623907652668),(671,1750498386058690073),(677,63282889),(682,4088065321900617),(688,25168269336142),(690,4582918421183233567),(695,131285),(728,17143547118745),(730,4475091798226463),(740,1107159247667671765697690),(741,33468270233),(742,28398206598670),(758,25951813785),(773,32140282033),(776,66971873),(811,34290918095),(829,12428826978315801),(841,31871062705),(844,13696692466830),(854,17556951106722),(859,8175442373722153),(861,1034912703362023575055),(862,13654288373124100),(874,59085471),(876,437583660209506094909187190297),(878,9024343486066841),(887,93843),(889,47276409424),(895,8262059592213),(897,4257884219280223783),(899,8812405492381362),(904,17137102844064),(909,9024336491008674),(910,65893547),(912,9024342811586744),(915,8988945424400015),(916,8986473671521946),(924,2365785690830986116258),(933,65631907),(946,17695193801882),(948,529875341137587553456132),(953,586246145406093682909725838),(960,17551706388127),(977,9292596615844358),(978,11407790846519817),(983,31721608352),(987,8599651066922118),(992,8701967509033095),(998,12668855468180),(1000,27016025885188),(1002,1108825956161720947204),(1008,34418826945),(1011,2292129433137478712),(1026,1750639673706313776),(1030,32140284644),(1035,13357122403989),(1039,86681),(1041,8735442101279),(1044,7009610039469812233),(1050,109240),(1052,20969114578953),(1054,34410426544),(1060,9020686553354812),(1067,9019316173556233),(1072,4472270941077014),(1086,3841331969881567257),(1089,12955628209216041),(1097,34423014072),(1100,9023723262283944),(1103,66970319),(1107,30652330661),(1110,67224265),(1117,33483506335),(1122,17131724417160),(1123,4476743355236923),(1127,10280716258265604),(1129,17143547129506),(1131,4476739048717849),(1144,20080190573060),(1146,21043877537298),(1150,2003119425784651268),(1151,8315627931721765),(1154,1043991431966739938842),(1158,31720032416),(1160,5840507096467247620),(1162,31457640107),(1169,13081442861121),(1173,17625668504248),(1181,9859947973849620),(1190,17623906076732),(1192,2292129427896170009),(1194,6345191731852225033),(1198,16799408672916),(1203,4476807771352601),(1207,65389239),(1209,65397435),(1222,25801572895),(1224,1921998404075052634672),(1225,30253613728),(1229,8601228253128764),(1235,4474695597593),(1239,59089049),(1240,8459665037886001),(1241,13838695605385),(1243,66928281),(1244,65389215),(1248,65389243),(1249,13357525057173),(1252,24204447889485),(1254,59093200),(1256,1135530430408291286601890),(1258,14527771484197),(1259,25953136281),(1263,2962884457302622745110),(1264,16241463478332),(1268,23798297750),(1272,31990040206),(1299,11263474171670569),(1309,55919769),(1310,20081801185801),(1314,2183831177381321289),(1325,22724817544),(1326,41759374),(1330,2183901958441824276),(1332,4474127646628019743),(1333,34425135785),(1334,8950050333473947),(1336,896326703490107719194),(1349,21640813087),(1350,1921998196476869644842),(1351,2143576213353649967630),(1356,34274628767),(1357,62758091),(1359,81558),(1372,13214706598431),(1374,17139789022342),(1375,9859809325362184),(1376,4476739050561561),(1378,4475983136579615),(1382,14645434902935071),(1385,2198916445158978658377),(1412,26080788114),(1416,127713),(1430,32926679194),(1444,4403832715783238252),(1447,64072357),(1449,39353339401),(1450,10351428197436937),(1451,17694254546624),(1453,2292128671981926448),(1455,2021313873752902159),(1456,9023792384938672),(1457,191271),(1459,20217633197577),(1463,2290119863566098463),(1473,4472889415843353),(1476,54345366),(1481,8988945424400022),(1482,4475987439157791),(1484,130719),(1488,30249382431),(1492,4294264730930463890),(1493,4476739050552857),(1500,4617889883009338405),(1503,34408321189),(1510,2347066505970300780063),(1554,2292093693768267320),(1576,20218437193225),(1621,4330928912239732817),(1624,8495814055645838),(1710,109216),(1888,4261783857282585),(1894,2183901960056381496),(2024,3465321331036290591),(2100,66962073),(2116,34291162807),(2145,1135437345850348567281177),(2254,3608236054414376472),(2356,66942642),(2370,4476743348141593),(2495,22076029452862),(2523,63282886),(2574,16589900837033),(2711,67217605),(2717,7895059508793375)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfa9d111b6c116047873e1118d4d04ccf220d585e204c43c320caa9104cc4a61d187360f083ce1118131195ce6e195439f00b8fa90d8cf3e11f43573c884a61b682a61a187450ccc3620d5839e0cca0ea0cba0390ccc3325dc43637f29fba0db833e73d839e7db43570d89d5a0d59d410d8c3629f746eb17b83e27ea46df82583de83d46db12986223c886ad1b4c6d21b683ea0fd9e611b6de260f89e211b4de2e79b83de7a546af52786ae1e6a1091abe8c60f89fb91aac75e1d8889200d46934f086921aa83e20ff9f8d1aadfb20fc9f711a4d3c2a3b840281a46870eca2e1196c75e1d8803623aa715192e2ea192465332a8bc635346233c891660a98622192ce3a3a7462717aa6e9188cf221299a39187c03a2cb91f9184c6127efa07e0f7a0d5184c61281483f67dd46130fa83e27e646033998d8a3a645ff7d69f5e0f89f65179c5e680783de80845e70fd83ea806403320c8031175ccb600d8c9d0baca760ba45d3366a88d068ca02390a2be0688db9173c00e7b645cb0039e8116bce3a298457b0878651030c0c28c743031d086260c0861679945731348d65156ce623bb8e9d14ece7a196453753495f619a960d14bc4b68ab851f167858654144c343ca68912fca0217da5c112ec9d6425a3de9be87fd12dc4b6530a2ae53744b712d967a16696d912dc58a8ab9695107cd8235944172cf83aa30243db27e88210eec0460b187f600999b90eddc8a25289b627095a10c0c6267ae42c32d2a989093c5f22fa409330c83d9016c346aa440332db8fad000c5366c583ba6c184b668280326a7890e3129b2600084de13e9b0e0939b49000c4c26c583ba6c19b121bd890e3129b2600c9a9ea7b8002682899225d9b4a02489222c9953a01681f9000da0a00c9a9e0ee82d2244890e246898e264897612f9b1200084ee6d280920c09b262488b260eda9ee01681faa9a95963809b360e382c25d4405b0ca80326a782d2016ab1e0e299e66cd9ade380aa925b18d7d0eddb160ee84b66c143036c583ba6c1890e31284b5024db1207299920459a41000da0a6c3851e000832a12f9b126c580326a782d20729992690805a0e283b66799ade6cd8522aa48ffa8b5841614b4003147832a6829b0e04f84be6c486e60249ade14885ae40c9036413a2ca3e984ba0568ac60008301024c51e6c39a0a12f80326a78a52243898e26489760e2838e66481fa1079b3600980928bd815a6c98fb2a9a823a09e8b12420956252995161df451f12f80326a78f6a14344bf17883ba6c19b1600c9a9ea7b84b70ff9b39105c6121059b1d07fc99225d81fa08d81fd107c90e26289768bb88290eec12269043932c5833a2d98bb10b0cb72107403300c853a09bc97604a81222ac409324384b500cc0326c4853a09b83926b783ba6cd855a66480922ca802a14796a60b0426f6d4851e156999200a84be0248b2a14e80326c482c23f98fee4138f8a15c9ade15e9b3610699e6010812a09b808d15eca4e2638e2e34ea3aa3ce457301182c66cd8e2e34e8c121f4808d156c11a14e451f14e855a6cd836a147455b6d484be14e80326c48a4e2638e2e34e8f3a8ea9ade0cd851f046999112fc53a00c84be6c440936d28092130ce926d444bf1c89a41024c4be6c540336c58032024441f24589122cca7fd105c71e6d4426f1fd9b2d00cc0321309a4100cdb1600c9ade1059b1e1ba8a522938652264841a09b99e62628a4a10788a26d0898e8ea8916246851e136830a15695ba58796320d98c7e6cd9b5234e9629156caca690886e04d9b2d147db1e1ba858226389926c38572184851e5d144b71f487f21e29b25108c0420234033243855a12d8032108853b0249b1500cdb1600c80930fd9b0500cc33200c80926c9803a67991fa6d0842612d40933fc91023fb8f8a0cc890e1729b2e15e9b36206a2aa66487d200a80460248539172c90ea149b36920878a2d99b4a1f48e022ed457b2438c4a6ce8b663398bb22eb87d2380a78a6d2403300c890e15644b724384b6156cb2e2c89b263129b3912dc4b63fe8fea00cd19e00c853b682853708d9a4112ddb1e149833224384b68b28fe614da61e0c09b362af919e00e802a6c9881a66445370cc890e000804646791e26648b2e6cd881a6c944b76c59b1e149898e16089920bc857a0cc8a52293891624686521369b0e3eb86122b184b5130c72e6d4405b244891a01644bf10083ea6ce449f68581ca668449366281ca681444f25d89790a4c84e0a443bf2dbaaae0dfc93e32243733fd80890beeaae4008f9e03642b701296350abe7825bd429309087ea41d90c6234428f3ce8e263a8428b1fc9d910a1c7f21e0428319f875509cc6ce393426b00c8fa1098c66e2da425b0b4aa9d094cf12279424f2c98a29090cb1e48842270298a45079ca6a2aa41934f88191076c9c296c41d708ba54106fc27646841a706590c1067c9c60ef417f273a51d05ec0a2201415719f9fa103ac17a89640930728091034cc4aa64a7d5) (ReplayFast.packedGroup 6 0x7083210d2c34a41447572c596bd1d4ce82266474b1a295990efc6e655c431f175831e1d2431721b83bd088c4ce08842731d7876209c41bb06e831615d474b1758ee51d1cf12535474337685c638f473f22580351c5cbc235347030b582da11446df00da9851b6c67e5b740972eea93602546c719c87c91afcc7e5ef46b785a86f286446a73639be91a6cb46209468f9389eb5181ddf67ba89227bf45e733080368e242972a2a56e2e5999e1b58e720a541ef17081ed16ac3c6ad383c9067c486067456f23288c264142bb2958e990a5c5de3768db909ecdb616a42732288035067c3caac283c5063e10a1ca9e95054c27a60a819e0549652508941e4e1a63d054c1520a7a6ba054c2a655b815264d8272650827a60a868a063993e3c682027c686a25e9427b0ae9422507827a594869a40ba63d09ec56e64f8272650815264d827aa2993ae5e9427b09c815264d827a650956e080829515bc2ba17a8e2209ec27a0a9988909ec60659486be09e82bb1b7988909ed7a609e8272650815264d82020a7956d09ec27a594427309c96521cf9a52622427309c982a1ad819f622865e06742731b382ba8f2827a26a8272a5742bb1c098890a5c56e5e941530a596521c5988a054813264e41530a596521c5988a3c982ba55b81821d0994229e8fc20af8f32456992a8c7993e6368c7e22e879e26c8db605490e6288868d0a5c6c60a586da17942970ae956e169859a62297a63c982961a946db1d0994236d87450aec74265082ba62286da5e98606594a5523c5993e1638f1e64e8dca1d1ca0e36a992a636a9a205447433bd8742704956d1d0d42250787423c39a9a8f1a43e594993e5e9982aac08d6a3084743622860620396511c0c606594942250787a5067c606594819e5cc9941067c19e60a86df181a5f2594419f395860659482761d098da067870264d86de64a80f25c494ba06d956e4b397a51b7ce56181965222d8e5a442a3528d386dd1c0c6065948476179e4f664e419f1d098da181965209d819e64d86065948a0e64a8e5619c87025ad905631fa35264e9c0645d993d067ce5619c860659489c61c096b64188c6a8eb819e2a9993a22d85e51d0c60659482763959422507a3ba55b92ce1b7e70e5e946071b9871664d873e650867e1b7993a1d0860660a8842098905623388be1c098da64a931a11e993e97f97011d0c65e60a8607181a50e5e946df18197a61c59936508941e46986de64f46071c599361cf9942508941e080a8a655b993e280a5ee1c599361cf99429b0910a415a8a664f820255b867e64ea5360679702636860688d8d9a407473f1c599361b7814264f4717588993e1bac6e65d046df1b993191b6e48655b86da588993d1b6c6da90396511b6e4ba06097029889c1a60a46c74dc993d179c5e664a433b0ce9cfd1a3ca1e9c4462332987c117fc8c239645ef1b18cb6a6741cf27381cd179c0f223a889a4528a5a34c44a77a19e460f79eb10acc5ee0ac83ea1b742b31ba9fd504cc1320ac84a63c8a431110c0b627fa61651daaf50d5c4420f241331298f220d5813297582ee178874604981161298d4e1789ac6a534547178a9ed04cc13217982a61299e2504cc5e60d584a61888f22a8786e6332871604c811604781021cf8d4e76e844617f83c30d183c104cc71612986220d5aa1e17986e63329cd21d0835612986223c8a86604caa1e1c585e673483761a48c621b685fe2e1854635380d2111882695289ae1a39f7d151cc4ea1984a63c888a623e88f623a8d0e04987461cf858219985451c5c4a61888f220d5a86604caa1e1a48c6217986da1b98cca0f8871673783761d085fe1d2812678b474b2e184a63c88d4e11180d295289ae7f388261a3d6fa1a3967d1d0c37620c82c51c5c4a6a8786e6332811604781021cf8d4e76f844617faa020f046db1f4878e1b683e27f487e61fc9fd60479cdd1b6df821f987f217b811e73445e718884a60d58692318aa1e1b683f60f785e61f4878e82487e61fc85ee0479d15179cf22a19835604c86da0f783f61298622a878692332871623d8d4e1d085e62e184461cf811603488251d0c35e2c5839244d904eaa49dca0409d1600a87391c5c35612986223c8a86604caa1e1b6835e0f783f62c586923188cca1e3a09200e87163538742179873a0e49d1644d8102413aa92772474359f844695289ae82396fa1a3c68e56f47170499e6d1b6c35612986223c8a86604caa1e2c586923188c4e33286da1c586f600a874222988fa23d88ea34381261e387461cf8582199874a1fc873a151474b83c83ea81745475bb96e653196e259f883a29a818a217909e40985462538dae90b96f91d0c4a61888f220d587161bd802aa8786da2c586923188cca35387421ce85e611187511d0c7d21fd87f21e3a11d1cec0462d9a93d1c5cf2218884a6a8786da1a48c62332811604781021cf8d4e11185e67988b160fa9dce1b78d761f487e61e3a0f11b6c4a60ce836a17986da1bddd2e)) (q (ReplayFast.packedGroup 6 0x5440ab05d80a92b9d85a581805260b40ab02aa27d288deee33c9ef11f5ca222b99caa0dd9e3d0cbc32e2c290ae1f5432f2c29cf60cb9d0d2c2dd4242b9fb907ac1ea571417fabb817d2bec01255d4ae7288835e0d69cc12b2ca669614ac727381823f2a97d18bc9ce060862ea5f44bf6778d9a12f8dcea86a4eeac791892aace2e44a4a1f0b7a531091c24603e49f319286ad268c9a22328aa9268d57622f95691f0cbf25b047af1b387ad063c7c2063407f01f8a1e54c46c344490ee1668db271b44571b0845506fc73e06f499b16689f1070c59e070484721189a122ec91a26642430dd82411c0cb0a22e46273c68625107ce66107431f04781021cf827606a42731c0831d064c272064473b0d48739110d9f211041a33c481a10eec3520ee4abf3a0a7e9114e62e0c2a6261144aab22b95852a8c00e7c44a9f2a380f90a0c67e0a04a9ba6a92aa71a4a8f99ba57d29ed03a3e14a1b2e08d4d285c5a6277428341582828ada3522868a1669e4a3f88c959126ec0f6ae6495726daae9248c9227a744571b584551d3c0261d3459326e8955055ca3e05541c3070912e164978129dd6da12b95b9291d4a212b954528ac1ca72c4a272b4a98d288dcb27a9836a7894a1304aa15d055c156acb9785055c1562844a1f10fa95d284d5fe57649f336fa2e514ec6ca14e49e79c380f9277c672612495729b8955275dcb27a787f27a949d34e6898654f49b344b84b526bc27e9958ab126ac00e731497b68e86ad258c96225e428700b8285268d932644994622a995d266c21a298497b86b9d661fca199211ea5a21148b708594d91cfc75e1d8873d07ec99207e488f2238b890dfcc1e22d837d25cc9aa3e0496f0729e1525ac1227bd405f017a289259c1167bd449f1279bb50fbe07e85a83ee7ef4963258a19e1fd9d61258c7e61fa9d69251c94686f495f7379d6e0fb9d15247c91e86c495b8239fce0fba191252c98226849477f683ee82643370cd831524fdbf624ec8027bb491f82583ee7f5490b08b8c362394907729a24e25148ef1daa19d188c2d218841ab06aa265239c84a20048d32638a4e3b640eb03aa2ed231cc1e0c5488f25f8e3121fdc166fb892268548670c6886521dc3fa86f487378b83fa7bd42431fc8241215c7d21faa6328684813a1c88010dfcb6e0dfaacd200c22e298475b0b6a28238e474f07281591aac1267bd40db01080d9188cb52175414b2048c9504fc13e21e8802052441b01082cbad6808d052dd760528872106ab3a21ca1ba75d841a87087f68428cf2a7b903e0ca8b4a0b48c9686a802e2c4873a813838685c82ca309a7362e081321d184c25039216169939d0b2e10a870a1d20b2887d106e9ee0ca8b4a84286860e3a1728138046406a1d262890023e29f0208d8f4678642cb75da1aa424824300b8b1205bc422a4daab5052e10a75d9c1e7089fe200a835a090a1ba106a1c233c87f62c5873a81382d60b288261d68c4a2d180d226987ba1ef900e89f816e3db8f4e0528d622c042cb106a1c275d9fe200a824286e87f6842835a2c58cf21cea04e9f582ca2159de1106cb327079c221ab82da30ca2ea319821e1968e6e298a87203d8622130424375da10a7f8835a00a810e77882428708b160b28b469f587d223d84229cd888e3e342cb7f88b1675da10a0d6802a42484223de8f8e1ab904e440805aaada04e10ca1d1090cb32348887504fc13e04688c504fdd761aa88c6676a1c2090832a0d4837a3daa2c6813a172875a1aa10184de13d874e00b841a82aa15a7869de20b280c604f8f4a010a87d090d9da0b49d768738242048812a209875a8bb89e23d8a5dd090c12a042a1ba778804209048c729c888368c8649090cc96220a1aa00baa6e090486737780211dfd8a224f877d1aae1ce7f888667f89d7687383ee82a86aa0cd88c51aae1ce7f883ee82a9d761aa87d20fba0aa104a1d200a840e77880420238f7a413aaae231c40681346ab1aa812a86e46ab104a1d20b6a1ce2298cd222086aa231a1aa1e2a63235081225bc817a97748c7220a1d28738cd221396e212898e122eccceaac48b39a3a2ed226cb4a6b3488f440aab687448831fd87ea870a63286a487f77881067c0487b0459f0121dcc6630c86ad21cc1267c048670fea109206c81a529485710b86ad214d092870484774298f2231992d20cc01265d481b8ce9561203c4ee15d41eb07a97391a2c80e1a2979a634480f58a967219c96091a2c67e1a297fd201c05265d48030489f011ffe2623a88e3a1a447fb0039ef51f5c3427db47c31c987227c047af264898e5c947ab36f858e38547a3380a0f903fc8ea03f479f36f858e57346fb200909a1be479b3c78ef659c478306293bd1dfcb6e32245ef1aa9be5093cd9e09340ff03f85ed174cf12174451f168851d14bc6e614b429300b82910a1cb120a140c33bd80c115cce7e15c441f373841d090c02e090477b9d78c9a3288cae00da2bd1dcc5f238d419b0a681991dbce6e3834323) (ReplayFast.packedGroup 6 0x2508a3d069d23a0698f1a16f41a70698a921b98af917ccd9a89845eb17a95420698a922be45eb56a8eaa1b9931a02a44bf3aa81e256484be2a49aba0a9824d12fe6be004424f2b789423ce41e3078824e28d81e30788a9202a41e30788f3a06c81e20668f39078dc1204f81e20048ade93981d612f98d262d962aab497fd12fe4e6075865e61883be58241e3078817295c85f612f45a333da23102ac01258880a9164cc9e17b41b30b782d205c85f614140ab00482aa00481a602a997e633a28e647994e6ae996e1da878a164966e7ba865e618a46605381b2433a6c294380f9164d4821e940ab16888fa02a41c70b482daa40869102ac4ae02a94b21e6962a071a6be59941c736d85a627696568a3964649f8c8217a905e59888aa1da8a6e240859289d909e429a45e43581c606c45eb1da8a6e20d8a56296823a05381b253290da35a90aa2188ea1168c4ae8a3a9da17a85a21e29646a42965517ad1462ae89862ea45a3a7696665158c062ae41a7015801351981a616899461b9801265d85bf1dc9b7618985ea2f1a24a44c45a365181a61b98f1a20c44e74958d9a107cbee3a6429f8f584e61cd424f0a78bd906ec9fa1d041a763081ba5cd85f259a9466069841e615934e066959d069d8c206e93625cd85f259a81a665d85a2093959ea9291ae6159c3265e424f630997617c83be59a41bb17c966a06998c2706985619781ba65d9d820ef959d06ec1a637698c2706985619785f259a85be3779466093997a41184aa06e802117ce392069441f94381a7069966a51987a50bac27606a41a703e82ea630959e162a186630959e162819619d9466087868a11a93621b6997a5d5a81e25381a665d82f212a86561078d9a17c83d6303850e0f2816a32846db1b2a4ae65d8052651468b630860e16286765c1870665e87821b2a4ae65d42eb6518806519819b17d8199075c29a91a40ab93980aaa3e962902ac0aa4db829a075a46a58241d702a8eee398829a49f8172949a75a0069666595a6765918f72304865e23b40ab02aa4e659c40ab1b98eaa0a680aa3cea4e659a81721f6966629989b6919a2de2a7960902ac0aa05c876102ac29a3aa86e649f80aa599a48691aa34203e868a5828f160818e5695f966e46d858e26f8fce59581d60ba8f72236966102ae44a68080aa992461719786d9173d61619796010f7c00217383e20f79ab1173db5e0fa9aa5172ce9208c85ca17892b9172cad6007c21e086801d003cf6aa7b87a23a99b760bba2e22b48d321cb871a89882e617385ca1fe800e2a89f3e5a486165ae837a04689a934cc2ee2b4a2620b982a63d74d2f65b986265faad259b4cff85a8e0286f4cfb0fca0591e8c4f613e82ee5df8b4a1caa775196c65a33e83f24cd87a28354cfb81ca052380a065339c23aa7b82ee2d4a5a5333e1b27f583fa83d487321c9ef678b83fa7a5445730f82bd006c01a1154cc700696111b3c01a1b340ab00680a915ac01a15a4cbf006a5a11d6c01a1d641ab00681a909cc01a09c4cbb006aa89068c01a06844c300684c132bc01a8f64ca7006a595328c01aa6047730068771327c01a9df4c9b00690f1324c01a4d94c8f0069579066c01a0664b630068b611e9c01a1e94c8b00693a1321c01aaec4b930068b91320c01aa154c7b006a96531cc01aaef4c57006902d314c01a9844c37006a599306c01a8944c0f006911d302c01a9774c07006a3cd2fdc01a3564bef006a5a92fac01a97b4bc7006a60d2edc01a8af4baf006a4592c0c01a89f449b00691710afc01a2c040230068021015e4260af8a823c9a26a25da6f2126932604a80565df89f12eac10e8994b970f8a86d196e13e196a0e52dbcb6e80183ea8314b6f10083f27e248772db9fda21da0f92dbcb6e0fd840284f4b6f80183fe7eb4af30f89cd12b6c43604e4a9b0e082ed29cca7a16d49ff6af9ac2298453b08782da0b7853926bc10a04a89ad249c44e2ac491339b8e951d8c27ea52475f065867626d8b6d1cfc18a1668a99196ce0285140371a4872e486401f16e84d9006c7621d78036a83865a2bc8ada31980362a18762244801e00689263d78126041873d249da12ae147271009fb9176c72629ca0760fca149132c76624a89260538d6a08e8c4a96944570a689fea8f424f17686d60c2a2d237a85be093848611584ca8e346ff0a0867e1bf4a13053862e06191520c1c30624a4a0f03c81bd23eca0e03b803626b81aa23e8a112aacaaa0cb4b83a828fb649d4b6f464a5352dae38210ca3d1218cc4e21846cf038a5dd01fc27e1b3807d2d7c3fe0f9a09a8298e0281f472729c83e20ffa0cd120d29a120a0120fc9f95120c3ea100a0cd114c482114418f1c9872a063887321c83f647f487378983fe790418f21c818d115c5e61154b232cfa2b12becafa56a46df03d86dd198cbd21984867901aa1915ac56a2198c1902ac0aa8cf4b1f339a0f902bc0ae3d84b1b145814614246c336f9112a1786c12c2ca6a766417729a8a66))) (q (q (ReplayFast.packedGroup 6 0x233959616282466f087f266645cb14285fa243898e26486121729be2a7b85020ea838213a9c927209afe15d9bae38085225f2461317e898e25da5c1172c5fa22681fa11a8c4e142890e0a7a2f60ed9a2e6759c5a1729596563955603c8b9e1fa8245172dbe207299d5142c50a29485c9142c50aa7b823616ec89a0e082d22628992320810a01d450b16e84ee14245bb16e8611186d99a38099d1184c5621c3800267685fa243829e8bd871207e871a7139bd668a9ba671d99ce1fc81ca184861a544471b0fc86111c4d496143470f0b484060b9840e2b49ace201461367685fa243829e8bd898e2649bb621f9bee6e59c022d48f6a5258a9a28299a212785766ba87f214894ed17eca5213d85cb048823916eca52293998d0a7c29e243a2ed158c502142ca4e3a8429f0b4898a25d829e043811e201882a12dc38e8b8435729482390a7c98a25d8822ac7881d00dc48e00d41332098c4a03487be302405f73b83ea7484037017835600d870e8ba403701787120a7854600d8c5604ca9010d5c05e0a782361518979018c4b60fd80610a7c05e0d58a3a8ba821ea4ba4661ca829d129dad60fd9b890f3de467ac83f67bf435701785460d5805e1ca86ad0d5c05e178a9ee1b440632bc9cd5017c3ce28780628929b660178b4aa7ba7362fb8e9a1c78356919823aaf08b010d5db6601783ce0188a1e8928b4a2fb8e9a1c784ea1dba736a7babc2320405f0d59b6628e83ce2878a420f786ae3a2805e0858a623018a0ea6543576d980620f3871a287a24a3a68bee2d2871a8f586a221940630f391261238062a9c8a3a15740636b4a8fa93282a64498d2a3428d1e12383ce017969ea7ba83a01881020d5406304e806211643cf3a4830312390790abc2ae3d39b720f89b310abc0020f89b6d00dc0363a4805d07aea1e33c8cda17e81ea84042273d38c6507ac3ea7ed405f3c882a612384a6015a8fa0f78a4200da24aa408ad63c68efa3a29aba32083021848732145850a05382321588f4e298805e31981aa2cc8226a878d6e0f38e0207a970e0ab972d0c0c2a600d848ea408c826ae8e8a3be8f1a2b5a24a015a8fa0f78a42160871225185e216e84e2172a18a053907e37b83020178ae61f5817656d817e52f405f0298a0601745631588ded251c5ca08e491f25fa3a5241dda275a83f2748490379e9eee0fa9e3923ecad291982e523bde3a7cd84027bb45af68485ad201c992262891a201486325f898601d483378a9eda1009ec5177c5de25647db24787da0fc84027e147db83083ea800479f73483f273c4717820a1660faa9ee7f042bb30ba4560ae46f72db8945113c44e2ab45df17783f20fa9fe9177df7e100a0ad175c5d61cf8bc232a87da21845d73608d921bd85d61c541a317781a11cfce9a20c8ea514fc18a1c1879e415905a418902643ba3de8eb853e3858b0e1cf467b19e870641590628d4a3aea3aa34d23ac4321a441a32808f120688e422b48aee1bd48db049a46506ae872a65869103bc0ee06a477b3bf8e621de8e99234ce623bb8bf63a648ab29a9391223c116919488b060867e1c1a48e415905a28ca3528f7957e3ad479b2bf8799069ccda069424f9af824d218cdd622345bf3c485bd1b3c6ba2da44531a88451057c02e057445709d86cd059c2da115409f0a6809e2c0823a05980210b7c2de35882bd210e7d69a38c49139cd9a3c48ea61748a1e139483766a890509cc6ba09c48333998ca51bdcca62fb8e9d14bc65e51344b71bd9cd5070c9b214b84b607095451cdc73674c480701d80211f6cb7e28647c31f987f674683ea73943ef0fb87c27dd840282147c30fa83f27f147a31e89aa66b283fe6ac47a31e883f61009b791e8dc0a0fe9b5d1e6cbb615c47731dca1311e0c16a00847531e0879a1d49cd51e6c3fa0ff9cdd1e0dd3e73c83f675b47731009fa91d4c40274b47430fd9ff11cdc3f6739472f0fd9fed1b6c04666e98a107ec97607e44572dc84551a2c9ca3809b9aa72465722295350bec04e0be465323aa995189c8c222b963917dc6de17ac30a12184590a5ceee0a545bf12589fa2fc88f61f086523188c5e32f457b2738a7d12fce6e15e425f09784be84583e282b44bf0ff8cf9097e19282383e683b4247340aa2e2a941bf03b81bd06dcb8a0af41a72c487e62d68ed1057cb121fc873903cc0f252c923a1e940f303c95ae069814256a815e3698c2206d415f03c95ae069814256a815e31a81b603c95ae05095aa3bd8c229af915a5748d6a564955e561948a55d415f03c95ae069814256a815e3bd81b74c68011057c0f256b81a605095aa5508e622a2923a457a42e23480fa2608bae1d49526197815e451801103cc0f206d80f903ce50e54980f252ca6ee21080fa44284be17aa2324b7801106dc0f252ca6c244281a65508eaa02a82fe16f40f303ca5f254940f309d85f608580f209781b603ea57e470a3ae9c68a3d03cd57617d8a6a08580f29c2824503cc0f226845f73aa80a916fd5aa) (ReplayFast.packedGroup 6 0x14443a32ae822e11341eb00083a230a8c2e2a088ba99f8a923098c323178aee2bd82aa4e68c821f380c22aea46628980aa15584da15481ea105c10a04688610e8cc2a30b80022a088ba3098c322bb82b20e8821e08b8aba10584da155810a119441700083a208b8aba3a485110e8cc2e30c8c2a27f93aa15f8f4d000cc2e30980029e9803630c8c2a07d83a208b85360a781220f743a30e880029a38c4a30a8c2e00d81f622e8c5e2bd802240380a60f6a4daace43a330a8c2e00d81f622e8af605e80210abddf228a9e91000c03630b8c263178c2a2bd81f622e868a24f80022bd8c5e3098c2a30b803630c81f622e868a0ab822e79e8af630a8c5e3098036000a9ee2b481f630b88ba1a282ae087822e0b88ca200286820caa7d62bb8ae20f8865a3a49ea21058a9a0e8850e136851a7cc9f1e1869e59196c65a84e42af30c82ae3d3468330b8c3230a8232a1382af07e82ad000c69e2bd8c5e3098c2a30b8ad200d8c3207d88ba1a2868208989fe0fa80011a7caf63178c2630a8c2e00d8c3207d88ba1a29bf620089011a2c592211468308b8901196c12a0489f39193c12621c4223038822233145e38b188250b7cb361d682de19345af06c8199157c49683f45471ca800d138c5ca21c434f20088710cecbee3a840cf0d39d56033833a73640cf0da80cd137c9829eb44532c1a84e68d9a4a0fd9a590edcd8a36882bd015c3fe0fc9dfd007c056007437378183e2783434b85a9e16855a04675b834a009804635e43670d98cee2c7436786b8cea83d414b83fa1be337a1c5026c65a0158b5e2e58cfd007d336007a145015d3360ff83e2832401f0fca071003c48e01587320d9800e295a2c266d84de063400f123801e6938366692800e08c85ad015c00e123801e6929a4e0d9922a3108c46a13400f123836601584e20079df20b68f22003a776919823a0ca85e213ba6262c087327a4842a1a89e8e7ab803e794aa9a1488ffa03e8fa6026874eac79cb1015c48e1a08365007c5460d9848e007855e21c868a1cc8ada1238366007855e21c868a1cc922a2b482ee2b8a8fa01585460b688a60438c060dc869e114842a1ac83ca0528d3620d8f1a0ed469f007a9411a2d14e2b4a9420b9437311c88721cc922a2b48c3e0bb809a052838e1a29f4a7c99cc69939e5eab3802e0dc468b0ff8cd67be43b70ed80f200480fa34b86c2379401f08c85460d982da1238782007a2c28ba82e638e88721a28ad213d8a620bb873210d9b8d007c2320d9848e1a587320079a451a2da7e0ff9a59151c366123854606388728ba8a3a3a299b51a0c872157e4668ba45470d9848e151914e13d88f9151c4e2ac786e61cc922a2b48c3e0bb809a0e285460ff9f3e79784360f09db5151c73248a8ad20bb838aac784e230f809a1b99ef279584360f09db1138ca3a15187310d9c48e00d8f5d063c2a6123818e3a48871063c036063401f138a46608e82e62bb801d063c18e12386920d9863a157436712386921e883968b082e638e8aeea8686a2200873106dc98a24581b50d3dd560d9834d186c02e1fc861301199ba5b345fb2ff869d0dcc0460dc45df836a0e21fc9d29172e2c238e88010a8e4d239d41f37ba9efa72d9ef27a5824276c41c727d82a22ad935e047812a0718c5207c45bb0b482da1a4457733387720ff83f6800456f73a8ede3098bad158cea23a68ca63ce42231e0822109cc49609c454f3bda9fd119c54e154846514dcf4e239450b39b8e39127c95e1e784020fa9d25124e2623a881561b88e6a0b985dd0d3c34e0de9ccd0e0c38214d962e1a097810e0c536600435730f8c261a442870858c5608e426f11d861507fcf3a6a49a969bc41fb07e82a6294823a15885baa7b41fb04685fa07f826e67682d208d828607e83f20008406103880507ec26e08d99da07e850a17e890e0a7a2f67139bd671d99ce68a87f207295550a1c50a17e890e0a7a2f66fb99a21279c021fc955509bc1fa158835507ec49609b81fa17e82866769bcd0a1c5fa226999a243829e8bd9bc22d2850a292898a1fc990204a8c1622499566f141fb15d889a142890e0a7a2f615b85ca0de81fa0729a1e1fc82865ba987241b8382162904e5aa849107ec5fa22681fa142890e0a7a2f6563955603c88ce1fc812a70f45cb15d85ca2269982243829e8bd99ae2e3850a17e898e25d8e9238f99d21868dfe65b9966233812a1fb456f226856e67699c515bc5fa226857607e85ca313850a11a890e0a7a2f66769c463a4890e263897638f9a2671e81ca1e19596563856e03c45772268c4e14285fa11a890e0a7a2f62638992a7b85020ea838213a8576184870e1c49c466bc99c671e9ba200b852235791825f080fa15bc56e1a24713263899217e8576142890e0a7a2f61868e026ea9c526be87f214897911c3dbc26669b926f79bce3578b2645e8285184c50a243898e25d85fa140a9ee0ea8e3e264838213a85762268c4e11a829e8bd996e62e990a65997ca05c89c6)) (q (ReplayFast.packedGroup 6 0x1a804e2599d6e01b86aa86c813a21b82a60238072629ab9a2159879023c026013806e1aaa1b27f7896675b802a0ca8006871a0fe81188561b6407310a839a1ad406f0099fde013896675b802a0ca8006871a0fe1499dde86f8b16186816d013c0267f78006871a0fe1499dde01a804e86f835e1aaa1b221b971eae6889e5bc897e5c287f62309d6e00481162ac404f001804e2599d6e1aaa1c61499dde01aa1b221b971eae688565bc404f0099fde83f835a0f04027009a04683f8006871804e016cce2184404f259804e1a1a16a01c9ef5013c06e75b402783f84b686f80260dd83c1009c00612d814a86f8526777a0fe87180260139d6e0908c96868404f01a811e0e2a1b25bca2c61f9a1a1009c00612d814a86fa1c683f8526777806aae680268b1971e868886e090a1b20479d6d009c7d2001814a86fa0fe01a80ba0e1830a75ba16a03e8026163859a41c847d009c0962ee858a0d84007001a04601384b686fa0fe001a0460139ef60459d6e0dd806a111a192049a1b233c87f600986f285a838617896f1009e1be0139ef60459d6e049a1b21fda0fe33c83760a98526777806a00996d5013c00623aa045001def6049a0fe0459d6e0d0a1b20168b7200186920d582e610ea192013821e0b7404f7f7811675b8526777804e872808e85585320bd902251e408f7f7a1ca2ca811675b802a0b284d21fa81662cea1a1001e0fe0459d6e0d0805a2dc82f216e86862cfa16a02384760019e16072834a13b8339001cb3e0d08526777804e01a850213aa1ca85585220bd8ffa3ff90028b5903a3e291ea16c800637caa26108408f016868685a80730459d6e01a829a08d896e03c406f86f815e86882c68b1405b7bda1be016811675b405b83f9ef61499dde016900644083462d9812686c83ba33c87f678587562ec9fde2c38502872406b157896675b806a868806e86c87ea00b808e026852677780c601ca1cd031dd6e010846a868a1b21fa802e332a1be2098d460dd8422111843232c8f7a864a09e5be8f92031853619f80d501cc0423328d16871886e0e484223de8f8e3e28f9243f90ca40580de0368ac2235847e03186fe1bc851a827406f01aa1a22599d6e15fa1ce86f8d3e346a0fe871824277781127bd406b125806a86f896675b808e0b5809a83f837606b806e1aa8d523518546112ab46111843232c8552864849a191a07aaaa406f259806a023807201b827223d81261e28c961a4831b1e38ad29cc82e509cdd6e703827106bc96675b806a023809a70381ae01c806e1aa827309c9fde0cf869109ccc968bb84de3d041af06bab460c98d462b388f61e341af0b5a2c60088b1a24d84c6141406b149896615f8b3a8738d3a7029c0e023a632026806aaca8d162fc8b7e0b5813a00881ae2028de21598272172845d01ac57e8738d3a83f8d16871a6322fca1b22599d6e02382d6026801601a85ee777813a21b831a0e497225a1841a85a858e0a996c9106c5460a686090e4c36e0d6a16a1a19fdd023e0460f0808e0d0835283f860286f408f026839202387d2106a1a298ca1be186c7f6184c6aa86c441b332815e1faa1be15fa1b10e4c02e00aa1a28b19fdd023c046332808e3e39102106a1be0e4873a1849fde2c3a1ca13e84ee381441b106860334ea1cd106e0fe1b68601026c32a0269fde186a1be2f88bfa15f878e86ca1a22cb803a2599d6e1fa9ef6041841a777461b2598b8e1499dde128809a1a49fde83f85ba75b83c60cf8432049a1c6090a1a2a58830e302457f34da1cd026c09a0f0c96675b409b186a1be332809a868815e15fa045026c65218684a216e8cca8bb8c961f488f62788d4602b80267778106302402786fa0fe0ca83c2811838610c8536009847e7859012140863e0268bb915fc61a86f84a283f865a043a1ce7778d1a15f465b00b861a86f87f219484a283f832a3328d4614d844a777465318684a283f8cca0b1a0460e1a16a1bc9ef686481261118d450b1c07a86f832a0bc8b6605782c60f2a1a24018c9644087d213e8bb22c3a1c9186c4a283f832a2feab1e0e3a63275ba046868804600ba1ce3458d36871a1b262887ea66e46038718d16873457f090a1c514dc47eaa08421149c1067bd451b10aa1910cfc02a86c8cca86f8d461fd8b161ce851900cc33e1498031146c43281144db2658a866fe882e21142bf2d182be3199cbe34a860104bcb4204b81b707a8c6504bc12e1408e920b686ad04bc12e1408e921ab412f04b8c32326412f3a385022d0812e1368d0e34881b6194a84d06dcaea2b8898e2469d7e06d44db3a4a9b63a48e8e1408b7a1aba76e08d8467a1c8451113cd2a3438d2204783a386aa10a778a1c2874824275d41eb30c81ea000812a1b48af60e8821a008821e309abc2a7b43a300d83a207d8f4d0e8c0022bd810e047812a30c891a20183de008830ea7b41eb049800330b8c2a00083a207aa9ee0aa8af608e817a2c043a308c823624941eb30a8c2e00083a23a481ea) (ReplayFast.packedGroup 6 0x2098b8604d8aa9033c00e05f814a02581be033860a5889aba07e814e05a82621e989124c4930a11b81da4b44263494949a57b95ea9d589ce299a232073910e01e80862ef95de13289fa1ef882a026ce2e02641fb9e6a46657b95ea575846e076c65e93e40cf05f80ce3e6417f052809606f859e47c87a652640cf05281be11b9e92003809612580fa03382d207e84eaa7b850207d87a6969a26257895d68c18f65033c49603e809606f80ce0fb812a046810a07aa90234982ea1c581322e995dd033c40620c8c320468d26033414b00380964b887a657640970038096052977a58882aa12b9781052c09606f814a076975a05f829a4d394fd05fc00e0528096076975a06f84ae5f5934e05f41db003814a08f81da05586e206f81c658882aa147860a7b241db025a5b605081d9052c0960529d8e1f781db5f580525ea414b00381be05281c658887ce5d0851e541979e5f9846e0218889052c09606f97da05297d60efa4ba53f414b02581be11b92e603e814a05fc5ae53f414b5f6859e222958a0218c6a05289ba5e5409707682c209881be16b82a62448e6e11b80960b182ca2738182721866692b84be5ed83d629a817e2b1814e01e808693f88da5e8a67620985be0b3cbe62f38c890b2c8d254242c706f859e1f79509025c1be0b081da09885ae0a9846e19f82821c18582167894217c84e60b194fa31380fa5ca86ee31f8c6a53b89ba02542a7003823e5398142055859e273818246482cd091c67e0a941db0b085ae00382c207689425dd41db00382625d182c206f81da4b980f9076c00e5db94eaac1911645891128f7910e428818229a88ca0b28246053888e236847231691060489d3636686ee2e3885a84d837a0769769091c9ce05f862e454836e0de8d6a42d82450b2c8caac191164588a6a9199106053817e0de862d0b0c00e0b0931a5e042c3003826206f82ca182800e4c6851e0b097e65d8950694480fa5ec847a2328a6a05f814e91988da048a0dd0b2c2620a683be91a97610b0c00e19f82824c6976208782c20a6a3410b0c51e0b3426300381be0b082624c682caa058a6a5ec42cb0b081be098a8160b1c94205d42c305081be003931a5e0932a08f860e0e0821231c80fa11e82c251d920a5f242c3003978208f9506147a8aa923426300382624c697e5098c2c2003978608fa4aa08482610b0c00e11b9785098c00e5e1894216b97ce5428a6616794e1070ceee9b941bf4a381be1e995b106fc00e07081be03e968e59e928e4c69696234969a0a0867e09882c25a0846a22a88ca1c18c5a442911616087762e6883e4588c6a03296863408d9a2278b8e24742c3003928e070968e06f931a5a588d25a6826259e80fa5a088aa232910a1dd8b9a20f8c6a0329686205889e59f87c6323968a1e284764c8426300381c25a381be4c6969659e80fa229826259d88da5a0814e22a910a1dd8b9a20f8c6a0329686ae6967e9e0968a365aa529f5a26106fc00e070968e59e928e1258c725a681be56c931a5a58f1209485be175968a59f88a6098968259da75207941bf30181bd0a9c2821c141c3003967a0a995b291480fa0719372070860a4a387ce26b84560c7967e304878a11d85dd0a9c00e59e96220aa88865a542730729e9608d9e0906be93a1c0416f0c68789044c5c249140df23f8112228409ba1d8e2a2f3841d01bc8461f6403701b80b9003c16e0038302026816e00d409b026a4760c040371c8803602ec1ae02e80de7f840bb02ea37906be10a02ea149064e9ee3d7418f087965905bc16e1a5809905bc09a087816e13ba92d05bc036898415f303866232b8799052c6be5f6412f39e856d037c3fa00140db1a487a20e584e1026c0360264057015800678083e678240d781f83e683540570158371031d7e601295f9026c09a031400f0038236151818e14140c7123864a176409b151809a6d940bb0ff8725026c71e0034097167858653d408f86ba0be0fa9ffd020c08282e83ea7fd408310083f27e0407338a8e2e3a9406f01a86ae8ba9bca01b80723538cb6a1c9a11009c236009851101cc06a0258d0e047809a043832e113808e84a9fba774a02e187a14d01ac0721aba2ea30c82da00d8d062cc806a8f5812e32ea46608781060a68192182406b1aba2ea8f586ae8ba807230c8b320b684c2025a9f20cc85d2341803604b850618e8462020810601a40971ab8c320b680962cc8b7e13040971ab842e10c8d4e047809a02583a1026c8f69f540971ab8432353811e10b808e1ab84323328c4e84aa8d27eea14e2cb803a0478b5a750836a1fca97501cc6ae8ba8c320b680720c4830e1308b421e085121338021023c3f67fe9cf6803a0160909dc501ce2ea30c82da01ca9ba02380a232884c21e084ce2d08511023c2c21304073348811e0f1406f1299c1d01ac68e29d405b86d8c1e759a1b6810877e83d404f07180f100cc6f200c40272008642172400725a8006871a0fe01680261a48006871a0fe1499dde)))) (q (q (q (ReplayFast.packedGroup 6 0x591aad22509905044c29a0138112038847603c411303780e2914805225082120448246544aad255542470378a0206c8be9044c2760a694a5013c0de01382b2091404f09180e201380de250827e0a98052273814a5e4a232299910a44390a209d95de19f8d121e5978a28b88ca04485f10a9c2464e080dd09fc0de09181d653b9382037894209181d65558052a358a6614a8276529404f03882a6914827e01396460ad970603e42b709182b203742a709180de03880520758942084990603c89c205282530ac80f9091c2760a680de03882a69148052094824616084e5094c00e03882a69148052037926217394a658089ce19c900a299825258f42a700380e20aa80520a985ce529960227386724028a6a58d42a700380e20aa80523aa867e18582466069512167858a13c8d125a8974a470824e0c28eba121981231a8c7e299a23205fa36a44280f60838b9a17a980a0be8c5a8baa029037c0e203782aa03f40df0aa800e3aa80e201482a66478f3a11d827659286166079a328f581f60ae8b42639a6f29cd88ca26280de71c42a7032827659240cb0388eaa032981e014a81629a98e5013e452013427b09e964a5c1979d09ec0e246b958257740e300380e24e587a5038c00e585827a0a99882250800e038805261c8a66255a81614a97ea5da82b337686ba17185690a9c00e03880524c6987d09ec00e0388052585931a050987d038c00e0a9988209e80e237292de5da40e300380e258582b25fa81c654b82a6aaf98810acd38209ec00e61a80e258581c609e952d0a9c00e61a80e258581c654b814209ec32261f40e300387624e580e21e0412f1b28ef61538c222d0812d03fc05203f83be0a6a4e6498947658f8a66463a46a58040ff00380524c680fe07fd2121e994a503fc052942827a03f960294387e257785a258f40ff003827a37c8eaa03f82761e98cca07f934109ec0524638a6a5538e5619c92a103fc23e03f82634d087a503fc0fe97c9645084c0fe94492e603240ff37ca51203f41e7140887103fc00e032805207980fe084800e01480ca07980fe4c6963629a81d6529a9d633da50e57741e7032a5f2003805207982134c6964d079c0520038db605f89ca4c681d652985a658d8a6a1898f0a20e8b0a4438d6a428a262044cc4e21740cb014992650281e659280ca51d829a05d990a26d852a5e786ba1258111032c0525929562080979e032859e08440cb19f805234484f24708eba31a82025e78246639ab064428b9a032996211b96f508ac58a558421370696f5079d40a1e941db19793421de981d014c1da5908052a9d9915076c1da89b9ad9014c00e61d81da60581e6014a5f259041db4ff81da64682122349915084c00e08496420259875084c1da5cc9919076d3fe07687a659041db0039876076991670183be470955a3f7a395076c00e0848e5661d86723aa93fe16b955a076aa4a197934e185a6ee1d2904616096ee11d979641084aa0048dde18c850e14183d2361862217d41db556814e6468052605a3963f5a3de060867e935895224c81d2167807a5bb8052605991a9bb97968e58fe24719c06645a2b6415867e1f2854a004405308a955a646805200484765c181d908ac5ae0ef9915014d8de01492e664541fb19f8b81079d3fe2344097003823e37c931a014809622141db9439795073c29a027a25506fc21e394417f05f98f24fb962263598fa014963a065cc06274417f4fb817e1e9963905fc17e60381be63fa81629a98d505fc17e55481be63f820206541bf00381424c698f905fc21e06f98fe05f98fa012a34106fc9ea05d879214a8197943978d05fd3ee234416b0039319052c58a19e413706589ce1629c85033deb22489df1031cd1e3488085026e0f674b87ea83c40970aa98e60ad98dd018c2b2a8787f60188961021e1aa75d87ea86e401b021a4e602595e202181c602595ee494947657a8a660a6817200695de17f81e6230876a4438d6a4f34087003814a02581be05f80ce09d949a021860a00382aa09d95ee57d809a575813603181569bf852d04dd25231c80fa04d95ea43ea68e577413711e81d9026d5f64948e6e1f895ea299a232444912243b906602695fa94486a603e847a2e88aca8df8706a2b8dae35a86660538eea898a3d61558b4a179409b3ef95de09e80fa1258a9623d95e6578846e22ba0dd021c00e02580ce09d949a0aa95ee273925205f814a06f809a04d814e08a8d9a05084e625080fa57a847a88c8086299910e44881ce2ef906601e892a1c1876619981569948abe0b3413702580ce09da4fe57a809a0aa95ee526925205f814a06f8d9a145a2320219122419a2e205a409b03382aa025827657b949a494817e05281be25095ea88c910e4488bbe4198136021809a05a408757ba23244495de02181fa12e876a57841fb57795ee23095e105ac00e05085be03e847a1c1815617c888e236ab3904dca66273925206f814e13d81ce24a807a021876657789fa026a9de) (ReplayFast.packedGroup 6 0x9c682da0b493d2046812a04289ae26189a6099a80a1258426a40889e01b401fa7b82ee2b48da689882e60074173824a0961fa87e6745a09aac78d1e055416b27b881d055c11a1a4400f00385f9053c00e124414b003856104dc00e291412f00388b5044c00e0a340ff00396ad038c00e62440df00396d5032c00e55240c30038f3902fc22e3d7406b347806902cc4a216e80b216e8bca2fb40b33518caa2fb40ab00381f5027c4fa20340630188826012409700381561b8825d01fcd463a48d4d019cc9a1cf405300384ad013c85234a8961012c04e014a58e014804a013926231c4053025804a5919732013404b025804a019981a038866e0138e6201481420718c223bd991e03c8d6a0eb85a6a8181828e5807a3f590ee40a807e03e899a38482f20d496f216a846aa90407f014a6b6013405302580660138052050991d014c16a0144067003804e012913e3bc8e6203880660148a8a4c6a9fe0768c5e70788e67c04067095804f003804e0278052071956663a807e0198322649409f003804e0259922125807e01282464c6992501fc04e02a964d019c04e01280960539921012c07e0128212038404b025804a647804e6488a8a070404b0198096013992201f805223f884602787ae591804a69c409f019809601399220278f025914067025804e648821e0278066591409f003807e4c6805101fc00e0278096013992201f96460509742647409f02f800e01390de63a81c655999260c8804e93d964d025c096030809e14e9341025c09693980b203081d658040970278142030809602c809e03280de58094a604b805202c80fe22a963503fc0b2030960202780e259289da11d809636f853e199a7f612a818a0878e7a332910a444902643ba3de15087aa07782f22e38f7201e819d037c276030804e89c8285032c0e21638229030c0ca03780520aa80b202792623088c8603040df03280e2025866a02c809e050964a272858e36f80de529847614f40df038865e02c80ca027814259289ca038809619a86fa40f95bd025c09602c95de032d73202740b3027809603880b2032805205086ea5e740cb003809602c931a5e780964bc88d202740b303880b20bf80ca03795625029476642875e40f96f5037c14202740cb03880b219d847604d40b30278052050a0d2038823e206858a02c809e05080e2032aa4a60740cb003974201440b30149d8e027c04e02597a250480e211d80ca5938676037805204d95660bf829a51d809e649990e31480b21d796f9037c04e032964e03780e1032c04e02ad4121e9409701380aa025a50e608409702a804e025a392593409703880ca014866e02a804e504809664981ce55984f241887c9032c0aa01380e203280df1ba962264940cb01380aa903964d02adc329ada3b2038805239886d6844a4ae05f88be032964a607866e15e80aa55840cb003a6b60148e62844817e22fa3b2038931a37980ca44894a641985a611d85ce1c240ab0a6829650280a9032c29a49880ab05c809e07b404f00380ca01380528c880de02a934260784ae1e9960102ac0ca01481c60388eaa01388de02aa32204480fe285881903fc0fe044c0ca014804e8c8940a0448196592411301380ca01480e23aa88de09b80a903fc0e2032805207180fe0138112277858e9c394ed044c0fe28580e103fc0ca0148eaa91480a9032c00e0328cca3aa824e06180fe88c814a58f40ff00380e20328cca3aa824e06180fe032811227380e2037804e4cf93466049602299a23219f84d613c8d125caa36a442910e4708eb631b8c76081820a0838b9a2ef8dc22848239061c0de098800e03880ca3328eaa09380fe88c93f61e940ff44890661b140cb0388a9203f818650287a606180e22a480fe64780ca59241870038186037981a04489ce0138eaa0939906ab48a665918a8e2794187037814f1258245044c0e22a480fe037804e044814e544956203c8f121979f01053c1120388a9203f80de0138eaa078a4e6053867e032800e3c481b20689231053e4e60388a9203f92622d89649044c1120388a9203f814e93992620669649053c1fe044c00e33280de3aa8112544aad20939555044c0e23328a9203f80de0138112052aad229989b6607852a6c29749052c0e20a0867e03787ca60441130038eaa09340df013a46a9cc80de5558112529814a014a8d6299852a6bb414b0138a928c88819037c0e20378476044804e052a3229438279052c0e20378476044804e919814e9cc8052273a50e05295de5e492f64bb867e06084d613c8d12299a232454972a07491c28da910a4438c6e31d8eb6082820e2e68bbe37081860c140df04480de013a46605380e259181fa647a322943805208080f9044c04e18a40df038a452084404f03880de013846a044a45208482473c487466d8a9ee27c411304480de4e08245044c0de0148246044827609f9646080825109fc0e211d804d091c04e038824611d9819091c2aa01380e2014827611d80de)) (q (ReplayFast.packedGroup 6 0x3204013001804e01288f624b824a016a8f20609b5a00d4007001804600b8c96060801204f4007011802604f801a1f3802a001a5fe1eda5fa030402b13680fd001c5ba011802604f844200a80f200680320a7804208d8062001850a2044007001805201581ca035406303a83b206040331e8869206a850a0d3402b0118026001813e00687ce00a83662ff800e00e85ba321402701180320098d4a3518bfa006402701886920e587a200c804616e83560b9843e04e8a9632aa87200981822f7875a242402708780262d38b91018c03201185ba0a7805a8bba2c62d584fe2788bfa02a8d4602b8b0254d80b2298405b060a8f28b84033011804a00b8c9600c808500bc04a1d4857600b87f698c8875011c12601188f6016869200d816e00c405b01188f60498c9600c9f01011c126016813e0119a5a6978f5e21c80ca062806213a82a1018c0c217c8079016c05a23c804a0498062193405b0499f02011e852049801a01185ba34d801aa1481260438a8a193838e004880623c8bfe00e80ee140807a02f8239011c0460048871011c8f2003402f1d480060568099004c01a00c8012016812604385ba1a1838e00b903e20180f27b180061a180460f980aa072809e79b85028988079011c272835402f00481267a58b3e1a180320018cd600b80d685b8b22059a6263898e1e15c402f0018cd60f98b3e00c8012016812600b81ca7be809e79b8b220598c3e1408e1e15c82e500bc00633584760f9801a0e38032004805a0ca80a6824a0a2807802e2c880460228df229c40a70018cd611d801a0e38032004805a049832a03b82e69898a26812a1a637c804600b817e16d405b0499cb5004c032012801a001809a0fe83e600499a26699cde7589d6674586862138cee752903e03880f21bc858a72d9d5e03e86ba1724013001804a02683fa004814215d4013012800602683e602d803200685ba1a18b3e004805a00a40132cf8686012800602683e602d803200685ba004805b2c88c3e057a625004c01a00c838e012800602683e602d832a0298012142805a866a1a60dfa03d02de0921faa095029c2aa010c18604e4033332804a006832a00185ba0298d363458be22f2809a2fb83fa0f98172010805a866a1a67f48c1e1a1838e858a03e00c83168638436776405b00187ea6fe9bf615d838e016886aa1c8939010c3fa0ca9cde0e380420419cb5029c182043812634681f101ee306172803d018cc9672d9ef21fc9ee9014dd2e0f99d15010dd0275c9d662319c9900ec0c23988ea1006c002010801a04580620b680d221c80c6000801a045806201082da034887278b9e9604b811e2889eee01b810201e9eea033804a1f380b60298052302803a03740d3045811e7bba9ee0bba2c60018b527ba80ce122884e01281520298782181406306486d1006c002010801a03486d21a481260188133acea7d5034e9ee8b187fa0498181006c00201082da0348006063a2c6ae5818208881260439e9672d9ef20329eea76c81f233a837613d8d1a10e86ce57280de0e79d5200640d30b68c328ba80d26969a5e04c8d2a043a24a68482be19581f104cc18204ca7d5034c2360498182034a7d631287ba0eda899063c0da21c87a208782aa0418236049818205d8092030a4fe92087fd024c3d60e587a23518cb606340438b8804202480da21c81638b880920e587a20b682aa08b810608d81260f581760588d16063819745285922699af5063ce6e23941771b281be1ec8eca16541630308e261ff40933478091010c6d21a48a420f7822e3478b32089402b00a8cee334a10100ae0f6335a1b5000c12204a9eee0429db20469cb6125802a6769e2e00080061fe84121019efa7958c1e334833500ac1220469cb60429db2010812a7bb81827bca2c604d87f64869e2e00184120da802a06b9ef9056c5760fe81431fa9fd1000c00234941372d18002319412f78b835e7bc405302d80a61f4a9ee21e811a040811e045807a01b87ce11d846e7bb9e2e1b482da3028c4a7ba803a572936203c8e92014817618b8dfe0f3403b00e8b2e76c87d23428d1e9a19efa7bcaab621b81a644e94ce570971a5c58a6e09a862d033deee7ba87e67bc40c79f58c4a0298c09013c0c601340cb00f8239027ddfa0ff9df500fc5ba0878b020b98ad20bb818a00fa85205e403f08c821e0b98ad20bb818a0ec85ba2c0830e0ca803e989809e0ab9e527a79df272c9eaeaa6802e3fe8fa605681627a384ee033409f08782e62b482ee06283b252d8216027804a2fe8bfe032a64e0ff818d032c0f211d8135027c5ba297821e2c0a6260b98ad22b882ee52d818a0ec80ca3aa85ba2c0830e08686de118897204b8c1a027a5a5032c1420ff80ca063dec677d81ca72d414399380cb1f4817a06380f2300847605080c9063cd363a7418b08782e62b482ee16e8b020c383ca13ea5a5061c2d21b7821a08e82d20398781060c826258804905fca7a02240ef063a26101bc0ee0b682d21b48216) (ReplayFast.packedGroup 5 0x41a401700480163d78012005802208e801a00f8871006c02291982e62b88ad208e821a005850a3a88e9e00485ba0478c7a3248ce600684b2012878e15d80521f98875008c0161428ea200481e5005c03200081ea0058c662d18b32008801200d804a275804e0fd803900dc03200480368ba850a919802218d846500edcaa1fc9e3500cc0368baa46614281ea0058c662d18b3200880120478452a1c803201280ce00e804e1f99e9e0fd9e35013de3e0fd9ea5010dffe0fda12d00ede3a0fd9ea100dc02200486d1005c02200486d2008801200d8d0a34a8e8a0b6a2ea9198c820058592119402307a82d2a7baa3602a8c8202880228ba850a08780e60c3a836201a8fd008c2d232081eaa7baa36004ab223438179004c12a00e850a0088ea2010801204888ed008c11a04a803a8ba850a10299b61018c3210384120b6821e0488806919814600885eea3f899e265807500ec01204a8496046803a07a8d2606d81362d2806d00ec11a04a80121f6803a013805d01bc002023882601b404f021804a325804d01bc7ee01287f254683ea7fb404f0138001017e0be88283f286b403b67687d900cc0f6238806d004c012229849600ca90200e8c32048841214282e6101840a91999b605180221a284164e6403b00e8032004804a01c8b322d1811a000807a01787ea7fc83ea82d405f017800101ec7c2000407300c849606d403b121a9ee00cc012012803a01c8c9600ca2e2046802d01cc04a055800212787ea1fd86f698c808100cc3aa0e9802f000802e24180321fa83f282d403b00e850a3a880431218f6900ec012012811a0428412000850a3a8a64a01084961428e9e389848630440132298496046801207a8079004c7ce229811a021809a0488062125a68e022a7f201c803a3a180c2486811a2528412004409b220848101ccd9a0f6807296987be2878c35022e68e209a676920aa5e398803a06e814d021d9da22c882501ecc66349869901be9028928ad61ed8816225a7368e78cc22958b462d0a5da05a89fa052406309d806d016cb7a2dc889d015c7ea014dfa60ff9fa60fd9ff5011c046882404f54683f2011c28a87d404301087f61f99ce61009d89010c0321009ff28029cee0a49dc100cdda21faa20100bc7f61f99d8a0fc9d1900ac826012951e1fd87e672740270308d96898400784787f284b40030008005004c40a3ba40031218001001c006210800600481b62cc813e006818204981b62cc8b4aa40a82a))) (q (q (ReplayFast.packedGroup 4 0x6c01a8ba400b041811604995a6546800a09082da8ba9c4270f801b087823606588e5001c826012801a009800674d40271f987f674c401b209801a012402300380160458126004801e2d281b5007c8260128002007804200887ea74e83f673b40231d0a121007c826012800200780221fd872e00140231cd8001007c7e61fc87ed006e12e74e87ea848400f008800e01280160aa8012049811608b800200982e2006801e00280060ff8045007c012012802600685ba00b88821428ea235a8d9a13b801e13e83ca10c807e1a280c224682a1009c5761d487f621d4023003804a00580120498116000a63200885760158751008c016041822e045801216e8b3e12da2e220180aa0088bca2fb8e9e3a88a623458c9a3118459008c68641a80aa005811600485ba04184b6201a2e22cf812600382aa0a680620088a263008a060168b7621288e63069a12398850a02540231569b622f48bee044400f00880160aa801216e822e04180260a78b3e12da2e202a8bd62fb8e9e3a88a6200384ee3268c3a0a88459009c10608b81260aa87a21a480da02e81760038161008c0160aa8012049811608b8106209801a1ff87a21a480da02ea48205d8092009401b8bb80ea) (ReplayFast.packedGroup 3 0xe0008b3200182d2a7b81b63178d1e2f28065001c00200380122cc806a06d40030038016049811604c80160458002049800e004882601280060f8800a00780220b68019008d51a1f987f6746401f000801200183e2209804a096801a82fa0b61fa9d21006c01230c850a0078e9aa7b8c9a0c485a9002c0160458002004812600183e2209804a041800e3a280223178d0a002825a009802a1fa9c5e718801a82f402b04181267119c4a006a0b5009c11600083e2041812667199ca0069d21002c11600083f60f88126209804a041802a00299b21f987f673999ae74682d2)) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z738:=zu 14 0 [12,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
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
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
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
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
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
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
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
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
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
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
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
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1661:=zu 31 1 [30,15,63] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1670:=zu 31 1 [27,15,63] (by decide)
  have Z1671:=zu 31 1 [23,15,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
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
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2481:=zu 47 1 [39,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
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
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3222:=zu 62 0 [60,58,54] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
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
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3503:=zb 18 3 (by decide)
  intro h16 h22 h64 h70 h72 h78 h87 h90 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 72) 78)
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u94 := (R u126 (R u90 (R u78 (zu 29 1 [25,13,61] (by decide)) 78) 90) 126)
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
  have good : Claims4 f s35665 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 4 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u22 Z1113 22),(zp true [35,47] [32] 0 1 (by decide)),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1862,(zp true [28,31,59] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2675,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2675,Z2675⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),(zb 44 4 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u90 Z1353 90),(zp true [11,26,55] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [35,41,47] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2866 u64 64),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z617,(zp true [11,28] [32] 0 0 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),Z617⟩,⟨Z1458,(zp true [14,28,35] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨bk107.2.2.1.1.1,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3067,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨Z960,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),Z960,Z960⟩,⟨(R (R Z1649 u16 16) u64 64),(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3297,(R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u94 94),Z3297,Z3297⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 28 1 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.2⟩,⟨(R u87 Z1191 87),(zp true [38,55] [32] 0 1 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨bk45.1.1.2.2.2.1,(zp true [28,38,55] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(zp false [33,39] [46] 0 1 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 51 4 (by decide)),(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),bk65.2.2.2.2.2.1⟩,⟨Z1384,(zp true [11,31,55] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨(R Z2204 u110 110),(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2887,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),Z2887,Z2887⟩⟩,⟨⟨Z738,(zp true [11,59] [32] 0 1 (by decide)),Z738,Z738⟩,⟨Z1510,(zp true [14,35,47] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3103,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3103,Z3103⟩⟩,⟨⟨Z995,(zp true [28,35] [16] 1 0 (by decide)),Z995,Z995⟩,⟨Z1676,(zp true [19,55,62] [] 0 0 (by decide)),Z1676,Z1676⟩,⟨bk113.1.2.2.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3318,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z156,(zb 33 5 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),Z156⟩,⟨(R u87 Z1232 87),(zp true [55,59] [16] 1 0 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2020,(zp true [31,35,62] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2801,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),Z2801,Z2801⟩⟩,⟨⟨bk43.1.1.1.1.1,(m.conC 2 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Z1413,(zp true [11,38,47] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.2.1.1.1.1,(zp false [3,9] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u126 Z2973 126),(zp false [3,33,39] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u72 Z808 72),(zp true [14,55] [32] 0 1 (by decide)),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1584,(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),Z1584,Z1584⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨bk109.2.2.1.2.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1016,(zp true [28,62] [16] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1755,(zp true [26,31,59] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.1.1.2.2,(zp false [23,54] [46] 0 1 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3353,(zp false [17,20,33] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(zb 38 4 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),(R Z191 u66 66)⟩,⟨(R u90 Z1281 90),(zp true [11,19,31] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2060,(zp true [31,47,55] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R u87 Z2833 87),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z565,(zb 62 4 (by decide)),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z565⟩,⟨(R u90 Z1442 90),(zp true [14,19,38] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk43.2.1.2.1.1,(zp false [3,39] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk43.2.2.2.1.1,(zp false [6,17,51] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [19,55] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1611,(zp true [19,31,35] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,39] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3237,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z3237,Z3237⟩⟩,⟨⟨Z1037,(zp true [31,47] [16] 1 0 (by decide)),Z1037,Z1037⟩,⟨bk107.1.1.2.2.2.2,(zp true [26,41,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2659,(zp false [27,33] [40] 1 0 (by decide)),Z2659,Z2659⟩,⟨Z3436,(zp false [17,27,51] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 23 2 (by decide)),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),(R u1 Z18 1)⟩,⟨(R u87 Z1178 87),(zp true [35,62] [16] 1 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1875,(zp true [28,35,41] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2679,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z2679,Z2679⟩⟩,⟨⟨(R u72 Z388 72),(zb 47 2 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),(R u72 Z388 72)⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [11,28,35] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [35,47,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2870,(zp false [3,20,23] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,35] [16] 1 0 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),bk45.1.1.1.2.2.1⟩,⟨Z1467,(zp true [14,28,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk45.1.2.2.2.1,(zp false [9,23] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3076,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u87 Z969 87),(zp true [26,47] [16] 1 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1658,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),Z1658,Z1658⟩,⟨bk49.1.2.1.2.2.1,(zp false [20,27] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨(R u126 Z3301 126),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(m.conC 5 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),bk1.2.1.1.2.2.1⟩,⟨(R u87 Z1195 87),(zp true [41,47] [32] 0 1 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1964,(zp true [28,41,62] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2737,(zp false [33,57] [40] 1 0 (by decide)),Z2737,Z2737⟩⟩,⟨⟨Z463,(m.conC 3 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),Z463⟩,⟨Z1388,(zp true [11,35,38] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk43.2.1.1.1.1,(R (zp true [37,55,62] [] 0 0 (by decide)) u102 102),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2892,(zp false [3,27,39] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨(R Z749 u16 16),(zp true [14,26] [16] 1 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1516 u94 94),(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z999,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Z999,Z999⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [26,28,38] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3323,(R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z165,(zb 35 1 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z165⟩,⟨(R u87 Z1236 87),(zp true [59,62] [32] 0 1 (by decide)),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2043,(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),Z2043,Z2043⟩,⟨(R Z2812 u23 23),(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(m.conC 8 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk43.1.1.1.2.1.2⟩,⟨Z1421,(zp true [11,41,55] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.1.2.2.1.1,(zp false [3,20] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u126 Z2983 126),(zp false [3,39,53] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u72 Z812 72),(zp true [19,26] [32] 0 1 (by decide)),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1599,(zp true [19,26,55] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨Z2435,(R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64),Z2435,Z2435⟩,⟨(R u126 Z3195 126),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z1020,(zp true [31,35] [16] 0 0 (by decide)),Z1020,Z1020⟩,⟨(R Z1781 u66 66),(zp true [26,35,41] [] 0 0 (by decide)),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2633,(zp false [24,27] [40] 1 0 (by decide)),Z2633,Z2633⟩,⟨Z3382,(zp false [17,20,54] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z318,(zb 41 1 (by decide)),(zp false [23,24,27] [] 0 0 (by decide)),Z318⟩,⟨(R u90 Z1287 90),(zp true [11,19,41] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2072 u8 8),(zp true [31,55,62] [] 0 0 (by decide)),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2843,(zp false [3,17,20] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R Z587 u16 16),(zp true [26] [16,32] 0 1 (by decide)),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z587 u16 16)⟩,⟨Z1446,(zp true [14,19,62] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,57] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [26,28] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u87 Z1615 87),(zp true [19,31,47] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,54] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3244,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),Z3244,Z3244⟩⟩,⟨⟨Z1042,(zp true [31,55] [16] 1 0 (by decide)),Z1042,Z1042⟩,⟨Z1837,(zp true [26,47,55] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2663,(zp false [27,51] [46] 0 1 (by decide)),Z2663,Z2663⟩,⟨Z3462,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(zb 24 3 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u87 Z1182 87),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1885,(zp true [28,35,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2705,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),Z2705,Z2705⟩⟩,⟨⟨(R u72 (R u70 Z393 70) 72),(zb 47 5 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),(R u72 (R u70 Z393 70) 72)⟩,⟨Z1362,(zp true [11,28,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2175,(zp true [35,55,62] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2878,(zp false [3,20,51] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,38] [16] 1 0 (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),bk109.1.1.1.2.1⟩,⟨Z1473,(zp true [14,31,41] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk45.1.2.2.1.2.1,(zp false [9,39] [46] 0 1 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3085,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3085,Z3085⟩⟩,⟨⟨(R u87 Z981 87),(zp true [26,55] [32] 0 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1668,(zp true [19,38,59] [] 0 0 (by decide)),Z1668,Z1668⟩,⟨bk49.1.2.2.1.2.1,(zp false [20,30] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨(R u126 Z3305 126),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 31 4 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u87 Z1199 87),(zp true [41,62] [32] 0 1 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z1968 u6 6),(zp true [28,55,59] [] 0 0 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u126 Z2771 126),(zp false [39,51] [46] 0 1 (by decide)),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zb 55 3 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1399,(zp true [11,35,59] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨bk43.2.1.1.1.2.1,(zp true [41,47,55] [] 0 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z773,(zp true [14,35] [16] 1 0 (by decide)),Z773,Z773⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(zp true [14,38,55] [] 0 0 (by decide)),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z1003,(zp true [28,47] [16] 1 0 (by decide)),Z1003,Z1003⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [26,28,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.2.1.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3327,(zp false [17,18,27] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(zb 37 1 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u72 Z173 72)⟩,⟨(R u72 Z1246 72),(zp true [11,14,31] [] 0 0 (by decide)),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2048,(zp true [31,38,47] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2818,(zp false [3,6,39] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(m.conC 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.2.1⟩,⟨Z1431,(zp true [11,47,59] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u126 Z2989 126),(zp false [3,51,53] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u78 Z816 78),(zp true [19,31] [16] 1 0 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u87 Z1603 87),(zp true [19,28,35] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(zp false [17,20] [46] 0 1 (by decide)),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1026,(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),Z1026,Z1026⟩,⟨bk43.1.1.2.2.1.2,(zp true [26,35,62] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨Z2646,(zp false [24,51] [40] 1 0 (by decide)),Z2646,Z2646⟩,⟨Z3412,(zp false [17,23,30] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),(zb 42 0 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),(R u72 Z331 72)⟩,⟨(R u90 Z1336 90),(zp true [11,19,62] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u72 Z2082 72),(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2850,(zp false [3,17,30] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R Z591 u16 16),(zp true [11,14] [16] 1 0 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),(R Z591 u16 16)⟩,⟨(R u90 Z1450 90),(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk107.2.1.2.1.2.1,(zp false [6,17] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z883,(zp true [26,31] [16] 1 0 (by decide)),Z883,Z883⟩,⟨Z1621,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1621,Z1621⟩,⟨bk113.1.1.2.1.2.2,(zp false [18,23] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3261,(R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u22 Z1097 22),(zp true [31,62] [16] 1 0 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1847,(zp true [26,55,62] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2667,(R (zp false [27,63] [40] 1 0 (by decide)) u64 64),Z2667,Z2667⟩,⟨Z3467,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2.2,(zb 27 0 (by decide)),(zp false [18,27,30] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R u87 Z1187 87),(R (zp true [37,62] [16] 1 0 (by decide)) u102 102),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1889,(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),Z1889,Z1889⟩,⟨bk113.2.2.1.1.1,(zp false [30,51] [46] 0 1 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u72 Z397 72),(zb 48 5 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),(R u72 Z397 72)⟩,⟨Z1371,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z1371,Z1371⟩,⟨Z2179,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),Z2179,Z2179⟩,⟨Z2882,(zp false [3,23,33] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [11,47] [16] 1 0 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1490,(zp true [14,31,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3099,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z3099,Z3099⟩⟩,⟨⟨Z991,(zp true [26,62] [32] 0 1 (by decide)),Z991,Z991⟩,⟨(R Z1672 u94 94),(zp true [19,41,62] [] 0 0 (by decide)),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨bk113.1.2.2.1.1,(zp false [20,39] [46] 0 1 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3309,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z3309,Z3309⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 33 1 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u22 Z1214 22),(zp true [47,62] [16] 0 0 (by decide)),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2012,(zp true [31,35,41] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨Z2790,(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),Z2790,Z2790⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zb 57 1 (by decide)),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1409,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1409,Z1409⟩,⟨(R u43 Z2225 43),(zp true [41,55,62] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2960,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u78 Z804 78),(zp true [14,41] [32] 0 1 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1576,(zp true [14,55,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1007,(zp true [28,55] [16] 1 0 (by decide)),Z1007,Z1007⟩,⟨Z1744,(zp true [26,31,38] [] 0 0 (by decide)),Z1744,Z1744⟩,⟨bk113.2.1.2.1.2.2,(zp false [23,39] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3337,(zp false [17,20,23] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(zb 38 0 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),(R u72 Z184 72)⟩,⟨(R Z1275 u26 26),(zp true [11,14,55] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2052,(zp true [31,41,47] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨(R u87 Z2822 87),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(m.conC 6 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.1.2⟩,⟨(R Z1435 u26 26),(zp true [14,19,26] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2242,(zp false [3,33] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨bk43.2.2.2.2.1.1,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R u72 Z820 72),(R (zp true [19,37] [32] 0 1 (by decide)) u102 102),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u87 Z1607 87),(zp true [19,28,47] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2483 u110 110),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R Z3232 u64 64),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1030,(zp true [31,38] [32] 0 1 (by decide)),Z1030,Z1030⟩,⟨Z1807,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),Z1807,Z1807⟩,⟨Z2651,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z2651,Z2651⟩,⟨Z3420,(zp false [17,23,53] [] 0 0 (by decide)),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),(zb 42 4 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u72 Z335 72)⟩,⟨(R u90 Z1343 90),(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u72 Z2093 72),(zp true [35,38,47] [] 0 0 (by decide)),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2859,(zp false [3,17,53] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z613,(zp true [11,26] [16] 1 0 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),Z613⟩,⟨(R u90 Z1454 90),(zp true [14,26,55] [] 0 0 (by decide)),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk107.2.1.2.2.2.2,(zp false [6,27] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3052,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨Z936,(zp true [26,35] [16] 1 0 (by decide)),Z936,Z936⟩,⟨Z1630,(zp true [19,35,55] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.1.2.2.2.2,(zp false [18,51] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R u126 Z3292 126),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u22 Z1104 22),(zp true [35,38] [32] 0 1 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1853,(zp true [28,31,38] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2671,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z2671,Z2671⟩,⟨Z3496,(zp false [17,33,51] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 18 5 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R u87 Z1175 87),(zp true [35,55] [32] 0 1 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1863,(zp true [28,31,62] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2676,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2676,Z2676⟩⟩,⟨⟨(R u72 (R u70 Z381 70) 72),(m.conC 4 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R u72 (R u70 Z381 70) 72)⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [11,26,59] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [35,41,55] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2867,(zp false [3,18,39] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨Z618,(zp true [11,28] [32] 0 1 (by decide)),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z618⟩,⟨Z1459,(zp true [14,28,47] [] 0 0 (by decide)),Z1459,Z1459⟩,⟨Z2294,(zp false [9,18] [40] 1 0 (by decide)),Z2294,Z2294⟩,⟨(R Z3073 u64 64),(zp false [9,20,53] [] 0 0 (by decide)),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z962 u23 23),(zp true [26,38] [32] 0 1 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2522,(zp false [20,23] [40] 1 0 (by decide)),Z2522,Z2522⟩,⟨Z3298,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),Z3298,Z3298⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 28 4 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.1⟩,⟨(R u87 Z1192 87),(zp true [38,59] [32] 0 1 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨bk45.1.2.1.1.1,(zp true [28,38,62] [] 0 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [33,51] [40] 1 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 51 5 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1385,(zp true [11,31,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R Z2206 u110 110),(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2889,(zp false [3,24,39] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨(R Z746 u16 16),(zp true [11,62] [16] 1 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1513 u94 94),(zp true [14,35,55] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.2.1.1.1.2,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3104,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z3104,Z3104⟩⟩,⟨⟨Z996,(zp true [28,35] [32] 0 0 (by decide)),Z996,Z996⟩,⟨(R Z1677 u94 94),(zp true [26,28,31] [] 0 0 (by decide)),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨bk113.1.2.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3319,(R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z161,(zb 34 0 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),Z161⟩,⟨(R u87 (R u72 Z1233 72) 87),(zp true [55,59] [32] 0 1 (by decide)),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨Z2021,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),Z2021,Z2021⟩,⟨Z2804,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),Z2804,Z2804⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zb 59 0 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),bk43.1.1.1.1.2.1⟩,⟨Z1418,(zp true [11,38,55] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,17] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u90 Z2976 90),(zp false [3,33,51] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z809,(zp true [14,59] [32] 0 1 (by decide)),Z809,Z809⟩,⟨Z1585,(zp true [19,26,38] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u126 Z3185 126),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z1017,(zp true [28,62] [16] 1 0 (by decide)),Z1017,Z1017⟩,⟨Z1756,(zp true [26,31,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.1.1.2.1,(zp false [23,57] [46] 0 1 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3355,(zp false [17,20,39] [] 0 0 (by decide)),Z3355,Z3355⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zb 39 2 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R u90 Z1283 90),(zp true [11,19,35] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2061,(zp true [31,47,59] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2834,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2834,Z2834⟩⟩,⟨⟨Z567,(zb 62 5 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z567⟩,⟨(R u90 Z1443 90),(zp true [14,19,47] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,51] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [19,59] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u87 Z1612 87),(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,51] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3238,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),Z3238,Z3238⟩⟩,⟨⟨Z1038,(zp true [31,47] [32] 0 0 (by decide)),Z1038,Z1038⟩,⟨bk107.1.1.2.2.2.1,(zp true [26,41,55] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2660,(zp false [27,39] [40] 1 0 (by decide)),Z2660,Z2660⟩,⟨Z3437,(zp false [17,27,53] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 23 4 (by decide)),(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.2.2⟩,⟨(R u87 Z1179 87),(zp true [35,62] [32] 0 1 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1877,(zp true [28,35,47] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2680,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z2680,Z2680⟩⟩,⟨⟨(R u72 (R u70 Z390 70) 72),(zb 47 3 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),(R u72 (R u70 Z390 70) 72)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [35,47,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2871,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [11,35] [32] 0 1 (by decide)),(zp false [39,53,57] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1468,(zp true [14,31,35] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk45.2.1.1.1.1,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z3077 u64 64),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z970,(zp true [26,47] [32] 0 1 (by decide)),Z970,Z970⟩,⟨Z1659,(zp true [19,38,41] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨bk49.1.2.1.2.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨(R u126 Z3302 126),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 31 0 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk1.2.1.1.1.2.2⟩,⟨(R u87 Z1196 87),(zp true [41,55] [16] 1 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z1965 u6 6),(zp true [28,47,55] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2746,(zp false [33,57] [46] 0 1 (by decide)),Z2746,Z2746⟩⟩,⟨⟨Z474,(zb 54 5 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z474⟩,⟨Z1391,(zp true [11,35,41] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk43.1.2.2.2.1.1,(zp true [38,41,55] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk49.2.2.2.1.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩⟩,⟨⟨Z750,(zp true [14,26] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R Z1517 u94 94),(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.1.2.1.2.1,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z1000,(zp true [28,38] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [26,28,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.2.1.2.1,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3324,(R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 35 2 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R Z166 u8 8)⟩,⟨(R u87 (R u72 Z1237 72) 87),(zp true [11,14,19] [] 0 0 (by decide)),(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨Z2044,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),Z2044,Z2044⟩,⟨(R Z2813 u23 23),(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 59 3 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),bk43.1.1.1.2.2.1⟩,⟨Z1422,(zp true [11,41,59] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,23] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u126 Z2984 126),(zp false [3,39,54] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z813,(zp true [19,28] [16] 0 0 (by decide)),Z813,Z813⟩,⟨(R u87 Z1600 87),(zp true [19,26,59] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R Z2456 u64 64),(R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z1022,(zp true [31,35] [16] 1 0 (by decide)),Z1022,Z1022⟩,⟨(R (R Z1782 u66 66) u102 102),(zp true [26,35,47] [] 0 0 (by decide)),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨Z2636,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z2636,Z2636⟩,⟨Z3384,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u23 23),(zb 41 2 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R (R Z321 u8 8) u23 23)⟩,⟨Z1293,(zp true [11,19,47] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R Z2074 u8 8),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2844,(zp false [3,17,23] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R Z588 u16 16),(zp true [28] [16,32] 0 1 (by decide)),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z588 u16 16)⟩,⟨Z1447,(zp true [14,26,28] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [6,27,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [26,28] [32] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u87 Z1616 87),(zp true [19,31,55] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3246,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u87 Z1083 87),(zp true [31,55] [32] 0 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1840,(zp true [26,47,59] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2664,(zp false [27,53] [40] 1 0 (by decide)),Z2664,Z2664⟩,⟨Z3463,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zb 26 0 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R u87 Z1183 87),(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1886,(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),Z1886,Z1886⟩,⟨bk113.2.2.1.2.1,(zp false [30,33] [46] 0 1 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u72 (R u70 Z394 70) 72),(zb 48 0 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),(R u72 (R u70 Z394 70) 72)⟩,⟨Z1365,(zp true [11,28,55] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2176,(zp true [35,59,62] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2879,(zp false [3,20,53] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,38] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1477,(zp true [14,31,47] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk45.1.2.1.2.2.2,(zp false [9,51] [40] 1 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3089,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z3089,Z3089⟩⟩,⟨⟨Z986,(zp true [26,55] [32] 0 1 (by decide)),Z986,Z986⟩,⟨Z1669,(zp true [19,41,47] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨bk49.1.2.2.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨(R u126 Z3306 126),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 31 5 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨(R u87 Z1200 87),(zp true [47,55] [16] 1 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z1969 u6 6),(zp true [28,55,62] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R Z2783 u86 86) u102 102),(zp false [39,53] [40] 1 0 (by decide)),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u78 Z486 78),(m.conC 9 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R u78 Z486 78)⟩,⟨Z1404,(zp true [11,35,62] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk43.1.2.1.2.2.2,(zp true [41,47,59] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2942,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z774,(zp true [14,35] [32] 0 1 (by decide)),Z774,Z774⟩,⟨Z1572,(zp true [14,41,55] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,33] [40] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z1004,(zp true [28,47] [32] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1731,(zp true [26,28,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.1.2.2.2,(zp false [23,30] [46] 0 1 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3328,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(zb 37 2 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u72 Z174 72)⟩,⟨(R u72 Z1247 72),(zp true [11,14,35] [] 0 0 (by decide)),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2049,(zp true [31,38,55] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2819,(zp false [3,9,39] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(m.conC 1 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.2.2⟩,⟨Z1432,(zp true [11,47,62] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u126 (R u90 Z2990 90) 126),(zp false [3,51,54] [] 0 0 (by decide)),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u78 (R u72 Z817 72) 78),(zp true [19,31] [32] 0 1 (by decide)),(R u78 (R u72 Z817 72) 78),(R u78 (R u72 Z817 72) 78)⟩,⟨Z1604,(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),Z1604,Z1604⟩,⟨(R (R Z2460 u16 16) u64 64),(zp false [17,23] [40] 1 0 (by decide)),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1027,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),Z1027,Z1027⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨Z2647,(zp false [24,53] [40] 1 0 (by decide)),Z2647,Z2647⟩,⟨Z3413,(zp false [17,23,33] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u87 (R u72 Z332 72) 87),(zb 42 1 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),(R u87 (R u72 Z332 72) 87)⟩,⟨(R u90 Z1337 90),(zp true [11,26,28] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u72 Z2084 72),(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2852,(zp false [3,17,33] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z608,(zp true [11,14] [32] 0 1 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),Z608⟩,⟨(R u90 Z1451 90),(zp true [14,26,38] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk107.2.1.2.2.1.1,(zp false [6,20] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [6,33,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z907 u26 26),(zp true [26,31] [32] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1625,(zp true [19,35,38] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.2.1.2.1,(zp false [18,27] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3262,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),Z3262,Z3262⟩⟩,⟨⟨(R u22 Z1099 22),(zp true [31,62] [32] 0 1 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1849,(zp true [26,59,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2668,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),Z2668,Z2668⟩,⟨Z3488,(zp false [17,30,51] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.2.1.1,(zb 27 1 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R u87 Z1188 87),(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1890,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),Z1890,Z1890⟩,⟨bk113.2.2.2.1.1,(zp false [30,53] [46] 0 1 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u72 Z399 72),(zb 51 0 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),(R u72 Z399 72)⟩,⟨Z1381,(zp true [11,31,38] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2201,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),Z2201,Z2201⟩,⟨Z2883,(zp false [3,23,39] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(zp true [11,47] [32] 0 1 (by decide)),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1492,(R (zp true [14,35,37] [] 0 0 (by decide)) u102 102),Z1492,Z1492⟩,⟨(R u45 Z2312 45),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3100,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z3100,Z3100⟩⟩,⟨⟨Z992,(zp true [28,31] [16] 1 0 (by decide)),Z992,Z992⟩,⟨(R Z1673 u94 94),(zp true [19,47,55] [] 0 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3310,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z139,(zb 33 2 (by decide)),(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z139⟩,⟨(R u22 Z1216 22),(zp true [47,62] [16] 1 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2015,(zp true [31,35,47] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨Z2792,(zp false [51,53] [40] 1 0 (by decide)),Z2792,Z2792⟩⟩,⟨⟨(R u78 Z498 78),(zb 57 2 (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨Z1410,(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),Z1410,Z1410⟩,⟨bk107.1.2.2.2.2.1,(zp true [47,55,59] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u78 (R u72 Z805 72) 78),(zp true [14,47] [16] 1 0 (by decide)),(R u78 (R u72 Z805 72) 78),(R u78 (R u72 Z805 72) 78)⟩,⟨Z1578,(zp true [19,26,28] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1008,(zp true [28,55] [32] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1748,(zp true [26,31,41] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨bk113.2.1.2.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3339,(zp false [17,20,27] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(zb 38 1 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),(R u72 Z185 72)⟩,⟨(R Z1276 u26 26),(zp true [11,14,62] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2054,(zp true [31,41,55] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u87 Z2823 87),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 62 1 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.2.1⟩,⟨(R Z1439 u26 26),(zp true [14,19,28] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,39] [40] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u72 Z821 72),(zp true [19,38] [32] 0 1 (by decide)),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1608,(zp true [19,28,55] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R Z2484 u110 110),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R Z3234 u64 64),(R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1031,(zp true [31,41] [16] 1 0 (by decide)),Z1031,Z1031⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2652,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z2652,Z2652⟩,⟨Z3432,(zp false [17,23,54] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u87 (R u72 Z336 72) 87),(zb 44 0 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u87 (R u72 Z336 72) 87)⟩,⟨(R u90 Z1347 90),(zp true [11,26,38] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u72 Z2094 72),(zp true [35,38,55] [] 0 0 (by decide)),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2861 u64 64),(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z614,(zp true [11,26] [32] 0 1 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),Z614⟩,⟨(R u90 Z1455 90),(zp true [14,26,59] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3054,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z3054,Z3054⟩⟩,⟨⟨(R Z957 u23 23),(zp true [26,35] [32] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1636,(zp true [19,35,59] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk113.1.1.2.2.2.1,(zp false [18,51] [46] 0 1 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨(R u126 Z3293 126),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u22 Z1106 22),(zp true [35,41] [16] 1 0 (by decide)),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1856,(zp true [28,31,41] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2672,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2672,Z2672⟩,⟨Z3498,(zp false [17,33,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(zb 19 3 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),bk1.1.1.1.1.1⟩,⟨(R u87 Z1176 87),(zp true [35,59] [16] 1 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1866,(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),Z1866,Z1866⟩,⟨Z2677,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),(zb 47 0 (by decide)),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u72 (R u70 Z382 70) 72)⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [11,26,62] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp true [35,41,59] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2868,(zp false [3,18,51] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [11,31] [16] 1 0 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk45.1.1.2.1.1⟩,⟨Z1464,(zp true [14,28,55] [] 0 0 (by decide)),Z1464,Z1464⟩,⟨bk45.1.2.2.2.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨(R Z3074 u64 64),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u87 Z967 87),(zp true [26,41] [16] 1 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨bk49.1.2.1.2.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3299,(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),Z3299,Z3299⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 29 0 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.1⟩,⟨(R u87 Z1193 87),(zp true [38,62] [32] 0 1 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R (R Z1939 u69 69) u102 102),(zp true [28,41,47] [] 0 0 (by decide)),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2731,(zp false [33,51] [46] 0 1 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z455,(zb 52 1 (by decide)),(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z455⟩,⟨Z1386,(zp true [11,31,62] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [37,47,62] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z2890,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z2890,Z2890⟩⟩,⟨⟨(R Z747 u16 16),(zp true [11,62] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1514 u94 94),(zp true [14,35,59] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3105,(R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64),Z3105,Z3105⟩⟩,⟨⟨Z997,(zp true [28,35] [32] 0 1 (by decide)),Z997,Z997⟩,⟨Z1678,(zp true [26,28,35] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3320,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 34 5 (by decide)),(zp false [20,27,54] [] 0 0 (by decide)),(R Z162 u8 8)⟩,⟨(R u87 Z1234 87),(zp true [55,62] [16] 1 0 (by decide)),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2025,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),Z2025,Z2025⟩,⟨(R Z2810 u23 23),(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 59 1 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1419,(zp true [11,38,62] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,18] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u126 Z2978 126),(zp false [3,33,53] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z810,(zp true [14,62] [32] 0 1 (by decide)),Z810,Z810⟩,⟨Z1588,(zp true [19,26,41] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R u126 Z3186 126),(R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z1018,(zp true [28,62] [32] 0 0 (by decide)),Z1018,Z1018⟩,⟨(R (R Z1779 u66 66) u102 102),(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨Z2626,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),Z2626,Z2626⟩,⟨Z3357,(zp false [17,20,51] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z300,(zb 39 5 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z300⟩,⟨(R u90 Z1284 90),(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2063,(zp true [31,47,62] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2840,(R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z2840,Z2840⟩⟩,⟨⟨Z579,(zp true [14] [16,32] 0 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z579⟩,⟨Z1444,(zp true [14,19,55] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,51] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [19,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u87 Z1613 87),(zp true [19,31,38] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2505 49),(zp false [17,53] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3239,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),Z3239,Z3239⟩⟩,⟨⟨Z1040,(zp true [31,47] [32] 0 1 (by decide)),Z1040,Z1040⟩,⟨bk107.1.2.1.1.1,(zp true [26,41,59] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2661,(zp false [27,39] [46] 0 1 (by decide)),Z2661,Z2661⟩,⟨Z3439,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 24 0 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R u87 Z1180 87),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1879,(zp true [28,35,55] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2681,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),(zb 47 4 (by decide)),(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1360,(zp true [11,28,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [35,47,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2874,(zp false [3,20,33] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [11,37] [16] 1 0 (by decide)) u102 102),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1471,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1471,Z1471⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R Z3078 u64 64),(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u87 Z979 87),(zp true [26,55] [16] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1660,(zp true [19,38,47] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk49.1.2.2.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨(R u126 Z3303 126),(R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 31 2 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R u87 Z1197 87),(zp true [41,55] [32] 0 1 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z1966 u6 6),(zp true [28,47,59] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u22 Z2750 22),(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 55 0 (by decide)),(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1394,(zp true [11,35,47] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk43.1.2.2.1.2.1,(zp true [38,41,62] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk49.2.2.2.1.2.2,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨Z767,(zp true [14,28] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1518,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1518,Z1518⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk45.2.2.1.2.2.2,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨Z1001,(zp true [28,41] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [26,28,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.2.1.2.1,(zp false [23,27] [46] 0 1 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3325,(zp false [17,18,20] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 35 3 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R Z167 u8 8)⟩,⟨(R u72 Z1244 72),(zp true [11,14,26] [] 0 0 (by decide)),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2046,(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),Z2046,Z2046⟩,⟨Z2815,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2815,Z2815⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 59 4 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.1.1⟩,⟨Z1423,(zp true [11,41,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,27] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u126 (R u90 Z2985 90) 126),(zp false [3,39,57] [] 0 0 (by decide)),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R u78 (R u72 Z814 72) 78),(zp true [19,28] [32] 0 0 (by decide)),(R u78 (R u72 Z814 72) 78),(R u78 (R u72 Z814 72) 78)⟩,⟨Z1601,(zp true [19,26,62] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R Z2457 u16 16),(zp false [17,18] [46] 0 1 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1024,(zp true [31,35] [32] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1784,(zp true [26,35,55] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2639,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),Z2639,Z2639⟩,⟨Z3385,(zp false [17,23,27] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),(zb 41 3 (by decide)),(zp false [23,27,33] [] 0 0 (by decide)),(R (R Z323 u8 8) u23 23)⟩,⟨Z1306,(zp true [11,19,55] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2080,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),Z2080,Z2080⟩,⟨Z2846,(zp false [3,17,27] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z589,(zp true [59] [16,32] 0 1 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),Z589⟩,⟨Z1448,(zp true [14,26,31] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [26,28] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1617,(zp true [19,31,59] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3258,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Z3258,Z3258⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(zp true [31,55] [32] 0 1 (by decide)),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1841,(zp true [26,47,62] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨Z2665,(zp false [27,54] [46] 0 1 (by decide)),Z2665,Z2665⟩,⟨Z3464,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zb 26 2 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u87 Z1185 87),(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1887,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),Z1887,Z1887⟩,⟨bk113.2.2.1.1.2.2,(zp false [30,39] [46] 0 1 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(zb 48 1 (by decide)),(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1368,(zp true [11,28,62] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨Z2177,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),Z2177,Z2177⟩,⟨Z2880,(zp false [3,23,27] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z698 78),(zp true [11,41] [16] 1 0 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1483,(zp true [14,31,55] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,53] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3093,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),Z3093,Z3093⟩⟩,⟨⟨Z989,(zp true [26,59] [16] 1 0 (by decide)),Z989,Z989⟩,⟨Z1670,(zp true [19,41,55] [] 0 0 (by decide)),Z1670,Z1670⟩,⟨bk49.1.2.2.2.2.1,(zp false [20,33] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3307,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),Z3307,Z3307⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 11 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1201,(zp true [47,55] [32] 0 1 (by decide)),Z1201,Z1201⟩,⟨Z1996,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),Z1996,Z1996⟩,⟨Z2787,(zp false [39,54] [46] 0 1 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zb 55 4 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1407,(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),Z1407,Z1407⟩,⟨bk43.1.2.1.2.2.1,(zp true [41,47,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2946,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z775,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z775,Z775⟩,⟨Z1573,(zp true [14,47,55] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk45.2.2.1.1.1,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z1005,(zp true [28,47] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1742,(zp true [26,31,35] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.2.1.1.1.2.2,(zp false [23,33] [46] 0 1 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3333,(zp false [17,18,51] [] 0 0 (by decide)),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z176,(zb 37 3 (by decide)),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z176⟩,⟨Z1254,(zp true [11,14,38] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2050,(zp true [31,38,59] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u87 Z2820 87),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨bk107.1.1.2.1.1,(m.conC 7 (by decide)),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),bk107.1.1.2.1.1⟩,⟨Z1433,(zp true [11,55,59] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,30] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u78 (R u72 Z818 72) 78),(zp true [19,35] [16] 1 0 (by decide)),(R u78 (R u72 Z818 72) 78),(R u78 (R u72 Z818 72) 78)⟩,⟨Z1605,(zp true [19,28,38] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨Z2481,(zp false [17,23] [46] 0 1 (by decide)),Z2481,Z2481⟩,⟨Z3211,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z3211,Z3211⟩⟩,⟨⟨Z1028,(zp true [31,38] [16] 0 0 (by decide)),Z1028,Z1028⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨Z2648,(zp false [24,57] [40] 1 0 (by decide)),Z2648,Z2648⟩,⟨Z3417,(zp false [17,23,39] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u72 Z333 72),(zb 42 2 (by decide)),(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),(R u72 Z333 72)⟩,⟨(R u90 Z1341 90),(zp true [11,26,31] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u72 Z2085 72),(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2853,(zp false [3,17,39] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨Z611,(zp true [11,19] [16] 1 0 (by decide)),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),Z611⟩,⟨(R u90 Z1452 90),(zp true [14,26,41] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk107.2.1.2.1.1,(zp false [6,20] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [6,39,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u90 Z924 90),(zp true [26,31] [32] 0 1 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1626,(zp true [19,35,41] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.1.2.1.1,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3263,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u22 Z1100 22),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1850,(zp true [28,31,35] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2669,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2669,Z2669⟩,⟨Z3489,(zp false [17,30,53] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.1,(zb 27 3 (by decide)),(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.1⟩,⟨(R u87 Z1189 87),(zp true [38,41] [32] 0 1 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨bk45.1.1.2.2.1,(zp true [28,38,41] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [33,39] [40] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u72 Z404 72),(zb 51 1 (by decide)),(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),(R u72 Z404 72)⟩,⟨Z1382,(zp true [11,31,41] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨(R Z2202 u110 110),(R (zp true [37,41,55] [] 0 0 (by decide)) u102 102),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2884,(zp false [3,23,51] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(zp true [11,55] [16] 1 0 (by decide)),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1503,(zp true [14,35,38] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk109.2.1.1.2.2.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3101,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z3101,Z3101⟩⟩,⟨⟨Z993,(zp true [28,31] [32] 0 1 (by decide)),Z993,Z993⟩,⟨(R Z1674 u94 94),(zp true [19,47,59] [] 0 0 (by decide)),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3315,(R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64),Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z141,(zb 33 3 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),Z141⟩,⟨Z1219,(zp true [47,62] [32] 0 0 (by decide)),Z1219,Z1219⟩,⟨Z2017,(zp true [31,35,55] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2793,(zp false [51,57] [40] 1 0 (by decide)),Z2793,Z2793⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zb 57 3 (by decide)),(zp false [27,30,51] [] 0 0 (by decide)),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1411,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z1411,Z1411⟩,⟨bk107.1.2.2.2.2.2,(zp true [47,55,62] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R (R Z2971 u26 26) u62 62),(zp false [3,30,39] [] 0 0 (by decide)),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u78 Z806 78),(zp true [14,47] [32] 0 1 (by decide)),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1579,(zp true [19,26,31] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨bk109.2.2.2.2.1,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1009,(zp true [28,55] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨Z1749,(zp true [26,31,47] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨bk113.2.1.2.1.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3351,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(zb 38 2 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),(R u72 Z186 72)⟩,⟨(R Z1278 u26 26),(zp true [11,19,26] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2055,(zp true [31,41,59] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨(R u87 Z2828 87),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 62 2 (by decide)),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),bk107.1.1.1.2.2.2⟩,⟨(R u90 Z1440 90),(zp true [14,19,31] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk43.2.2.2.1.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨Z822,(zp true [19,47] [16] 1 0 (by decide)),Z822,Z822⟩,⟨(R u87 Z1609 87),(zp true [19,28,59] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2485 u110 110),(zp false [17,30] [46] 0 1 (by decide)),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨(R Z3235 u64 64),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1033,(zp true [31,41] [32] 0 1 (by decide)),Z1033,Z1033⟩,⟨bk107.1.1.2.2.1.2,(zp true [26,38,41] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2653,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),Z2653,Z2653⟩,⟨Z3433,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u87 Z343 87),(zb 44 1 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u87 Z343 87)⟩,⟨(R u90 Z1348 90),(zp true [11,26,41] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u72 Z2095 72),(zp true [35,38,59] [] 0 0 (by decide)),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2864 u64 64),(zp false [3,18,23] [] 0 0 (by decide)),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z615,(zp true [11,28] [16] 0 0 (by decide)),(zp false [33,39,54] [] 0 0 (by decide)),Z615⟩,⟨Z1456,(zp true [14,26,62] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨bk107.2.1.1.2.2.2,(zp false [6,53] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3056,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3056,Z3056⟩⟩,⟨⟨(R Z958 u23 23),(zp true [26,35] [32] 0 1 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1647 u64 64),(zp true [19,35,62] [] 0 0 (by decide)),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,57] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R u126 Z3294 126),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u22 Z1108 22),(zp true [35,41] [32] 0 1 (by decide)),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1858,(zp true [28,31,47] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2673,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2673,Z2673⟩,⟨Z3500,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 23 0 (by decide)),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk1.1.1.2.1.2.2⟩,⟨(R u87 Z1177 87),(zp true [35,59] [32] 0 1 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1867,(zp true [28,35,38] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2678,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),(zb 47 1 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),(R u72 (R u70 Z383 70) 72)⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [11,28,31] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [35,41,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2869,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),Z2869,Z2869⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [11,31] [32] 0 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk45.1.1.1.2.2.2⟩,⟨Z1466,(zp true [14,28,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk45.1.2.2.2.2.1,(zp false [9,20] [46] 0 1 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨(R Z3075 u64 64),(zp false [9,23,53] [] 0 0 (by decide)),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u87 Z968 87),(zp true [26,41] [32] 0 1 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1657,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1657,Z1657⟩,⟨bk49.1.2.2.1.1,(zp false [20,24] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3300,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),Z3300,Z3300⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 29 2 (by decide)),(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.2.1.1.2.1.2⟩,⟨(R u87 Z1194 87),(zp true [41,47] [16] 1 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1955,(zp true [28,41,55] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2734,(zp false [33,53] [40] 1 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z459,(zb 54 0 (by decide)),(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),Z459⟩,⟨Z1387,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z1387,Z1387⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [37,55,59] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2891,(zp false [3,27,30] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨(R Z748 u16 16),(zp true [14,19] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1515 u94 94),(zp true [14,35,62] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.1.2.2.1.1,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z998,(R (zp true [28,37] [16] 1 0 (by decide)) u102 102),Z998,Z998⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.1.1,(zp false [20,57] [46] 0 1 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3322,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 35 0 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R Z164 u8 8)⟩,⟨(R u87 (R u72 Z1235 72) 87),(zp true [55,62] [32] 0 1 (by decide)),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨Z2038,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),Z2038,Z2038⟩,⟨(R Z2811 u23 23),(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨bk43.1.1.2.1.1,(zb 59 2 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk43.1.1.2.1.1⟩,⟨Z1420,(zp true [11,41,47] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,18] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u126 (R u90 Z2979 90) 126),(zp false [3,39,51] [] 0 0 (by decide)),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u72 Z811 72),(zp true [19,26] [16] 1 0 (by decide)),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1591,(zp true [19,26,47] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u126 Z3189 126),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z1019,(zp true [28,62] [32] 0 1 (by decide)),Z1019,Z1019⟩,⟨(R (R Z1780 u66 66) u102 102),(zp true [26,35,38] [] 0 0 (by decide)),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2628,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),Z2628,Z2628⟩,⟨Z3359,(zp false [17,20,53] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z315,(zb 41 0 (by decide)),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z315⟩,⟨(R u90 Z1286 90),(zp true [11,19,38] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2066,(zp true [31,55,59] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2841,(zp false [3,17,18] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R Z586 u16 16),(zp true [19] [16,32] 0 1 (by decide)),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z586 u16 16)⟩,⟨Z1445,(zp true [14,19,59] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,53] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [26,28] [16] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1614,(zp true [19,31,41] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.1.1.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3242,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),Z3242,Z3242⟩⟩,⟨⟨Z1041,(zp true [31,55] [16] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1833,(zp true [26,41,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2662,(zp false [27,51] [40] 1 0 (by decide)),Z2662,Z2662⟩,⟨Z3460,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 24 1 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.1⟩,⟨(R u87 Z1181 87),(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1884,(zp true [28,35,59] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(m.conC 10 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1361,(zp true [11,28,41] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2155,(zp true [35,55,59] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2877,(zp false [3,20,39] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1472,(zp true [14,31,38] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk45.1.2.2.1.1,(zp false [9,33] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3083,(zp false [9,39,53] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨(R u87 Z980 87),(zp true [26,55] [16] 1 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1661,(zp true [19,38,55] [] 0 0 (by decide)),Z1661,Z1661⟩,⟨bk49.1.2.2.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨(R u126 Z3304 126),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 31 3 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨(R u87 Z1198 87),(zp true [41,59] [32] 0 1 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z1967 u6 6),(zp true [28,47,62] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u126 Z2762 126),(zp false [39,51] [40] 1 0 (by decide)),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 55 2 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),(R (R Z484 u14 14) u26 26)⟩,⟨Z1397,(zp true [11,35,55] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.2.1.1.1.2.2,(zp true [38,47,55] [] 0 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨bk49.2.2.2.1.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z772,(zp true [14,31] [32] 0 1 (by decide)),Z772,Z772⟩,⟨(R u22 Z1521 22),(zp true [14,38,41] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨Z1002,(zp true [28,47] [16] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [26,28,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,⟨Z3326,(zp false [17,18,23] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(zb 37 0 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u72 Z172 72)⟩,⟨Z1245,(zp true [11,14,28] [] 0 0 (by decide)),Z1245,Z1245⟩,⟨Z2047,(zp true [31,38,41] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u87 Z2817 87),(zp false [3,6,33] [] 0 0 (by decide)),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 59 5 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.1⟩,⟨Z1430,(zp true [11,47,55] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,27] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u90 Z2987 90),(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 Z815 78),(zp true [19,28] [32] 0 1 (by decide)),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1602,(zp true [19,28,31] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨(R (R Z2458 u16 16) u64 64),(zp false [17,20] [40] 1 0 (by decide)),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1025,(zp true [31,35] [32] 0 1 (by decide)),Z1025,Z1025⟩,⟨bk43.1.1.2.1.2.2,(zp true [26,35,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2645,(zp false [24,51] [40] 0 0 (by decide)),Z2645,Z2645⟩,⟨Z3388,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u23 23),(zb 41 5 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),(R (R Z325 u8 8) u23 23)⟩,⟨(R u90 Z1335 90),(zp true [11,19,59] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2081,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z2081,Z2081⟩,⟨Z2847,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R Z590 u16 16),(zp true [62] [16,32] 0 1 (by decide)),(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),(R Z590 u16 16)⟩,⟨Z1449,(zp true [14,26,35] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk107.2.2.2.1.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [26,31] [16] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u87 Z1618 87),(zp true [19,31,62] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk113.1.1.1.1.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3260,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),Z3260,Z3260⟩⟩,⟨⟨(R u22 Z1096 22),(zp true [31,59] [32] 0 1 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1843,(zp true [26,55,59] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨Z2666,(zp false [27,57] [40] 1 0 (by decide)),Z2666,Z2666⟩,⟨Z3465,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zb 26 4 (by decide)),(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.1.1⟩,⟨(R u87 Z1186 87),(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1888,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),Z1888,Z1888⟩,⟨bk113.2.2.1.1.2.1,(zp false [30,51] [40] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u72 Z396 72),(zb 48 4 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),(R u72 Z396 72)⟩,⟨Z1369,(zp true [11,31,35] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨Z2178,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),Z2178,Z2178⟩,⟨Z2881,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(zp true [11,41] [32] 0 1 (by decide)),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1489,(zp true [14,31,59] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk45.1.2.1.2.1,(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3096,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z3096,Z3096⟩⟩,⟨⟨Z990,(zp true [26,59] [32] 0 1 (by decide)),Z990,Z990⟩,⟨Z1671,(zp true [19,41,59] [] 0 0 (by decide)),Z1671,Z1671⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3308,(R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64),Z3308,Z3308⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 33 0 (by decide)),(zp false [20,23,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u22 Z1212 22),(zp true [47,59] [32] 0 1 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2006,(zp true [31,35,38] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2789,(zp false [39,57] [46] 0 1 (by decide)),Z2789,Z2789⟩⟩,⟨⟨(R u78 Z492 78),(zb 57 0 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R u78 Z492 78)⟩,⟨Z1408,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1408,Z1408⟩,⟨bk43.2.1.1.2.1.2,(zp true [41,55,59] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2949,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨Z776,(zp true [14,38] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1575,(zp true [14,55,59] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨Z1006,(zp true [28,55] [16] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1743,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1743,Z1743⟩,⟨bk49.2.1.1.1.2.1,(zp false [23,39] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3335,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z177,(zb 37 4 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z177⟩,⟨Z1267,(zp true [11,14,41] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2051,(zp true [31,38,62] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2821,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2821,Z2821⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 62 0 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk107.1.1.2.1.2.1⟩,⟨(R Z1434 u26 26),(zp true [11,55,62] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2241 107),(zp false [3,33] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2999,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z819 78),(zp true [19,35] [32] 0 1 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u87 Z1606 87),(zp true [19,28,41] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2482 u110 110),(zp false [17,27] [46] 0 1 (by decide)),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3222,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z3222,Z3222⟩⟩,⟨⟨Z1029,(zp true [31,38] [16] 1 0 (by decide)),Z1029,Z1029⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [26,37,55] [] 0 0 (by decide)) u102 102),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨Z2650,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),Z2650,Z2650⟩,⟨Z3418,(zp false [17,23,51] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u87 (R u72 Z334 72) 87),(zb 42 3 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u87 (R u72 Z334 72) 87)⟩,⟨(R u90 Z1342 90),(zp true [11,26,35] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2092,(zp true [35,38,41] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z2856,(zp false [3,17,51] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨Z612,(zp true [11,19] [32] 0 1 (by decide)),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z612⟩,⟨(R u90 Z1453 90),(zp true [14,26,47] [] 0 0 (by decide)),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk107.2.1.2.2.2.1,(zp false [6,23] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3047,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z3047,Z3047⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(zp true [26,35] [16] 0 0 (by decide)),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1627,(zp true [19,35,47] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.2.1.1.1,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R u126 Z3291 126),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u22 Z1102 22),(zp true [35,38] [16] 1 0 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1851,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z1851,Z1851⟩,⟨Z2670,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2670,Z2670⟩,⟨Z3495,(zp false [17,33,39] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨Z88,(zb 28 0 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z88⟩,⟨(R u87 Z1190 87),(zp true [38,47] [32] 0 1 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨bk45.1.1.2.2.2.2,(zp true [28,38,47] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.1,(zp false [33,39] [40] 1 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 51 2 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1383,(zp true [11,31,47] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R Z2203 u110 110),(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2886,(zp false [3,23,53] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨Z724,(zp true [11,55] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1509,(zp true [14,35,41] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk109.2.1.1.2.1,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3102,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3102,Z3102⟩⟩,⟨⟨Z994,(zp true [28,35] [16] 0 0 (by decide)),Z994,Z994⟩,⟨(R Z1675 u94 94),(zp true [19,47,62] [] 0 0 (by decide)),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨bk113.1.2.1.2.2.1,(zp false [20,53] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3317,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z150,(zb 33 4 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z150⟩,⟨(R (R Z1226 u8 8) u23 23),(zp true [47,62] [32] 0 1 (by decide)),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2018,(zp true [31,35,59] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2795,(R (zp false [51,63] [40] 0 0 (by decide)) u64 64),Z2795,Z2795⟩⟩,⟨⟨Z512,(zb 57 4 (by decide)),(zp false [27,33,39] [] 0 0 (by decide)),Z512⟩,⟨Z1412,(zp true [11,38,41] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.2.2.1.2,(zp true [55,59,62] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R (R Z2972 u26 26) u62 62),(zp false [3,30,51] [] 0 0 (by decide)),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u78 Z807 78),(zp true [14,55] [16] 1 0 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1582,(zp true [19,26,35] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1014,(zp true [28,59] [32] 0 1 (by decide)),Z1014,Z1014⟩,⟨Z1754,(zp true [26,31,55] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.2.1.1,(zp false [23,53] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3352,(zp false [17,20,30] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z187,(zb 38 3 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),Z187⟩,⟨(R Z1279 u26 26),(zp true [11,19,28] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2057,(zp true [31,41,62] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨(R u87 Z2831 87),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z559,(zb 62 3 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z559⟩,⟨(R u90 Z1441 90),(zp true [14,19,35] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,39] [46] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u72 Z823 72),(zp true [19,47] [32] 0 1 (by decide)),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1610,(zp true [19,28,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,39] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R Z3236 u64 64),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1036,(zp true [31,47] [16] 0 0 (by decide)),Z1036,Z1036⟩,⟨bk107.1.1.2.2.1.1,(zp true [26,38,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2654,(zp false [27,30] [46] 0 1 (by decide)),Z2654,Z2654⟩,⟨Z3434,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u87 Z346 87),(zb 44 2 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u87 Z346 87)⟩,⟨(R u90 Z1349 90),(zp true [11,26,47] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2096 u102 102),(zp true [35,38,62] [] 0 0 (by decide)),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2865 u64 64),(zp false [3,18,27] [] 0 0 (by decide)),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z616,(zp true [11,28] [16] 1 0 (by decide)),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),Z616⟩,⟨Z1457,(zp true [14,28,31] [] 0 0 (by decide)),Z1457,Z1457⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3061,(zp false [9,20,23] [] 0 0 (by decide)),Z3061,Z3061⟩⟩,⟨⟨(R Z959 u23 23),(R (zp true [26,37] [16] 1 0 (by decide)) u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (zp true [19,37,38] [] 0 0 (by decide)) u102 102),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [18,63] [40] 1 0 (by decide)) u64 64),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3295,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z3295,Z3295⟩⟩,⟨⟨(R u22 Z1110 22),(zp true [35,47] [16] 1 0 (by decide)),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1859,(zp true [28,31,55] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2674,(R (zp false [29,51] [40] 0 0 (by decide)) u94 94),Z2674,Z2674⟩,⟨Z3503,(zp false [17,39,51] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
