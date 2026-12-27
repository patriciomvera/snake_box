import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s15585 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116553870213160) (lf 90117) (lf 90117)) (lf 2007205) (lf 15369543845) (lf 3342691)) (node (node (lf 5301985295) (lf 1080963973643714614) (lf 5301985295) (lf 5301985295)) (lf 46734412128261) (lf 62129856946225) (lf 10939760684)) (node (node (lf 1400995) (lf 116010288283668) (lf 1400995) (lf 1400995)) (lf 5436465229) (lf 17249034479) (lf 6715398552731947221016)) (node (node (lf 61026049810471) (lf 1062942977795899412) (lf 61026049810471) (lf 61026049810471)) (lf 15101272277) (lf 3457327) (lf 1008893184392364062))) (node (node (node (lf 1335435) (lf 900815587817930796) (lf 1335435) (lf 1335435)) (lf 35737953558569) (lf 66527500509225) (lf 3449251)) (node (node (lf 46730922074131) (lf 112155286831162) (lf 46730922074131) (lf 46730922074131)) (lf 15503843527) (lf 7852679219) (lf 123158389325888)) (node (node (lf 88859811120685952352403462) (lf 7674584199774221926408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 123709085573325) (lf 70926621089889) (lf 819738703387082776)) (node (node (lf 131404458762415) (lf 7010555472807673069606) (lf 131404458762415) (lf 131404458762415)) (lf 104576584825608356753915930) (lf 3408193) (lf 86865714036766))) (node (node (node (lf 4765048839) (lf 116553870213164) (lf 4765048839) (lf 4765048839)) (lf 11584834533905444192282) (lf 15906726059) (lf 819744752580083736)) (node (node (lf 3825410069) (lf 109959484866624) (lf 3825410069) (lf 3825410069)) (lf 1663051) (lf 2039929) (lf 1008919579315667022)) (node (node (lf 57727649128485) (lf 7674674271766769500168) (lf 57727649128485) (lf 57727649128485)) (lf 64327135043605) (lf 3408145) (lf 7600959361861928157208)) (node (node (lf 35737416622125) (lf 9003074050948594499626) (lf 35737416622125) (lf 35737416622125)) (lf 17181712600) (lf 3440973) (lf 918821193724297246))) (node (node (node (lf 109960357789828) (lf 819750793585803310) (lf 109960357789828) (lf 109960357789828)) (lf 105015642808479) (lf 131957302001868) (lf 107212585271320)) (node (node (lf 104464276177038) (lf 123153624596544) (lf 104464276177038) (lf 104464276177038)) (lf 130306155323589) (lf 9445854497302812229816) (lf 711652312329994264)) (node (node (lf 59926672416811) (lf 6494019603950962294798) (lf 59926672416811) (lf 59926672416811)) (lf 1777815) (lf 3162407) (lf 8265096191712208519192)) (node (node (lf 1450158) (lf 8707908134668730171440) (lf 1450158) (lf 1450158)) (lf 1990851) (lf 3424599) (lf 109955994976296)))) (node (node (node (node (lf 548875) (lf 8322023464) (lf 548875) (lf 548875)) (lf 31339772796967) (lf 7449927719) (lf 3285391)) (node (node (lf 113810124955783) (lf 954863182198341686) (lf 113810124955783) (lf 113810124955783)) (lf 117111747322053) (lf 111225898279995991730552880) (lf 900827140072210486)) (node (node (lf 10773096719422698307588) (lf 950363986791481392) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 6510223439) (lf 140754267586798) (lf 8264925054926368129048)) (node (node (lf 34637770711055) (lf 1044931877552914452) (lf 34637770711055) (lf 34637770711055)) (lf 15101272265) (lf 3195187) (lf 783713199668428830))) (node (node (node (lf 2483101701) (lf 1008901980485435436) (lf 2483101701) (lf 2483101701)) (lf 66524279136281) (lf 136905372803273) (lf 3219847)) (node (node (lf 10182981044251920580612) (lf 131948912050234) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 99135164195684672269221896) (lf 68727597867093) (lf 136347495456832)) (node (node (lf 1035923583015338118) (lf 8560036922513145774088) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 132506252353743) (lf 17249018097) (lf 1008889885857628184)) (node (node (lf 105015105904783) (lf 8781442903887011250214) (lf 105015105904783) (lf 105015105904783)) (lf 6510321749) (lf 3547567) (lf 918821190502973470))) (node (node (node (lf 11208351879) (lf 8322023468) (lf 11208351879) (lf 11208351879)) (lf 1564735) (lf 16846250155) (lf 89620398735384)) (node (node (lf 118757524684936) (lf 1117004865827602496) (lf 118757524684936) (lf 118757524684936)) (lf 8634004080183119200394) (lf 113643749955258445950943288) (lf 123158389555296)) (node (node (lf 57727649128457) (lf 7674728314962298044424) (lf 57727649128457) (lf 57727649128457)) (lf 1098997070630109380) (lf 3277077) (lf 9150485864056349065240)) (node (node (lf 7583703087) (lf 8560090987698906873904) (lf 7583703087) (lf 7583703087)) (lf 876647) (lf 3359055) (lf 9150539910550412492830))) (node (node (node (lf 2885804043) (lf 918829986595995694) (lf 2885804043) (lf 2885804043)) (lf 105015575691422) (lf 16175194347) (lf 927848736225869854)) (node (node (lf 794655) (lf 8855355999663247949896) (lf 794655) (lf 794655)) (lf 1062963875027697860) (lf 2056315) (lf 1116976278524985368)) (node (node (lf 1351139265060642858) (lf 7010555459613533536270) (lf 1351139265060642858) (lf 1351139265060642858)) (lf 1630359) (lf 3326247) (lf 8855446045267516456984)) (node (node (lf 32439284424723) (lf 9445795923012080205892) (lf 32439284424723) (lf 32439284424723)) (lf 7315693605) (lf 3391835) (lf 131948911886376)))) (node (node (node (node (lf 1138821) (lf 1080980466318344232) (lf 1138821) (lf 1138821)) (lf 34638307680295) (lf 16577781927) (lf 3457393)) (node (node (lf 927837191354310794) (lf 100063880151094) (lf 927837191354310794) (lf 927837191354310794)) (lf 8412634141899923931268) (lf 132507192074417) (lf 113262784528442)) (node (node (lf 125355399856260) (lf 1062965522348212272) (lf 125355399856260) (lf 125355399856260)) (lf 5436448841) (lf 137455464202430) (lf 819738699360550936)) (node (node (lf 97318524510375) (lf 6494001601647080685604) (lf 97318524510375) (lf 97318524510375)) (lf 14564270233) (lf 3211577) (lf 86869740453918))) (node (node (node (lf 1122437) (lf 100059853537324) (lf 1122437) (lf 1122437)) (lf 66524279021593) (lf 1117024664621465800) (lf 3441021)) (node (node (lf 10671562903) (lf 1008922871206674490) (lf 10671562903) (lf 10671562903)) (lf 114912455598217) (lf 16712114405) (lf 8322048064)) (node (node (lf 31338833174565) (lf 9002776794681489833992) (lf 31338833174565) (lf 31338833174565)) (lf 132506252353737) (lf 3162371) (lf 900803493190172696)) (node (node (lf 131404458746023) (lf 7010555475006696325162) (lf 131404458746023) (lf 131404458746023)) (lf 8389369933) (lf 3342661) (lf 1080950779504230430))) (node (node (node (lf 2751668233) (lf 113258019799084) (lf 2751668233) (lf 2751668233)) (lf 35738356211759) (lf 62129722466349) (lf 927848735823216664)) (node (node (lf 118759605084296) (lf 1117005965339246656) (lf 118759605084296) (lf 118759605084296)) (lf 12249052440094493458500) (lf 113643749955257345633878072) (lf 711652308303462424)) (node (node (lf 90068884478223274941366282) (lf 8781587002582412951560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 134154714497220) (lf 3440927) (lf 8855355973274968883224)) (node (node (lf 4362477613) (lf 7674674293757002055728) (lf 4362477613) (lf 4362477613)) (lf 1892581) (lf 3539279) (lf 1008893186271871006))) (node (node (node (lf 11476787339) (lf 1116988373153087534) (lf 11476787339) (lf 11476787339)) (lf 11806492703664705568816) (lf 132507191861423) (lf 1116999920575774750)) (node (node (lf 6510092313) (lf 9150666036628746534988) (lf 6510092313) (lf 6510092313)) (lf 100949364644900102929432590) (lf 70926889558125) (lf 83567179038744)) (node (node (lf 26941189349391) (lf 7010564466812788293646) (lf 26941189349391) (lf 26941189349391)) (lf 6510288981) (lf 3260715) (lf 1080947481775046680)) (node (lf 11289920813158002606098) (lf 15906709733) (lf 3408225) (lf 1008901980485435432)))) (node (node (node (node (lf 1204359) (lf 131949717749800) (lf 1204359) (lf 1204359)) (lf 9076626847213796245654) (lf 62129454243913) (lf 3252619)) (node (node (lf 663567) (lf 8855446061760190873654) (lf 663567) (lf 663567)) (lf 4899528711) (lf 141303419314353) (lf 113262784528448)) (node (node (lf 88858040197222780681601030) (lf 936823494652624904) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6510223433) (lf 70926889590849) (lf 7822239225953552613400)) (node (node (lf 105015240155303) (lf 8560081973902582349860) (lf 105015240155303) (lf 105015240155303)) (lf 680011) (lf 3522875) (lf 8264925058224903012382))) (node (node (node (lf 1613957) (lf 123151745237036) (lf 1613957) (lf 1613957)) (lf 12416639129) (lf 7315742763) (lf 3383707)) (node (node (lf 10671546503) (lf 954873077803057216) (lf 10671546503) (lf 10671546503)) (lf 8560226109437932765320) (lf 2040055) (lf 1080973874818842696)) (node (node (lf 57727649128487) (lf 8707655911099364409352) (lf 57727649128487) (lf 57727649128487)) (lf 1728707) (lf 3293443) (lf 1008889885857677336)) (node (node (lf 8781505959783715651750) (lf 9002803834970951778346) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1843297) (lf 3424585) (lf 9150485867354883948574))) (node (node (node (lf 110511187370119) (lf 123153624596524) (lf 110511187370119) (lf 110511187370119)) (lf 34638576148511) (lf 132507057823949) (lf 1080953530968047640)) (node (node (lf 86441664369572064459407374) (lf 1117009263874179136) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12249124504285802504260) (lf 136905641238713) (lf 7822131139562495524888)) (node (node (lf 1053937981793255562) (lf 9445777875628221857800) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 103367511432038938879508502) (lf 3227941) (lf 8265069170114444247064)) (node (node (lf 62126769446953) (lf 8560145030894435418160) (lf 62126769446953) (lf 62126769446953)) (lf 1990887) (lf 3473749) (lf 95660598984744))) (node (node (node (lf 13691338884) (lf 1008901982364893230) (lf 13691338884) (lf 13691338884)) (lf 1630403) (lf 8855513644349823500462) (lf 10939269164)) (node (node (lf 352291) (lf 1117024657305698416) (lf 352291) (lf 352291)) (lf 1071971074416623758) (lf 14020102025499227553884) (lf 1008889885857513496)) (node (node (lf 61027123601455) (lf 1062939679260966932) (lf 61027123601455) (lf 61027123601455)) (lf 8120967257) (lf 3506477) (lf 86865311236126)) (node (lf 1466533) (lf 15906676933) (lf 3539297) (lf 4295442472))))) (node (node (node (node (node (lf 155653) (lf 123151745286184) (lf 155653) (lf 155653)) (lf 134152768077988) (lf 1892455) (lf 3162479)) (node (node (lf 96217938911371) (lf 900819985864589366) (lf 96217938911371) (lf 96217938911371)) (lf 97926681079912863791333380) (lf 62129856913457) (lf 13087244332)) (node (node (lf 1466531) (lf 950356289404665892) (lf 1466531) (lf 1466531)) (lf 53331750412361) (lf 17249034431) (lf 783709901938868248)) (node (node (lf 34637770743823) (lf 801737494051029012) (lf 34637770743823) (lf 34637770743823)) (lf 14564368585) (lf 3522863) (lf 1080950779504033822))) (node (node (node (lf 1597579) (lf 918829986595848236) (lf 1597579) (lf 1597579)) (lf 35737953558553) (lf 136905372803303) (lf 3506553)) (node (node (lf 46730922074117) (lf 113254932676666) (lf 46730922074117) (lf 46730922074117)) (lf 1646665) (lf 9224480056519836713138) (lf 131954482479168)) (node (node (lf 127005338427527) (lf 8560027915313891016712) (lf 127005338427527) (lf 127005338427527)) (lf 132505178595533) (lf 70926621089857) (lf 83567179153432)) (node (node (lf 131403519221903) (lf 7231916401692590342182) (lf 131403519221903) (lf 131403519221903)) (lf 2056403) (lf 3440961) (lf 1008893184392511518))) (node (node (node (lf 9597689991) (lf 123151745286188) (lf 9597689991) (lf 9597689991)) (lf 11585104751532957909034) (lf 16846282987) (lf 878301993096364056)) (node (node (lf 3825410057) (lf 954875276826345536) (lf 3825410057) (lf 3825410057)) (lf 5302231115) (lf 70926621122617) (lf 1117005970372755534)) (node (node (lf 57728185999397) (lf 8560117987306438590472) (lf 57728185999397) (lf 57728185999397)) (lf 102762974726248130400632900) (lf 3522833) (lf 7822320290746845429784)) (node (node (lf 3288719405) (lf 6789203556619568693296) (lf 3288719405) (lf 3288719405)) (lf 17181712592) (lf 3457357) (lf 9150512888952648220702))) (node (node (node (lf 109961364447366) (lf 819750793988456494) (lf 109961364447366) (lf 109961364447366)) (lf 12819292335) (lf 1957999) (lf 107212987383838)) (node (node (lf 253977) (lf 1117024657037197376) (lf 253977) (lf 253977)) (lf 14027432133) (lf 9187586568371679461560) (lf 83565836828696)) (node (node (lf 59926403964965) (lf 9002776797980024717326) (lf 59926403964965) (lf 59926403964965)) (lf 1728711) (lf 3211559) (lf 8855392002071987912728)) (node (node (lf 16107577518) (lf 9003074054247129382960) (lf 16107577518) (lf 16107577518)) (lf 8929278100447367282850) (lf 3473751) (lf 112155286667304)))) (node (node (node (node (lf 548883) (lf 918844280247222312) (lf 548883) (lf 548883)) (lf 65424767508531) (lf 6912794663) (lf 3375473)) (node (node (lf 113811198828687) (lf 1008906378532094006) (lf 113811198828687) (lf 113811198828687)) (lf 117111478853765) (lf 111225898279994892218925104) (lf 927848737836482614)) (node (node (lf 10773348923201055662114) (lf 950367285326413872) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 7583965263) (lf 140754267586750) (lf 9150368770466037219352)) (node (node (lf 61027123585063) (lf 1062946276330831892) (lf 61027123585063) (lf 61027123585063)) (lf 16711950553) (lf 3227955) (lf 86865713922078))) (node (node (node (lf 2483200005) (lf 1080959575597105196) (lf 2483200005) (lf 2483200005)) (lf 35737953443865) (lf 9150666052579048063176) (lf 3375485)) (node (node (lf 3691192343) (lf 136347495432250) (lf 3691192343) (lf 3691192343)) (lf 99135754527527676485877768) (lf 68727329300565) (lf 136352529055808)) (node (node (lf 1035927981061849222) (lf 6494019600652427411464) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 123709085556937) (lf 17249018081) (lf 1080947480969297944)) (node (node (lf 131404458746027) (lf 9002803832771928522790) (lf 131404458746027) (lf 131404458746027)) (lf 8389402717) (lf 3178821) (lf 927828389891932190))) (node (node (node (lf 11208417415) (lf 1080973869248479276) (lf 11208417415) (lf 11208417415)) (lf 35738356244535) (lf 15772246187) (lf 107212584779800)) (node (node (lf 118759605084310) (lf 112158508154944) (lf 118759605084310) (lf 118759605084310)) (lf 1679437) (lf 113643749955258445950812216) (lf 136352529088632)) (node (node (lf 32438747504683) (lf 9002893888271801679880) (lf 32438747504683) (lf 32438747504683)) (lf 118761551708356) (lf 3326229) (lf 900803496679899160)) (node (node (lf 35737416605737) (lf 8707664940288851722288) (lf 35737416605737) (lf 35737416605737)) (lf 942183) (lf 3408207) (lf 954849990743326750))) (node (node (node (lf 1171595) (lf 954858784151830574) (lf 1171595) (lf 1171595)) (lf 35738356228145) (lf 16175194343) (lf 954870333990141982)) (node (node (lf 6510092319) (lf 9150503904843137646664) (lf 6510092319) (lf 6510092319)) (lf 61028331806791) (lf 8389615675) (lf 783709901133545496)) (node (node (lf 1433647) (lf 8560081961807954444302) (lf 1433647) (lf 1433647)) (lf 2023575) (lf 3162411) (lf 9150593950447406153752)) (node (lf 63225878470707) (lf 7852564549) (lf 3490139) (lf 136347495268392)))) (node (node (node (node (lf 1335429) (lf 1117015860944044072) (lf 1335429) (lf 1335429)) (lf 93696104730989123407855638) (lf 15503777959) (lf 3482023)) (node (node (lf 927837191354310790) (lf 9150485880549023481910) (lf 927837191354310790) (lf 927837191354310790)) (lf 8412670170696942895236) (lf 132507057856721) (lf 116561319460922)) (node (node (lf 1368103) (lf 1098994319367241776) (lf 1368103) (lf 1368103)) (lf 6510223437) (lf 2105473) (lf 7379517368183718068248)) (node (node (lf 105015240155307) (lf 8560036937906308562980) (lf 105015240155307) (lf 105015240155307)) (lf 16711884953) (lf 3359035) (lf 6715398556030482104350))) (node (node (node (lf 11074084997) (lf 1008906378532012076) (lf 11074084997) (lf 11074084997)) (lf 11511056563710617518104) (lf 1117024664621449416) (lf 3473789)) (node (node (lf 10268893319) (lf 1117015860944044090) (lf 10268893319) (lf 10268893319)) (lf 128107132035209) (lf 16712114389) (lf 13087244352)) (node (node (lf 22542605918217) (lf 7010555456314998652936) (lf 22542605918217) (lf 22542605918217)) (lf 1080978823360118984) (lf 3187075) (lf 918817891968090136)) (node (node (lf 131403384938639) (lf 7231916403891613597738) (lf 131403384938639) (lf 131403384938639)) (lf 794719) (lf 3211591) (lf 1116979577060065310))) (node (node (node (lf 4899151881) (lf 1008922871206674476) (lf 4899151881) (lf 4899151881)) (lf 35738356211743) (lf 68726792429613) (lf 954870333587488792)) (node (node (lf 3959676955) (lf 113258019799104) (lf 3959676955) (lf 3959676955)) (lf 12249124497688531386436) (lf 136905775456441) (lf 7379409281792660979736)) (node (node (lf 90068884532267569981440010) (lf 9002947931467330224136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 974937) (lf 3473695) (lf 9150503878454858579992)) (node (node (lf 62126769446957) (lf 8707691961886615994416) (lf 62126769446957) (lf 62126769446957)) (lf 1925349) (lf 3375445) (lf 9150666011339979096094))) (node (node (node (lf 13624500363) (lf 95665833639982) (lf 13624500363) (lf 13624500363)) (lf 565315) (lf 16040943791) (lf 107212987924510)) (node (node (lf 794689) (lf 9150666047623862812768) (lf 794689) (lf 794689)) (lf 131405666967755) (lf 114852675792889672658419804) (lf 900803493190008856)) (node (node (lf 61026184060971) (lf 9003056021156922195982) (lf 61026184060971) (lf 61026184060971)) (lf 5973385289) (lf 3375405) (lf 1116976278794076184)) (node (lf 11289920815357025861650) (lf 16443580645) (lf 3440993) (lf 100059450884136)))) (node (node (node (node (lf 1335431) (lf 136347764326440) (lf 1335431) (lf 1335431)) (lf 9076653869361651826838) (lf 66528037642313) (lf 3375481)) (node (node (lf 1225023082331226120) (lf 9150593966940080570422) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 6912860231) (lf 132506789224625) (lf 116559171977280)) (node (node (lf 88859811120685952419553314) (lf 1062924286098046984) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 7583965257) (lf 70926889525345) (lf 8264961083723387158552)) (node (node (lf 97318524477583) (lf 9002803831672416895012) (lf 97318524477583) (lf 97318524477583)) (lf 1007691) (lf 3162431) (lf 819741997492781086))) (node (node (node (lf 13221798021) (lf 109955995140140) (lf 13221798021) (lf 13221798021)) (lf 16711622809) (lf 7449960491) (lf 878288798956634136)) (node (node (lf 12282224791) (lf 1008916274136809536) (lf 12282224791) (lf 12282224791)) (lf 8560262138234951729288) (lf 2023667) (lf 1117002671837872200)) (node (node (lf 57727112241161) (lf 9002803816279254106120) (lf 57727112241161) (lf 57727112241161)) (lf 1990867) (lf 3326211) (lf 1080947480969347096)) (node (node (lf 8781442908838841073806) (lf 9445525692740786323498) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 106390194929471084095537232) (lf 3457353) (lf 900806795214782494))) (node (node (node (lf 110511187370117) (lf 1117024657037197356) (lf 110511187370117) (lf 110511187370117)) (lf 34638576082975) (lf 131957302051044) (lf 1080971123154092056)) (node (node (lf 10671538318) (lf 116556554731584) (lf 10671538318) (lf 10671538318)) (lf 14027432139) (lf 136904835801273) (lf 8264852997332330070040)) (node (node (lf 128654337392778) (lf 9003074032256896827400) (lf 128654337392778) (lf 128654337392778)) (lf 1777875) (lf 3260709) (lf 8855364980474223640600)) (node (node (lf 7583703081) (lf 8707718983484380266544) (lf 7583703081) (lf 7583703081)) (lf 1892547) (lf 3490133) (lf 100059182366760))) (node (node (node (lf 1171471) (lf 1116988373421981742) (lf 1171471) (lf 1171471)) (lf 1663171) (lf 1974385) (lf 13086752812)) (node (node (lf 417827) (lf 950373879711924232) (lf 417827) (lf 417827)) (lf 1071970524325265550) (lf 14020088513050675347548) (lf 1080947480969183256)) (node (node (lf 61026184060943) (lf 792724797103849492) (lf 61026184060943) (lf 61026184060943)) (lf 8120901705) (lf 3522861) (lf 86865713889310)) (node (lf 2007219) (lf 15906676901) (lf 3195235) (lf 109955995140136))))) (node (node (node (node (node (lf 548869) (lf 131948912050216) (lf 548869) (lf 548869)) (lf 1499191) (lf 7449944167) (lf 3211631)) (node (node (lf 113810124955787) (lf 918834384642506806) (lf 113810124955787) (lf 113810124955787)) (lf 97926681115941660810297348) (lf 70926084202545) (lf 1008913530592428078)) (node (node (lf 24741763391493) (lf 950356289807319082) (lf 24741763391493) (lf 24741763391493)) (lf 62127843434569) (lf 17248936127) (lf 783709902341521432)) (node (node (lf 61027123585067) (lf 855780690384781332) (lf 61027123585067) (lf 61027123585067)) (lf 16711885013) (lf 3211569) (lf 1116979577059868702))) (node (node (node (lf 7158066364012550996100) (lf 927837185984806956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 66524816023607) (lf 136905372803301) (lf 3539321)) (node (node (lf 1243006692703223812) (lf 116553870213178) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 57729796874309) (lf 2007157) (lf 136347495432227)) (node (node (lf 819750800901554310) (lf 6494001586253917896712) (lf 819750800901554310) (lf 819750800901554310)) (lf 123709085573321) (lf 70926620958785) (lf 900803493190123544)) (node (node (lf 105015105904807) (lf 8560081975002093977638) (lf 105015105904807) (lf 105015105904807)) (lf 2056395) (lf 3473729) (lf 1116979577060016158))) (node (node (node (lf 11208302727) (lf 131948912050220) (lf 11208302727) (lf 11208302727)) (lf 11585104751532957909018) (lf 16040943819) (lf 89620398686232)) (node (node (lf 101715094462601) (lf 1008918473160097856) (lf 101715094462601) (lf 101715094462601)) (lf 7181295691) (lf 66528306077753) (lf 113262784905294)) (node (node (lf 57727112224777) (lf 8707691939896383438856) (lf 57727112224777) (lf 57727112224777)) (lf 102762089264516544363790356) (lf 3178773) (lf 8265042148516679974936)) (node (node (lf 35737416622121) (lf 7010564485504485965872) (lf 35737416622121) (lf 35737416622121)) (lf 843877) (lf 3490125) (lf 927828392979054622))) (node (node (node (lf 109961364447364) (lf 95661807058990) (lf 109961364447364) (lf 109961364447364)) (lf 12819292319) (lf 62129856700463) (lf 107212987432990)) (node (node (lf 4362330137) (lf 131949717749824) (lf 4362330137) (lf 4362330137)) (lf 15906513101) (lf 9445854497302006923448) (lf 83567179005976)) (node (node (lf 59926672416805) (lf 6567833601843698991118) (lf 59926672416805) (lf 59926672416805)) (lf 1728663) (lf 3227943) (lf 9150539907251877609496)) (node (node (lf 1966257) (lf 9445795912016963928112) (lf 1966257) (lf 1966257)) (lf 1876069) (lf 3490135) (lf 116553870049320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080976068271767592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 34638441930791) (lf 15638257831) (lf 3408241)) (node (node (lf 927828394254614662) (lf 1080963973643763766) (lf 927828394254614662) (lf 927828394254614662)) (lf 117111747289221) (lf 132507192107185) (lf 1008913531129298998)) (node (node (lf 10773348921001831055364) (lf 1044951123838697520) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 53331750395977) (lf 140754267521214) (lf 783709906368053272)) (node (node (lf 91276186993368266130636814) (lf 1062950674377408532) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 15101272217) (lf 3277107) (lf 1008893184392396830))) (node (node (node (lf 4630683653) (lf 1116988373152940076) (lf 4630683653) (lf 4630683653)) (lf 66524816023593) (lf 1117024664621465828) (lf 3391869)) (node (node (lf 3691241495) (lf 8322023482) (lf 3691241495) (lf 3691241495)) (lf 99135754527527676485861384) (lf 13724918087124272316500) (lf 8322023459)) (node (node (lf 8486322024707295297670) (lf 6789167505832317108232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 132505178579145) (lf 17248952545) (lf 1116976278525132824)) (node (node (lf 131403384971407) (lf 6567833617236861780010) (lf 131403384971407) (lf 131403384971407)) (lf 6241820749) (lf 3260741) (lf 954849988058808350))) (node (node (node (lf 13356032135) (lf 1117002666804314156) (lf 13356032135) (lf 13356032135)) (lf 35738356244527) (lf 68727060930637) (lf 900827138058944536)) (node (node (lf 972878684850667656) (lf 954876376337989696) (lf 972878684850667656) (lf 972878684850667656)) (lf 59928551710789) (lf 113643491687329514818043960) (lf 711652306961285144)) (node (node (lf 58827831877675) (lf 8560226073697495678984) (lf 58827831877675) (lf 58827831877675)) (lf 134154915848402) (lf 3359007) (lf 7822338305145354944536)) (node (node (lf 3288703017) (lf 8781451916583824146480) (lf 3288703017) (lf 3288703017)) (lf 876611) (lf 3457359) (lf 8855446048566051340318))) (node (node (node (lf 1400971) (lf 1008901980485582894) (lf 1400971) (lf 1400971)) (lf 4362592313) (lf 16175194319) (lf 1008913529518686238)) (node (node (lf 532505) (lf 1117002667073142856) (lf 532505) (lf 532505)) (lf 100948774286038799349235726) (lf 2056435) (lf 819738698689380376)) (node (node (lf 26941189349415) (lf 8707655914397899292686) (lf 26941189349415) (lf 26941189349415)) (lf 1108004269683425430) (lf 3195179) (lf 1008889887736987672)) (node (lf 11289668611578869858322) (lf 7852564517) (lf 3318163) (lf 8321859624)))) (node (node (node (node (lf 1597573) (lf 123153624596520) (lf 1597573) (lf 1597573)) (lf 93696104730989123407757334) (lf 9076870068535266164902) (lf 3506545)) (node (node (lf 122889) (lf 7600977392753112088630) (lf 122889) (lf 122889)) (lf 1630279) (lf 132507057856689) (lf 123158389325882)) (node (node (lf 30239724216359) (lf 7674485120582419595272) (lf 30239724216359) (lf 30239724216359)) (lf 7583965261) (lf 70926889590897) (lf 7527091320773662916632)) (node (node (lf 97318524510351) (lf 9002776810074652622884) (lf 97318524510351) (lf 97318524510351)) (lf 761931) (lf 3391803) (lf 783713200473751582))) (node (node (node (lf 13221568645) (lf 1116992771199516716) (lf 13221568645) (lf 13221568645)) (lf 11511308769138242404392) (lf 1925227) (lf 3506557)) (node (node (lf 12282175639) (lf 123153624596538) (lf 12282175639) (lf 12282175639)) (lf 8560262142083443769540) (lf 1117027414004498644) (lf 954873085252239432)) (node (node (lf 57727112241189) (lf 7674638242969750470664) (lf 57727112241189) (lf 57727112241189)) (lf 696403) (lf 3195139) (lf 927825091357048856)) (node (node (lf 131404458745999) (lf 8560081977201117233194) (lf 131404458745999) (lf 131404458745999)) (lf 778319) (lf 3375433) (lf 86869740617758))) (node (node (node (lf 4899282953) (lf 1080987063388209196) (lf 4899282953) (lf 4899282953)) (lf 35738356146207) (lf 68726792233005) (lf 1008895936929988632)) (node (node (lf 1302559) (lf 1008922871206674496) (lf 1302559) (lf 1302559)) (lf 12249124504285802504266) (lf 141303956283625) (lf 7526983234382605828120)) (node (node (lf 95668988559498) (lf 9445669789237164769288) (lf 95668988559498) (lf 95668988559498)) (lf 729111) (lf 3178789) (lf 918817895189413912)) (node (node (lf 7583703085) (lf 8781478938181588418608) (lf 7583703085) (lf 7583703085)) (lf 1876163) (lf 3391829) (lf 1080950780309930014))) (node (node (node (lf 1679499) (lf 8265096203806836424750) (lf 1679499) (lf 1679499)) (lf 581699) (lf 16040911023) (lf 13086752808)) (node (node (lf 303139) (lf 1080987064193646688) (lf 303139) (lf 303139)) (lf 1071971074416656582) (lf 14020102025499227619436) (lf 918817891967926296)) (node (node (lf 26941189316623) (lf 765702099425329172) (lf 26941189316623) (lf 26941189316623)) (lf 8120901717) (lf 3391789) (lf 86864371712030)) (node (lf 1089971177395601554) (lf 15638241445) (lf 3490145) (lf 100059853537320)))) (node (node (node (node (lf 1597575) (lf 819750793317302316) (lf 1597575) (lf 1597575)) (lf 9076653868811560468630) (lf 66528037642281) (lf 3408249)) (node (node (lf 3422724115) (lf 1008906380411404342) (lf 3422724115) (lf 3422724115)) (lf 98531217785703672605851654) (lf 9445818464107210014928) (lf 123151745286179)) (node (node (lf 88859811084653856798556166) (lf 6125057697579801018376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7584096337) (lf 70926889525313) (lf 8855256894083166552088)) (node (node (lf 131403519221927) (lf 9003074047650059616292) (lf 131403519221927) (lf 131403519221927)) (lf 614427) (lf 3350935) (lf 819741997895434270))) (node (node (node (lf 1105927) (lf 112155286831148) (lf 1105927) (lf 1105927)) (lf 136351858475160) (lf 16846266603) (lf 89620398571544)) (node (node (lf 1253401) (lf 1080973869248479296) (lf 1253401) (lf 1253401)) (lf 8560262142083443769480) (lf 2023655) (lf 109964250021960)) (node (node (lf 31339370061861) (lf 9445525674049088651272) (lf 31339370061861) (lf 31339370061861)) (lf 1728659) (lf 3350935) (lf 1116976278525181976)) (node (node (lf 8781505959783715651726) (lf 8781451913285289263146) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 140752589619408) (lf 3375437) (lf 8265060166213724373022))) (node (node (node (lf 83572078723204) (lf 131949717749804) (lf 83572078723204) (lf 83572078723204)) (lf 96111964126363120197550110) (lf 131957302051020) (lf 1116982327987077144)) (node (node (lf 12751986838) (lf 1080987063388209216) (lf 12751986838) (lf 12751986838)) (lf 13758980293) (lf 9445854497302812360920) (lf 8855148807692109463576)) (node (node (lf 1053937981793255562) (lf 6493992582353198022670) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1777863) (lf 3309861) (lf 9150512885654113337368)) (node (node (lf 7583834161) (lf 8781505959779352690736) (lf 7583834161) (lf 7583834161)) (lf 1990891) (lf 3359063) (lf 3892674600))) (node (node (node (lf 3154370575) (lf 100059853570102) (lf 3154370575) (lf 3154370575)) (lf 1613893) (lf 62129856946281) (lf 123156241842220)) (node (node (lf 1351843) (lf 1152996279988248584) (lf 1351843) (lf 1351843)) (lf 1712209) (lf 14020102025498824900700) (lf 1116976278525018136)) (node (node (lf 34637770743847) (lf 792726996127137812) (lf 34637770743847) (lf 34637770743847)) (lf 5973286937) (lf 3359023) (lf 900806791724859422)) (node (lf 1515685) (lf 16443547845) (lf 3228003) (lf 112155286831144))))) (node (node (node (node (node (lf 90119) (lf 136347495432232) (lf 90119) (lf 90119)) (lf 34638441930803) (lf 7047274535) (lf 3244399)) (node (node (lf 96217938911367) (lf 927841584031465526) (lf 96217938911367) (lf 96217938911367)) (lf 97926681115943859833552900) (lf 111225898279995991998988336) (lf 107214597996598)) (node (node (lf 55528357437477) (lf 950357389721616432) (lf 55528357437477) (lf 55528357437477)) (lf 5436465225) (lf 16577847487) (lf 7822203197156533583896)) (node (node (lf 61026049810447) (lf 882802288551657492) (lf 61026049810447) (lf 61026049810447)) (lf 14564368537) (lf 3162419) (lf 86869740421150))) (node (node (node (lf 1089541) (lf 954858784151683116) (lf 1089541) (lf 1089541)) (lf 66524279136297) (lf 136904835899593) (lf 3187075)) (node (node (lf 10182981044251920580612) (lf 123151745286202) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 99135754527527676485877828) (lf 68727329415253) (lf 136350381572160)) (node (node (lf 1035927981531652258) (lf 7674593206973476683784) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 132505178595529) (lf 70926084087873) (lf 954846689523875864)) (node (node (lf 131403384971431) (lf 8707655927592038826022) (lf 131403384971431) (lf 131403384971431)) (lf 16778936522) (lf 3522881) (lf 900806791725056030))) (node (node (node (lf 13355786375) (lf 136347495432236) (lf 13355786375) (lf 13355786375)) (lf 11585104751532957843482) (lf 16040943787) (lf 107212584730648)) (node (node (lf 101165338640520) (lf 1080976068271767616) (lf 101165338640520) (lf 101165338640520)) (lf 13893214411) (lf 113643749955258445950943320) (lf 1117015865977405536)) (node (node (lf 57728186064937) (lf 7674701293364533772296) (lf 57728186064937) (lf 57728186064937)) (lf 102762974726248130400632852) (lf 3195157) (lf 8855337958876459368472)) (node (node (lf 4362477615) (lf 7231925414389403238448) (lf 4362477615) (lf 4362477615)) (lf 876645) (lf 3539277) (lf 8265096195010743402526))) (node (node (node (lf 1138699) (lf 1008901980485533742) (lf 1138699) (lf 1138699)) (lf 12819226783) (lf 13503521126143666995246) (lf 900827138461597726)) (node (node (lf 532511) (lf 136347764326464) (lf 532511) (lf 532511)) (lf 15906480325) (lf 9445854496202495295672) (lf 1008889885857480728)) (node (node (lf 1351106279510458404) (lf 6789194530728616263694) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 2023623) (lf 3260711) (lf 954846692208443416)) (node (node (lf 1466419) (lf 8781505960878864318514) (lf 1466419) (lf 1466419)) (lf 7047258149) (lf 3359067) (lf 123151745122344)))) (node (node (node (node (lf 1106053) (lf 1008922871206674472) (lf 1106053) (lf 1106053)) (lf 65425170178103) (lf 16040911015) (lf 3441009)) (node (node (lf 927837190347636870) (lf 1116992771199598646) (lf 927837190347636870) (lf 927837190347636870)) (lf 7822338331541218279556) (lf 132507192074449) (lf 13086752826)) (node (node (lf 10773348923200854310916) (lf 1062946276331118640) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 62127843418185) (lf 140753999085758) (lf 819738698957897752)) (node (node (lf 91277957943850287122169870) (lf 1099008059235991572) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16711885001) (lf 3359031) (lf 1116979577059901470))) (node (node (node (lf 4630814725) (lf 95665833492524) (lf 4630814725) (lf 4630814725)) (lf 66524816023577) (lf 1080992019110461640) (lf 3416479)) (node (node (lf 10268893331) (lf 1117002666804314170) (lf 10268893331) (lf 10268893331)) (lf 114912455614601) (lf 16712114419) (lf 10939760704)) (node (node (lf 26940786663461) (lf 7674611221371986198536) (lf 26940786663461) (lf 26940786663461)) (lf 132506252353741) (lf 141303889133792) (lf 83571205685272)) (node (node (lf 105015105872015) (lf 6789194546121779052586) (lf 105015105872015) (lf 105015105872015)) (lf 8389369941) (lf 3293509) (lf 1008893184392560670))) (node (node (node (lf 1122313) (lf 109959484866604) (lf 1122313) (lf 1122313)) (lf 35738356244511) (lf 68727060930605) (lf 918841536568459288)) (node (node (lf 972878684850667656) (lf 1008919572671742016) (lf 972878684850667656) (lf 972878684850667656)) (lf 100344827939109294114947140) (lf 113643749955258445145505848) (lf 711652307900809240)) (node (node (lf 90068884532267570048622626) (lf 8707800026287440527368) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 1098997070630109380) (lf 3408159) (lf 8265060162915189489688)) (node (node (lf 62125695672361) (lf 7010591507102250238000) (lf 62125695672361) (lf 62125695672361)) (lf 106994141370981130044981282) (lf 3490127) (lf 9150593953745941037086))) (node (node (node (lf 1663115) (lf 1080959575597252654) (lf 1663115) (lf 1663115)) (lf 8657575993) (lf 16175194287) (lf 1080971123556745246)) (node (node (lf 794649) (lf 8265096220299510841420) (lf 794649) (lf 794649)) (lf 100949364644900102929465358) (lf 2056427) (lf 83566776385560)) (node (node (lf 34637904994347) (lf 8781442890692871716878) (lf 34637904994347) (lf 34637904994347)) (lf 1777753) (lf 3244331) (lf 9150666008041444212760)) (node (lf 11289920815357227327522) (lf 6778560549) (lf 3375457) (lf 95661806960680)))) (node (node (node (node (lf 1138823) (lf 1117024657037197352) (lf 1138823) (lf 1138823)) (lf 105015642841255) (lf 1908841) (lf 3178869)) (node (node (lf 401423) (lf 8265096208204882935862) (lf 401423) (lf 401423)) (lf 5302198343) (lf 141303419347121) (lf 13087244346)) (node (node (lf 56628540203047) (lf 765686706262409224) (lf 56628540203047) (lf 56628540203047)) (lf 62128917192777) (lf 70926889590881) (lf 7600878297068635340824)) (node (node (lf 131403519221931) (lf 7010555471708161441828) (lf 131403519221931) (lf 131403519221931)) (lf 1007709) (lf 3473723) (lf 783713200876404766))) (node (node (node (lf 1351813) (lf 4295442476) (lf 1351813) (lf 1351813)) (lf 11511308769138242289688) (lf 7449976939) (lf 3539325)) (node (node (lf 10671546515) (lf 918844280247222336) (lf 10671546515) (lf 10671546515)) (lf 7969930299079227113608) (lf 8121147447) (lf 1008916280780783688)) (node (node (lf 26940786663433) (lf 8560081958509419560968) (lf 26940786663433) (lf 26940786663433)) (lf 1745107) (lf 3252619) (lf 954846689523925016)) (node (node (lf 7010555477762724118670) (lf 8707655929791062081578) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 778271) (lf 3408201) (lf 8855337962174994251806))) (node (node (node (lf 40134926082057) (lf 1117015860944044076) (lf 40134926082057) (lf 40134926082057)) (lf 34638576148527) (lf 132507057873101) (lf 1008913529116033048)) (node (node (lf 4228112399) (lf 1080980466318344256) (lf 4228112399) (lf 4228112399)) (lf 12249124504285601153092) (lf 136905641238745) (lf 7600770210677578252312)) (node (node (lf 128654538793122) (lf 9003056017858387312648) (lf 128654538793122) (lf 128654538793122)) (lf 974919) (lf 3195173) (lf 7822347312344609701912)) (node (node (lf 4362477609) (lf 7231979457584931782704) (lf 4362477609) (lf 4362477609)) (lf 1925351) (lf 3424597) (lf 1116979577328959518))) (node (node (node (lf 1679493) (lf 9150593962542034059310) (lf 1679493) (lf 1679493)) (lf 1614019) (lf 16040714415) (lf 123158389325864)) (node (node (lf 319523) (lf 1117015861212676192) (lf 319523) (lf 319523)) (lf 1071971074416656526) (lf 14020102025499227619420) (lf 954846689523761176)) (node (node (lf 61026184060967) (lf 792723697592205332) (lf 61026184060967) (lf 61026184060967)) (lf 6510288969) (lf 3457325) (lf 819741997224230942)) (node (lf 1515699) (lf 16443613413) (lf 3514795) (lf 1008906378532012072)))) (node (node (node (node (lf 1204363) (lf 95661404307500) (lf 1204363) (lf 1204363)) (lf 1515577) (lf 62129453998121) (lf 3424633)) (node (node (lf 115460667523219) (lf 109955995140154) (lf 115460667523219) (lf 115460667523219)) (lf 13893181639) (lf 9445818464107209818288) (lf 123156241842240)) (node (node (lf 88859811120682653817520134) (lf 6493992579054663139336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 114912858317001) (lf 70926889394241) (lf 9150404799263056248856)) (node (node (lf 105015240155279) (lf 6494019617145101828134) (lf 105015240155279) (lf 105015240155279)) (lf 1007643) (lf 3375425) (lf 8264961087021922041886))) (node (node (node (lf 2617368583) (lf 113254932676652) (lf 2617368583) (lf 2617368583)) (lf 34638576115755) (lf 15906726091) (lf 107212584615960)) (node (node (lf 1677893641) (lf 1117002666804314176) (lf 1677893641) (lf 1677893641)) (lf 8560262142083443753096) (lf 2023607) (lf 954876383787122766)) (node (node (lf 26940786647049) (lf 7674647250169005228040) (lf 26940786647049) (lf 26940786647049)) (lf 1744981) (lf 3514795) (lf 83571205734424)) (node (node (lf 26941189365801) (lf 9445669807928862441514) (lf 26941189365801) (lf 26941189365801)) (lf 15101264080) (lf 3391821) (lf 9150503881753393463326))) (node (node (node (lf 900803497552822404) (lf 136347764326444) (lf 900803497552822404) (lf 900803497552822404)) (lf 11732417495893667069982) (lf 130307833233612) (lf 1116999920173121560)) (node (node (lf 12751986830) (lf 1117015860944044096) (lf 12751986830) (lf 12751986830)) (lf 15906480331) (lf 9445854497302812360888) (lf 9150296712871999160344)) (node (node (lf 26941055131685) (lf 6494001589552452780046) (lf 26941055131685) (lf 26941055131685)) (lf 2023641) (lf 3326245) (lf 927825094444171288)) (node (node (lf 91882494649641645491191848) (lf 8707746005082144538672) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 1925315) (lf 3408215) (lf 4295327784))) (node (node (node (lf 5301854223) (lf 1008906378532044854) (lf 5301854223) (lf 5301854223)) (lf 46734412161093) (lf 70926084202605) (lf 123158389325868)) (node (node (lf 1368227) (lf 950356287928270862) (lf 1368227) (lf 1368227)) (lf 44535523156041) (lf 17249034487) (lf 83571205570584)) (node (node (lf 25841409253391) (lf 828755793682972692) (lf 25841409253391) (lf 25841409253391)) (lf 8120901657) (lf 3408175) (lf 918821190502776862)) (node (lf 2007225) (lf 16443547813) (lf 3309923) (lf 113254932676648))))))
set_option maxRecDepth 524288 in
private def p15585 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11ec088892f034e24540d989510902002421d8483090a05444a68955000213544a9845d05960b9c07e8918834f08dc04b8934822308dc08181a713fa1202085c1f7128208dc49a826b0076248409e810301ea08cc0b58111125e069c4fe894f09020fa40b281df054a042a088c23302d607dc4a08237126a09ac01d8921027a057c13785550aae157431386290bda15ac2c885850b5e08d40ef84c1001206cc088400988f624d401d892102be03d44a884810876120c0a8894d0002002420683f10856117415182cb05ce25241f78282846708dc49a83c5125e05bc0fb894104d600ec490815f027a09bc2ab86290b2208cc2aa86270b36038c12f43c580da040c0aa42a58802155a0c5c20d0812062a137c1f7128200ec4908237126a04f4084423794220f1c0fb8941020600ec49089f7125e0f140b1894f03f628644a985570aba18a42f685910b5e0a944aa84c3046d03f607e8948846f25044f6826f046d0f1608183c713ee24bc508803b124207840cc819f078a249a4fbc06d13ed284e0d08533142505ce0818172942700ec49080f502d6067c0a88069122928461e381f7128200ec49081310286249c508894c892f12e41b642a591f6125c22e82a5087a28121e3c947142607dc4a0803b1242050c4a683c7129e12540f24a139426251c0fb894104da27b43724a198076248407a81fb12a624641f6802b0219285624a83f1098b103421643c7807624840fb8941020603d40988927081a0f1c48a84c5142a24bc21c8069030605442b786190ab2285e4a58918942b06440aa80170251131601d892102c624bc0c884c4942707dc0634a118206085c2068199024d060621d8180887f254448a83f98876061c0348150878f066c206843e821300ec49080f502110f1648a817f807e05fc07a83c7023a0f141e4810b07f2185a1e3c0f50ac2158c31386290aaa15b408583c70c2d04264fd81088c2f01a40bf8150830306042048616941f1024233455b8a9218242ad418b81ea04c40c5811a941b00ec49081910326249c4a3813107f5282e1e4812087f316ac2aa42a5807624844a983ed08b611741fc83f105962524152894c941317b42d743ff87fe1552503c0f5021d281616f83a693eb0b741d3428584e60d04142412d8ade18642ac810a8033040c1eb83dd025a00640fa4171820605ac0b88173802e007c09683d903e905c60b5810302e604b400c804903ea24541ee817113e905ce0b583d7081e05744a88173125d280e081803b1242057c0b2892f1403253c4fec06d13f927ee01d8921005624624fac15d125d213626c894089cf013409544df89be0d7c273461781f215842b5811d0b0f001c0a8453d81c608ca29bc951036a2452299c43b12a114c6298800c898b01b40aa445f82d60fec01f894708be0472256c0f702d6046c08e8211007e251c0d4891488bf10240d5895087f705ac07b820d02360464204803f12a206b448a43eb80da21340ad8449074d07b60f6845e8223025c48a40fd84e60fac1a08286807703f44fd8111007624d407e83d307f6253c0b0892f094701b40ad434f8c4e161a0a3c4ed094504462998953007624d407e88fb03fa24644a08037022227d41fa8949129a0d040a384c50fca0d3c3f5443f809204a2200c6290b090ffe3138560867f14dc2b242b9879e14f4300414f8872053a0f6c43d087e0e9a01dc40103da251c0cc80fd007627ea0f6c401140a281c500403b92320ffc4a9840113ea0fd415c803b03fa25044a684c507ca0f44501892f140a2524016827301fa049c094803d0092245403481ed067e251c10b893f013a128400684ad0c2e14c20f6c20512320ffc4a9840113ea0fd415c803b03fa25044a684c507ca28145008947042e07b2501c0fd1405281607e80f91409281e07e833f140b24bc501c191140605541e9801102210cfe11f833e940706440ab4a01923227d44a4853312a60d041f581fd128203f401b811107ea25342628a0103f207b649f84a103da12b42c386178c4e185a500c1fd1282081c19f41ed813a07b24ffc0fd0221100620089530a670ffc07e89fa8803249c299833f83f224fa149c19f03c500ee19f8341129209dc01d8401052527f6220815a869f0e141a749fb806e04422d5c6270ad514ce07b891903fa250404e84a1041207c42c385330b56185c4fa894904e60fac0168341095a0a1426084c509860a8c4a68955093210c24fcc5630c5216224fbc19302a927d607e803b080204424a5c3e90056043a426c44b00e6056a40cc381077d117622e83d308c1153607c803f02fe0472049c6390a990246048801701250a96139802f050e0a0c40c82a50682246240cc953054a252a40bc7eb083e2132408c819102e12a4408492386b601cc1d347d380e21ede220815c8efb187c31085a2886710cc3be87b9083a1eda2ddc6130b7505b6493893502da24ba222c6d30dba106c36f443388661e1420d87828867107c21087d2886310cc1e88430857f04e40978922823f101c08f42b9857e0d7415c4443888a110c1d345d58c5e17522e7c2c305a113fe1b684ff074d14fe29f85ce85f30a7c17c49f386560ef2068c44702b9031e0688361018d27c60d9812c93df0dfc11484ca8f9f27bc07980e70f9d27be3d980e911bd27b648c80c1128112064a8894f090224d24f5c06f074d) (q (ReplayFast.packedGroup 6 0x2e144834a8013104c208836c800b12fc285400381fe104c27340018076248400189350002057c0b2892f129e04044fe40018012000c49a8005128e05ac000893f007624840058941040e04f413581090aaa155c31386290b36164429e825c80170024000893f0076248407a81ff12a60fb425089190056027408781f3069e1552004c005128e000449f823f125e040447d83ea800f04042514003800a251c0b58001127e00ec49080f50012254c2508003047e24bc0ca8191032e24544938951007e084420481210ac618a42c4810b03e1000e000893f0012254c250803b12420fb4002894702d603d447d8019125e001c49380ff033a066c0688951122a01a40a9856f0c3215642c585fd03de07cc10282070006002c4a0810f079e058c2018405129e04ac4a68a15009a012c26984db06d9001e00c892f000224fc0048953094200ec4908005128e05ac07a821103de163430485670ae203f448a81a312a210ec204800681fb01a401f8a0b02a50066000893f0012254c250803b124200144a3816b01ea06540c88197122a249c4a88211007e10240f789f90241002601d892101fa00241f3894d07d200644a740fd886a0f24086895101fa253c1fb848d08b50436000893f000a251c068892704220f241e6843502d600ec49080f5087624bc080819513f6245401f81210ac618a429a815b00ce0034085c09d123103460c8819d0a6624ba004c005128e05ac000893f0076248407a800901a208441038927128206440ce819b125e254448a823f080a01a44a6815309b215bc50a8619129e15640b1810a81a3100c002894702d6000449f803b124203d40688951032e06740d1892f124e245411f8407007e01a44a6815307e612442b786190aca0464098884d085903461e58005128e05ac000893f0076248407a8409124e06440cd892f122a08fc03481530ade18642c581ee801303444a780fd0012254207ec005128e05ac000893f0076248407a8197033a068c4978927122a03f4108803f0ade0cfc090400981a2253c002894702d6000449f803b124223ec00486290ada03f4497810782020faa07ec0f5047e058c0a7400981a2253c0b586050012255423f84668013158c002894700762484004894d07e6126426a81ff1282062c26289268013158c068894f001200144a3816b000224fc01d892101ea28340a1892f047e058c096814e81a300144a3816b000224fc01d892101ea27ec1fb8019129a03f4497823f01a2249c0cd891500d2054c2b786190ab2041c0a18008820f00ec490810581ea0432068c005128e000449f8019129a27ec0b5803b124203d4108813501a2046a07ec005128e05ac000893f0076248407a81950322065c2208915124e254422d803f042204d423d811f0aca1864303846681a30ffc0864019892a0fdc22d843d08ba23ec50240078242001c0a9400582d600ec49080f5000a03f449780d102be058c0838935129e06640cf81a1124e24544a88131026a01a421d84091282253424a801902a615bc30c85fd03fe000449f803b124203d44a9811109420f3a00cc03b124203f449780d102c6253c0af8935000a06644938135129a12540d08951081210ec0cf891500d200fc083810502d6000449f80f50032254c2508111079e18042ce85690a7604840f4800c82230fc4139894905ce118207ec005007624840c981a5126a04bc49340d1800a00ec49080f501a218642b78a13126a04bc49381b1035e10fa068c0d10ab203f2085c03b124203d450b40fd8076248407a89fb021d0346002803b12420fb44a98019126a04f40044019800a00ec4908199124e04c4004c1ff1281001601d892101ea00144938199034a06c40d78935125e254448a815f07f215bc30c85590211001601d8921001224bc002894f02c60062002c00500330024497803b124204240bf8555122a189c0da818112a10016004892f000224fc01d892101ea057c49a819f034224544a8843b081215342b085630c4e18a42aa85fb0032254c1f684a1021a00141e740198076248407a88fb13f60fdc08683ef03da0b9c4a44009800224fc01d89210202064c0d5893512a2102425685610c4e155408481651401000601d892101ea07dc4a08237126a04f4004826f0aaa189c2b08001124e0064068894701fa24bc0d4845f122903f6068894700320004493800904de155431381f7128200ec4908237126a04f40c0817f0a6d034600c816b0002249c004826f0aaa189c2b5856103ee250401d8921046e24d409e80f5041a0fec08d8119125e0f242c34019800200240fb89410076248411b8935027a00640b687d88033006448a8001124e002413785550c4e180c11b8935020601c43e9815d01a2120421a895102ee283a00cc001124e002413785550c4e15840fb89410076248411b8935027a040c07a817502fe00fc497811d0812254403680d08003002413785550c4e15ac081803b124203d40008947042e042c00c817301fa057448a892f07f225442078126821700044a3800904de1554313856b0076248407a81a5036206bc21f892e81fb0124092400183ee250401d8921046e24d409e810b040a05c400480010fb1002611b8a031269000611b8935021608140b881f7128209ac01d8921027a03d413785550aae157431386290bda15ac2c285af03be) (ReplayFast.packedGroup 6 0xf261c9823b062d05c602a842102e10c5e25c83c882ff12e428441119086016c41d8845062e21041d48371012e212428d817f0be611041e58847083612a408884d1009e087c06343cb908a210c42083a900b620ec424851b02fe17cc1bb85f10baa0c5c1b883cb04fe20f425984e78f16025c05880db09ce010c03b8060896703a442143cb812e0d0c252823b079504461bb84410965027e05880da80b7212404b88430a6e03f41c8884107520dc402d883d0626027c423851709520ecc2f98441078e047c418409f812e0e44074878b0162044202dc6790cf6025c02d8059072201d401280af013e07dc06540cf8162033a29bc097072214d60648533816214c6074878a85f302cc17c44e78476031a26dc27d094a053a26cc36705f50b7619b83a7059200e416e835889ab01ac03c44d386d60372262c0bb01b5130e16a839b09e50d664f5807885570d642dd82aa89770a5c17644b38952106c0b843f787ee116a256c4610bb1128e29f8614894302dc012449b889a121a24cc3fd03e912560d18342891b0b1c17a4485816e027a006c00d079d11fe23f84c68907106c15644818826151223fc357054d0fee1cd84f8856b0a7c15a4035806a0b221e5c39307f50f2629483c885cf0e4c1e541e9875607a201dc52900750afe19382e681ef03dc30b4137826e0afa1ddc0f51295054607f89f081f303e40a8428384e60a0a143c273050d0bb61da82ec868f0cd41a34343866a0d0a1d9c3b3077503661db80d885e30ed417842ef876a0bba23ac5a90af511ce2d48598874317dc1d044038bee100a233c6290a8d118630985c288bf184c2bb44078c42101a220c6210c3d10263178408887f18bc2df443d8c5e15d2208c639082110ee31c8592886b18e42be44258b3a16c2211c6090a91104e3138530879f17fc1e743a18bd60e82208c5e7074110262f483a086b3178c1ac44078bc20d62201c5e506b110062ef8358853b16cc14e417f876605fa1fcc0b101b90d4625b89ee867b03e41fc409f867a027a095c0ff025505560808154825303fc094412781fe049a092c0ff02490d2e19b835085930cdc1a5429184f60b22147c277051d07d613b829082af04040ab415b8202056a0acc10102b1040e08181f486570e24195433b871227ca17cc02504bb02bc064409781fa100404b851304ba211c201817710760f041e1836105fa0be4194832f067616d441f883d0f1618e41da82970586036c2e4807b05d9100e378825d108e025c07e8845083a079402881db0806144c1c2c3890781097604b82358a2605ca04bc6f101fa043c423838500a2101441d8063084214b447e895907860bf417c8329065e126c2da883f107a08d431c82970586025c12e440587120cc41df4385821e211c07e8845083a1bc411881e500a2076c1c2840380c610c449b438586fe0e241c2861f0c42183c19583bf107a0bf4245844d10910e16268840310910d361c2833709660d32201c4a910820cdc20143ef87de13da201c4a50699100637880ef10850ffe1b580ca87f7032c063836b009e138c20b82ac87e706742a743ef89d620da19fc33f0b710fb631a83eb8bee17121e6c2970b9e0aa4085c10b0b7d0f2e25c823b0793138427284af00750cae19583be83d30de428b81e8878f089c25b84ca83d307a427b43c58c3a131a0d8c23903610ef63be827086ef18842dc400584ca00121a2c33506890d5620e842110950d3e14b82aa8693122c30f833f8c42183a19dc2fd076e05dc194832f05f220ec41f883d0b6a01fc14b82c30c72097217cc177065220ec103883e801b00342f6853885cf0a7c0b642a586d20322137c5f70bb509ae1c683c084bf16a42a1423581fa018c11a893c84bb172417642378c72172211ac05100aa1bca119c1010f6d051e26e81470075085e10a819b0b3d08361aa83530429002e19b800a840f10841bd8055052e0c1c15542058c2618420c3c99f12be061c4d441f392662684099899683e316a42c141ef864e0be20f6c6130b0107a626581b5836a18b20efc10d0b41062e19b818a836b18bc30e417182e2131a0d8c0b503570e1c06541a7866a12a41a341a5871a047e05a8239019503f63ef80fd023d068e2ea861c81fb03f40d0c0bb04ca03720cec62f0b29066e31c858e83331874265419788e606420cac6390bba0d620c8c4bb097a0f8a0c5c387069905de1988389077904862d485a681fb1f7c07e811f81ce1dd207ec1910fb604843f587df044a12dc08f87e7031603b4371838d016203741df82490fda14b43f481dd0fba09c42d085a30c5e1884316861f02ee047426583b106f603f20bbc1210fd6129425481768327184c2e6418b823e1f9c3ef818b0781064609087eb0fbe14643f6418b871a03b4371418186f6106c267417f86ee0c5c1dd417782a61f920bac9eb004905ce1c583c082e30d5c155416d88da0bd20aec4ef09da0f8a0a3c33b028d054e19b834c829f0cdc1a4413d8bee17d2098c26700cb11bc287406380c6003c032403b884a00ea097c47308ea0f8a096c4af09620f8a090c11f021e1f9a08fc0f30fbd047627584f682370e4c0654119871e10a427241118476032a087c38b0a560f02086c62f0c59042e31785b6821318842eb40fd8fc20cac3f140d18162032a01dc4b908460f8c27784690a1100662fa85f70c45))) (q (ReplayFast.packedGroup 6 0xb661ea83db08550b36007807885670edc06984eb0599049e228848a824b0acc218404b824a049c025800882b30e040a984990abd01ce039815885a70b4c1ca82d88817165420545b98ace18ca0d3c375034d169e1d384430b4d16de4c780bf12b50f761e983dd0969165606080c3123514c60a5816889e70ec416c83ed09e511ce25f850e88cf13ac1a384728817263405f8944868f0edc29842d18b2a132a036c06d00f10a06254813a84eb10fc1684041866a0d1c1a18195013a0a04020840b014a119c13a40878b6a052c04345b589d614da043c087048d16ce254859c8b63115416a45af80f60bea2d4c391023d1326018821b008b011403042cd821a17541d8837509520d0c16684c88b4f11dc14842cd859a13ca2cec10d087e0ec422a84c28b3712940c545998296091a29fc27103be0e5a193c31508ca14fc25183268a7f119429f41d783ae074407e43498692133a2cac1b509e5164e080806d00491646398858f81c61e9a208c4110c1516363da80e30e7d162e03f87ac8b131cec2c3c0e30f6116161a783870932054a17cc36105f1160e1ad8365019112f625e858302ca057c4e0458393c6058c4dc458186b60d9406543ff86be0ffa091c12302550a961ae82a48afb010c2bdc03100c107d61a7838703e915de07387d089930cd41d6840886a713241a984d0892b0eb41ba841b04fe1254268453181a614c202cc0b300b203220fac15307fa07d22bac389064a0efa2b8c4a50ad515be07386e08adb0d741df456b8702054a130c0bb04c203722b4c0e70d9914e60e88270868b0eb41a2449b81ce03cc36d414f84fa053a14ec3b10a71056e038815a812f0dfc04b412381fe048a13ac27505390ea61d4849a8a770dfc29d4567840a122a2b2c5650a3e145c35545658d6614943654497867209e41c984968ac714d431a414f8702053a2b0c2770abf0e04164413f88360c1209bc65f08361932099c135026604dc4c9813f1251157613b827907220aea1a7c387059104ce09a8937133204cc4d2433f8176086a182c305069e0cfc24544fd8a5205fa24dc37107650c9e18a849a84870c9c15a424184860e7c12044f583aa15721cbc4f5072e13f22aec44f090d156603f807d1049155e403880109522022119c06d04650fd6036815480670fd401989fe82470f6c09180248aa71034095454d91c2152607487b48a1b103c09344e5809204921cdc045024905260c1806901f105061c984e482770dcc1cd413986f6106c1734135826a050409c8149123904d609d8145026a249209dc13b123d0d5607e8355102e216a25ec995133a05844cd4447888e055a09dc13b13210546207815087bf0e041e0439987b60f7c23c41938aa6064c2a883b700fe0a5c203839905d90e0e237850f0a1a0d7c25e82c902a60ff40ae400b8706002a0c8c1910a1d02e606e80b706c202e406f82c900d600e4012450b80d6023a0cbc50b032e14322a3c36106d20aea05bc0b701b9150e26581b509f914fe16182ee8a7b0e9428644a18172128229dc37506f61d0a201c403099d0aae1da8297055514e6275844d09f10e8604580de87370eb413f839a835b0e8431a415b82aa056c0d684ef0a2114de22a84f8868f0eb41a3434584fe0d1229ac13d076500662658019076514ce19483c289cf0cbc1e142b98572157a263c61d021a13da259c4a90995127e008805e879f0c8c24f430d88e20bde19182f684f709ec1d3428382ba14220d1c3cf14120a0a04bc231083a134202dc05b0346144c1358096810b021406d41a3861a068c02d8097071a12b6164815307fa12b40fac28b03e912b61c681530592206415881ff018d0c3604b805b03460e3440c82e30591068e04b805b071a0f0404b81a30f1602c4186805b071a036c064803109a911ce31584f287df01fc25d41a3834621221cdc343095a0b620d1c841061a20f402d81a306ea14ac42341a3812e016c1c683bf075a0fbc41f8325065220ec422827f07360d5c25988470952106c1a181a3098d0e6e04b805b071a0efc1f7883f0652211422681a5106202b41db83ad066a12cc2738847073612a425b84f3021a10021f7c2c3076e0eb419a805b08e614ac42384a907de20dc315853189d61042273c05b012e069441880ad071a0efc17e83b7075a0cd425988470a5a12dc4228195089a16f416a430d9082212403b830c896714ac02d430d80b60cac41d8097071a0efc190883f052e0ed4197884506e60cd40d2830d10621e2c056852b108e12a420d84b7098e100e201862288e7034c41b430d8162036c064804300c1021e239863680b7025c02d8387010e0c3406380cb006a0f2e0598060861b210c043805b012e0e1c14583cb018a0c34030428b80720b22043c05b012e0e1c42180870a66032a043c05b012e0e1c00582c90516210c1e580c500f201ac04343cb80b6025c1c3853510850a7e14f82f485cf11041bb847e822300e4147405b80b6144c0888843012e19e433d88490a2e0b9c423430d8086021e06d85308107020c043802482a301240a8417187f2036c133808e80b7044402d883b108621041d48371109205c441e830d04fe0ecc2f885d507960d0a0b8c05b1076210c18c88490222016c41d884310820ea41b883b30be611041bb83cb0966211c0b880fc896703a427343cb812e19e433d84a9108e) (q (ReplayFast.packedGroup 6 0xbcc4b685cd020e25840dd8079001e00e401b8031000625742a9816306aa25aa0bac0af02e90bce28085a68523110c1798290853f273c28289d4829f20a40a7853f0dd5053e0a7810f1059053e24d8491103a20ac1c683c100b6089428983bf05fa20bc279829f0656209c410814f03ba168c40f824b04e1126e1c6852d078112460d0805b01ce1e22247c157088e1422240c491007511e6247803a88930fb427d412989d61662026c04d025100ee01d84ed09f9108e295826a881b0e341df43d38162046e11d811a82b311641f14035806a05620d1c27303450f2e28f8854877715941ccc6a10d92146436340a986820274054439582c60eea00cc5170031004600b801100c103de1f48a070aaa16ac21c80f6850f0a1c37480ed100d0a1e143881301e6201a143c2870f0a039c403428781620374403828701b60e3413380c90577010c2854287850e03b404f86e8850f022407980ed10261ba41c68575016215ec06440cb81960f2c06340a98152108c14341b381da15a2052c09d0149057624d86d101d21ce20a8c023002a01e2010c021002601e2002c1b302a2103c048839908f200141e9815c8007000c095840d0575072e3c38783089a1dfa0bdc395038a072c414407180e2055206cc0d3015a096406c4179895213320b7c16f138a27340c289ac82df05ec0bc816f137905ee4f3817b12e10c7e1c984e082af11240ab40a78902029a15ac31f056914fe076805a853f207c25483af0a2a04743188441053d13ce28a805b10460ec429f8827095213cc30e810d023a207a29fc823036220742cd805b044a113428a881f0496077429f44f38a2a12a414fc29f01f913661d5851b05ed112e28e829c868b0dcc1a2405987220162039c44b00e5064e183819285cf0dec17343cd85fe0f32268c4d90a1d0d8e236836289671cfc28d873a8907239c28d88e286c70b1c191836309190ce613f848284f70ce413d429f845a0a7a256c22f0e1d108e21185ac85ef13ac22784f885930b1c17b428d851a0b22186c2c70619049e0ea81268917113c0ea848a86cb052c0c7416d858e0c8c0b642bf858e0afa0bac365016605d2082c4a5099500a601483e90209128e112822f0e3512561de81808807094c20144898082232a22dc465054d0f5e1eb845a88cf0dd425940cd89520332210c41706a51046254811c8807095443041a7875e069a144c289069d0d8e1b183a686af0dec20d8297066a100a194c3bd06a50c461d7811c85db0bb4474842110190bb620e841b10150b46190856d09190ace19083be80330eac1bc8018854f122425182f083b714b4273419986160c6c3a041958e8e0c1c3ad414f88360dec22082a706ae0602066c30f033101060a780cd00820e3416584ac80830104073814f019a229406981a51112096405684b7071a0efc1db88db03b622e41bd82b311ae113446b88b906f60694444838d077e0bf40ca880085670bf406a8329119a162c0c980d883b7229446d84eb07620e341df82fd059610142ba88d710022334226841d03b60b0c22e81e5121e1044245427584a6220210ac41b096e0d22020c0cd029e09ac2968375071a0efc17e80e7042a010425488e51122202426881948083085407380cd029e09ac296838d077e0bf402082b305a211340cc8275044e1fec1d683350aea1fe42df87fe85a32234113880485672244113880884eb0eb419a887d1106119c2ba82c3110d06661d6827f08360bb2020c21501ce03340a7826b0a5a0eb41ba8335071a0efc17e8041033212542268275089a0dd443e81950ff106661ba888d115212dc15981988083053c066821501ce09ac29680bd11ca2244456849504b2034c020880884eb13ac23382d1058612dc44383251105085606681a5029d033607380cc842708b411287f6832b12dc0ed841d044e0d22020c0ad096e0eb41ba83b7078e089c30d861d0126066c2ea80d9042a084c03f8040819b229c470814f019a0654445827511aa12a41ba82b30c3a0f1c4014275914e0e440a984a5069e09f402d825909d6034c0568455093213cc3158093013203620cac14f0b52033647083b1029e0edc16588bb06f60c44066888b096e02b40fa88d5066a09fc254827506860bb446785d30836065446e829508da229c29bc093015a034c12c834701b20b042d740cd829e22ec18888e107620b2c05a82391006108406688d504fe12a417640cd870e161401a80cc85db0dec17644db896e150a1f7c3b10a6d053e0a785b484eb0eb418082c304fe0fbc13a85ca89a3114402d447f8242171a176c3430bb217542dd861d08fd053e073814e853f10741a9414f89a2038c39f82ed0e76016c18a83b101c6053c30684f508c60a7c2e284610c661264391429f85820b0c39a8325053d1346071873f05da1cec226831509a21cc2176c0e30e7e0bb439144d189a20a0439b44d1859613421f7c31105860fba0a7c43f08aa16742d982d3094a053c39b42ed880a038c39883110a5a170c39a82c300fe0a5c17685cb05660f7c39b44c3887e043426144d187020a2c0ac42a788820ddc26884db054d173625f82630a21172625f826300c9171618a845105a9170e2968532881310242a745bf8586119a265c4b7044a132a2dac0e301aa126c39c4499876216d2215c4a909ed0e563f881c101f9021e27583b1010d) (ReplayFast.packedGroup 6 0x31402d80a900de03dc340868300e6135c18b410386062742039c0c501c2016c0548513097201bc0a0807281c32164062c0e1018a03ee29f86f8818b03ec06280e10cfe19f41e440fb81ee016a06bc26709a604c2062c0c500b501be06b810f01ae01bc1c9805b0a7e1bfc28f86f881c3147c02d404b8a1a012c1d1817e80df035c289805b01ee01bc02d851f01ae08ec039c0f10dfd01be33e867f00e607fc03740738cfe19f4234846b025a07dc03940c98162036c2be80c881af038406b851304d608f207cc27f0799035e02d80d70a2603e4132826b036503e607e851301f217241dc814f038a11cc23681a101f6095404881e10ab225a207dc78f0a321e4207cc0f910ba148c42f40f98a32147442d40f781ee2164293885c81ef14741e540f586f6064a070c05b01af02a4062c51f0a32215a054c8590a4a217a053c03913ea0d62052c03100bd02762918040812b11541694079858616c2039c4b9028d01be25c852900761372036c3ed09f1019e29e84d0808f0c1c25d403f911a00fc38e800301e6226201fc0ed111900f605c833707be0e042af881905160b8c2818358806f099c0458511074a0bec1b480e0805f120c28b852111c900ae13f82d2804f0eb422684670952130c30e401f89d61e92001c00304d614b40f240118102116a001c26b0a5a000c0eb805b039a0754402400784ce0fe2001c007018e07f40038583020e001c2c1826b0006140c4f581a5071a032405882690a0a02cc12e852d0846103401380110862154c192801e804f01dc1908123003f02340dd4011881a0694003838d04ba0324059826b0006141405882690b06140c4f580c7043e0a942968513084602f40088333011a151c2ae803900e5004617e83b9064a11741348011005604cc095812307b2009c0818067003e10ca015c0470082039c3fe401184d20a1c099812b02460f64013810300ce0d541248133035e0bec160802b04e2168421f810d002223c447c83b10b61004620f88eb115e0a744764003800e0e3406480b10166160c06381a504d614b42898423081a02f41dc81f9020e07f40ff81f70316004402d84bd0aae000c07f804b0256154c1ed840f037a01ac17c808d004e01dc19280670866007c015c8bf083e238a001c423071a09ac00380c703fe062c0088583020e103429681f903fa016c25e8557019202c405981a5026607cc218832b064a00f40dc850b006e000c0c481868023001c2c18107071a032405880b3034a09ac2968423081a00ac218855306560c9401e81b90a16000c008809512650046008802f0f3609343c9402f849609443ca402b800e031c0ff818b03fa160c083840d071a09ac29681f9019202c405981a5084600bc190807505b602341d38501005606f4025402f800e031c0ff818b03ee07f42c18107081a0e34135852d03f2032405880b304ba069421180bd007a00ac02581bd00d602340918325004e00fc0338433005e01b44998145132d01b61278274805f00bc20e841f04a6224a033c989133227844da89c9072a156c052403f81fa12f4408802f007e011e21981cb13c100fe12782530fe500ae09980fd0056204425e403d8a0227ac14883a6805706e4015802f93b2277423e89da805700443bc824b0eed007e02082ec8023093c2014007800e00c4021806106561352003c26b0a5a004422e8006802310341728007881a108c135852d024a0e3400181a50062035c015801105460abc195807900da00840a8801f00de00fc2c083ff06b213bc27685030a02040c0de839b082a0f8c1f2803d005e25f44c28983000e25ea017c02d005d00f64d989c713ae001c4d140118022032c0308079018a07f402382db007900fe06281fd007b240c27f402f80f2019c00f806d017a1604068835909da140c2808103037a0e6c017816f138a00dc13689c2805f09cc07d809d014a15142a58413084a00fc1428991040226aa015c40d084609ac2968125034a000c1c6802f121a26244f08107005626d4034816301ee10e41ca89a50aaa012c2d5816b01f100be206803101ae00f44c58987005e02a201ec149020e0e34135840d00060f9c07a803101ae02f401580a9136e277c034803d0196274c195814306b2140c28089db037a060c13687ee807b09cc0ff81f713c6272c1a0809d014a029c2a5803d084a018415182848293103401880d712162404488802d0151035e17182b103ea0a3a054c3e7081a0e341358031017a035c00880cb00c201e406281ff03ee011c16582e305b613fc4898907121602a448040d7881a0e34135852d0006069401882af065601e4036806700de0524482835909fe140c05880c501ae26bc0a181ca82930f9c0b1843901fa281c0a185550b560cf40a480f9053e05ac0628185121213fa080c3d107ad035e06b89b0815f0f741fb407384d602bc0ba850500e502be05780b302ea164c07f81b680e703fc08081ba806f21943cb825910c5001e11f817d04222182001c8ff04d614b4211840d071a0ee400181f912da001c4f583a705b60a444b781f912da01cc4b0811f030a00dc4b44185830a036c1344185816a02c4134400789de140c280800712d225bc4b08037830a053c01b816312b907e6172845c806f07f40fc896712ca09b411f88648007000c27785030a02001c0de400391fe27ac1d382db08ba)))) (q (q (ReplayFast.packedGroup 6 0x22b211fc07b008d08f611e877108aa1d4211ec44f08a21d520e2c1c5089e114446541c591ca115446340bb8176099425f81c4846b12dc11284ce8463092c1288866845f12a40e5422b83ce0902111c5230a3223d2110c71304fe1c5210ec225095906561168194839708941de84ca838b072c0e240118616106c008415982b20ba2108c4b7044a02361d7808c83e70ebc0f9415b82f2056a103c3870519023628c808c807b0ebc01e41f38a3210420d5c18b03fe06aa0d7c51d0edd061e1338186833f099c1c14197835e067c1864187830e065a0f7c14b10ad00260fd8008809b0c4c1848894801308641b6800900990506125814083b311b40f741d78c66117c0b441cd84fe1ee20e5c1f70439071625f8265067d070e133805d016e008c04141bd86c20372097c477004604ba044c38f09b9021604285270a3e1f52042c7d10a3a1f32012c085011200920ddc4870c16183411b810d07f60bba008c297002105fe0ab817e8023072400841b9894a0c7a0acc45702b100e601c8546836f230c0db80f311dd06de461800301da1d320dac07907da0fba0b0c16112ed020e04180de80570c3c01540c1836a02fc060892c836b245c061897e80e301c406d416182ca05844bc416382c6262a0b2c98112fa05944ba41af88e20f3a0d6c321078506a618e856282eb0c54226806c82bb05740ba80ef034b038c3d7417581da0572083c175020e20d20cac1c504e1064608c838f03fe13720c4c1890a461454439418990e2147443d406d873a0e7c03682d4830f13b4277812f032106163d4805f0f55060e1b3850e82fb11342dc844a82f306a40384175845e041c3764171807e1cec11488e282d70fc4249842e82a30d6c1d34149918a039c3de40ff86ce141c17a400581fe00120a3c37502f104c61878130825b07240964079876201e201ac381006904de25f848e8267071c0e1805a82630dd419c412d81020c9a093c315024d04ae0cc819481e314544f24079860201e2062c7b500df1eb425487b2806f11dc01b405d84ce0e82011c0230d1e039c03780f10046191c02e8695018a09ec274868f045e068434b85610d0e146434984b7075e12a4263846680bb008c347805d01e304c4062c0230cc50176078864680a304540df899e804701440b580e701da008c33681310cad008e01183850a260cac02880ed00de017407380030c761984327865b0ac204b41d8844d0ca60314321405d804601440b5805d080a04c40a4405d80ba0542046c08d082103ae1d7837509d61464254814480bb09dc00a8279003a0e24198805c811b06d4233406f8266014403780f30d8d01be099806f0006197a037c0ed00a1008e011814680bf13ac1da82c300dd008e09580510266008c35d86b90a46000c32686bb06fe158435e86b501ca12a418886670c62068422084cb0d11008e0958051000604cc011801d00be04b413d8561011a023c13380dd06c20f0428980ed0cc2197c32d86530c86077409b84a9044a092c194408d81b6037c1b085030781017e0018015003a017c09982d901d60f8401183d5011a158425a817101ca19c4339866f0cd6014c20d84a912ad05c61f083d5096a0b64330865f0c76196c329807f026e12a44b9412b80a2051c001812b01da039c31d412b8a5a008c00e812a828f01440a380f30d6d05ae0798050828f0144079814702d505be126859882d704cc36380eb00a205440b585a306ee081c33b416b82661b1c011801d02de1a14047824d02d6089434680b501ce036c336416f800e05220b5c5390cfd054607686568293039c3364147826601440a385650d8d051e292839880bb017415b405180a21a840a381490263008c00e80b102e1014600186750c96014409986ab0462007400a805d02920f6c1ea813103421a8c216823d083a250a0a4c66501c6192c07480030d41051627b810d078904c6296826b0c96008c00e80e30cca04ae1e0835f06c204c40954133826605140a3810f02661a820a3c0ef0c9505160878133028a03a4350414587a619920a1c3b1066a09fc1b983470b7a174c16784f1068504ce0a180e70265050e07980ed07a6043c32b414184420764138413381e619b407680030c7504b605d8023003a0984095c08f01b5049625c8529026103ae09680eb021e1b0a075c12d025603ac328869904ee08bc09986690d221b140d0868b096e157c092413381d619440728698825b03ac328812d0d3104ae07586510d3204ac096c0f10d8104ae34c810f0d86146436241258d7e048e23384a90c3a043418840eb81d6000c36040eb8d8a03ac3618277069e1afc254869901ce19a40d086910d1613ac25b822503d103ae34c8497016203ac33440cd8a2a0332035c06b059a142a083c223044a1bf2081c0ed0df903de1d680f881c3038429f86fe81c3016c00180f310b101be0d6829c804f000c013853f0de5009e037853f004d0316112803d86ea12a426d40278c7a18fc19586f50712016c01d8385077e0bf437f852b0dfa15a40d086ed044a12dc013803d0ded01be202805b01da1bea01dc03b0a26016c135806e81530994239406f81da016c03786fd0a321bfa039c0d308120362037c23500770384062805b01ee02a40398513097201bc08c884f0d021a0c26f831f08f200ec24086ff08da11bc07e822b10a220bc0e2810280e7) (q (ReplayFast.packedGroup 6 0x5f42b7401b80660084001800f0546009c296832b049e15d429582150342000c2958513003603b43b987670ebe1c843aa83ad058608942e2847f0a71006e021824b0035010e076872e806714b4001852b046a000c167401d840200cc271401b81da1c8200bc7cb0f761f043e2837501ed003e007801d0149003e0528017001e006c0218276819b0ac440c40c380be1ea2057c39708360c6c129405f8f4e1ecc06687ac8073106c09c40218072087c093852d0a2602bc16980cf0a5606840108171043e033c0d080c30e7a1c8c39f87330e6e05141d883350aea05d402f87348187016c10f823c816f0a9447340af8a560b3429680b70342000c09385890a5a000c05b81a1024e016c01c851301be057c0c080af03ca075407180c300de24ea0c0c12700b602dc0d0815f089e165401c415f81c61ed205bc52d024e016c05b80390a2606040af41398e7e1cc424581390c1d06062968127007202dc00181510656144c12781810a76051411488911106221c22781d50836014c18241458a761cfc398872304a21c4439b84eb083612dc0a2415f859a000c0a8815f00b505460a8873a82bf037c11480e30f39037e39f81d5089e0b0205bc1270a5a238c02d81d5065622fc18d80390a26000c47388ab0e7a113c275837d000202dc19088d911a2038c19a83af076a0a5c3d984f9034218ac3188633111e10ec11b8205015613d42038465041e082c438824504ce0e7411f80de82a308a401f40cf871a033a05bc0b705b100e629581270a5a144c16981a100722394471803f096e054412788d682a30ebc25484670c3a043408e88a880730b4c127812700b6075400181510e7e0b4c0d08891015614ac47384b706fe1abc296851311b60884465845d038a0c541a484170836102c46081fd02be099c0e1803901b90886289832b0302230411088d282a30b4c0a8824f859a00820a8c12700b6075422782d30342000c295852d0a260b540a8845d081607fc0fe85b7049e057c02e829f066a0ebc25488d1119207e60ba805e82bf078c1fa815f017e24e20a8c513024e14ac00182d30342016c22782d503aa14b4195818100ee054420581ff0b6e07e435388bf0386014c0f1893883f312a434d88b9119a070c008886a82a307e416f8285077e140c0a842d58e7a1cdc01e871085a7000c093852d0b12049c001858d024e016c001852b0a5a144c1dc844f05a60b3405b82d904c10b4e093805b089e0754001852b0a5a144c16082d308ba07e419580010b1d0b4e20581ff01c603142db42d181c61eca160c3b90e7a0984128832b072e1cc4319831b0836159a11ec45d038a102a110c3b506ad0586399800b0e6102de0b0845c810702dc041421d80a61ee2093c2d5024e14b4295821581da05f6001851303ba05f40d08215004e1bf437786ed020e0b4210ac51302fa06840ee8003089e0b0410e822106560604166853b0332085425481f30c62110426580770479085629d87190e86089410a422189d60684289802105a60ebc1ba84a903e618d4318826f08820d0c2658715044206d42ba871685a71c640db8225049612640ef8538843b068428986470c8a1c3c10e803d05a61c9a160c44f0342077400185130cba1cb438f824b05821d4c1958181059a1d740cc8765075e0bdc3198205090e119438582db80ee070a160c4eb076206d40ba875d010e0174385417d800615a422782c109d6088c073817d0daa0cac22286d30636122c306810d05060e5c2b886d882fb13ac0ee8315036a05f436b857508890b662b581ff08150b56093852d0a56000c11ac0ed0e56000c3b786590cb608d40d0803f044a12dc046876305a70e0416e85030171000618d80530002078c49a42d1849612dc24a423d8e3e190438b871303860044380423581ce1b720c0c2c705660b442808150824f000c07681270a561dca093c52d046a038428980ed013900862b0838105ba140c01080b8813b0b3c0e983b90eaa0274397823d062a06843908225096e092c29c85a10b46169421e843f088208140b482d30302049c0a5827d0e96105c386854704ce0372167c0ed0ee102763b88755013a1b8211ac235059b157c1718818846b03842968513051a0cac29d81a101da1dc4397874b0e42106c11282350496189409085388583039c36742b782960abe029813312550a9624487b4853f22940db88cd053b12641f680788523052c49541a388a6068a147c14b0319098613086d0828b0ebc0a2428d81da15ba142c0dd06c20efa141c3af0855088e07680e70dbd065e39c82291115022625c8088802f005c24f40ff85ea03fc1508282805f00bc1114065832e12341b38064805f00bc14288df0a3a23da142c523050909a613488de8517055c2844085810a1ec2017c527005d0a1628a88e084ef128406d422384ee088c479851f11f109d613a880304ea202428b880684471494111427b84c611ca13cc35d06be105414140f980a603e213bc02f11b909d613a88130a3e206a13ac5190a4a2052139c88b10da0454401426d918a235413f88ba84d303b43b5426580aa1d120e6c7bf039a1f22130c73300821cf20f7c8b303de21da12ec6d50db209fc369416581da1b520b1c0e30e6505862af82e11031057e0b0816502be058a12ac77b044e1e72129c2e70c61094639b84a90e79093e45288ab0952) (ReplayFast.packedGroup 6 0xb5c46a827d069500fe22a83b109f500d625284a903162352019c3b108aa000c34f8017033e233c46a807909521122015c4a503160312006c25901a601f40068128804f18d418c853480430eac0d484d8803f096c094401b88da060c0b6401784ce11dc0458066802305540ab8922801b0fcc06c4003801a016c001826b0022043c081401181c209ac26083df003500360198017004e007c22a800304d60f7c1e183850782043c17e836f0022236445f86a50d5222ac39e88e30056014c13f813b03aa17042e384ab094e0ddc084825f08ea0ab41548345013605a420c829901460284034814d0019004600183c305fa043c1c283df004e007c22a83b90022008402f85150081008646b82811179004600183c106c20d7c1c2801108ba09ac00780db01ba00d4149803100421cea018c1d501e1009e00f845500221174001826b07be0f0c1c2810f0666009c11183c106c2043c0e8826b01b6037414980ed035e2792013c1d108aa039c28c89e50222078c07689e900ba097200fc00304d600441ef8385021e007c47281c50e7e236c46088e700a600ac0858130803f043c001826b003e03b43b9401f80060044135828d021e0e14135800f01da02740218770802f000c13583df021e005c070805b0206006e0d9803b0342041c07686f70dde00c43764017800600cc1e0836f021e0f7c0bb85c304d6004400b83b10036007c46c88d1117e03e439e401f88aa000c1e182fd021e0f7c0bb85c304d60ee40358591003e01040718026803f01bc09d87ac8037039c1d881770b86007c1e0836f021e0f7c135801b039a1ee436f87c3043a0f3200fc3c305fa043c1ef81770b8609ac00d80ed04ba1b64254801e80370f041b0803e802f000c01983df04d6005c00d873e802f000c08783df02ee170c135801100d6039c00b406b80060f041b085c3002200fe06d803500d5009e3918735004e1cda00fc3b108aa0254230863309f6007c1cb84fb0a3213ac3d040178dc21eec3eb8053002d00d613381bd078100ce0088003006609ac07381628067000c1e08361021e0e14135801107be06dc0198035116e1ccc02d88a10f52232402981a1001e03741338071095222144348229029600e649681ff126100d61e0836f06c2043c13583df036e05940d080dd049203b43a986f50e2a12a428c81d1039500ce46580ed0ea900c625b81228037000c0bb88c106fa006a013c2c305fe050a00dc05311b6000c07b853311a50046001826b000605cc013801b006200d436880330e6a000c19d8731052e1cf420d831b0e7e145400887050e46016c03f81d509160a9c3058463012609ec06c8710806b000c19d802700361cc439e803107860f04190836101ba1cd413387050022145439f40318006009c00d84e70e75006e00181730062009c01c822300060cec0138031007200cc01a8199083615bc073803900861b3c01f801b0db100fe0f98633040a122c36640398086000c19d83c30782068417e832106c20dbc1c080dd01b600e4124826700f600fa021c5230a3a1dca01fc1dd007e1c5c3ae875f045e1d5a01fc1dd007e1dcc3b2870b075e11940dd844f0df900fe20d80110e061c343838701096e03aa01cc74b0e921c4c39282110e8500d607386d2806300c4013800302e6000c27387710a321dba018c00302e6009c001803501ce000c018403587860f040d0832f070200fc3b8876f0e561d8c25b8225024500c627386dc804f000c0b98035004e03b4018815f0a2a0b4201ac00302e600c40768027006a014c019815f06fa016c0ea844f01c61ecc09f87aa806b000c19d858e804f00d4029802700060f041b080dd0492036c03d838b07020dbc1e1832105fa03b401881a104ce06240e480390a2a2344455829708ca0bc42e881f106ca016a01cc8e711a6236c448841b066a02ac25b82aa806b009c00183c1071603b4018833b117e1454460402780060f041b080dd01b6009c0768031006a014c23d805b0526075449e403580060f041c5838101da0cec45f88b90342220c44f8229096e048c4604033800606b2018c03103b603b42c3403180060cec1e183c1004e0cbc1af836101b60374133802182b6078c07688bd115221bc15b805a8037000c1ef40058152131400280ba800700d4019801b0042144c1dc852d0a56000c39d873f04c21924399800f0aea1cd409687050062070a01ac2cb0066006c289805b0a5a14ac001873d0e7600d41c0856b0abe002c0b082b3094a09f40958038806b006c02d8033000614b439d852b006a035428980de806b00cc00d80210006009c368403380860084019855f019a00d2019c52b0a26006c2968043004200cc071805b017a02943d6829f0aea003a052c1c5017a0cd41d780a5015e1ea43d080c30aea05d40c240af875e0cd405e81a1001e15d405788c9115607e446840af89520e5c31a863107d611041a8888500f2221a052c8e30f62068401f81510079010e29580e30085025e08e8397089e22a2021c01b00b6008405e80270a5a00cc28987b10f66113c021856b0abe002c252827d015e1e9a021c7b3018a0e5c3188441012e1dea019c52b003600cc29685130772239c05b837f0342224411484b700b623944658315038a07541a4841d101100ce01080bd004e006c0af40278656003a00dc0ed0066006c001852b0a5a))) (q (q (ReplayFast.packedGroup 6 0x3b43b6400b8016001445686b30d621ab4357800311c20034007873f0162027c1fc8007034206ac038807b049221cc44888db029604cc00c801b119601dc00b802502da12141ae81f701a1005e439850b0092005c404401b82960c4c1d485ef0be217e421a843b087a097c0c6818f0482059c0b4809b022a045c0f583e9086e0ae401440198a5e008a007c005000603bc470400d8016001445680030a26003404f80070342003c43988910023052c008400d8006001447080ef0e7d002e00280030a990016005801b001a00140798007016201c404f81a10006226c0f7801910ed008e0f189ba80370034002800301e609a2006c0050016068444788ab001a027c1fc800702f221c40a5801980320a1a008c01904e90036002800311be03bc39e400b80061f3c002c00d000a002c00d80f30162037406d81790342001c0d5801110d622940a5888910d6200400cc4e5002f078402840118162036c00381a1002218d41378379075612a41a1827d027a0ecc318844101ba05e425480b101b613940f0801700ea00642be80c7043e07f42338353096e04d43fa40198162036c1c8805901a2023c10f84210569005e00b8319062622da00bc4a90722034410f81ff03fa119c1a984bd096e105c22e82430099004625483ab0506047404b839709d221f422a84b711420d8c45182bb0612031c10f8018801b0034079800a801b002c002801b00220de41d5801701d200343ce87ad0c62062c22084a5078e1dea00bc4a901d21e843ce84eb096e09540f4401180160de4002801b023e0e4407483ab001a009c3d3400d8f4200ac08e400b800a006c00580b101ba036c00381a1049201ec00681ab0006004443f88b103a20dd411740118022000c43a8897044a14e42cf843500460454407401189d6000c1d7842b0c6e04841098538801b02c406e80db02f2000c45384eb000621b40a586a10d3e02c406e824901b604cc01888c50356235403a8077075e10ac016862b004a10ec11584848017001400d80110006003407387a30f32052c0e080310292005c0f980330015005e00187a3049a18dc09081950f01003600187af10da229c069825b09d604a4006843b111618ac0d8828311a90046001801b000a004407387a3002e1e7c112824b096e14e404685a10f8e04340c581ab093207fc05987bd018e0a241038060802f047c25f80b50472098c1c884c9018d004600187af00822314008888b002e2354019c38703160a2410381ff0195005e25b8003114e048c11388028023000c02088c5023e12fc05a823904c60e44063821b00ee0112005c0e70f8d001600580f30009002e01780050036000c008801709d6000c0d084a301da1c2432b86550e36071c126814b096e14e4018808d0b3e1d3c3b0843b046e002c0b782410e8a01dc03a839d03ce09dc250848500f600940238758804721d40e3824d051d004600280030022005e0768728802300bc133800500060684251805d004603b432a871b017212dc0468760801f111c038836b05150016002801b001e00bc00b81a100660b2c077864b0c921c14388814b026600d42528251066e05840a9834b01720c6400880a705c6140c4df403584ae12dc2758379075604740f4862b0c6a10d421d813d04820ecc1048099031900ce00b81a1075603bc38887330e0a095c22a831300da021a007c02f001e0014077864905b5003e002801b001e005e0778722801f0de41d5800f093218d409e83130765003e0778732800b000c45387390d421a7c00d8005002e21b40a5813302ba00c446280390342222c0cb84b70246235419b800b0172003c1fa85030182029c0ff834a806311540eb8498802f000c45386a10d3e006c01782670342222c0cb84b7024600ca002c003114e006c29788dd089e075400281e310da00c40a582331375001600188dd089e1a8434f802f04ce005c002888b032e00f4019c0b911a900be001815c8037000c28b8519114e0eec01785130072006c058809f000e0684038886d1116052c0998033118a01d4016816d057e0d74064402d811e012413981e1133d006e0018039006a229c27587af01a6006c436814b001a096c099807d0252222c2cb843b023e12fc05a8239026e07b4315835d031a00fc08988c5043205b40fd809112c5006e0018035114e1a7c34e85c9111612dc05680430596006c467807f005a036446a828901ea22ea00dc46f00360b1c19180ff08b20192016c3af06ea0cd40568259096e034c1db84eb00fe0364039854f0aa2064c162819d0baa04342038245034e0d0c27d829b03d600b40d140438006229c27588c5007e18ac31a809307d6036403c807b0132233c0ec809503ea09b201cc003114e1ce40ae81a1111600cc46280d710da052c01c88d5001622ec00783f503c20aba01cc00302ba06840cb87390d3e12a401c846d00360b240b682bf058e0c8c1b18179054222ec00780ff09da014c49883fd02b100e62548003114e068444580d710da095c09980ab096e0dfc34f88cf0072069c2ea8042807302fc03b807507ea09dc15d8038808702041da83350d3e18742a0857f0802051c0c7818d052a0a5c20b846305d6044c45d809b065a013c24e82bd08b209e2019c003114e13ac22a83b1006621b40a5813304ae05a42b9857908be10ec1f58633048e00fc1ce84a50952) (ReplayFast.packedGroup 5 0x7840318265002d003600280090002000c0098015001a039c3e6400d81ce14741a680030db600343e387810726047c1d7879f05ee077c0a04015802602f4017401389d6001400480010006001c1a683d30df21d843b4844f075e147427c863308be00540098708802b000c37c844f03a614c2009c0050006001c00483d300021da428e84eb0df2195425c80370eb206d416d874e800f03b400040058012001c001800510ad002e29484b9005e0e4c11d800b0232032a004c0f300030024000805b000a12e411d85290232002c1c980ca8017004c00a83c88013000400480b500b6046c00240098036000400380030016237c470869f11ba222c3d7823b09720d3402d88a711aa13ac0698259066a0ebc00c862b012610ec06c8009048a21b40f3801d0236080c1b484af096204bc29b807f119d002e00d85490016006c001801f0a3603a4042401f80b60d3407487a10f621eb41b88020803313ac227801905ed00761c9801d018d006e00083d30015006627d85130371000600081a1005d000600180190e7206940018019114e000c00c87391006002c25c80010a52003c09288bb10da015c031805b0022078400b40018006006440188e11116002c46e834d00b6235422781cf075e0794000838f003e21b4139814b03ae0bdc289804b0036269a00fc00300b61a8434f84b9006e099c467801f0a26061c21384b10111007e00186a10d3e0a744628077010500060f288dd1006016c0e788e1089e1ce445d8057083e018c0008939126e04040b5401b8466014200cc00302ba002c1a680ef0e6e0dc439186e500b612e400c8529001e049439887050022018c0f08055002d006639f873b0966008200bc1bf05210046294844702fd003e21481908013034c00f400780061304003800f002e004401d8019003612fc11c80b5029e03840bd80fd107208b412682710b4204340f98853066e0e1c004818a803700642608007002200ec00b800f0006084c0a780e1106605ec07e8231096e09c408a8839011a167c2d18853033611040c5820d020900662608007002200ec00b800f0006006400184a3029e1be4419817b01fa02ac11884b704e2045410b40198df203940d0800c801f130400784c1000e005c133800307f203ea00bc0f300231304003805a801f001400580f301ce0036001878c8017016c002c007000a000c47b80f311cd001e00580f3000a002c00381d1001a000c43c88b5049a052c07387d10162027c03881a100f62274112800f04e2167c21a818d022a2052007c003113a21e400888b4800f001c079800a800f0014005800d0006001c2bb400d801603cc002800b0006)) (q (ReplayFast.packedGroup 1 0x2c001800d01ce1e8a006c00b000a0024001800707a61ca2005c005001a002c002800d0a5212e40048001000604941e98011001e03b438486f90dce) (ReplayFast.packedGroup 0 0x4004800b00060014003876d07a615da005c0010012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15585 : (runProg 6 (evenMask 217) (s15585,get4 s15585 0) p15585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h72 h78 h84 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s15585 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5376 u84 84) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u94 (R u90 Z1351 90) 94),(R u113 Z2558 113),Z3774⟩,⟨⟨(R u8 Z310 8),(R Z5659 u93 93),(R u8 Z310 8),(R u8 Z310 8)⟩,Z1749,Z2844,(R (R Z4362 u86 86) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6186 u74 74),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u8 Z2053 8),(R u127 Z3239 127),Z4967⟩,⟨⟨Z1161,(R Z7223 u74 74),Z1161,Z1161⟩,(R u107 Z2269 107),Z3540,(R Z5203 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5422 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1418,Z2648,Z3861⟩,⟨⟨Z463,(R (R Z5709 u93 93) u96 96),Z463,Z463⟩,(R u107 Z1827 107),(R u49 Z2902 49),(R Z4572 u96 96)⟩,⟨⟨Z962,Z6787,Z962,Z962⟩,Z2077,Z3281,(R Z5000 u126 126)⟩,⟨⟨Z1183,Z7504,Z1183,Z1183⟩,(R u45 Z2312 45),Z3615,(R (R Z5258 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5467 u86 86) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1487 u30 30),(R u113 Z2714 113),Z4074⟩,⟨⟨(R u16 Z577 16),(R (R Z5759 u96 96) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,Z1890,Z3052,Z4656⟩,⟨⟨Z1002,Z6842,Z1002,Z1002⟩,Z2175,Z3393,Z5022⟩,⟨⟨Z1203,Z7628,Z1203,Z1203⟩,(R (R (R Z2484 u80 80) u110 110) u111 111),Z3674,(R Z5290 u126 126)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5521 u93 93),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z1615,(R (R Z2786 u86 86) u126 126),(R Z4116 u126 126)⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R (R Z5781 u96 96) u126 126),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,Z1981,Z3101,(R Z4935 u126 126)⟩,⟨⟨Z1099,Z7095,Z1099,Z1099⟩,(R u107 Z2230 107),Z3498,Z5042⟩,⟨⟨(R (R (R (R Z1248 u72 72) u84 84) u86 86) u96 96),Z7678,(R (R (R (R Z1248 u72 72) u84 84) u86 86) u96 96),(R (R (R (R Z1248 u72 72) u84 84) u86 86) u96 96)⟩,(R u113 Z2518 113),Z3719,(R (R Z5318 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5380 u84 84) u96 96) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1362,(R u49 Z2588 49),Z3823⟩,⟨⟨Z344,(R Z5666 u96 96),Z344,Z344⟩,Z1768,Z2865,Z4480⟩,⟨⟨(R Z904 u26 26),Z6462,(R Z904 u26 26),(R Z904 u26 26)⟩,(R u8 Z2058 8),(R u127 (R Z3258 u111 111) 127),Z4974⟩,⟨⟨Z1165,(R Z7233 u74 74),Z1165,Z1165⟩,(R u107 Z2273 107),Z3555,(R Z5208 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5426 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1423,Z2671,Z3868⟩,⟨⟨(R Z483 u26 26),(R (R Z5713 u93 93) u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,Z1859,Z2958,(R Z4579 u96 96)⟩,⟨⟨(R Z985 u84 84),Z6801,(R Z985 u84 84),(R Z985 u84 84)⟩,Z2083,(R u127 Z3295 127),(R Z5007 u93 93)⟩,⟨⟨Z1188,Z7509,Z1188,Z1188⟩,(R u45 Z2330 45),Z3620,(R Z5269 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5471 u86 86) u96 96) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1572,(R u113 Z2725 113),(R Z4082 u96 96)⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R Z5765 u96 96),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,Z1939,Z3074,(R Z4704 u126 126)⟩,⟨⟨Z1008,Z6863,Z1008,Z1008⟩,(R Z2202 u110 110),Z3417,Z5026⟩,⟨⟨(R u8 Z1211 8),Z7638,(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u49 Z2495 49),Z3680,Z5300⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5543 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1619 u93 93) u96 96),(R u127 Z2815 127),Z4228⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z5792,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,(R Z1990 u110 110),Z3105,(R Z4949 u84 84)⟩,⟨⟨(R (R Z1119 u6 6) u30 30),Z7110,(R (R Z1119 u6 6) u30 30),(R (R Z1119 u6 6) u30 30)⟩,(R u107 Z2239 107),Z3506,Z5047⟩,⟨⟨Z1266,Z7829,Z1266,Z1266⟩,(R u49 Z2529 49),Z3735,(R (R Z5323 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5404 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1371,(R u113 Z2616 113),Z3829⟩,⟨⟨(R Z350 u72 72),(R (R Z5670 u96 96) u126 126),(R Z350 u72 72),(R Z350 u72 72)⟩,Z1780,Z2873,(R Z4528 u93 93)⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z6478,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,(R u8 Z2062 8),(R u127 (R Z3263 u111 111) 127),(R Z4992 u96 96)⟩,⟨⟨Z1175,Z7399,Z1175,Z1175⟩,(R u107 Z2277 107),Z3582,(R (R Z5220 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z5444 u86 86) u96 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1433,(R Z2679 u84 84),Z3876⟩,⟨⟨(R u107 Z545 107),(R Z5738 u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1876,(R u90 Z2987 90),(R (R Z4583 u96 96) u126 126)⟩,⟨⟨Z991,Z6816,Z991,Z991⟩,Z2092,Z3317,(R Z5012 u96 96)⟩,⟨⟨Z1192,Z7570,Z1192,Z1192⟩,(R u45 Z2337 45),Z3641,(R Z5273 u96 96)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5492 u86 86) u126 126),(R u8 Z158 8),(R u8 Z158 8)⟩,Z1577,Z2750,Z4096⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R Z5771 u96 96),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,(R Z1965 u6 6),Z3078,(R Z4927 u96 96)⟩,⟨⟨Z1065,Z6871,Z1065,Z1065⟩,(R (R Z2206 u74 74) u110 110),Z3463,Z5032⟩,⟨⟨(R u8 Z1215 8),Z7646,(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u113 Z2506 113),Z3688,(R Z5305 u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5548 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1647 u30 30),Z2823,Z4244⟩,⟨⟨(R u16 Z796 16),Z5832,(R u16 Z796 16),(R u16 Z796 16)⟩,Z2021,Z3169,(R (R Z4956 u86 86) u96 96)⟩,⟨⟨Z1151,Z7120,Z1151,Z1151⟩,(R u43 Z2243 43),Z3522,(R Z5052 u126 126)⟩,⟨(R Z1278 u26 26),(R u113 Z2549 113),Z3759,(R Z5335 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5413 u84 84) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1410,Z2634,Z3854⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z5698,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,(R u43 Z1793 43),Z2884,(R Z4564 u96 96)⟩,⟨⟨Z957,(R Z6758 u74 74),Z957,Z957⟩,(R u8 Z2067 8),Z3277,Z4996⟩,⟨⟨Z1179,Z7429,Z1179,Z1179⟩,(R u45 Z2306 45),Z3596,Z5230⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z5459 u86 86) u93 93),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u90 Z1442 90),(R u49 Z2688 49),Z3881⟩,⟨⟨(R u107 Z556 107),(R Z5755 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1886,(R u127 (R u107 Z3031 107) 127),Z4608⟩,⟨⟨Z996,Z6825,Z996,Z996⟩,(R u109 (R u107 Z2139 107) 109),Z3325,(R Z5016 u96 96)⟩,⟨⟨Z1196,Z7576,Z1196,Z1196⟩,Z2435,Z3654,Z5282⟩⟩,⟨⟨⟨Z176,(R (R Z5501 u86 86) u126 126),Z176,Z176⟩,Z1584,Z2772,Z4106⟩,⟨⟨Z750,(R Z5776 u96 96),Z750,Z750⟩,(R Z1969 u6 6),Z3093,Z4931⟩,⟨⟨(R Z1091 u86 86),Z6877,(R Z1091 u86 86),(R Z1091 u86 86)⟩,(R u43 Z2225 43),Z3491,Z5037⟩,⟨⟨Z1219,Z7662,Z1219,Z1219⟩,(R u113 Z2512 113),Z3712,(R (R Z5313 u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R Z5579 u126 126),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,(R u113 (R u65 Z1720 65) 113),Z2836,(R (R Z4330 u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5869 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z2047 u111 111),(R Z3182 u30 30),(R Z4961 u86 86)⟩,⟨⟨Z1157,(R Z7198 u74 74),Z1157,Z1157⟩,(R u43 Z2248 43),Z3533,(R (R Z5197 u84 84) u93 93)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R u113 Z2554 113),Z3764,(R (R (R Z5363 u84 84) u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5377 u84 84) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u90 (R Z1357 u74 74) 90),Z2575,Z3818⟩,⟨⟨Z340,(R Z5663 u96 96),Z340,Z340⟩,Z1754,Z2847,(R (R Z4364 u86 86) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6302,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2054,(R u127 Z3241 127),(R Z4968 u93 93)⟩,⟨⟨Z1162,(R Z7227 u74 74),Z1162,Z1162⟩,(R u107 Z2270 107),Z3543,(R Z5204 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5423 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1419,Z2659,Z3863⟩,⟨⟨Z474,(R (R Z5710 u93 93) u96 96),Z474,Z474⟩,Z1837,Z2942,(R Z4576 u96 96)⟩,⟨⟨Z981,Z6788,Z981,Z981⟩,Z2078,Z3282,(R (R Z5002 u93 93) u96 96)⟩,⟨⟨Z1184,Z7505,Z1184,Z1184⟩,(R u109 Z2323 109),Z3616,(R Z5263 u93 93)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5468 u86 86) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1488 u30 30),(R u113 Z2718 113),Z4076⟩,⟨⟨(R u16 Z582 16),(R Z5762 u96 96),(R u16 Z582 16),(R u16 Z582 16)⟩,(R u45 Z1892 45),Z3065,Z4664⟩,⟨⟨Z1004,Z6843,Z1004,Z1004⟩,Z2176,Z3399,Z5023⟩,⟨⟨(R u8 Z1204 8),Z7633,(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R (R (R Z2485 u80 80) u110 110) u111 111),Z3675,Z5295⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R Z5522 u96 96),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,(R u127 Z1616 127),Z2787,(R Z4212 u93 93)⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z5783 u96 96),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,(R u70 Z1982 70),Z3102,(R (R Z4937 u84 84) u86 86)⟩,⟨⟨Z1102,Z7105,Z1102,Z1102⟩,(R u107 Z2232 107),Z3500,Z5043⟩,⟨⟨(R (R (R Z1251 u72 72) u86 86) u96 96),Z7683,(R (R (R Z1251 u72 72) u86 86) u96 96),(R (R (R Z1251 u72 72) u86 86) u96 96)⟩,(R u113 Z2521 113),Z3721,(R (R Z5319 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5382 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1364,(R u49 Z2591 49),Z3826⟩,⟨⟨Z346,(R Z5667 u96 96),Z346,Z346⟩,Z1772,Z2866,Z4488⟩,⟨⟨(R Z905 u26 26),Z6466,(R Z905 u26 26),(R Z905 u26 26)⟩,(R u8 Z2059 8),(R u127 (R Z3260 u111 111) 127),Z4976⟩,⟨⟨Z1166,(R Z7234 u74 74),Z1166,Z1166⟩,(R u107 Z2274 107),Z3557,(R (R Z5212 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5427 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1430,Z2675,Z3873⟩,⟨⟨(R u43 Z522 43),(R (R Z5714 u93 93) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1862,Z2963,(R Z4580 u96 96)⟩,⟨⟨(R Z986 u84 84),Z6806,(R Z986 u84 84),(R Z986 u84 84)⟩,Z2086,(R u127 Z3296 127),(R Z5008 u93 93)⟩,⟨⟨Z1189,Z7510,Z1189,Z1189⟩,(R u45 Z2332 45),Z3632,(R Z5270 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5477 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1573,(R u113 Z2726 113),(R Z4084 u96 96)⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (R Z5766 u96 96) u126 126),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,Z1943,Z3075,(R Z4724 u126 126)⟩,⟨⟨Z1044,Z6867,Z1044,Z1044⟩,(R (R Z2203 u74 74) u110 110),Z3420,(R Z5027 u126 126)⟩,⟨⟨Z1212,Z7639,Z1212,Z1212⟩,(R u49 Z2496 49),Z3682,(R Z5301 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5545 u96 96),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,Z1630,(R u127 Z2818 127),Z4232⟩,⟨⟨(R u16 Z787 16),Z5793,(R u16 Z787 16),(R u16 Z787 16)⟩,Z2002,(R u45 Z3115 45),(R Z4952 u86 86)⟩,⟨⟨Z1148,Z7113,Z1148,Z1148⟩,(R u107 Z2240 107),Z3517,Z5048⟩,⟨Z1267,(R u49 Z2530 49),Z3739,(R (R Z5324 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5409 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1383,(R u113 Z2617 113),Z3830⟩,⟨⟨(R Z351 u72 72),Z5677,(R Z351 u72 72),(R Z351 u72 72)⟩,Z1781,Z2878,(R Z4532 u93 93)⟩,⟨⟨Z936,Z6486,Z936,Z936⟩,(R u8 Z2064 8),Z3264,Z4993⟩,⟨⟨Z1176,Z7406,Z1176,Z1176⟩,(R u107 Z2278 107),Z3589,Z5223⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5449 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1434 u26 26),(R Z2680 u84 84),Z3877⟩,⟨⟨(R u107 Z547 107),(R Z5744 u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1882,(R u90 Z2988 90),(R (R Z4584 u96 96) u126 126)⟩,⟨⟨Z992,Z6821,Z992,Z992⟩,(R Z2098 u72 72),Z3318,(R Z5013 u96 96)⟩,⟨⟨Z1193,Z7571,Z1193,Z1193⟩,(R u45 (R u43 Z2383 43) 45),Z3644,(R Z5274 u96 96)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5494 u86 86),(R u8 Z159 8),(R u8 Z159 8)⟩,Z1578,Z2752,Z4100⟩,⟨⟨(R u45 Z634 45),(R (R Z5772 u96 96) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,(R Z1966 u6 6),Z3087,Z4928⟩,⟨⟨Z1068,Z6872,Z1068,Z1068⟩,(R u43 Z2213 43),Z3464,Z5033⟩,⟨⟨Z1216,Z7648,Z1216,Z1216⟩,(R u113 Z2507 113),Z3707,Z5307⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5549 u96 96) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u49 (R u1 Z1688 1) 49),(R u127 Z2828 127),(R Z4248 u126 126)⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z5863,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,Z2025,Z3179,(R Z4957 u86 86)⟩,⟨⟨Z1152,Z7165,Z1152,Z1152⟩,(R u43 Z2244 43),Z3527,(R Z5054 u126 126)⟩,⟨(R Z1279 u26 26),(R u113 Z2550 113),Z3760,(R (R Z5352 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5415 u84 84) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1411,Z2645,Z3858⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z5699,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,(R u43 Z1801 43),Z2885,(R Z4566 u96 96)⟩,⟨⟨Z958,(R Z6760 u74 74),Z958,Z958⟩,(R u8 Z2068 8),Z3278,Z4997⟩,⟨⟨Z1180,Z7432,Z1180,Z1180⟩,(R u45 Z2309 45),Z3606,(R Z5247 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5464 u86 86) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u90 Z1455 90),(R u49 Z2694 49),Z4056⟩,⟨⟨(R u107 Z557 107),(R Z5756 u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1887,(R u127 (R u107 Z3037 107) 127),Z4612⟩,⟨⟨Z999,Z6827,Z999,Z999⟩,(R u109 (R u107 Z2140 107) 109),Z3327,(R Z5017 u96 96)⟩,⟨⟨Z1197,Z7577,Z1197,Z1197⟩,Z2456,Z3656,(R Z5283 u126 126)⟩⟩,⟨⟨⟨Z182,(R Z5503 u86 86),Z182,Z182⟩,Z1586,(R (R Z2782 u86 86) u126 126),Z4108⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R (R Z5777 u96 96) u126 126),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,(R u70 Z1973 70),Z3098,Z4932⟩,⟨⟨(R (R Z1093 u86 86) u93 93),Z6879,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,(R u107 Z2226 107),Z3493,Z5038⟩,⟨⟨(R u8 Z1220 8),Z7663,(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u113 Z2513 113),Z3713,(R (R Z5315 u84 84) u86 86)⟩⟩,⟨⟨⟨Z300,(R Z5584 u126 126),Z300,Z300⟩,(R u113 (R u65 Z1723 65) 113),Z2840,(R (R Z4332 u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6006,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z2048 u111 111),(R Z3183 u30 30),(R Z4962 u86 86)⟩,⟨⟨Z1158,(R Z7203 u74 74),Z1158,Z1158⟩,(R u43 Z2250 43),Z3534,(R (R Z5198 u84 84) u96 96)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R u113 Z2555 113),Z3767,(R (R Z5373 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5378 u84 84) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1360,(R u49 Z2576 49),Z3820⟩,⟨⟨Z341,(R Z5664 u96 96),Z341,Z341⟩,Z1755,Z2849,Z4404⟩,⟨⟨Z895,Z6402,Z895,Z895⟩,Z2055,(R u127 Z3246 127),(R Z4969 u96 96)⟩,⟨⟨Z1163,(R Z7230 u74 74),Z1163,Z1163⟩,(R u107 Z2271 107),Z3546,(R Z5205 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5424 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1420,Z2665,Z3864⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5711 u93 93) u96 96),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,Z1849,Z2946,(R Z4577 u96 96)⟩,⟨⟨(R Z983 u84 84),Z6794,(R Z983 u84 84),(R Z983 u84 84)⟩,Z2080,Z3283,(R Z5003 u93 93)⟩,⟨⟨Z1185,Z7507,Z1185,Z1185⟩,(R u109 Z2325 109),Z3617,(R Z5265 u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5469 u86 86) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1489 u30 30),(R u113 Z2719 113),(R Z4078 u93 93)⟩,⟨⟨Z599,(R Z5763 u96 96),Z599,Z599⟩,(R u45 Z1904 45),Z3067,(R Z4668 u126 126)⟩,⟨⟨Z1005,Z6844,Z1005,Z1005⟩,Z2177,Z3412,Z5024⟩,⟨⟨Z1206,Z7635,Z1206,Z1206⟩,(R u49 Z2490 49),Z3677,(R Z5296 u126 126)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z5532 u93 93) u96 96),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,(R u127 Z1617 127),Z2797,(R Z4216 u96 96)⟩,⟨⟨(R u16 Z783 16),(R (R Z5784 u96 96) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,(R u70 Z1985 70),Z3103,(R (R Z4942 u84 84) u96 96)⟩,⟨⟨Z1108,Z7107,Z1108,Z1108⟩,(R u107 Z2234 107),Z3501,Z5044⟩,⟨⟨(R (R (R (R Z1253 u72 72) u84 84) u86 86) u96 96),Z7684,(R (R (R (R Z1253 u72 72) u84 84) u86 86) u96 96),(R (R (R (R Z1253 u72 72) u84 84) u86 86) u96 96)⟩,Z2522,Z3722,(R (R Z5321 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5393 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1365,(R u113 Z2605 113),Z3827⟩,⟨⟨(R Z348 u72 72),(R Z5668 u96 96),(R Z348 u72 72),(R Z348 u72 72)⟩,Z1775,Z2870,Z4496⟩,⟨⟨(R Z907 u26 26),Z6474,(R Z907 u26 26),(R Z907 u26 26)⟩,Z2060,(R u127 (R Z3261 u111 111) 127),(R Z4977 u126 126)⟩,⟨⟨Z1169,(R Z7253 u74 74),Z1169,Z1169⟩,(R u107 Z2275 107),Z3559,(R Z5217 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5428 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1431,(R Z2676 u84 84),Z3874⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5715 u93 93) u96 96) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1863,(R Z2970 u26 26),(R (R Z4581 u96 96) u126 126)⟩,⟨⟨Z988,Z6808,Z988,Z988⟩,Z2087,(R u127 Z3298 127),(R Z5009 u93 93)⟩,⟨⟨Z1190,Z7567,Z1190,Z1190⟩,(R u45 Z2334 45),Z3637,(R Z5271 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5478 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1574,Z2748,Z4088⟩,⟨⟨(R Z615 u74 74),(R Z5768 u96 96),(R Z615 u74 74),(R Z615 u74 74)⟩,Z1949,Z3076,(R Z4922 u86 86)⟩,⟨⟨Z1051,Z6869,Z1051,Z1051⟩,(R (R Z2204 u74 74) u110 110),Z3460,Z5030⟩,⟨⟨(R u8 Z1213 8),Z7640,(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R u49 Z2500 49),Z3684,Z5303⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5546 u96 96),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,(R u16 Z1631 16),(R u127 Z2821 127),Z4236⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z5814 u126 126),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,Z2018,(R u127 (R u109 Z3143 109) 127),(R Z4954 u86 86)⟩,⟨⟨Z1149,Z7114,Z1149,Z1149⟩,(R (R u107 Z2241 107) u111 111),Z3519,(R Z5049 u126 126)⟩,⟨(R Z1275 u26 26),(R u49 Z2531 49),Z3756,(R (R (R Z5325 u84 84) u86 86) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5410 u84 84) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1385,Z2626,Z3831⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z5680,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,Z1784,Z2879,(R Z4536 u93 93)⟩,⟨⟨Z941,Z6742,Z941,Z941⟩,(R u8 Z2065 8),Z3275,Z4994⟩,⟨⟨Z1177,Z7421,Z1177,Z1177⟩,(R u45 Z2299 45),Z3591,(R Z5224 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5451 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1435 u26 26),Z2681,Z3878⟩,⟨⟨(R u107 Z548 107),(R (R Z5745 u93 93) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1884,(R Z2993 u126 126),Z4600⟩,⟨⟨Z993,Z6823,Z993,Z993⟩,(R u45 (R u43 Z2103 43) 45),Z3319,(R Z5014 u96 96)⟩,⟨⟨Z1194,Z7573,Z1194,Z1194⟩,(R u45 (R u43 Z2393 43) 45),Z3652,(R (R Z5275 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5499 u86 86),(R u8 Z160 8),(R u8 Z160 8)⟩,Z1580,Z2754,Z4102⟩,⟨⟨Z724,(R Z5774 u96 96),Z724,Z724⟩,(R Z1967 u6 6),Z3089,Z4929⟩,⟨⟨(R (R Z1089 u86 86) u93 93),Z6873,(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,(R u43 Z2214 43),Z3488,(R Z5034 u126 126)⟩,⟨⟨(R u8 Z1217 8),Z7649,(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u113 Z2509 113),Z3708,(R Z5308 u126 126)⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),Z5572,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,(R u49 (R u1 Z1694 1) 49),(R u127 Z2831 127),(R (R Z4276 u84 84) u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5864 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2043 u111 111),(R Z3180 u30 30),(R Z4958 u86 86)⟩,⟨⟨Z1154,(R Z7189 u74 74),Z1154,Z1154⟩,(R u43 Z2245 43),Z3528,(R (R Z5193 u84 84) u86 86)⟩,⟨(R Z1306 u93 93),(R u113 Z2552 113),Z3762,(R (R Z5353 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5419 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1412,Z2646,Z3859⟩,⟨⟨(R u1 Z414 1),(R Z5700 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1807,Z2887,(R Z4569 u96 96)⟩,⟨⟨Z959,Z6779,Z959,Z959⟩,(R u8 Z2069 8),Z3279,Z4998⟩,⟨⟨Z1181,Z7484,Z1181,Z1181⟩,(R u45 Z2310 45),Z3613,(R Z5248 u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5465 u86 86) u96 96),Z88,Z88⟩,(R (R Z1464 u84 84) u96 96),(R u113 Z2712 113),(R Z4062 u86 86)⟩,⟨⟨Z565,(R Z5757 u96 96),Z565,Z565⟩,Z1888,(R u127 (R u107 Z3042 107) 127),(R Z4616 u126 126)⟩,⟨⟨Z1000,Z6828,Z1000,Z1000⟩,(R u109 (R u107 Z2141 107) 109),Z3328,(R Z5018 u96 96)⟩,⟨⟨Z1198,Z7585,Z1198,Z1198⟩,(R (R Z2482 u110 110) u111 111),Z3671,Z5287⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5504 u86 86) u126 126),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,Z1593,(R (R Z2784 u86 86) u126 126),Z4110⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R Z5779 u96 96),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,(R u70 Z1976 70),Z3099,Z4933⟩,⟨⟨(R Z1094 u93 93),Z7070,(R Z1094 u93 93),(R Z1094 u93 93)⟩,(R u107 Z2228 107),Z3495,Z5039⟩,⟨⟨(R u8 Z1221 8),Z7664,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u113 Z2515 113),Z3716,(R (R (R Z5316 u84 84) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R Z5653 u93 93) u96 96),(R u8 Z308 8),(R u8 Z308 8)⟩,Z1731,Z2841,(R Z4350 u86 86)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6027,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2049,(R Z3184 u30 30),(R Z4963 u86 86)⟩,⟨⟨Z1159,(R Z7215 u74 74),Z1159,Z1159⟩,(R u43 Z2251 43),Z3536,(R Z5199 u84 84)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R u113 Z2556 113),Z3769,(R (R Z5374 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5379 u84 84) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1361,(R u49 Z2579 49),Z3821⟩,⟨⟨Z343,(R Z5665 u96 96),Z343,Z343⟩,Z1756,Z2864,(R Z4472 u93 93)⟩,⟨⟨Z896,Z6450,Z896,Z896⟩,(R u8 Z2056 8),(R u127 Z3255 127),Z4973⟩,⟨⟨Z1164,(R Z7231 u74 74),Z1164,Z1164⟩,(R u107 Z2272 107),Z3553,(R (R Z5206 u84 84) u126 126)⟩⟩,⟨⟨⟨Z35,(R Z5425 u86 86),Z35,Z35⟩,Z1422,Z2668,Z3866⟩,⟨⟨(R Z481 u14 14),(R (R Z5712 u93 93) u96 96),(R Z481 u14 14),(R Z481 u14 14)⟩,Z1858,Z2952,(R Z4578 u96 96)⟩,⟨⟨(R Z984 u84 84),Z6800,(R Z984 u84 84),(R Z984 u84 84)⟩,Z2081,Z3284,(R Z5006 u93 93)⟩,⟨⟨Z1187,Z7508,Z1187,Z1187⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),Z3619,(R Z5268 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5470 u86 86) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1490 u30 30),(R u113 Z2720 113),(R Z4080 u93 93)⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z5764 u96 96),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,(R u109 Z1918 109),Z3073,Z4700⟩,⟨⟨Z1007,Z6857,Z1007,Z1007⟩,Z2178,Z3413,Z5025⟩,⟨⟨(R u8 Z1209 8),Z7636,(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u49 Z2491 49),Z3679,Z5298⟩⟩,⟨⟨⟨Z194,(R Z5537 u93 93),Z194,Z194⟩,(R u127 Z1618 127),(R Z2809 u63 63),Z4220⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z5786 u96 96) u126 126),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,(R u70 Z1988 70),Z3104,(R Z4947 u84 84)⟩,⟨⟨(R (R Z1116 u6 6) u30 30),Z7108,(R (R Z1116 u6 6) u30 30),(R (R Z1116 u6 6) u30 30)⟩,(R u107 Z2238 107),Z3503,(R Z5045 u126 126)⟩,⟨⟨Z1254,Z7709,Z1254,Z1254⟩,(R u49 Z2526 49),Z3733,(R (R Z5322 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5403 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1367,(R u113 Z2614 113),Z3828⟩,⟨⟨(R Z349 u72 72),(R Z5669 u96 96),(R Z349 u72 72),(R Z349 u72 72)⟩,Z1779,Z2872,(R (R Z4516 u93 93) u96 96)⟩,⟨⟨(R Z908 u26 26),Z6477,(R Z908 u26 26),(R Z908 u26 26)⟩,Z2061,(R u127 (R Z3262 u111 111) 127),(R Z4991 u93 93)⟩,⟨⟨Z1172,(R Z7288 u74 74),Z1172,Z1172⟩,(R u107 Z2276 107),Z3572,(R Z5219 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5429 u86 86) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1432,(R Z2677 u84 84),Z3875⟩,⟨⟨(R u107 Z542 107),(R Z5722 u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1870,(R u90 Z2976 90),(R (R Z4582 u96 96) u126 126)⟩,⟨⟨Z990,Z6812,Z990,Z990⟩,Z2089,(R (R Z3316 u96 96) u126 126),(R (R Z5010 u93 93) u126 126)⟩,⟨⟨Z1191,Z7568,Z1191,Z1191⟩,(R u45 Z2335 45),Z3639,(R Z5272 u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5479 u86 86) u126 126),Z141,Z141⟩,Z1575,Z2749,Z4092⟩,⟨⟨(R Z616 u80 80),(R Z5769 u96 96),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1964,Z3077,(R Z4926 u93 93)⟩,⟨⟨Z1064,Z6870,Z1064,Z1064⟩,(R Z2205 u74 74),Z3462,Z5031⟩,⟨⟨Z1214,Z7644,Z1214,Z1214⟩,(R u49 Z2505 49),Z3686,Z5304⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5547 u96 96),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,(R u16 Z1644 16),(R u127 Z2822 127),Z4240⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z5823,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,Z2020,(R u127 (R u109 Z3145 109) 127),(R (R Z4955 u86 86) u93 93)⟩,⟨⟨Z1150,Z7115,Z1150,Z1150⟩,Z2242,Z3521,Z5051⟩,⟨(R Z1276 u26 26),(R u49 Z2532 49),Z3758,(R (R Z5330 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5412 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1397,Z2628,Z3842⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z5693,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,(R u43 Z1789 43),Z2881,(R (R Z4548 u93 93) u126 126)⟩,⟨⟨Z954,(R Z6751 u74 74),Z954,Z954⟩,Z2066,Z3276,Z4995⟩,⟨⟨Z1178,Z7426,Z1178,Z1178⟩,(R u45 Z2300 45),Z3594,(R Z5225 u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z5454 u86 86) u93 93) u96 96),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1439 u26 26),(R u49 Z2682 49),Z3879⟩,⟨⟨(R u107 Z551 107),(R Z5753 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1885,(R u43 Z3009 43),Z4604⟩,⟨⟨Z995,Z6824,Z995,Z995⟩,(R u109 (R u107 Z2129 107) 109),Z3322,(R Z5015 u96 96)⟩,⟨⟨Z1195,Z7574,Z1195,Z1195⟩,(R u45 (R u43 Z2395 43) 45),Z3653,Z5281⟩⟩,⟨⟨⟨Z161,(R Z5500 u86 86),Z161,Z161⟩,Z1583,Z2763,Z4104⟩,⟨⟨(R u16 Z732 16),(R Z5775 u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,(R Z1968 u6 6),Z3092,Z4930⟩,⟨⟨(R (R Z1090 u86 86) u93 93),Z6876,(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,(R u43 Z2222 43),Z3489,Z5036⟩,⟨⟨(R u8 Z1218 8),Z7660,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u113 Z2511 113),Z3710,(R Z5310 u126 126)⟩⟩,⟨⟨⟨(R u78 (R u70 Z291 70) 78),Z5578,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,(R u113 (R u65 Z1714 65) 113),(R u127 Z2833 127),(R Z4296 u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5866 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2046 u111 111),(R Z3181 u30 30),(R Z4960 u86 86)⟩,⟨⟨Z1155,(R Z7190 u74 74),Z1155,Z1155⟩,(R u43 Z2247 43),Z3531,(R Z5196 u84 84)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R u113 Z2553 113),Z3763,(R Z5358 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5420 u86 86) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1413,Z2647,Z3860⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R Z5708 u93 93) u96 96),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,(R u107 Z1815 107),Z2890,(R Z4570 u96 96)⟩,⟨⟨Z960,Z6781,Z960,Z960⟩,Z2076,Z3280,Z4999⟩,⟨⟨Z1182,Z7489,Z1182,Z1182⟩,(R u45 Z2311 45),Z3614,Z5253⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5466 u86 86) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1477,(R u113 Z2713 113),(R Z4064 u86 86)⟩,⟨⟨(R u16 Z576 16),(R Z5758 u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,Z1889,(R u127 (R u107 Z3044 107) 127),Z4652⟩,⟨⟨Z1001,Z6833,Z1001,Z1001⟩,Z2155,Z3337,(R (R Z5019 u96 96) u126 126)⟩,⟨⟨Z1202,Z7622,Z1202,Z1202⟩,(R (R (R Z2483 u80 80) u110 110) u111 111),Z3672,Z5289⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5506 u86 86) u126 126),(R Z189 u72 72),(R Z189 u72 72)⟩,(R Z1597 u63 63),(R (R Z2785 u86 86) u126 126),Z4112⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R Z5780 u96 96),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,(R u70 Z1979 70),Z3100,Z4934⟩,⟨⟨Z1096,Z7083,Z1096,Z1096⟩,(R u107 Z2229 107),Z3496,(R Z5040 u126 126)⟩,⟨⟨Z1223,Z7669,Z1223,Z1223⟩,(R u113 Z2516 113),Z3718,(R (R (R Z5317 u84 84) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u8 Z309 8),(R Z5658 u93 93),(R u8 Z309 8),(R u8 Z309 8)⟩,Z1742,Z2842,(R Z4352 u86 86)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6122,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2050,(R u127 Z3238 127),(R (R Z4964 u86 86) u126 126)⟩,⟨⟨Z1160,(R Z7217 u74 74),Z1160,Z1160⟩,(R u43 Z2252 43),Z3538,(R Z5200 u84 84)⟩,⟨(R u94 (R u90 Z1346 90) 94),(R u113 Z2557 113),Z3773,(R (R Z5375 u84 84) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15585 ok15585)
