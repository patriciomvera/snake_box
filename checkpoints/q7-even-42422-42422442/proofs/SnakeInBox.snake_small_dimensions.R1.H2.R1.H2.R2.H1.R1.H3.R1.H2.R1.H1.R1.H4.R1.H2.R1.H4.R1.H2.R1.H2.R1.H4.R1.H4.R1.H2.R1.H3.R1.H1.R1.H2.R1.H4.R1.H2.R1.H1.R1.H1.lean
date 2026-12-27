import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s32917 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 1062953976402378814) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 8855337958876459368472) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 116561118134336) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 140748226887688) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3408215) (lf 855775192826740774) (lf 1006739467)) (node (lf 34637770743823) (lf 9150449838557864919070) (lf 34637770743823) (lf 34637770743823)) (node (lf 121510062301381) (lf 1117009264142909524) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579048063176) (lf 1062930883167813644) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1677910023) (lf 878304192522305566) (lf 7674728336952530599984) (lf 1677910023)) (node (lf 34638307680295) (lf 123156577386536) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 122606956314666) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 114354578489356) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 86441664369572064459407374) (lf 116559172304980) (lf 1153055658179723332) (lf 86441664369572064459407374)) (node (lf 4362575931) (lf 8265060179407863906358) (lf 4362575931) (lf 4362575931)) (node (lf 614427) (lf 116011227922492) (lf 614427) (lf 614427)) (node (lf 141303956300021) (lf 140747018305550) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 872488965) (lf 3326247) (lf 6789149506826970382372) (lf 872488965)) (node (lf 128105521160357) (lf 116558433779736) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490512007) (lf 927851482723237960) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 765686707470549000) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750407) (lf 3178857) (lf 9002803834970951778346) (lf 25840603750407)) (node (lf 7583703087) (lf 954849990743326750) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 1004396184519131144) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943787) (lf 792723697592205324) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330428896601853558792) (lf 1597486) (lf 1153025970157371442) (lf 10330428896601853558792)) (node (lf 35737953558569) (lf 954865381221548078) (lf 35737953558569) (lf 35737953558569)) (node (lf 679959) (lf 1004399485067329574) (lf 679959) (lf 679959)) (node (lf 141303419314385) (lf 1062977062656868364) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15100813465) (lf 1015843) (lf 15100813465) (lf 15100813465)) (node (lf 106115691405495) (lf 12214829110) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 140752455188542) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389615723) (lf 1153022669609173012) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 7674638258362913259556) (lf 2617319431)) (node (lf 1053944578863022218) (lf 756691607138664478) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107132035269) (lf 8855365009061525962828) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1153022668803866632) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288440841) (lf 3408249) (lf 1098971775351881770) (lf 3288440841)) (node (lf 131954281685160) (lf 6863008542915004121128) (lf 131954281685160) (lf 131954281685160)) (node (lf 6510223439) (lf 116010422517772) (lf 6510223439) (lf 6510223439)) (node (lf 1080994218402152652) (lf 792726996127137804) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7969714099905612644488) (lf 954870336271843392) (lf 1044939574134423612) (lf 7969714099905612644488)) (node (lf 106115288719529) (lf 1008918473160097838) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023623) (lf 1044951123436044330) (lf 2023623) (lf 2023623)) (node (lf 68727597867123) (lf 1062937482520002574) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1368103) (lf 7527028270378879615000) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 7822347331036307374138) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 140753864646772) (lf 778271) (lf 778271)) (node (lf 141303889133792) (lf 1071947981517602854) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 8707800041680603316260) (lf 40134926082057)) (node (lf 7315267597) (lf 9150404802561591132190) (lf 7315267597) (lf 7315267597)) (node (lf 15772278987) (lf 116562057658446) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205353373736) (lf 8707908112678497615880) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1243006692703223812) (lf 878304192119652376) (lf 828759092486406192) (lf 1243006692703223812)) (node (lf 12013838485) (lf 9150485872852442087464) (lf 12013838485) (lf 12013838485)) (node (lf 132505178595529) (lf 17181696012) (lf 132505178595529) (lf 132505178595529)) (node (lf 1080995317913796814) (lf 882802288551657484) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12550627475) (lf 13423370312) (lf 1099008059235991612) (lf 12550627475)) (node (lf 34638710399019) (lf 16107044910) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368585) (lf 1044957720908464176) (lf 14564368585) (lf 14564368585)) (node (lf 8121147495) (lf 1153014972625010702) (lf 8121147495) (lf 8121147495))) (node (node (lf 1384489) (lf 819738703387082776) (lf 1384489) (lf 1384489)) (node (lf 1153027620231119008) (lf 9150485886046581620800) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746397716005191840) (lf 6493893499862860808200) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3547567) (lf 936845490254381104) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 1044942876427747396) (lf 1335429)) (node (lf 57728185999369) (lf 8265060162915189489688) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172896167502018) (lf 123158187999296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 6789140484234552836104) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3318163) (lf 140748628918310) (lf 11476787339)) (node (lf 61027123585063) (lf 8265042151815214858270) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854109071898132676) (lf 131956428636256) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579047833768) (lf 96767761055756) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3691241495) (lf 1008913529518686238) (lf 8560226095687728234544) (lf 3691241495)) (node (lf 105015777091751) (lf 1116985074887098408) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632852) (lf 950352990869733412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 134148203708428) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 105014032031887) (lf 1080987068958376032) (lf 1153052360450097232) (lf 105014032031887)) (node (lf 1423205656265465914) (lf 8265096208204882935862) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1810643) (lf 127558314950716) (lf 1810643) (lf 1810643)) (node (lf 141303956283609) (lf 9002947934765865107470) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1409392645) (lf 3195187) (lf 6494019616045590200356) (lf 1409392645)) (node (lf 128104984289417) (lf 123155503644696) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486430125394151096454) (lf 954873080487510088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 8781415865796572561416) (lf 15906676901) (lf 15906676901))) (node (node (lf 86871016292486) (lf 3342697) (lf 8560090984400371990570) (lf 86871016292486)) (node (lf 532529) (lf 123155906297886) (lf 532529) (lf 532529)) (node (lf 8781650092566125297862) (lf 950363984107126792) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194667) (lf 936838887815544844) (lf 7584194667) (lf 7584194667))) (node (node (lf 10330573028832560971784) (lf 107214598537270) (lf 936849882932019256) (lf 10330573028832560971784)) (node (lf 66524279136281) (lf 102262903357486) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038938879508502) (lf 1062965521677123622) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464107210014896) (lf 140753326931980) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 319523) (lf 711652307095502872) (lf 319523) (lf 319523)) (node (lf 864796144299327646) (lf 8265006138411358617658) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8389402717) (lf 1062965524495695952) (lf 8389402717) (lf 8389402717)) (node (lf 138004951548090) (lf 747687708834709540) (lf 138004951548090) (lf 138004951548090)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 1153018272636338212) (lf 11208302727)) (node (lf 7315267627) (lf 900806791724908574) (lf 7315267627) (lf 7315267627)) (node (lf 128107132035209) (lf 8855446073854818779212) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 1062924286098374664) (lf 1908841) (lf 1908841))) (node (node (lf 1225023082331226124) (lf 3539321) (lf 7674728333653995716650) (lf 1225023082331226124)) (node (lf 11289920813158002606098) (lf 9150404808059149271080) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5436448841) (lf 14965768204) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 855777391849848844) (lf 1957999) (lf 1957999))) (node (node (lf 7969822190145161560200) (lf 1116999922857476160) (lf 936856480001851452) (lf 7969822190145161560200)) (node (lf 136901614297241) (lf 13825065006) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777753) (lf 1071979318270083114) (lf 1777753) (lf 1777753)) (node (lf 13724936103172250681444) (lf 6493992582353198022670) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88859811084653856798556166) (lf 756688308603781144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691389105) (lf 954865383906115642) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 738665108095467528) (lf 1843297) (lf 1843297)) (node (lf 1157561459784024256) (lf 855777398426681386) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 110512261111943) (lf 3359055) (lf 8781713118765142343716) (lf 110512261111943)) (node (lf 7315365901) (lf 7527109338470707314718) (lf 7315365901) (lf 7315365901)) (node (lf 59928551710789) (lf 9150666037728258162766) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915977) (lf 87970459795468) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268876947) (lf 954870333587488792) (lf 855780690384879664) (lf 10268876947)) (node (lf 16443187365) (lf 8855355982071061905448) (lf 16443187365) (lf 16443187365)) (node (lf 132506252353741) (lf 1004396184921784334) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 1071953475719790604) (lf 1974385) (lf 1974385))) (node (node (lf 10738679956) (lf 1117004870861127756) (lf 7674728344649111994430) (lf 10738679956)) (node (lf 105015911276715) (lf 7527109351664846848054) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711950553) (lf 140751649767472) (lf 16711950553) (lf 16711950553)) (node (lf 16712130743) (lf 8560081961807954444302) (lf 16712130743) (lf 16712130743))) (node (node (lf 57727112241189) (lf 7822257240352062128152) (lf 57727112241189) (lf 57727112241189)) (node (lf 581699) (lf 8855355995265201438784) (lf 581699) (lf 581699)) (node (lf 942181) (lf 7674485120582419595272) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 101165807665208) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 140751448309840) (lf 1335431)) (node (lf 101716705222823) (lf 8855364980474223640600) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670172895966150788) (lf 136352327729216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 8707601867903835865096) (lf 7852597349) (lf 7852597349))) (node (node (lf 909820593553129611) (lf 3473761) (lf 6789194546121779052586) (lf 909820593553129611)) (node (lf 91277957943850287122169870) (lf 918821193724297246) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464516) (lf 1117024657305698416) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449960523) (lf 107762877497356) (lf 7449960523) (lf 7449960523))) (node (node (lf 10671546515) (lf 13087522846) (lf 1153049059767681072) (lf 10671546515)) (node (lf 105015642742935) (lf 864791188308672558) (lf 105015642742935) (lf 105015642742935)) (node (lf 8117540287063797563540) (lf 116009483075620) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363505) (lf 1071961172301299724) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8191210140627843072142) (lf 15033720928) (lf 1153052362060709992) (lf 8191210140627843072142)) (node (lf 35738356244511) (lf 8855446061760190873654) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 134154579509308) (lf 2056415) (lf 2056415)) (node (lf 136904835801273) (lf 1153055654555844622) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 7674611236765148987428) (lf 4630683653)) (node (lf 8560118009301034107016) (lf 1116976278794076184) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535120437257) (lf 1008916276016054344) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 7231916385199915925512) (lf 1892455) (lf 1892455))) (node (node (lf 113260302033030) (lf 3285391) (lf 8707691958588081111082) (lf 113260302033030)) (node (lf 7583703081) (lf 10604216350) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092016033906830) (lf 116009482878988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194637) (lf 1098968476816801804) (lf 7584194637) (lf 7584194637))) (node (node (lf 88520954912905) (lf 1008913531397734458) (lf 8707718987882426777656) (lf 88520954912905)) (node (lf 66524279021593) (lf 927847081589604398) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023641) (lf 1004399485335765034) (lf 2023641) (lf 2023641)) (node (lf 9445818463007429755056) (lf 747685508603494414) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1368227) (lf 7600770210677578252312) (lf 1368227) (lf 1368227)) (node (lf 105565935550622) (lf 7600959380553625829434) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101305045) (lf 1099005866588143720) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347516) (lf 936838893184614436) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 1153022670682914852) (lf 11208417415)) (node (lf 4093992973) (lf 1116979577059917854) (lf 4093992973) (lf 4093992973)) (node (lf 8560262138234951729288) (lf 9150666036628746534988) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642281) (lf 7674701293364533772296) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3422724115) (lf 3391869) (lf 1153035865225297962) (lf 3422724115)) (node (lf 16308953267) (lf 7379562412976084877352) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192777) (lf 116012436029452) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995278) (lf 1062942977795899404) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3959676955) (lf 918844288233209928) (lf 1044949469739221052) (lf 3959676955)) (node (lf 12416524441) (lf 116556554731566) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 950360688256548912) (lf 5973385241) (lf 5973385241)) (node (lf 16443662549) (lf 1153011674090078222) (lf 16443662549) (lf 16443662549))) (node (node (lf 127005875314855) (lf 927825091356901400) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197744817) (lf 123157785346106) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457348688) (lf 855758700151930888) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195139) (lf 1062942981286101034) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110512261243017) (lf 3539279) (lf 1153014974235623462) (lf 110512261243017)) (node (lf 34637904994343) (lf 837756400431480862) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928551661581) (lf 136353267253326) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388489) (lf 78069352218636) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14295441557) (lf 107212585271320) (lf 1062946276330930224) (lf 14295441557)) (node (lf 134152768077988) (lf 8855364989270316662824) (lf 134152768077988) (lf 134152768077988)) (node (lf 1080987069898670284) (lf 122605076447246) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856913489) (lf 855781789896425484) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14765211796) (lf 13690830915) (lf 8707908142365311565886) (lf 14765211796)) (node (lf 138001528610987) (lf 837769594571014198) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711884953) (lf 1062965522482430002) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 1153018271159943182) (lf 2039929) (lf 2039929))) (node (node (lf 31338833174537) (lf 102264782405656) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 7822347334334842257472) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 765699906710355976) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 1062950677867495480) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597579) (lf 3326245) (lf 140753327358060) (lf 1597579)) (node (lf 101716705222821) (lf 8265096191712208519192) (lf 101716705222821) (lf 101716705222821)) (node (lf 5302181895) (lf 8855355999663247949896) (lf 5302181895) (lf 5302181895)) (node (lf 7852564549) (lf 747672308961034248) (lf 7852564549) (lf 7852564549))) (node (node (lf 2080497671) (lf 3162467) (lf 7674638261661448142890) (lf 2080497671)) (node (lf 35737416622121) (lf 113260301500446) (lf 35737416622121) (lf 35737416622121)) (node (lf 100948774286038799349235726) (lf 116007603634184) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 130852622024716) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282159239) (lf 105564055535662) (lf 1153055656837546032) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 12214255662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729159) (lf 1071979317867429924) (lf 729159) (lf 729159)) (node (lf 132507057856689) (lf 140750642249740) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15100813471) (lf 131954482577520) (lf 15100813471) (lf 15100813471)) (node (lf 34638576148527) (lf 1080963974449463350) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728667) (lf 17181696060) (lf 1728667) (lf 1728667)) (node (lf 9187586568371679461560) (lf 7010528441314304147476) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11074183301) (lf 3309881) (lf 1153014974101405732) (lf 11074183301)) (node (lf 102266058326154) (lf 6862945487022662680606) (lf 102266058326154) (lf 102266058326154)) (node (lf 99135164195684672269221896) (lf 131954818023496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 1153018270757289992) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435940877) (lf 3506545) (lf 936842186350624810) (lf 5435940877)) (node (lf 131954281685160) (lf 954855485616799784) (lf 131954281685160) (lf 131954281685160)) (node (lf 5436465229) (lf 116009885581324) (lf 5436465229) (lf 5436465229)) (node (lf 132507057873101) (lf 91263491948556) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 101715631349897) (lf 13087752250) (lf 1153049060304551992) (lf 101715631349897)) (node (lf 12953526455) (lf 105561438289966) (lf 12953526455) (lf 12953526455)) (node (lf 1728663) (lf 116009885728810) (lf 1728663) (lf 1728663)) (node (lf 16846348531) (lf 855771899660582926) (lf 16846348531) (lf 16846348531))) (node (node (lf 10773348921001831055364) (lf 86871619387416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356260913) (lf 109963645616186) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810645) (lf 1099008065611399276) (lf 1810645) (lf 1810645)) (node (lf 141303956250849) (lf 792724804620124198) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 40133852209157) (lf 3342661) (lf 1062939679261163556) (lf 40133852209157)) (node (lf 3288637453) (lf 7084369466302363254814) (lf 3288637453) (lf 3288637453)) (node (lf 5302231115) (lf 136353133035596) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820840) (lf 8707745983091911983112) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 1153051258388316202) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 105564391079976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 129757338238988) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090831) (lf 801737494051029004) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1532059) (lf 1117002669690388552) (lf 1062977062656868412) (lf 1532059)) (node (lf 136901614182553) (lf 123153624596526) (lf 136901614182553) (lf 136901614182553)) (node (lf 8120901705) (lf 950363986791481392) (lf 8120901705) (lf 8120901705)) (node (lf 16443547861) (lf 6789167509130851991566) (lf 16443547861) (lf 16443547861))) (node (node (lf 1035927981128999074) (lf 7600878297068635340824) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 141300197695649) (lf 1116994970491748410) (lf 141300197695649) (lf 141300197695649)) (node (lf 123709622460577) (lf 140746615259144) (lf 123709622460577) (lf 123709622460577)) (node (lf 3318163) (lf 828759099197292592) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7379454317793297612932) (lf 3473749) (lf 8707655927592038826022) (lf 7379454317793297612932)) (node (lf 61026184060943) (lf 7600923336363444011038) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939107644646129676) (lf 1008922873085821012) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803273) (lf 140747017928716) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1745045) (lf 878294296917508126) (lf 8560145030894435418160) (lf 1745045)) (node (lf 1499191) (lf 8855392010868080934952) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 1071979316391034894) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 1062950674377408524) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551960965571011592206) (lf 1008922877850550356) (lf 1153035866970128452) (lf 10551960965571011592206)) (node (lf 1126004372998078634) (lf 8265042165009354391606) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761883) (lf 1044957721445335096) (lf 761883) (lf 761883)) (node (lf 13872496543863466164280) (lf 936826793187835918) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 26940786647049) (lf 9150449835259330035736) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115941660810297348) (lf 113262583201856) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 855771899257929736) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 114359947362364) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 1106053) (lf 3473689) (lf 1071961175657136190) (lf 1106053)) (node (lf 31339370061833) (lf 900803496679899160) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111478853765) (lf 8855446067257749012544) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 6125057697579801018376) (lf 1925315) (lf 1925315))) (node (node (lf 2885787659) (lf 3424599) (lf 936839987327369254) (lf 2885787659)) (node (lf 61027123585067) (lf 864777998195752990) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306155323589) (lf 136353669906516) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063144) (lf 90170691190796) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3691192343) (lf 878307491057238046) (lf 8560172052492199690288) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 9150666016837537234984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 116010826072120) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 127550328635404) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88521357615247) (lf 116561319788628) (lf 9003056057440805912656) (lf 88521357615247)) (node (lf 68723839311931) (lf 918834387863830582) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007643) (lf 122608297689148) (lf 1007643) (lf 1007643)) (node (lf 141303956300009) (lf 8781505941087655018510) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 747687702123823140) (lf 1409359877)) (node (lf 128104447385737) (lf 8855446045267516456984) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503843527) (lf 113263120072776) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 7010528434717234380808) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 3211625) (lf 1153018273038991402) (lf 43433863667727)) (node (lf 4362477609) (lf 116558836432926) (lf 4362477609) (lf 4362477609)) (node (lf 114912858267791) (lf 950356287525617672) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250155) (lf 828752495148040204) (lf 16846250155) (lf 16846250155))) (node (node (lf 10330573011789929414664) (lf 878304194132918326) (lf 1153051258925187122) (lf 10330573011789929414664)) (node (lf 35737953558553) (lf 1008908577555300398) (lf 35737953558553) (lf 35737953558553)) (node (lf 974919) (lf 1004403883113906214) (lf 974919) (lf 974919)) (node (lf 141303419314353) (lf 140753058463756) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 15101075617) (lf 1015875) (lf 15101075617) (lf 15101075617)) (node (lf 106115691405471) (lf 7527136375461634375738) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 950373883738456132) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 1062930883168141332) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 8560081973902582349860) (lf 2617368583)) (node (lf 3288686629) (lf 92369580261406) (lf 3288686629) (lf 3288686629)) (node (lf 114912455598217) (lf 113263388508236) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 882780298319200264) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435924489) (lf 3424633) (lf 140748897353770) (lf 5435924489)) (node (lf 1466419) (lf 7084369471799921393704) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 116010825220108) (lf 7583965263) (lf 7583965263)) (node (lf 131957302051020) (lf 801734195516096524) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 7969822190145161576596) (lf 1008911880586788928) (lf 1062953972912341052) (lf 7969822190145161576596)) (node (lf 136902151184567) (lf 13690830894) (lf 136902151184567) (lf 136902151184567)) (node (lf 1630359) (lf 1044957720505810986) (lf 1630359) (lf 1630359)) (node (lf 68727329415253) (lf 1071944681774759950) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 30239724216359) (lf 7822176175558769311768) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702576) (lf 927843786141843514) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843423) (lf 140753864745076) (lf 1843423) (lf 1843423)) (node (lf 141303889133760) (lf 792727003643379754) (lf 141303889133760) (lf 141303889133760)))) (node (node (node (lf 79791760605869319544422404) (lf 3391821) (lf 1153035864822644772) (lf 79791760605869319544422404)) (node (lf 4093943821) (lf 819742001921966110) (lf 4093943821) (lf 4093943821)) (node (lf 13893197963) (lf 8855446074954330406990) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803303) (lf 1153049057083326472) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10182981044251920580612) (lf 878307490654584856) (lf 8560118009296671146032) (lf 10182981044251920580612)) (node (lf 16443138213) (lf 900812292772921384) (lf 16443138213) (lf 16443138213)) (node (lf 132506252353743) (lf 122606285078542) (lf 132506252353743) (lf 132506252353743)) (node (lf 131957436268750) (lf 936845484885409804) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 12550627467) (lf 954875284275494988) (lf 140753326932028) (lf 12550627467)) (node (lf 33539064487979) (lf 16643981358) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885013) (lf 1062965522348212272) (lf 16711885013) (lf 16711885013)) (node (lf 8121147447) (lf 6789194530728616263694) (lf 8121147447) (lf 8121147447))) (node (node (lf 26940786663461) (lf 100065759117336) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620231053472) (lf 109964048269376) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9445746397716005126304) (lf 6789041405042750504968) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178761) (lf 1044931881311469616) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 1062957274937262148) (lf 1597573)) (node (lf 97318121824421) (lf 8855355973274968883224) (lf 97318121824421) (lf 97318121824421)) (node (lf 7822338331541218279556) (lf 9150666030031676768320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 738665109706276872) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3375457) (lf 8707718977986822127654) (lf 13624270987)) (node (lf 61026049777679) (lf 109961766567966) (lf 61026049777679) (lf 61026049777679)) (node (lf 990906280989769924) (lf 1117015861212676192) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9150666052578913616040) (lf 101165807632396) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10671562903) (lf 1116999920575774750) (lf 8707800048277673082928) (lf 10671562903)) (node (lf 105015777091735) (lf 136350717116456) (lf 105015777091735) (lf 105015777091735)) (node (lf 134705007206549) (lf 1004396186398179364) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419363561) (lf 17180360716) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 8191075032088930599054) (lf 1117015865977405536) (lf 1153055658985029712) (lf 8191075032088930599054)) (node (lf 1564735) (lf 8855392018564662329398) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 129756532932668) (lf 1810635) (lf 1810635)) (node (lf 141303956283577) (lf 1153035863346249742) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 765702100633337892) (lf 2483134469)) (node (lf 8560118009301034123428) (lf 9150666008041444212760) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 116561655005256) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 1153014972222357512) (lf 16443547845) (lf 16443547845))) (node (node (lf 927828394254614662) (lf 3195245) (lf 1153019372550635562) (lf 927828394254614662)) (node (lf 7583834161) (lf 1080950780309930014) (lf 7583834161) (lf 7583834161)) (node (lf 8191291231262545068174) (lf 116008006303756) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792478797) (lf 1044925280483049484) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 88520954929301) (lf 13087719478) (lf 1044936275599523896) (lf 88520954929301)) (node (lf 35737953443865) (lf 12482723886) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777875) (lf 1071979318001647654) (lf 1777875) (lf 1777875)) (node (lf 8892402629997261095088) (lf 140753863868428) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 352291) (lf 6862900447727854010392) (lf 352291) (lf 352291)) (node (lf 105565935583414) (lf 9150449853951027707962) (lf 105565935583414) (lf 105565935583414)) (node (lf 6241820749) (lf 140752455336016) (lf 6241820749) (lf 6241820749)) (node (lf 68727329366077) (lf 765702107344224292) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 828752495416639524) (lf 13355786375)) (node (lf 4093992997) (lf 927828389891784734) (lf 4093992997) (lf 4093992997)) (node (lf 8560262142083443769540) (lf 9150593979034708475980) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642343) (lf 1071931485487333384) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1225023082331226120) (lf 3187075) (lf 1153029268155433002) (lf 1225023082331226120)) (node (lf 11289920815357025861650) (lf 100066832859176) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62128917192781) (lf 116011227922444) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929871) (lf 882798990016725004) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1269787) (lf 107215269625920) (lf 1044942872669356092) (lf 1269787)) (node (lf 12953526441) (lf 1008922871206674478) (lf 12953526441) (lf 12953526441)) (node (lf 6510288981) (lf 1098994318964588586) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101522781798484) (lf 6789140487533087719438) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 88859811120682653817520134) (lf 92369177608216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691389089) (lf 116560715481146) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517712) (lf 765686706262343688) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1157561459784024256) (lf 882798996190953514) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 92919001325701) (lf 3440975) (lf 1153051257985663012) (lf 92919001325701)) (node (lf 26941189349415) (lf 7822257243650597011486) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 1080977168588996686) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915945) (lf 738668406630367244) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1220755) (lf 1008913529116033048) (lf 882802288551755824) (lf 1220755)) (node (lf 16443187349) (lf 9150503887250951602216) (lf 16443187349) (lf 16443187349)) (node (lf 132506252353737) (lf 950356287928270862) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 1098975073886666764) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120957017735316) (lf 112163273277516) (lf 8560172060188781084734) (lf 120957017735316)) (node (lf 105015911276699) (lf 7822257256844736544822) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272217) (lf 140752455073840) (lf 15101272217) (lf 15101272217)) (node (lf 16577880247) (lf 8707655914397899292686) (lf 16577880247) (lf 16577880247))) (node (node (lf 31339370061863) (lf 8264979098121896673304) (lf 31339370061863) (lf 31339370061863)) (node (lf 1614019) (lf 9150503900445091135552) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 8781289765007005958152) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 855785095008075832) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 1062977066146562152) (lf 1597575)) (node (lf 97318121824393) (lf 9150512885654113337368) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630279) (lf 12885917760) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1153011673687425032) (lf 7047258181) (lf 7047258181))) (node (node (lf 630797) (lf 3490145) (lf 792726996932493354) (lf 630797)) (node (lf 1450033) (lf 112160789856286) (lf 1450033) (lf 1450033)) (node (lf 1062970472298815684) (lf 136355548954736) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7449960491) (lf 114359947362316) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282159251) (lf 900827139132686376) (lf 9003074054247129382960) (lf 12282159251)) (node (lf 135802505322663) (lf 927841584031383598) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 122606552842276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507191877809) (lf 140750239547404) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8191210140077751713934) (lf 15033172035) (lf 1153052362329145452) (lf 8191210140077751713934)) (node (lf 35738356211759) (lf 9150593966940080570422) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826971) (lf 17180549180) (lf 1826971) (lf 1826971)) (node (lf 9445854497302812360920) (lf 1062937482922655764) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 8560054952304818077732) (lf 10000343173)) (node (lf 1400875) (lf 136349643374616) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 123158724870216) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 7674638242969750470664) (lf 7449944167) (lf 7449944167))) (node (node (lf 927828394254614662) (lf 3342703) (lf 1153022671085568042) (lf 927828394254614662)) (node (lf 7583834161) (lf 864783491727212584) (lf 7583834161) (lf 7583834161)) (node (lf 1712209) (lf 122606552645644) (lf 1712209) (lf 1712209)) (node (lf 8389501029) (lf 140748494503948) (lf 8389501029) (lf 8389501029))) (node (node (lf 101715631349909) (lf 107214866972730) (lf 1153025970560024632) (lf 101715631349909)) (node (lf 11511056563710617518104) (lf 1008911876090232878) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1777815) (lf 950357389318963242) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 792721504877281294) (lf 7852679219) (lf 7852679219))) (node (node (lf 1400995) (lf 7822131139562495524888) (lf 1400995) (lf 1400995)) (node (lf 105015844192414) (lf 7822320309438543102010) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101305037) (lf 140753059340392) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 1062939682751217700) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 855774093315112996) (lf 13356032135)) (node (lf 7315365931) (lf 86869740470302) (lf 7315365931) (lf 7315365931)) (node (lf 8560262142083443769480) (lf 1080976069077368908) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 8560145008904202862600) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10134659219) (lf 3416479) (lf 8707908131370195288106) (lf 10134659219)) (node (lf 12550824083) (lf 8855301938875533361192) (lf 12550824083) (lf 12550824083)) (node (lf 6510223433) (lf 127557509644300) (lf 6510223433) (lf 6510223433)) (node (lf 13503521126143666995246) (lf 1071950177184858124) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1302683) (lf 954873085252239432) (lf 1062963868517138492) (lf 1302683)) (node (lf 16711622825) (lf 14227767342) (lf 16711622825) (lf 16711622825)) (node (lf 6510288969) (lf 1004403883784994864) (lf 6510288969) (lf 6510288969)) (node (lf 136905641205973) (lf 747675607495917582) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 127004935774343) (lf 1008889885857529880) (lf 127004935774343) (lf 127004935774343)) (node (lf 141300197744801) (lf 9150666026733141884986) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457315920) (lf 882780298318807048) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260675) (lf 1071950180540858410) (lf 3260675) (lf 3260675)))) (node (node (node (lf 756688309476966532) (lf 3375445) (lf 6789194543922755797030) (lf 756688309476966532)) (node (lf 26941189316623) (lf 102265185058846) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 13825441870) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388457) (lf 936826793187459084) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10268876933) (lf 10200834072) (lf 1071953475719888944) (lf 10268876933)) (node (lf 134152768077972) (lf 927833890537193512) (lf 134152768077972) (lf 134152768077972)) (node (lf 1080987069898670280) (lf 1004407180038225934) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856913457) (lf 1062947375842476044) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14765260948) (lf 13691805772) (lf 8781695118660283990078) (lf 14765260948)) (node (lf 102816351084699) (lf 102266795671606) (lf 102816351084699) (lf 102816351084699)) (node (lf 9150593986187708924056) (lf 140751649783858) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 66528440295481) (lf 828740400788733966) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 57728185999399) (lf 7379562404179991855128) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412161093) (lf 8265069192104676802624) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 792721504474628104) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 140749837697080) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597587) (lf 3162407) (lf 1099009161700474990) (lf 1597587)) (node (lf 97318121808009) (lf 8855392002071987912728) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217785703672605851654) (lf 918844283468480584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 8560036922513145774088) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154370575) (lf 3195235) (lf 8560081977201117233194) (lf 3154370575)) (node (lf 3288719401) (lf 8265096195010743402526) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929465358) (lf 122604673400840) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 17181179916) (lf 15906726059) (lf 15906726059))) (node (node (lf 6715326495144419672198) (lf 107215269134382) (lf 1062947375842558002) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 864793387331960878) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974937) (lf 140751649669156) (lf 974937) (lf 974937)) (node (lf 141303419347153) (lf 1044949469739221004) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 123705863954585) (lf 16107724912) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638576148511) (lf 131953610063926) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 1062972120357503038) (lf 2056395) (lf 2056395)) (node (lf 9445854497302006923448) (lf 1153014973027663892) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 6789194542823244169252) (lf 13221666949)) (node (lf 128655344099490) (lf 7379454321087469649950) (lf 128655344099490) (lf 128655344099490)) (node (lf 99135754527527676485877768) (lf 136352864600136) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 828737102253850632) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288457225) (lf 3195253) (lf 1044928579018129450) (lf 3288457225)) (node (lf 16107577512) (lf 1008898681950552104) (lf 16107577512) (lf 16107577512)) (node (lf 53331750412361) (lf 122606955347980) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823949) (lf 855775192826560524) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 119307817394313) (lf 900827140743299136) (lf 1153051259327840312) (lf 119307817394313)) (node (lf 12416639145) (lf 12885426222) (lf 12416639145) (lf 12416639145)) (node (lf 1827015) (lf 122606955495466) (lf 1827015) (lf 1827015)) (node (lf 16846315699) (lf 882793497424855054) (lf 16846315699) (lf 16846315699))) (node (node (lf 11342749829) (lf 756688303369289752) (lf 11342749829) (lf 11342749829)) (node (lf 35738356228145) (lf 8855355991966666555450) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810637) (lf 140753327775852) (lf 1810637) (lf 1810637)) (node (lf 141303956250817) (lf 828753601639153702) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2751668233) (lf 3211591) (lf 1098968476816998436) (lf 2751668233)) (node (lf 7315267621) (lf 7379517371482252951582) (lf 7315267621) (lf 7315267621)) (node (lf 13893214411) (lf 13691224140) (lf 13893214411) (lf 13893214411)) (node (lf 108807456308923179341512744) (lf 1153029265873731592) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1220629) (lf 3383707) (lf 1153055656434892842) (lf 1220629)) (node (lf 12416606373) (lf 7527172394363048755240) (lf 12416606373) (lf 12416606373)) (node (lf 123709085573325) (lf 130856849883148) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 828759092217905164) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671579283) (lf 1117002671837872200) (lf 1071984262045827132) (lf 10671579283)) (node (lf 9150449853405433495704) (lf 15033172014) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 5973286937) (lf 950373882396278832) (lf 5973286937) (lf 5973286937)) (node (lf 1117027414004498644) (lf 765690006005432334) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1035920284480454790) (lf 8264961083723387158552) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 141300197630113) (lf 136351925076026) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345375905) (lf 720654014831771656) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326211) (lf 96767761154096) (lf 3326211) (lf 3326211)))) (node (node (node (lf 900812294652502150) (lf 3490133) (lf 828753594928267302) (lf 900812294652502150)) (node (lf 34637770743847) (lf 7822284265248361283614) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114897932) (lf 123159530176596) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803241) (lf 765693303332175884) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1237015) (lf 107212987285534) (lf 8707718983484380266544) (lf 1237015)) (node (lf 34638441930803) (lf 9150539916047970631720) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728707) (lf 140752454795278) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 140749836845068) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10551960982613777399830) (lf 1080980471888609364) (lf 1153049061109858372) (lf 10551960982613777399830)) (node (lf 1126004372998078618) (lf 8855337975369133785142) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 680011) (lf 1062965522885083192) (lf 680011) (lf 680011)) (node (lf 13872496543863466033208) (lf 1044913185855340558) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 57727649128485) (lf 105563317338136) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943859833552900) (lf 8265096213702441074752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 882793497022201864) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 127554087092284) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 1138821) (lf 3490073) (lf 140750240350270) (lf 1138821)) (node (lf 57728186064937) (lf 109961363914776) (lf 57728186064937) (lf 57728186064937)) (node (lf 125907571875973) (lf 9150593972437638709312) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 6272631650169745866760) (lf 1925283) (lf 1925283))) (node (node (lf 5033287691) (lf 3359067) (lf 1062940778772791334) (lf 5033287691)) (node (lf 61026049810447) (lf 105563719991326) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960662733) (lf 14228095060) (lf 130306960662733) (lf 130306960662733)) (node (lf 8855486620552901755048) (lf 91270202834956) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2080563219) (lf 900827138461597726) (lf 8707746005082144538672) (lf 2080563219)) (node (lf 93696104703966975552176150) (lf 1080956277868068904) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632900) (lf 14966587452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363565) (lf 129749620326412) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88521357582479) (lf 14228414548) (lf 1153049061915164752) (lf 88521357582479)) (node (lf 8389107771) (lf 112162400469046) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608356753915930) (lf 116011630624828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956299961) (lf 8707800029585975410702) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 8560036937906308562980) (lf 2483101701)) (node (lf 101716705222793) (lf 9150593950447406153752) (lf 101716705222793) (lf 101716705222793)) (node (lf 13893165191) (lf 8855392028460266979400) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 7231889363602151653384) (lf 16443613413) (lf 16443613413))) (node (node (lf 113810124955787) (lf 3260777) (lf 801734196187250730) (lf 113810124955787)) (node (lf 401449) (lf 9150593953745941037086) (lf 401449) (lf 401449)) (node (lf 131405666967695) (lf 116007604027400) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 90163980304396) (lf 15772246187) (lf 15772246187))) (node (node (lf 10330573028832560988180) (lf 918841538581725238) (lf 855785088431390776) (lf 10330573028832560988180)) (node (lf 66524816023607) (lf 1080966172666970158) (lf 66524816023607) (lf 66524816023607)) (node (lf 581655) (lf 116009617293350) (lf 581655) (lf 581655)) (node (lf 132506789224625) (lf 1071986461069115404) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1008911880453079192) (lf 1597564) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691372703) (lf 7600923351756606799930) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 1062965523690389572) (lf 6510321749) (lf 6510321749)) (node (lf 16846315707) (lf 140747420958740) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 8707655926492527198244) (lf 9597689991)) (node (lf 4094042155) (lf 837756396002197534) (lf 4094042155) (lf 4094042155)) (node (lf 128106595131529) (lf 954875279510765644) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 936823494652952584) (lf 15503777959) (lf 15503777959))) (node (node (lf 5436219405) (lf 3449251) (lf 8707718980185845383210) (lf 5436219405)) (node (lf 11289668611578869858322) (lf 7527091329569755938856) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750395977) (lf 122607894986764) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307833233612) (lf 828755793682972684) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7969822186296669536392) (lf 1008913531800387648) (lf 1098982770468175932) (lf 7969822186296669536392)) (node (lf 101717107875993) (lf 1117005965339246638) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023575) (lf 1062965521945559082) (lf 2023575) (lf 2023575)) (node (lf 68727597867093) (lf 1098966279539032078) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 56628540203047) (lf 8264898033328603856920) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047669808) (lf 113262180548666) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 639585914816921608) (lf 1827023) (lf 1827023)) (node (lf 141303889002688) (lf 828755800662409258) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 92919001325703) (lf 3457357) (lf 8707908128071660404772) (lf 92919001325703)) (node (lf 7315365925) (lf 100066161770526) (lf 7315365925) (lf 7315365925)) (node (lf 8634004080183119200394) (lf 1008919574550937678) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404873) (lf 1153051256106614792) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1243039678052057092) (lf 918841536568459288) (lf 8707691961886615994416) (lf 1243039678052057092)) (node (lf 16443138197) (lf 109962437656616) (lf 16443138197) (lf 16443138197)) (node (lf 123709085556937) (lf 950349690858405902) (lf 123709085556937) (lf 123709085556937)) (node (lf 131957436235982) (lf 1044931877552914444) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10805797013) (lf 1008918479804039244) (lf 140753461166140) (lf 10805797013)) (node (lf 34638576115755) (lf 1015854) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 1062972119417978928) (lf 14564368537) (lf 14564368537)) (node (lf 16712130803) (lf 792711603769704462) (lf 16712130803) (lf 16712130803))) (node (node (lf 31338833174565) (lf 7379535382582227583000) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027619828400288) (lf 7600977398250670227520) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9445746397715736690848) (lf 639585917903945736) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3211529) (lf 1062946279820984368) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 140750643003460) (lf 1138823)) (node (lf 92919941079177) (lf 918817895189413912) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 1080969472007602240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 7674584199774221926408) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3408225) (lf 1153051258119880742) (lf 11476885643)) (node (lf 61027123585039) (lf 8265060166213724373022) (lf 61027123585039) (lf 61027123585039)) (node (lf 1062963875027697860) (lf 136354475212896) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1925227) (lf 10737909772) (lf 1925227) (lf 1925227))) (node (node (lf 10268893319) (lf 89620801880094) (lf 1153035865627951152) (lf 10268893319)) (node (lf 135802505339063) (lf 11275305000) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470204565) (lf 950356289404665892) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074417) (lf 936853181466918924) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8191210140627843104918) (lf 123158389555296) (lf 9003074085033454960744) (lf 8191210140627843104918)) (node (lf 35738356244535) (lf 954863184882860086) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056413) (lf 129757338239036) (lf 2056413) (lf 2056413)) (node (lf 141303956185273) (lf 8707908115977032499214) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4630618117) (lf 3326259) (lf 7010528450110397169700) (lf 4630618117)) (node (lf 8560118005452542083208) (lf 1080947481775046680) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 8855446071655795523656) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 6789194527430081380360) (lf 16443547813) (lf 16443547813))) (node (node (lf 113259295359110) (lf 3162479) (lf 828755793951522858) (lf 113259295359110)) (node (lf 925745) (lf 131951999451166) (lf 925745) (lf 925745)) (node (lf 8781650092566125297806) (lf 122605076070412) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930637) (lf 1062939679260966924) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 88520954929289) (lf 900827140340645946) (lf 1062950674377441336) (lf 88520954929289)) (node (lf 66524816023593) (lf 900825483422728238) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827033) (lf 1098994318696153126) (lf 1827033) (lf 1827033)) (node (lf 9445818464107209818288) (lf 6272559595874242691086) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 417827) (lf 7084261376612771282968) (lf 417827) (lf 417827)) (node (lf 864796144299327646) (lf 864793391358541882) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8389369941) (lf 1062977069569114216) (lf 8389369941) (lf 8389369941)) (node (lf 68727329235005) (lf 792723705108496420) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 8560118002699601379364) (lf 11208351879)) (node (lf 2885984269) (lf 1008893184392413214) (lf 2885984269) (lf 2885984269)) (node (lf 7969930299079227113608) (lf 1008918475039309900) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642341) (lf 140746615652360) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1225023082331209736) (lf 3219847) (lf 8560226092389193351210) (lf 1225023082331209736)) (node (lf 12550856883) (lf 8264979106917989695528) (lf 12550856883) (lf 12550856883)) (node (lf 6510223437) (lf 122608297689100) (lf 6510223437) (lf 6510223437)) (node (lf 62129856897103) (lf 936842186350477324) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2080595987) (lf 12886237248) (lf 1062957271447273532) (lf 2080595987)) (node (lf 12953526425) (lf 1080980466318344238) (lf 12953526425) (lf 12953526425)) (node (lf 5973385289) (lf 140752455024682) (lf 5973385289) (lf 5973385289)) (node (lf 136905641320661) (lf 738668408241160206) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88859811120685952352403462) (lf 837753097467314200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197744825) (lf 9150593969139103825978) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944728738600517712) (lf 792708304429219848) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 936842191719497770) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110511187370117) (lf 3457359) (lf 1153055656032239652) (lf 110511187370117)) (node (lf 26941189349391) (lf 8264979101420431556638) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 131955220676686) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608430249) (lf 765690004797243404) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10268876933) (lf 1080971123154092056) (lf 936845484885508144) (lf 10268876933)) (node (lf 16443023509) (lf 918826691282436136) (lf 16443023509) (lf 16443023509)) (node (lf 1008921229322191048) (lf 1004399483456716814) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946257) (lf 140749299908620) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 120957017735316) (lf 13690830883) (lf 8560226103384309628990) (lf 120957017735316)) (node (lf 138001528610995) (lf 8264979114614571089974) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885001) (lf 116010422599730) (lf 16711885001) (lf 16711885001)) (node (lf 16577781943) (lf 8781442890692871716878) (lf 16577781943) (lf 16577781943))) (node (node (lf 26940786663433) (lf 9150422813661565763608) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 918839885421969472) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 1152999579059339272) (lf 942187) (lf 942187)) (node (lf 3408145) (lf 882806692772347960) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 140753058922600) (lf 1204363)) (node (lf 128104984289447) (lf 927825094444171288) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302198343) (lf 7600977402648716738632) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 6494001586253917896712) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3514795) (lf 7010555475006696325162) (lf 1171471)) (node (lf 4362477615) (lf 9150512888952648220702) (lf 4362477615) (lf 4362477615)) (node (lf 1695823) (lf 16107143280) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 127554087092236) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546503) (lf 13087604776) (lf 1153051258790969392) (lf 10671546503)) (node (lf 7010591510958326464662) (lf 1008906378532012078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9002984002601856041108) (lf 1062965521542905892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347177) (lf 936856480001851404) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10805829785) (lf 15033983072) (lf 1153055660864077932) (lf 10805829785)) (node (lf 35738356211743) (lf 1008906380411404342) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 17181597756) (lf 1728715) (lf 1728715)) (node (lf 9445854497302812360888) (lf 6494019607249497178132) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 11074084997) (lf 3178809) (lf 8707628904894762926116) (lf 11074084997)) (node (lf 3959808043) (lf 10201563160) (lf 3959808043) (lf 3959808043)) (node (lf 57729796874249) (lf 9150666034429723279432) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 8560081958509419560968) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739465) (lf 3457393) (lf 855777391849996330) (lf 1006739465)) (node (lf 132504104607913) (lf 900812289283047464) (lf 132504104607913) (lf 132504104607913)) (node (lf 44535523156041) (lf 116009617113100) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389501005) (lf 765703198936973324) (lf 8389501005) (lf 8389501005))) (node (node (lf 119307817394325) (lf 12482723875) (lf 1153029269094957112) (lf 119307817394325)) (node (lf 11511308769138242404392) (lf 1080969471201902638) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1728711) (lf 950360687853895722) (lf 1728711) (lf 1728711)) (node (lf 16846332147) (lf 828750301896310798) (lf 16846332147) (lf 16846332147))) (node (node (lf 1466531) (lf 8264852997332330070040) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 8855337977568157040698) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 140753059438696) (lf 1843421) (lf 1843421)) (node (lf 14020088513050138345532) (lf 140748495519780) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 936838887815741476) (lf 7305658333200028598407)) (node (lf 7315218445) (lf 10603577374) (lf 7315218445) (lf 7315218445)) (node (lf 8560262142083443753096) (lf 131955086458956) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 8781505937789120135176) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013707411) (lf 3441021) (lf 1153049059365027882) (lf 12013707411)) (node (lf 16308986035) (lf 9150449844055423057960) (lf 16308986035) (lf 16308986035)) (node (lf 7583965257) (lf 127558314950668) (lf 7583965257) (lf 7583965257)) (node (lf 110620845065368920025317422) (lf 1098971775351734284) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269907) (lf 1008916280780783688) (lf 1071971067906097212) (lf 1269907)) (node (lf 16711622809) (lf 1080987063388209198) (lf 16711622809) (lf 16711622809)) (node (lf 8120967257) (lf 116010288382000) (lf 8120967257) (lf 8120967257)) (node (lf 16712114405) (lf 7010510423617259749390) (lf 16712114405) (lf 16712114405))) (node (node (lf 127005875298439) (lf 83571205586968) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115288670369) (lf 1080966173472718906) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345474209) (lf 936823494652559368) (lf 141302345474209) (lf 141302345474209)) (node (lf 3285391) (lf 140748898172970) (lf 3285391) (lf 3285391)))) (node (node (node (lf 900803497552822404) (lf 3391829) (lf 792724797909237798) (lf 900803497552822404)) (node (lf 61026184060967) (lf 7379562407478526738462) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827885064449117683724) (lf 8855446078252865290324) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835899561) (lf 1062927584632881164) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14295441557) (lf 10201096216) (lf 1098975073886765104) (lf 14295441557)) (node (lf 134152365310100) (lf 113260972589096) (lf 134152365310100) (lf 134152365310100)) (node (lf 1080987069898653896) (lf 1044957718626762766) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856716849) (lf 101159096745996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302559) (lf 113260637421646) (lf 8781713133058793504830) (lf 1302559)) (node (lf 138001260109995) (lf 105565330604086) (lf 138001260109995) (lf 138001260109995)) (node (lf 761931) (lf 116010825252920) (lf 761931) (lf 761931)) (node (lf 66528306077753) (lf 7674674275065304383502) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57727112241161) (lf 7527136356769936703512) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734143692805) (lf 9150512907644345892928) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990885) (lf 828750301493657608) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 104464342564924) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 140753864228980) (lf 7158066364012550996100)) (node (lf 128104984289445) (lf 9150539907251877609496) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893181639) (lf 112163608428616) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 8707610875103090622472) (lf 15906709733) (lf 15906709733))) (node (node (lf 5301854223) (lf 3309923) (lf 8707655929791062081578) (lf 5301854223)) (node (lf 4362477615) (lf 8855392005370522796062) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644900102929432590) (lf 1004380791356112904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 747687700647411724) (lf 16846282987) (lf 16846282987))) (node (node (lf 1253401) (lf 376867) (lf 140749434224690) (lf 1253401)) (node (lf 9076653869361651826838) (lf 918836583665713198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729111) (lf 140752454975524) (lf 729111) (lf 729111)) (node (lf 141303419347121) (lf 1062963868517138444) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 123708011454623) (lf 136352529088632) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638576082975) (lf 1116992771468492854) (lf 34638576082975) (lf 34638576082975)) (node (lf 1663131) (lf 1071979319612260414) (lf 1663131) (lf 1663131)) (node (lf 9445854496202495295672) (lf 792714902304587796) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 792723698397610020) (lf 13221798021)) (node (lf 128654337392778) (lf 7822176178857304195102) (lf 128654337392778) (lf 128654337392778)) (node (lf 99135754527527676485861384) (lf 13422788680) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 8560117987306438590472) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435940873) (lf 3309941) (lf 1062942977796046890) (lf 5435940873)) (node (lf 16107700401) (lf 1080956277062221864) (lf 16107700401) (lf 16107700401)) (node (lf 5436465225) (lf 116010288283660) (lf 5436465225) (lf 5436465225)) (node (lf 1080994218402152652) (lf 1062940778772611084) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 119309428072601) (lf 918841539252813888) (lf 1153052358839484472) (lf 119309428072601)) (node (lf 12416639129) (lf 13422362670) (lf 12416639129) (lf 12416639129)) (node (lf 2023647) (lf 1004407181917274154) (lf 2023647) (lf 2023647)) (node (lf 9224480056519836713138) (lf 936836692953399310) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15369314469) (lf 6715371531134182948888) (lf 15369314469) (lf 15369314469)) (node (lf 35738222010417) (lf 918836586887086138) (lf 35738222010417) (lf 35738222010417)) (node (lf 794719) (lf 140753327874156) (lf 794719) (lf 794719)) (node (lf 141303956119745) (lf 91270203015206) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4899151881) (lf 3375433) (lf 140748494700580) (lf 4899151881)) (node (lf 4094042125) (lf 7822239229252087496734) (lf 4094042125) (lf 4094042125)) (node (lf 15772262603) (lf 8265096221399022469198) (lf 15772262603) (lf 15772262603)) (node (lf 108807751456828358694338600) (lf 8707800026287440527368) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46730922074131) (lf 878288798956634136) (lf 801737494722134064) (lf 46730922074131)) (node (lf 12416606357) (lf 7822320299542938452008) (lf 12416606357) (lf 12416606357)) (node (lf 132505178595533) (lf 134154579509260) (lf 132505178595533) (lf 132505178595533)) (node (lf 1080995317913796814) (lf 96761050169356) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10671579275) (lf 109964250021960) (lf 140753058463804) (lf 10671579275)) (node (lf 1531963) (lf 1117024657037197358) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 1004417077924724784) (lf 8120901657) (lf 8120901657)) (node (lf 2023543) (lf 7010528438015769264142) (lf 2023543) (lf 2023543))) (node (node (lf 8486322021408760414342) (lf 8855256894083166552088) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 869299194036617376) (lf 12483264570) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9445746397716005191888) (lf 6051171642093026263048) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3350935) (lf 855780696961564720) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294652502148) (lf 3539285) (lf 8560118003799113007142) (lf 900812294652502148)) (node (lf 25841409253391) (lf 8265006123018195828766) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323595) (lf 1080980467123880020) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789159081) (lf 792714901499052044) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1677910035) (lf 819744752982736926) (lf 8781505959779352690736) (lf 1677910035)) (node (lf 31339772796967) (lf 116559507521576) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990867) (lf 950352989795991572) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510795824) (lf 104457765879820) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10551960982613777399822) (lf 1117009266760155220) (lf 9003074065242245660740) (lf 10551960982613777399822)) (node (lf 1126004372998013082) (lf 900819989354315830) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 679963) (lf 140751649833016) (lf 679963) (lf 679963)) (node (lf 13872496543862660726840) (lf 1062927584633257998) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 31338833158153) (lf 7822320290746845429784) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 8855392024062220468288) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 936836692550746120) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 129753110380604) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 1204357) (lf 3522841) (lf 936856485370658884) (lf 1204357)) (node (lf 57727649128457) (lf 7600977376260437671960) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377247941) (lf 1008911877969543232) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 6493992579054663139336) (lf 1990851) (lf 1990851))) (node (node (lf 10403045515) (lf 3391835) (lf 1071947978161750054) (lf 10403045515)) (node (lf 34637770711055) (lf 7600959365160463040542) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629957) (lf 1080987064193646688) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150634525732254580904) (lf 93469226123276) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2080563207) (lf 954870333990141982) (lf 1153029268558086192) (lf 2080563207)) (node (lf 93696104730989123407757334) (lf 131952670539816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 17181696160) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 130849266171916) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 105014166282383) (lf 14228676692) (lf 1153051260938453072) (lf 105014166282383)) (node (lf 8389140541) (lf 113261912113206) (lf 8389140541) (lf 8389140541)) (node (lf 1827037) (lf 127557509644348) (lf 1827037) (lf 1827037)) (node (lf 141303956283625) (lf 8781587005880947834894) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 8707610890496253411364) (lf 4630585349)) (node (lf 128105521225897) (lf 1008889887736987672) (lf 128105521225897) (lf 128105521225897)) (node (lf 15503777927) (lf 9150539933640156676168) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 7674611221371986198536) (lf 15906676933) (lf 15906676933))) (node (node (lf 113810124955783) (lf 3309929) (lf 7010564482205951082538) (lf 113810124955783)) (node (lf 7583703081) (lf 1008893186271871006) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 122604673794056) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 855774093314916364) (lf 1941613) (lf 1941613))) (node (node (lf 10330573028832560988168) (lf 954870335600754742) (lf 882806686598266936) (lf 10330573028832560988168)) (node (lf 31339772715033) (lf 1116994970222805038) (lf 31339772715033) (lf 31339772715033)) (node (lf 974871) (lf 1044957720237375526) (lf 974871) (lf 974871)) (node (lf 141303419117745) (lf 1099008059235991564) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 303139) (lf 6198817661073102192664) (lf 303139) (lf 303139)) (node (lf 105015911309471) (lf 7822284280641524072506) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 140751649931332) (lf 6510321741) (lf 6510321741)) (node (lf 16846250171) (lf 1153051256911921172) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 9002803831672416895012) (lf 10134560903)) (node (lf 3288686605) (lf 864777994169073694) (lf 3288686605) (lf 3288686605)) (node (lf 119311039013001) (lf 116561923440716) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 1044909887320457224) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5436219401) (lf 3506553) (lf 1153025969620500522) (lf 5436219401)) (node (lf 11289920815357227327522) (lf 8855256902879259574312) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 62127843418185) (lf 14160461836) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957302001868) (lf 93462515236876) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 7969822190145161576584) (lf 1080971125838446656) (lf 140750239547452) (lf 7969822190145161576584)) (node (lf 136901614297257) (lf 113258019799086) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076798002143725928598) (lf 1062972119015325738) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329300565) (lf 140748226936846) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88859811120685952419553314) (lf 9150341748868272947224) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187618913452080) (lf 9150539925943575281722) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1826975) (lf 87970057125896) (lf 1826975) (lf 1826975)) (node (lf 141303352131776) (lf 93469226270762) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 110511187370119) (lf 3490125) (lf 1153049058962374692) (lf 110511187370119)) (node (lf 7315169293) (lf 7084387480700872769566) (lf 7315169293) (lf 7315169293)) (node (lf 1679437) (lf 123159127523406) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 1153055654153191432) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1243039678253408260) (lf 954852741401444376) (lf 1153022671488221232) (lf 1243039678253408260)) (node (lf 12416491669) (lf 8265060171711282511912) (lf 12416491669) (lf 12416491669)) (node (lf 132505178579145) (lf 1004392886386851854) (lf 132505178579145) (lf 132505178579145)) (node (lf 131407344877774) (lf 1062946276330831884) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14832378005) (lf 1080976073842098252) (lf 140753863868476) (lf 14832378005)) (node (lf 94905178124558541550600218) (lf 7084387493895012302902) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272265) (lf 1098994319367241776) (lf 15101272265) (lf 15101272265)) (node (lf 16712130791) (lf 7674638246268285353998) (lf 16712130791) (lf 16712130791))) (node (node (lf 22542605918217) (lf 7600896311467144855576) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 8265060184905422045248) (lf 565315) (lf 565315)) (node (lf 843877) (lf 7010402333927667777544) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 140749300826160) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 1062963872007028816) (lf 1204359)) (node (lf 128104447402149) (lf 112160387203096) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 131954281152576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 8560027915313891016712) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 3440993) (lf 6567833617236861780010) (lf 13624500363)) (node (lf 91277957880799342247591950) (lf 9150503881753393463326) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062970472298815690) (lf 15033401440) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7449976939) (lf 104464342564876) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282175639) (lf 107212987924510) (lf 8707908134668730171440) (lf 12282175639)) (node (lf 105015642841255) (lf 837769590141796398) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 1004399484933111844) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363537) (lf 1062953972912341004) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 8191210140627843104910) (lf 15033172003) (lf 1153051262549065832) (lf 8191210140627843104910)) (node (lf 35738356244527) (lf 116560447045686) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810587) (lf 130856849883196) (lf 1810587) (lf 1810587)) (node (lf 141303956054201) (lf 1153051256509267982) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 7231889378995314442276) (lf 2483200005)) (node (lf 8560118009301034123400) (lf 131951596797976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874309) (lf 9150593976835685220424) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 792708305234821128) (lf 15369543845) (lf 15369543845))) (node (node (lf 113260302033034) (lf 3211631) (lf 7010591503803715354666) (lf 113260302033034)) (node (lf 4362477609) (lf 136350046027806) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092566125265038) (lf 14966587404) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389533805) (lf 1071946878649925644) (lf 8389533805) (lf 8389533805))) (node (node (lf 101715631349911) (lf 954870335869190202) (lf 140749836877880) (lf 101715631349911)) (node (lf 66524816023577) (lf 918839882200645678) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777863) (lf 950356289807319082) (lf 1777863) (lf 1777863)) (node (lf 9445818464106941382832) (lf 738678309348737038) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1351843) (lf 7379409281792660979736) (lf 1351843) (lf 1351843)) (node (lf 105565935583390) (lf 105565599039546) (lf 105565935583390) (lf 105565935583390)) (node (lf 8389369933) (lf 1062977070374420584) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 90170691387428) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 8707691955289546227748) (lf 13355835527)) (node (lf 7315218469) (lf 1080950779504082974) (lf 7315218469) (lf 7315218469)) (node (lf 8560226109437932765320) (lf 123158993305676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 7231979435594699227144) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1204243) (lf 3375485) (lf 8707800044979138199594) (lf 1204243)) (node (lf 12282388627) (lf 102265856147496) (lf 12282388627) (lf 12282388627)) (node (lf 7583965261) (lf 116011630624780) (lf 7583965261) (lf 7583965261)) (node (lf 62129856700463) (lf 1044928579017981964) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 2080595979) (lf 13087801408) (lf 140750642249788) (lf 2080595979)) (node (lf 16711688377) (lf 1117009263874179118) (lf 16711688377) (lf 16711688377)) (node (lf 8120901717) (lf 950357389721616432) (lf 8120901717) (lf 8120901717)) (node (lf 16712114419) (lf 8707601871202370748430) (lf 16712114419) (lf 16712114419))) (node (node (lf 100616656707719) (lf 900803493190025240) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115691323553) (lf 1008908579434659898) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348696) (lf 74770817318920) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3187075) (lf 1044928582776586282) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110512261111941) (lf 3490127) (lf 7010528451209908797478) (lf 110512261111941)) (node (lf 61026184060971) (lf 9150422816960100646942) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 1117005965608026190) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803301) (lf 792711602964119564) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1253525) (lf 1116999920173121560) (lf 1044931877553012784) (lf 1253525)) (node (lf 101167016476820) (lf 112161460944936) (lf 101167016476820) (lf 101167016476820)) (node (lf 1080978823360118984) (lf 1004403881503293454) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856946225) (lf 97860561813516) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14765260954) (lf 13691543628) (lf 1153035866567475262) (lf 14765260954)) (node (lf 105015911211163) (lf 9150422830154240180278) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 950373882530496562) (lf 14564270233) (lf 14564270233)) (node (lf 1117028513516142774) (lf 9002803819577788989454) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 57727649128487) (lf 837753101896597528) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663171) (lf 112163071557696) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 1153002877594271752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440913) (lf 936849888300892216) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335435) (lf 3260709) (lf 1099008062188847212) (lf 1335435)) (node (lf 128104447402121) (lf 113259898847256) (lf 128104447402121) (lf 128104447402121)) (node (lf 6912811079) (lf 8265060189303468556360) (lf 6912811079) (lf 6912811079)) (node (lf 7315693637) (lf 6789149491433807593480) (lf 7315693637) (lf 7315693637))) (node (node (lf 2080497675) (lf 3539297) (lf 7231916403891613597738) (lf 2080497675)) (node (lf 401455) (lf 927828392979054622) (lf 401455) (lf 401455)) (node (lf 61028331806735) (lf 16644014200) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 129753110380556) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282224791) (lf 107214597963822) (lf 1153052358302613552) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 100063880069166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1062972118612672548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 1062957271447273484) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12953329823) (lf 1117024662070427760) (lf 12953329823) (lf 12953329823)) (node (lf 35738356146207) (lf 123157516910646) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056403) (lf 17180647484) (lf 2056403) (lf 2056403)) (node (lf 9445854497302812229816) (lf 765693304540315668) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 13221568645) (lf 3277113) (lf 8781415881189735350308) (lf 13221568645)) (node (lf 129205167022219) (lf 756691601904173086) (lf 129205167022219) (lf 129205167022219)) (node (lf 99135754527527676485877828) (lf 1080973870054113352) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 8707655911099364409352) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288457229) (lf 3482023) (lf 882798990016872490) (lf 3288457229)) (node (lf 12886352040) (lf 927833887449923624) (lf 12886352040) (lf 12886352040)) (node (lf 53331750412365) (lf 122606686879756) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630630988) (lf 792724797103849484) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 101715094446217) (lf 12482797626) (lf 1153035866164822072) (lf 101715094446217)) (node (lf 11511308769138242289688) (lf 1116998268757737518) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 2023635) (lf 1004403883382341674) (lf 2023635) (lf 2023635)) (node (lf 16443662515) (lf 87970460172302) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351717) (lf 711652312329994264) (lf 1351717) (lf 1351717)) (node (lf 35738356260921) (lf 900822188377571386) (lf 35738356260921) (lf 35738356260921)) (node (lf 14832804045) (lf 1071986467847127148) (lf 14832804045) (lf 14832804045)) (node (lf 14020088509751603462204) (lf 765703206855852070) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1122313) (lf 3293509) (lf 1044925280483246116) (lf 1122313)) (node (lf 4094042149) (lf 6863008537417445982238) (lf 4094042149) (lf 4094042149)) (node (lf 1663051) (lf 1117004866096398412) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 7674728314962298044424) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 12013756563) (lf 3506557) (lf 9003074050948594499626) (lf 12013756563)) (node (lf 133603213631667) (lf 864783495753891880) (lf 133603213631667) (lf 133603213631667)) (node (lf 7584096337) (lf 129756532932620) (lf 7584096337) (lf 7584096337)) (node (lf 13503516619794991923246) (lf 140748897206284) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269899) (lf 1080973874818842696) (lf 140751447654460) (lf 1269899)) (node (lf 136902151184553) (lf 1117015860944044078) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510288921) (lf 122607358148656) (lf 6510288921) (lf 6510288921)) (node (lf 16712114389) (lf 6494019603950962294798) (lf 16712114389) (lf 16712114389))) (node (node (lf 819747502366670982) (lf 10200924184) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 141300197695665) (lf 131953878499386) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441489) (lf 1062924286097981448) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293443) (lf 801737501433020464) (lf 3293443) (lf 3293443)))) (node (node (node (lf 900812293645844612) (lf 3424597) (lf 8560081975002093977638) (lf 900812293645844612)) (node (lf 61027123601455) (lf 7527136360068471586846) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344827939109294114947084) (lf 9150593983432754987092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108474212521) (lf 1071934784021839884) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1220741) (lf 13087473688) (lf 140749300006960) (lf 1220741)) (node (lf 134152767963284) (lf 8265096200508301541416) (lf 134152767963284) (lf 134152767963284)) (node (lf 696403) (lf 1062965520066510862) (lf 696403) (lf 696403)) (node (lf 62129722695761) (lf 855785088431357964) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 34636696870935) (lf 13826023502) (lf 1153051259730493502) (lf 34636696870935)) (node (lf 855786745484361882) (lf 7527172402059630149686) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007709) (lf 122607895019576) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466164312) (lf 9002839848374808018958) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 31339370061861) (lf 8855301930079440338968) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681079912863791333380) (lf 927847084676726848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 87970057519112) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 107762877497404) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1089541) (lf 3260711) (lf 6494001601647080685604) (lf 1089541)) (node (lf 101716168319113) (lf 954846692208443416) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503794375) (lf 8855365006862502707272) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 6494019600652427411464) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301985295) (lf 3342691) (lf 8781442906086034505770) (lf 5301985295)) (node (lf 62126769446959) (lf 9150539910550412492830) (lf 62126769446959) (lf 62126769446959)) (node (lf 131405666967755) (lf 950352988990685192) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 765702099425329164) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759285257) (lf 548910) (lf 8707718984583891894322) (lf 31337759285257)) (node (lf 1515577) (lf 927843783054671918) (lf 1515577) (lf 1515577)) (node (lf 680007) (lf 950352991003951142) (lf 680007) (lf 680007)) (node (lf 132507057660081) (lf 140751447654412) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12953329817) (lf 16644595832) (lf 12953329817) (lf 12953329817)) (node (lf 34638307647519) (lf 136351656640566) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056347) (lf 140751649882174) (lf 2056347) (lf 2056347)) (node (lf 2056315) (lf 8707655917696434176020) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1006706695) (lf 3195197) (lf 7231916400593078714404) (lf 1006706695)) (node (lf 1053944578863022218) (lf 8264898036627138740254) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311039013061) (lf 8265069198701746569292) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 8707691939896383438856) (lf 15638257831) (lf 15638257831))) (node (node (lf 5436219407) (lf 3375481) (lf 1071950177185005610) (lf 5436219407)) (node (lf 131954281685160) (lf 11274666024) (lf 131954281685160) (lf 131954281685160)) (node (lf 62128917192783) (lf 122607358050316) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957302051044) (lf 140748628738060) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 6789122479188201341064) (lf 927847087293972544) (lf 1153055657374416952) (lf 6789122479188201341064)) (node (lf 16711622839) (lf 927853678659469358) (lf 16711622839) (lf 16711622839)) (node (lf 1826967) (lf 950367284923760682) (lf 1826967) (lf 1826967)) (node (lf 2007157) (lf 1044923084010487822) (lf 2007157) (lf 2007157))) (node (node (lf 1026913085091496068) (lf 7084306412609045069848) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11806208975238779568176) (lf 112162668904506) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778319) (lf 140753462091886) (lf 778319) (lf 778319)) (node (lf 141303419248833) (lf 1062940782262845478) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4899282953) (lf 3424585) (lf 8707718976887310499876) (lf 4899282953)) (node (lf 7315365937) (lf 8264961087021922041886) (lf 7315365937) (lf 7315365937)) (node (lf 13758980235) (lf 954876379022393422) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487591464) (lf 1153035862943596552) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 46730922074117) (lf 878294296514854936) (lf 8707664940288851722288) (lf 46730922074117)) (node (lf 16443187379) (lf 8265042157312772997160) (lf 16443187379) (lf 16443187379)) (node (lf 123709085573321) (lf 17181597708) (lf 123709085573321) (lf 123709085573321)) (node (lf 131957436268774) (lf 855780690384781324) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12550660251) (lf 13423108168) (lf 1071986461069115452) (lf 12550660251)) (node (lf 34638710399027) (lf 131949717749806) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272277) (lf 1044951123838697520) (lf 15101272277) (lf 15101272277)) (node (lf 8121147507) (lf 7674611224670521081870) (lf 8121147507) (lf 8121147507))) (node (node (lf 1035927981061849222) (lf 9150404799263056248856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027620231119024) (lf 8855337980866691924032) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8302034753247350751392) (lf 6272532570977943535624) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3514795) (lf 882802294725836848) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 3359063) (lf 8707691956389057855526) (lf 1138699)) (node (lf 61026049810471) (lf 8855301933377975222302) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 131955623329876) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835670185) (lf 81367887151116) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2080579607) (lf 878301993499017246) (lf 1153025970023153712) (lf 2080579607)) (node (lf 34638441930791) (lf 1008898683830009896) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 122606553661476) (lf 1728659) (lf 1728659)) (node (lf 13577312605488242360368) (lf 107756703416332) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10551960982613777367054) (lf 1117009268907638868) (lf 1153051260133146692) (lf 10551960982613777367054)) (node (lf 1126002723126591642) (lf 109963377180726) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007691) (lf 140752455139384) (lf 1007691) (lf 1007691)) (node (lf 13872496542763149099064) (lf 1071934784022216718) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 57728185999397) (lf 8265042148516679974936) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840344261) (lf 954868682440998976) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 1062937482117349384) (lf 1892547) (lf 1892547)) (node (lf 3408153) (lf 17181179964) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p32917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ba969c8c10ef54a960a9816ea4eb16e493a487f91b621fc294526f872a49bc95252d1a5020f128fcc4f923f14b3e07885650a254b362e184eb0ace1772937c809070649ba426c84f10994b2e14e83c490db22dc43652c980ba049a1a6c34d027d4b1e1d083dc874b054c1d245cb8aa613442e552c589fa1682961c63f0d094b06291843aa57f03dc0df52bd81de050a95dc7690f2d4ae62d984e90bb94ade2928122a56b017409152978aa6134c2e648939086212c46d88951012224c94b817aa4e349c407f889702f6204e42788129063231441852b3824a4ac64478801918a2002957c6ad23294ab63b392ab8eca182a929d25302f5234646988d10f694a1e421884b11b62254404889302f615e42e752858b7a05442e6888b11b603fc1ce9284a4ff4a1c40447f989f21fe2408c81124fe0f0a954c4f90b6e144a953c4f90a25143e1fe850ea54b042493452a39096495c0be52a18c3a1afa7f5cfeb077a3f7294fc4f90a1d4a7644a8892a53746bc092407d81fe49a203dc07b000601f294cc32307894a5e28e85cea52b192418f879aa5271d3c3aa860aa5230a7c1e2528f859a0dda946c7a307061eca945c2cd06f54a262b88142a50f236c4455285901205ea1d2c5c7074a045c0c6525d8ae24972930c55109ee4982941d1a307824a06449927f912a212a93ec56d0cf21e6a933c5c30ad2499a93dc769022e49e6166833f063149de077816ca4eb03c40b65273874e045c8d552678346499a938c5570b9d49be46d8843078149b620e8452a4d7234c46852698b820e440a8817aa4cf16d43de85e090ef231443b526589ee152c28492638cc2468a930c509024a21d643a88d30ffd497e0858142a38b1ecc2e791c511a149760878142a4b70b3418c5259813a032a3a9c4f90ea61a743055257912a204292ac893112a231a929c3c124a3202446d8842a49f0e541928fea8d8f170c363524d8ac216e4288524b8b6e0ff42884645865e157409346438c8a190c2a352498d421b7a923c6050bf601240ed5245918e201644a8804a4871874360523385fe18dc9195241811a1682917d22f1ba948fe2b68546a3ff190435091ff03bd48f634d823aa47715140a252398c7e085490a52378ed248d62b6867f0f3148ce0d381e50512071a918c0890479215e4448856a45f397470682631c8948b640d8814a457107c229522987920afa913c421003948960da85fb0c02077c00782d8a39f06d4006801503be17f416c479d8076473a3cac7950a621e72911c6950d7d05860b181610039488631c86950e061b7a3e6c7cd0001487e6f480b71ba90b1e0d482fd058d1f463e88000a43b18a435f4e5d9cba38cc722825d1ba9486e3798658a4331a8c2d048bb9176233445143fb87ce186428183faa42f121c23f85a0904f232c4134807824e1f863f08806917b166c247474b8e9603943ec88bc88230fac2085215809a076a120c1d703b200342fd82409037232c40d489f8e0a397a3eec5ef0fba227a909c6bd24231a5c34c85a083ab182c00e81d50c1600743b6920782320c72900c20b035e481c0df85f10be64802903c003000a076c2fd823c9cbb39149038e5c8f9f209c3e787f501c920ae34d823c8fab1f54415520f82b20dea906ce5d1c89482e1f5803d0c5e1032904c3eb007a18bc20747f98ac614523ecc7d90ff1481e6ea86291cbe1c749034e5d9cba3752903d20504a2389a902c69b0d7d39761348e5ca4072074414c8cd105148060ed91ff801a08f2249c53306391236249858b091947f68e48170a3f715848fcc5b90a2547de0d7803d0c5e06fa8fac6a5011e08fa8f9c6a104791b1e2d8855f0bbd1b0e36185f30d8d47c60d5804304fa07228f7c7eb0163236c40440af815e00340584c1fa3de47c460c84b9183d47c626784c3182926f61968325065e26f28b7d13722ae0edc8b751ef89aa132425e8c40a3db010431a81c896072c14581874515f147ae296852b23d3055c04785a0a3cf39043ba8e66a3cb068c72ac34b07c938a6296852b010e022c2d04deb81121a6c1204de79bce39546f582811c51395614682831bbd379e7118de7050a39528f1c3c51186231442351e1916e2182345c2dd02e51a2634585f10d11383e0f781e31c1d477e2e185690f7217828eec5c309b6116c25551db82a6062a8ddc5c52375332e6658ccd0a8d47661b482d90c0209028ebc6a3047947561bf91d38f4e1e9430551d1a35a064c22ac15d0039113e22a852f089d473e1f5850d0c56104234fc09b23951a7634f869d0b4147362b78144a39726a404f89b0a39305540ab801c828f15bc0a34661911a197e46988748bcf19842f3865ea38f057404851c591a622328e1c463096121be0d781b104591f7e3ef886ea3830d4407a8144a37f171420e845b09b212aa8dec5c309be46ee20e84aea37310742e184df095546de2e184e50b6617728dac45b091146ce70a8e2d03e638d2372c6a104811b8e37285fb0dc546c609391af9012236c3fe43798ae2051a0a4c239047a056435186a50b4104fe0a48533027d0dde1bc859f06ed46b6088815b032546ae0af818ca35301c422851a78aba0ca43bd519d872a46728d2c6f10dda45628d1c5bd0a9616942e751a182a606328cfc5a7099a17428cec10902f5466e2de84d70aae174a8ccc5a70b7a13348cbc5570b95) (ReplayFast.packedGroup 6 0x4e1604491f2a707203443588daa7034ddc92291a6a6ff14943ba8126a6271cfc989530986524c229bec41d09554dee1f99366a6f3117c245537782060ca40935375882a12629b9c03708154b0632792c0a6e3189435f536f88ba16829b6c5690f721792707c1191c1d4dae2b487b90bb94da6058888b0b9d4d9e2d28745234619863308504a6cb197c44685ce9173141c32f888d0b991f7e3ef88b8a6c703e43ad5361822200729afc5570ba14d7629991daa6b715b433f9287a50e11429acc2cf01b14d5e315840ca5a7116c25452618aa21d142d6850924c2197c29392d2a6ab16d42ef535388b212629a8c58109314d3e2d28745269b17343308508a697044406c52078a2e482c17b487590ea048a3bbc1cf240d10de21b8776a6931f343fa53358e8a469a998c12710024cc221bc523086d4cc644785d0a60f02c444585d0a5db0b84107831aa52f0b3418a52878a821e62942c03b0819499623e85a0a47b06f40dd8410a3ff1da43cc51ed883a112a8ecc3272661474601980370a2147060258546a33f16c42ee4e0f822600723a9c32725d91d363a6875291b716fc99a48d38b7a467a466c5bd250d224e2de88929197171c8e8414983660522462c54d260d230e2ab9284916f169493248b3836a4762458c5bd252d22b60d8923c848306cc12048ab836648f2454c1b323fd22760f68e0e913707d48f645d38aca47020bec5c102f917462de85d2859306b416442cb835a0b2a162c1ad058907260d481c8839b06a40e641c78352071a1fbc3e707ed0fe61f383f8893316fc24c450989ee1422282c4f70a0912762de85d0830317040c041798b8205e20bfc5c102fd126e2df849c837316fc24d41a7834e06e2440c8cd11011f4646687d090a72334429483f919a20fa44cc8cd1155219645b88648fe322dc3f84529918a14a2444c8c51185216e469885a90c7234c431458591b6161241dc8db1075208e46d8822908321044594887908222a242cc84110b11f9e44487e6906f22c441b47f791621fda2f7c8cb0bdd1f3646587cc910b232c45645ef913217ba441c89d0bdd220644d85ee8b0b22142c2485b910e1612294c8830a511f6e44085288837216c20d40018fb600023e9c7d300014d1e31a81cb8352072a2e5c5bd0b954d16084817b8b8205ea2e6c5bd0b99143e2b085b70a1d06360a98195021606328d3c763234d46762e0919ca61715c498552dd83424b7292ec34924b9493627c924c87f700c41fd5231836648c291bc347246d48560d89214a3b7171c8ed4deb836637aa8ebc1b323ad470e2e291c28dcb06cc372440987d61022207c3eb081d1cf627e873c81b313fc06c41bf835e06fa0eec1b103b9077e0d881de847306cc11c45e38b86178a2f0c5c30bc1177e2e185de8bbb170c2ee41db8362076a0ecc1b103b1075e0d881d68a2f13e428b451189f2144228ac4f90a2911961f7846488170fac205440d87d61032255c5c5095517962e185e488530fb4214423b836608ea11fc1b3047d08f60d9823c895b171425644a98b8a12a2257c5c5095d12c62e284b09c1b397470642d9836a0b620c8c5c7032146862e391a08317171c0c551ab8b8e46aa0c6c5c70319063e2e3818ea647159c99152e9874e4ba21d2c197074948e60d89238a3eb06cc8fa51b78ace46da8d6c5c723594c1e2649306a68700dc2455341806e01ca99fc56d0cf21e620c9c5c70325144e2b18512a67b1ab489d45138b7213e407c8512a677107c2a3533987e610e299bc4cb0d5a461a99ac1790b021262999c45908e5144e3ab8512a663040c8cbc5570b7a049c9589196a65f155c40391a2a65b116c2474807900e225a995c61f0eb617f434153298b8a10742a35327907a202a992c3a7022e0c62991c5c30b6613942ef489591ae219e44a8866a64321ec46b52b98b864ae298fc10f02894c760e1908890c322dc29188610875173e2de85cea637157419880610caa4c6609392450ef94c5e2d984db0911050e19e8142a62b170407f817aa627036c95348098a3a2022988c6550ef9217e462885ea61f4ac4090530da4aa1df2985c76906921e6a984c7630ef94c1e32a805f07e610f242ec82b10b9141e27b8506a60b116423b52db8b824b6a404c5c1078a210c42388db118a2024461817b0a4e1df2981c1af05e14c063cd863d0a8d4afe17892bf05e51f5e00088890fad49c62e09270a3e706cc8f952ff81fe049297ec05b024d384e1048e1290f7225443d484f819a1fce42787f290d320043f7482b91b621a2094c1b310550486094851d02414bee4178842a5f3200442352f78a3a146c183450f89f2143a925c4f924954bd644b92f3909a0f1a45ac8b711694bc629985450f2d1e4e3b386630f2546ce83b820923654bbe02b8452904b22dc41252ed82060c140fa8126a4a717049295251872203fc1e0925124d14a8e2e0829d01364a8c1e152eba4d6211218bc55d062d4b5696a877aa5d3171c08b815f03254b9e2a1854106314b9622d85a0a59f13e42dc92ce862f0494922877a862b0c542a28316a5834b043bb414381e2043c2b28142a5c716342c7837aa5c313dc3a28508a4e7171c93952df87060f0296ec56b257b043c19e92bca5b705ec96cd25107894b5e166833d05e54b5632f88c0a38b16f42aa85a9238947ee27c91fa907b234c41e482f91b6)) (q (ReplayFast.packedGroup 6 0x53d4128824b1d6553d6a6a905ca9e753cc82a824d1e0153ce128824b1d5153c685c8ecd04c640c2a77c2f729db035416c502ba9da40ac763824f1d4940ae12a902aa9db3c1482c824d217953aea75825104c640d2a75ced104963ab2a74c25522a5060e0c180870151539ea7394e9218a094478754e984a609a476454e7a28642d412a8efca9cb262c3278954a9c704c403954e1806a537e31481bea9bb0d8c863534d8a964d32a6dc2b506960f7aa6cc7f3112d535e26d85dca9ab3c2c12690c2a9a73a1c1258e82a9a34154780825921d940ae133902aa99f1a8411d54cd80ca0072a65c1f5203d4c362aa8651261a173a9d1c641274516c62d8855f0bc1532626684d714154e460af9390a54b065c95254c78aea1732a62c67d28bd530e2d385cca983169c26585cca693029c052801ca627155c269805d0ba24ac49bb524b8e62129439446e1807200f428840e58be61b8201fc023262a05fc2be814f029a00fc29480e507d24d22287c88910024c4a18bc5610a1e492c39f80db062d0c160d481ad06095206a40888ca97f0ddc1bd8163047952f62d485cc8af7203c436880d0b82027420a85290af61262a5dc55d024952e60ac816ea62715748d3931302490c5e3b18316a7234e440c754b78b1a163c1be51ada35a52dc0c988cb0b3a109425554b78a860454255845588c600720c8c561249505ce11e86a10d361cb2088c1110322063c08a845482d305a42c78172a96b1e8c3d954b38f5e024c9f154b18aae173aa57d10d01823c7aa56c59b09114efe0af818ea6cb16949b2534b8b4a152c9df415b82b64d2a088c111234152ae0a9816ca953129427853bf899a4efaa53c4b7294b11640dc54a3852e3b729b0c11526c152862a7855913f9527e63086cf16a54b563a292d4a8cb16cca32549d8d5a1ed2a4dc6ad0f461ed296ad2d50a09126e24d8180a93305640b653bb882a4eeaa4bc239291d525635a87b4a9271d8c5d0548fa91e5254a49909304c63b02a4ac24304b2095c76354938496093476e548fa91e40f475082512051523ea478e9f04ba40aaa48c24b049e43c2a47c247048a3a92a46c0d30235428687a8eeb04a24282593cb9f29162c9c1cd8a50a9170e7c1cc8a72a9131554a4453bb80ba4eeaa44c54f0aba2862a43c5ab0a1152162d28508a90728742ab8c76a903218c23b547f8496095c85152b3a5664662a3ec1030249370e6de87ab1b8551ee1f98506a8f31d8c5c752558ef649542e654778ec6278aa3ac763172d51ce3a293c0a8e3157444488010efa149c092546f86f6475c1bb546d800a08f2a35c4e30bc54a6e081929b283d51a62a794678e8a16b49e0431782060c5aa32c4e90bc5518e2b385e0a8c339a46ed80c11e65517e20e84e108a5517626b849ca8b70e540849459919a0f02a2bc071068a043c0a3540da81a173aa2ac52f0bb950d6a1a844aa8a70e8416692e2a8a30d0c3b49428a89f1d143bd544d8ada19e4225544ba4d6202aa24c00500e94aee1a192baa88f022400e54458542032aa21c2cd272150fe1d0943e8bdf17bc42854418d364872a1fc7690686505c1668799062a0bcc17880390c46083c0df543d8e3e177224dd3a1093550ee2c585dca5fb0cc497e54398e7e22248d3543789ba12b2a1ac037082150ce1f785a0a86318b43ad434186820ad41ef542fa66a49548d1542d80be032aa15c3f1091550a63dd927ca84f16942e654258e8a4e02a11c09b0195508602e864f2719500617b81bb2801507e1cf941d813605faa0dc6a5011e08f2a0cd02907b640e2a0bc5330a620e8492d5415873a05f2a09c06900de0072a08c66d0cee182aa07d23d05ed503692a91a6a817016c1989196a8130c541789407a4020ddaa02c0052801500e4028126a80316ec8fe53c7813a4f1c0dc53ff8cfe1e6a9fec179029605c29fdc58108ed4fe604e8178a7ef223c400888b105e040c092812701b6015c179822f0586070418253f5837e000c0ed51d980b647629f9c67b0f294fc6313840ca7df02749ba53cda79a05e29f6c0b102f94fae22f8490a7d34a742e753e7813a3cf29f2c41d095110de2db92a90a221cfc1f88436a7c715fc23b53e19112217c21b53af8d5a11ce9d78472a7bf167424753dd8ae219ec1ac879aa7b716942a584c507e622e29b2d3650a114f662078627091d4e8e02681dea36b1dd47f84761882a4e8a3afc4dd2369000600087610ebe1f729ebd27f0b994f5633a860aa7a7116c25853d18c5e10429e7c86d11214f362928498a7970e6c0a89344a793126c0dc8525278f16040bc53c5883a13c29e1c6950d814f0696a8508a77f4acc2e653bda6421eba9ddc0ff013a048c9dcc80127054ede2da816ea76b13849be53b389d616d42b385dea763105404e93b1270521d643a8508a763217c21d52b790be10e221ec43d0876140c95b53af8afe1eba9d6c2eb02d94dfe2ad873f0a2e0fc421e937f08714eae2cd8490a75300dc03a53a7808a01d29d2c0ff2747027446d53a190da203a9cfc64908754e762b080f924954e6e293877aa73315043cd5397806e12329cac76b05a21cf28cfc55f233d4e4e23086d909514e461bd83770f4e48c29c7c3750b411f6e27b8453089e104c1f887db0cbe14129c6d377248a4c229c5c15f03254e260198074a70f17f43ad53598f8646da089c11326b1) (ReplayFast.packedGroup 6 0x1b8c67c853b2a7233c41258ce68a7717143718cf92a7233a2140c3090b26164415c838b06fa551c65783392a6a54940d8853d0a7e0c6416895650a7632741408d371a1607f46a381ff1942350c92395548503164c2c8838b06fa55941408ca70092076c31f8cc506c22912662cd771b1207fc6894ca7998a092c65381fd1aed33166898cad86c22caa29dc3090b26164415c838b06fa5594aa38caf067254d4a92853d0a7e0c642c3853b195a0b841718cf9198a06fc3148b651b860f6c0b64cc5806a336c66a8cef041235dc1288cc499df326c1288ca699ab33541288d8899b732846a182091a6d32be2e3953f1b36522c1ce8b7286130c2415c8caf2a560f3c67f4caf8b8a171c6794309857254e41848caf050a34f4677952a861354e418482b92a7a3532657cd491b1e094466d4309857232bc69e83090b8a1c443714caf85720f44a954cad8c7e082c31193f48a77171432081db0dce000c6824309850a367215cc2b9195a33d4184953d0d3608ec2c894bf05aa08f400280190a7633ec1ed8cae99f755fc670453b8c5214ec65bc21d037d32b6aa28d992a8a36f4a9283091b421644aa2859304d209946568b651b860e1468e8cfb05c60dec5224cad995a0a341438cb71a3248046954da1aa8a0c246d0554585720f6cab04d9b8b8e54fc6a9d48b14c9341e170837a8573557418485930b22366c1bd82d51a0e1a6c11e80192a7a0ae438c8caf0a771a6c0d9853b0a7a480431486470c150ae6aae83090b22164c6cd837b1a0e54f434d823d00320b540d9853b0a7a0ae46578629043a182c90086469a0f32cc16d82e31aa6341a6cdd547047633346c1869b04d2366a66cc2390476001468243098b8e33641e783af2ac60c24aab9545056d0c2666c83cf2ac6171c1d792010612556c1774cd999b24804657558f813e2a5a6b0cce11b3209a46de4cd9ab1e341a659cd61199232cc1328cd8ab1f171c1e883af2ac6563c2e383b1067e555aac9d36305e136360da81b306fd351e6a38d3b049e36326a3c24b04ca351a44dc1a911351d2e399874aab2317ec11e43098b2616442e3830906f5563e2e187c4ab1b06cc11f86030039562e6c68d5704b6344a6a6cd991a9a094c6de4d058be606fa67fd52519c532be6578cff04c63412184c3090761562631f81d8ab0f1ccc165558587620deaac0d581197e332412b8cb2ab035604687825d1a25560e006823cab0309641318d56aa8b171caa2557f84c63472aaac63f0c3a5552691cd231ad555f60a89314aaf7170c3e2867b0f8d557e311955e9af335e4ab0555f844636d2aa7c53d0b8614b4aa74db5806a06fa6b0cd6104ce098c6c64d7f859a0ec26bcc3b52ab9358668982691a2d354e29e85c30a5a1f143e387230f31349e11487250581348e6bf82051b6934866918d531a4207cc6b04d239a4e348c0f78d789a4f07ac1028d26aaa3171caaf957b2aa22a12abdd55f16e917a62f482c8aaeb01240ee556b809201ca98cc0ff2631551e2e395472aea5536aa68b3a9a0319040ec4cf59b320f6c6824cef879e340264ec1e119de339c0ff81fd19ea55ac64e55358a7a14fca9a5579809a075aabacbaf2a8f551caba5577813a2cc2abacb2b0b8e0e4452a553f8b8e2954a9f8b18aae7164c2c8928aaae318fcaaa556f8092076aab6c04903ad55ae02495698c7e076a6e1cdc31b31559e521839f1595559655f9565073a2b3aab2c5c7148533e667c8ce9051a352267cc283050233e2916d22d2a81558e2e38369075d55862c9858702dd557e2e3954714aa0e5458c555d8b26161c0b8955b8b86171caacc0ef0349555e2c985910a7a14fc2e3837b06360ec2aaac1db0026182aaa9c0412a7555461cd8baeaa9f1e643e2554d873a2a12aa5c2ff038d55262e383aeaa8f171c1cb838f14e5549e02081ca996f549c65b554586760ec2aa1c6330cb55506021828b2a7533ce0578cf2aa57171ca9583b0aa7f0e6c595553d8b8a1c24371553b8c6e0722a95d52b075d54e62e285c714aa2c7e04e8b48948b17142e38a45013a2c7aa93c5c52a4d54de1a881a4aa4f1a84a93553586720c72372c0890dc92bc626084d715e154ce1738170aa63164c2c38170aa5f0bb40b8552b8b261644a95552d8f361e5c3319292a84f152ca13552b859a0dfaa94c4c10ba1549e32086e6aa4b17142e380aeaa47221c41055218c824852a8fc56b0bc154762b8879aaa370bc428682eeaa3318a436255178d3648c2a8ac19f02d14c1e04e84c1260e05f20dcc6cf097e06e260dcc1b189a132c2638c309837132c2688c1aaa271b6c21184a8880f16dc22d84dd0d76101c2445511814a471aa87c4450c4200dc20752878ada4a1aa86c1a12765542e2a984bb0b9952f62a994bcaa13154c2e855078a3214942e6927f02f54f862ac864f27c140f676e903d04ce43c233ac6750f310b1e39982c6aa0b1a6c31486c0aa0719443278adeaa0303c428854cb916a224270ac42b0d01380e70a81fb03de081c7014e15a99608040f48e14a9fb53f4a8090f6a997532c7035501a092098c77654ffa08e098c77554fda9fa417412c8f0aa9fb095c12e8eb2a9f753ec85d9057048643baa7dd4fb048a095c81954fba086092c84d54f9a9f2415c781825921dd53e6a7c8ee504ae3aaaa7cc26304ba410aa7bd4f720723b5c13190c2a9ef))) (q (q (ReplayFast.packedGroup 6 0x28061d28b7b186e50bc5004b7b8a0215542d38b7b0e8a2e62581cb031911503e07c85b9032e52aa7f6d5a7190d2c0e7f68b032696036c2aa80f914360ca408192b2a6970e9407c8b8a96073fb4ad6873f074a47ec50d8b8b06521cfc8fd81970b4e1dc426691d916060d2c3e08ff29fdb56b43a28fed01b6503c516832902064d2aa07c3a517313fb6ad68745074a065c5cc8a2d0652040c280873f0b4e119c26691d926962c14281834b281e3fb2ad6c3a52b4228b45cc91a7118e4a748cc53c588a24f1422749dd93ba303a287c5610a1d277642789dcab57231c94e957e869b067c077834c96f72e2c3308b7a909f03bca8a4779912e13344274469a4d6197c2d7854f0e8a141423487788cc313141f986610b99277655689dd191156a625684b1083a13d2ad3c0db01f251a463a55a580ba4dfaacdc3851ff927764ee8c950aaa16bc2e7888d0cbe566cad1c0db01f24b8463f559f8b5e15542e784f7269e1d14acf559b8672119cacd85b9254e1cfcad0c5af0aaa56762e78b4d11194a9eace92a6ab37566c63f540786720e8416683df062a501c177559f911a49ac44585c10b5e05443d1858508d311a43d74b4d899a52ca4eecc950b5e15542e7888f100213344ee80db01f2291450d8b8b158f0ca497f49dd899a16bc2aa85cf111e20045a6834b13ba2c1c8ec8a2e93bb277456380ff25f92d362d78b4d145e16e42aa85cf111e222423380ff17360ca48d3850f0e7e56762b09206969b16bc2aa85cf111602c4acd8b8b26ce2d32acdc4cd2b3316bc2aa85cf111a565e3a294b2ab2b01240ef54b3a4d6218c2d786b52965562e9058516aaff1334a615571835e0bbaab0c1512ac1559607f80db27f9558e11a8366aac3026c0be555da5fe556e95894b0aaaf028c3ef5555a9ca102aaa8c39507222dcaa0bd41714e5553e0a883832545521e1c19250a7db153ca4388ff10e6160c9f6554981260322975d2eb0f611f7e36795490fbe1bf2aa4c6cf2949366e2d783831b364bac1e1554780060014054526d8ace137c936554581360e5c96c817e901305441c888092a6154fe22c809d02f24e8424c552baa564452a9ecacf0126016c97e8869019954e61e292fb060554de1ca80ff065e4e048d388bf119202c4426817f01760f12a9ac38124a154c60a8839125b554ae7f285db22155446a888ffca7c715dc9f155259fb643dc2ed90ecaa23458c2ed9152a35f0e4407f957d235e1912a80c6b10d6a2f526cec5b50abe3672a79c55d065e1df298cc55d26314de68229379213953c63b18b74a9cb03dc0b454e387da13ec2a354d7a47a08c2a48ccf50aca4d5ca4854bf9dd6140c73e517b87e619548bd54a1836a06c418d513f8b3e05ba89ad0eb21ea140c7ce4fa1a27e3e842819134a82f0e44a0b4d2b88a61134487c62108211de627b85ab10b5146e3bc851b0efd23fe2a78d2a8e6f0bdc177873705b123f647e88ff00392436486890f0039526e0ac9276a92303c48fc548b8b72056407c816ca907159c26f85dea5ab16bc1f992d4a9031cfca22c5b52889513629785dea88b157c07c92a6a83f0aa41c083bea82f0e3453253f5836255c297ec55d25f94e062ae9380a6f7154c9bd538d8aba4e32951c39725454f5601994e2a69b16949a653bd8d3654629bcc24329214ddea449482a6cf0424a0f534f8a964d9a984c55d2611106e2ae937687d30fa420d4ca18c563282990c5b329ad4c5e2319510a4bf1574a50525d811208e2923c339282d47b62dd93789173152c2d288b895af068456b51a9902205f222ac4af095a109422a518d82a606540b645cb8b96134444888b50e01058616681bd037605827f5c0b10b821e8c93481510a421612701c19524bd33c6266847b19e2509a6e1c15f031536f602e94449b430fac2dc8d9d81f214426cdc3832935363e7f583b707723f626c4d0cf221609148a94d838a620c6a6bbc96712d61ac44cc4d65a64214224b3c6b50d5e259a6b0c681113a46326a6c0ef24b933d62dc8cf49a930fac1f793169a8f0fcc35a8f169a8753ac8154d3d8f52168269bc54d0ab225fa695c745195d348e07781689a331b7c2584d17843606fa689c99b19df1b3c490489da9ca26220fcce0319de227481281f91c35343e1f583ed0ade1142685d4f329e1341615a83e499ff026c73741b7836e40ac13294ea99f70dbc2d04cf98ade0fac1f6867d235133d62b2950099e7169c25b84592902509a678c865112133be7018e352086079c83b4ce987d60fb4a264ce7843a4afa66dc57109f60fb43b4810f0a8d33564b9896107e6261a666c32f2975058618a81cf03a20584662d1d306f532be2d693bd0a11329e27091ec9943143420747b78cd64f523d8c7b10aee1eda64ec6af0df92b5e2da951e948b15549a7453b85025602184d58b0612095c1328d648613343c12f8d1685730a04ac085c30b8e0c24ab095372a620b8429d85930b2214f429f837f2a920c64aa882b88a770bb41848a45115614ea522c53d0b220b84176873d061206f40d785930b8e0dec29d869b02520064305955703a20ec229dcd612af6553a184c58706120b9c2c98170861335e4140853b061206fa29dc6290c5a188caa78dc31a462b5a184c0392a610ae66c18d3d04a23332140c5c50b26164415c830907160df4aa38caf2a6a549414082b50416) (ReplayFast.packedGroup 6 0x4d9c5a5450f93ba00fc2878991146a036c511c4cd148a03e451049919322288c5d0855501b64664447880125fe0cc418f888d0cbe169c1d080f9059a0ddc0d98b0d190a26940b085090e7e0bc2511c9910aaa036c8cc888d0cbe169c9708a2301f22e3a511d199111a197c2aa85a701b64b840ac80ff111e2004091805725fe0cc418f83a101f20b341bd83a1059a0ddc0d98315130e2bf40b082b503a20bc4118861f23a526464c885a7099a2dea4c8d199111a197c2aa85a701b64b8444580b101f22f2cabe839d16a5143e5148c8f007e277407c8a2302b203fc06d85af0aba143c5cb89951322502c63d82cd07420cc43a2837b062a2c0443a87a50f4e074415a816100ae017430582310cee30ca511cc8f01f2288aa05d26118f5143e18f833928ea51cc5c4441b8a1e2f4201fc03f08362aa2903c3991499106e20d803f1452481c64753fb8b724c6e8fd958aa40f042496a931b16020d2c8cb880d240d4c6e2ae876300b64c6c9c0942518661cfc8fd8c7aa69702c49b353118c4a1d6a96ac39f16b5481e9b38b5aa32f0ca43b188891062469c181873f05860bca7f6d0c32146095c81c4c0d90024bf25c8c3cb1ffd106e01f841b1551296e2dc85a0883700fc20d8a28947b026c5ad441b807e106c6474753839e007220dc03f08362f4446188cf01621d4a461c5af1185288e2e08bd102a21e8c63d846910161d4eabe850f873a2d6a20dc03f184a2e5a13bc5b90a1d00fe13b89dd147a00fc2aa841b135e169c26285cd136e1d8c4d7888f11121d4c446846729661cfc3a289b30b72481a3a9c31f0696288a20dd199111e22248d3873f2612192440083290ec6155420d8a5b2626016c51d403f807e3fb22dec5b90a2d0c16615931b15f900fe8cc888f1112469c984873f065204242aa888f1002049c3b185bd007e13dc3a28529085a30f201fc5550ec60ca43248a5b0212223c400812725fe222c4178305016216f4233803f17220e7c2dc851724160bd41618753157d28f613b89dd181a28f42aa85a7099a17344db888d29661cfc3a291fb136528f62aa8a3d2b564c248d386490e7e040c19487630aaa169c26691992816296c5204a3d8aaa169ca06810306521d8c2aa85a70e7e1d148fd84cd2332502c51e82b5069619f49fb4c0d981a3fb62aa85a7099a173444580b118eb4d9c4eb4c0da332223c4449309234e1cfc8fd85550ec60ca4324873f14b6223c4008b910e8a042497e8b0c94b70ad452d4b918aaa0ca4447880125fe106c3b18109111620bc18280b10b7a00fc1cf8b5294b70d2c9fb4a23a622269a21ec05d185109de21e89b913ba10f451182770b72119c52d8339240e1cfc5c84a5b8b7215542d38a5b099a01742e6888d111e217c400937f2966298a511c27723f61cfc5118b91984a29cc55887a31721288e39f8a63099a4664a59888c91871e8c7f6443d93ba09dc21e8a23118630942aa85a7099a17345fec88b01622f7a461d199099a223423385b90672481c39f8c250b4e230a249c5310925288e2aa85a7099a173444580b10b72278c07f93fd01362c6221ec27723f61cfc21e8c250aaa169c2e7888b0162288c5efc9f117fa0e744eb411382aa044a511c5a70aaa173c266888d184a230ea598b7a887b09dc8fd85a70aaa173c446873f169a2e8213bc8c3154609dc4618a8b087a26e2461c2771446169c5c78c25185613144614a2384ee288c5ef4b8baafa2e2a5efcc0d17be10f461e4c0da6f6567c5dc4a23984a2dfc4f1843d80ba10f213bc27714452e461c291c484ef309413b8b91099a31d25c8c4cd0672309460685550b4e173444580b1232e05445c8838b262a2ff25c8c3dd05260ad42aa85a70b9a223c4008b9117bd465e4478801111602c44f880ff25fa2b3c15a83dd07162e2a13bc277099a309463acc7515453fb61c2949498eb169c461ca211796230c5a94277899a09da612c3a1160509de13b8c0d8b4e15542e78b99911a565c558427784ee2e625fec9f12ac2275a5efc9f12b3e28d25ccc5a70aaa173c44b87f313ae024c04d8297019109de2d385550b9e223c400827705260f3c15a8b03172303fc2d3953d11864bf455f4b8b82fe026c59542778b4e15542e7888d10c6222c05883392b3209dc5c583df22ae44341c5825d04be4fec98a4b8b8b4e0f4c5818b7b97ba230c5b2427789c2169c2aa85cf112e1fcc445882b016209da581c159059a4b8c0b8427781fe31cc049809d278e05fc064827716c9288e2668a23171d11de35a809308ed288eacc8ba094030b8c88e49f781fe50724eec9dd109e303a4eec9dd1402300c4fb8a2317be017421e8bfd01f2169c5ef8555098a1734447880110be223402e843d17fa16e49bf94b3181910f62aa85a7098a1734447880110be19841f9843d08721dd42929196944727745008c030b4e15542e7888d0cbe288c06d80f917fa4b846064a2393ba2804601855516062ff48fd873f14463032581c9dd140230344ee8a010e8a56846014a238b4e5672500c3a5160628045118b91185a15741948b7b074a2e443b18fec96f70e945c88763032e054c64392d516f631d2500cc251716280407c8b98984b2e2c500934a971728045c5819702a605b42dc8b9994364c4c6124b8b832e0e940a98b8b16f716e40b64a018aaa169c1d28b7b140219843a293131459)) (q (ReplayFast.packedGroup 6 0x69419d8fe901430e1ca9a8bce8003323c2d7946b065e03fc2ae8b5b1326263c6478b0118f60a643a2926101ba037c96d83c50b06053c4218845108e02c432f926b111205fc28287af0ef6146c05086130d560002468c8450b062342acac0ff290e54c45ac829915fd35fe1bf8d7f06f9555e2ce8170aaab1d648fc5545807e3022a9ec5830d6a2342a6bc397072a2c52213c4270c8d520e14e9544a8d70e5c5ad53d182ae16829e0c59f02e14b5696a839707222c8a96acba9073a2cca92cd3570ea614428f0c1df084619042584d3d8c0e180c1f78d3c9a3317dc2ff8680984b17fc1f6860307de3462582c54f27812bde258870f0955272696a8b96918b043c18e44698b8205443d184688d130114054403f909e00fa310c05f138500fe01f953d184a28d434488c5052616d40d186210ace520c2ef84b316ca31cc35895568c43119caaa8c850c4230f2344c8c50b6a068c57b86890ace177c58682b10ca2016caca8fe28d131ba423387710d12555464289c918792bde46285b503462c14a41817518e62bdc04e80af1e65402e221844129ad402601e93d0960b0d2c2338231187a32141f98fdf15ef0a845b249c98c9e0fcc804462187e61ba423386c30d62402a118c40b0812482c01b86210461231657b88c50b6a068c51687bf27660ad42f18a03139201ec392865500be398a462c0ff15ee0a4c2da81a328d6567463e8b0500b64bf440191e10fe2231461b85672906177c63584b324b156760d1959ca8d72bdc15a8c9495ef2bdc2da81a3145a287c3df93b328d6178c5018a150966116404e8415093221ac42f88c523ca2722acfd59f00b63802acfd5a115c92bde57b834b2b3d568602e8e00ab3f068c64a959d961a1efc9d9805b00f6380257bc1a32b3a325458687bf15ed567664a87bf23c9566ea0d85a0ab33112434454efa9de0bc2acac4491be54a9e2dc80f9254d54f6a9e8c24ab17075c0ec80510c85558607c8168881b110c8e8840caa7b03e43fe447b8d620ab40498ee688eb11d42ba847aaa072f441cd8b96a6571ac4156913b1fe20f6c8724c25807e323a5ccc64f23090b7e2988533063500fe16f8b99184a4cac2da81a3297200fca8186ad03461d14acd8bcaa6572e643a28c2518f52e6616f8c252656068c01f86ad1732540c80b517b8a9e4b825ccc03f0dd2119c3b88b99271a0bb48bd85b5034652e2a61c329171d45ee35681a3047645ea995c2df2656309401f86ad298654f48ca8f2722c20f6c12e9112aa7b0b7ca81c03f0dd2119c36154c38d5a1ba4233877117320bb43e091631e52098c835532b85be00fc35686e908ce530c99587710dd21f02a61cc2505be00fc35686e908ce530a8bdcffd1f66350e1258fd0984b03e416f4add8d361af201fcd4301f200fc18f80db06723092182c69b047d0bae02e805b15b900fe1da8175007e068c3df93b301f2350c1a582eb203a0ce43a28a2128f203fc1824d4381b603e48bd8a2f076a05d401f81a305d6350ca04953d184950261d092c7059a50228bdc2eb076a05d401f85b503461efc2f183e50e3e1c94a81917b0eea45743d5918ea2f71ad48ca42eb81f2036c175917aaa7b0ca45cd4c25984a51a463f540d8a6214cc18c517b876a05d401f85b5034652e46a1c6b5281a23fc63f47538a6614c418d94a10ea50bae3b880f905d60bb49c684670f3a0ed40ba803f0b6a068c3df93b30bc617841f282b50e3e1c946a192472a0654f451089cb22f62812a9ec32906622b2aa81c6b52275350e11d86b51a8551d6210806908a151ce04e8498a8970114039542594420fcc50249dd93ba3fc29c6c5f31f2718043ad4c258ec62e6a16fc7fd05bd2bde1988ff293bb3e4c08f8dfe85bf0b7c4ee83b502ea119c28786ad2896309457b83d9271a4cae361919495ef30941da81750a1e1ab416f89dd08ce509499582f70d86465489d87450eea28648c78331043a2bda995c6c3055a4452612d44b076a05d428786ad05be27742338771173230941ec834b2656463c3288b00984b1dc416f846713ba2e641da81750a1e1ab4a12913b28e63094a3a54738ee2119c5cc873f28e55316115959504614e361a5874514322bdc19c865100b64e345c454c38ee22e64a0e901897332e6498842df8ffa0b7aa5dc0ff27f122562d7847b112a1ebaa06c7a317ad0b7e2dc89dd076a05d4233850f0d5a5094a5d86c322c60b7ca4c83d5222a4c6c12b906a85bf0ed40ba850f0d5a509423389dd29761b0c8b1877120320f2c8bb833906960b7c8fd95030d12463a16fc73f05be5034891531b8b720ba498d54bba84a0ed40ba850f0d5a16e44ee8467254e1cfc361913b28e6501ca3aca2906522e5aa39c6ad0b5e51cc20d9176a8e70e2ca39815117a151cea3988cf0f5e1e8c5e8547381624c54514544b88ce50941da81750a1e1ab44ee86c3203150964ee941d8ee21f02a06c35f13d62db4566805b2701502ea2587ae973317d430086bc96f70e144f549dd876a05d4374803f0ffb068c0b4403f807e143c55487fd13ba26da511c42108a5277607c8aa3099a2e648cc49918ac253123fec0db01f22774551450f807e036c28787fd1322288c51a4a45896e530a511c0db1322288a4eec4cd14892646084919906524ac4a5d47fd807e143c6478a2902121d8c06d832928d203e4a5d87fd0162) (q (ReplayFast.packedGroup 6 0x40742da93ad82b24eb2408c04d015105ee408817aab7f1554a1255bd8b5a45eaad8c3fd19e9567636385b109d21f0aacbcc1d2632310aaa7c5350b4155162d6928caa130cbc928544d8b66136ca2692d2a92b0acc04e91a8a8470a74a11549182b2168295bc84b253a495e269950890674adc44743038ec604241818833253a495ca4852d98782211c96c88cc917f2d2c45f88c701624a74a48d19d0af2173aa12c5a90b9d49562d4855524a92c5e1cb8395162d4fb604e85590ec60e54084857b02fd4c6607f9318a73714749cd53e3872e2ca29a9c6b501264f8c8f1533b8b92000296cc51d2b392786192832f13c14b5619682af078946e625b9352807f1554192945a8003000401f91278342348a51ec351055e2c32328c3f30ca128462da81a1293519462a785ab0a0900feaa28a1117a200fc5cb83252a9d00fe328800108ce043c01f833d237100fe3288c3314222f4401f92d52a8a00042338c7b0b560fcc51e873f01de0cf417b920b224e0cb43ba8b0105520e048a5821d21d5449e1c09126947b05442ac850510e602c451e817ca44f0fcc5c451b981e24742508d545284a19446199545000200fc23387712676489c18f832d16024fb407782cd18f60bbc1f9920b0f8a46e464748099dda38e405a8f708ca35514a489495000215bc96c873f292255145e880ef067a48f417b8b01055e0cb45088809013a192432891f718ce329c64452d9a922551496c9495a92a2f445cb954fa4de323aa4ac325172d5246aa29491284b2e5c19281092849524600092d926771cfc96bc0ef25ad4b66aa28001244e0cb496c8b00a44f55149138c8e8edb1db499d5425a9062d6aa05c29d055e2aea8e8c5b90aca52448e88144a7db16e42b280f12922474495152d981de48f2204c62708114a8e0878345028948f60878071068a47328f1c5af070e52528dcc387229d11ce087833d0289000601f84730001274604d809d13a1366e22c809d2b6128460a8839125b205f23f6c7ed02f927564f0810929062752432c56709be17723f6c09b13a911ce23984791469148695189d488e711e4aa785212a9e502c23c85b50fda11cc43248678ca2146a432ca1113e2288450b8a2f02b2027435695bb256a4fb2239c7ed08e6159c2da877109be1f0c2ee485ba3c61dea3f6d54f281611e442d8a21142e027425c80930552565c3f6485b88e6553ca0585af08f2119c43289f12b76216c18f8325065a159c4f189cb059a19f46538867247a18ac178485b8b5e159c510854f1b360f1442288470cbe2224282885b0a35366e14e89d694230e4428f8a110566366a352c6a508c921960a88391251a233c05888651fd521e614e89cc90ef474c2d0486588ae46e40be485b87e21924653447388f2553c50284730a431d14510447389921ad492f85af14425094282887910ee219446a84728a3f027422c85af0b8205441c887a302fa147c405852110b55676444939aaa9f502c23c954f2b3a27c2addc39713ad553eaa789d6ab732134adbc2a9078536761f88d9cab6b027406455b1897212629f7c4c908b24fbaa05c47913f5489e15492268fb736446b3825f1b7111e63ed8479065e03fca4185b5055256ac06d8ccd1002211c1e3838716c94bae5d08745171d489e1c386b525d60f1a8c1c3ed244d21f60ac947a8fbf024c15480cc8fb721f43ed85b50dd2159c3b887c31826177435684df17f2027459d84cf05421f7a43ac39f16751f6e43e84792b620cc418f8329281630042d5856701fe15742e08467181e304c56c84eb0e8a19f4ad980db10ea015c3ed945f089e1dcc5fc879d0972460aad9c5b52b5705640b8540b8ace03fc27c944501f2368439f8b75059a0bbc0d7817518262b6459d85af02c2026cad5838b02fe1ad43cf940aab6311e4ad88c0102b216d460992b524c156c6ace8478ab5f2dd49b38b3aab3b0564ace547b81f205c243ec47902b216d4ace887d256b036c0b8487d81fe15745f18c010b5651ec43e87e12569567607c959cab5b0cec3bb55ab82b216d42e195a7ab3635faacec5b502e1565620a93a4a86b017459e486789be10742b3943524d920c619780ff106111e643384792aab0cbca9ec0ff29062d92433c86708f120c63b1839510624f0642383c4a633017404e841527721912922c77f248a191244ac3971655219e197948710c303fca418b2a88f3304c23c88669007049c98c88611005219e5d78c0108d2202ca9e957c8a3f170428f4479a88a36741f8873f0abe16d423c47ed8fda032223cc6b50b5e03fc3b893c10f5e024c46788d7112a02c443384b3099212e423c85dd0b02115c3e18179012a2f8c9da8bf88a3f116404e84b92a7e05e428f885b101554f61ce8b3aa37302548dc54d7848641729e0c7a3175d1f4e3e987f701c1494e192946896971d8c192877a800300045144831865e222440088312612469c666864506060c1c39980d116952d56155829516a92d2e165920311352c8e07c9554853316349e040a185460f1a000d545065e03fc01f8175000202840d2948b0532263c58a8b4b13271d14a9b498f865e1aae07f94828533520c5ac40a1aa8a0004a6b832f01fe028492883c124a62f3c42285792a790006aa2832f007e05d43b881a50532522c3e28ff30676000214cd545065e03fc01f82992b2a520c591429982ea) (ReplayFast.packedGroup 6 0x4f2c567532ba69e222a656d5cd01260334656811f11564caaae6cb43282a2efaad2cacf282a2afa9a7c0b10e0357445ee43e9833e0fa426b864a87d315543809425111e200442f8889111602c41f484d7269e469c5b9941516314d3e2dd87452b9603e40c895cc87d315543809425111e217c444888b01621dc42e487c10672135cae983df0526569496095d507d2571c0c88bb9282a2cf21f4c555284a223c42f84d711124b0444888b5112e1fcc400888d0cbe222c2d484f725c24d3c06f83e9019a047c77d55d58aaa5094446865f111602c42d480db01f24b84ae355a586721554a12888b2ba60f7c07f888f10024bf442f80b10b761cfc3a295c701f2064495495a505ee14c4299831d04162b92ae9c38b17151c06ae4864d833e28d2325c55517fa17421f4c3f1016203fc2dd84670b8205c40a595cf02f21a9c04e8099016a1c04093864b0c9a1dcc1fb887f10a60fa2656c0c9019a026c08f912f195a42ca5c5c0b101fe2e2aae7c5bb2b9d5746a0a8b64ab9f167424855cdab4a2ee49e58b7eab93466cae4888aab972e3c9e58bcaab9302c4ae4815117b9572607f817901362d92ae3cb53282a2f2aa15c5bb01b650ac28355c58cb60fdcae0c85311454ad62dd8555284a223432f85a9256a4b82acfc45d04794f1e26093c6ab3b16e443e530d86624c32089c0eb0225565e19c92a6a583017496053c981361b3c9e45565aaca048aabec6af2abb0ab4380555781f256928d8d1b102e150560a89414aaab116c26c93e4aa7b017406554c7901e02c4436888b298e1262a9bc5c52a264b129f1cb432696222a412c59b091e139c2cf859b27c605c2148c17d0522209440755358982169c2e6888b016220aca2c5531880e21daa85c4dd08b6544c2e2841d27264b1435d83ff0ebd4b1630591d32589526e2bc85cca8b3116404e93cca89f16eca2754578b7612cc26084d318e630f422d944f87fa122aa0ac09b282914262dd85050a120fc406d9421aaae122a622c5d10996283462285a5296120ce25d88332a15507e19e80ef027d4fb63138410a7d3093c7e35343a6863fca4edc325065e276a9f1c491194300ec65053d987021dfa9d7c89307854eb626885d0a6873f9c1de8ffea6772104410531987222b3a96ed3e910954b6e084839502fd0ede1db83bb1fb54b666c78ff4a59706d40d98376a56f105425a8438a4e3189c35f52518bf61afa922d245118d493e46b9245a53a56fa8d8c5bb0b3a4d0c8e44bb78b3a05ba302c6050d7d2d1e07f91b102f128f61c287b493c3182c3a89394906316a49384521896e2e921d6c5a92ab9050e2a7944e820f16bc9d74085810a0ed40ba810706ba05440a18ba1075a0c949278831147a14824ead3d90915050e0a1808525ba1486aaa8a34820f050c0428521064a27544f0810716e12756290832f0286021496e8a3490630e5408492da8a43050c5a38521020e15ac2e4808516e216d400085df177a12cc27284db176e4fb45e145219062148404295c301b627542ae92ff1002211c4f7c2a9078920c60428b7113de0424a4182a910612d1e0a1808525ba54f451a4143810a323c04283b50ee205d40a187c517420e541d89004962f21349654521810a2c5a0a1c555010a0ed43b881750a420cf43e28ff3065a2c340a1835d07220ebc8024143a8ae30f45ee8143190a169496b83030e7e198462d4a03813a2d1a290c085076a1dc429087c5146a0cbc07f948b1fe6321419d932f00b62c323f6c32f24891486290808514060cbc4f78a1f02a20e448d1888b01621fb2501c521010a280c1c881512a6a287c2d28893283d280e2aa80851405148607c80850a424944197838113dd49462908555010a0e0450152458722155407f957d235e54c4058888b018e1742501c9ef01fe4f8c46692cb165114860428a03065e27bc0a885209407155404292450aaa02141c8925125b20f0439f91fb256e280a922c9ef01fe4f8ca2c48bf8b5a1df63a2928c8597233c2aa9425112e21344478889111620bc0588763064a0b2a181c5bb29350b2e1ca8109060622fc8ce83070efa0f140bf8741029a010c31a81ef04e60b2c90181c8a2f70a740654fef89a603327f5c38705520f1a042c0850ee223d41da87c4919f1554a128897109a2234935888b107616a40a883910706233a4c9c64f0b521abc15585ca91eb0e1c7ff48f38d5e315207ac0f502d102166918084919f1e8c1b383c30fa709243da477f85660f0a1fac5b309d2177a083c5b5293504161c395b6810b4cec991899309d21b1c92f9319010a0cbc07f948717962ee42d68745248a2b3c02e95370c8a2dcc3ff87e10676197c4648fef0a0a10bc3bf4085a4be23d44798a21140a27c42d6874502a20e4494688cf11ae02c47f5887b24d205f4042917b0a0a041408383f50fa54c6699d85b329714bce1c382a925e5491619780610caa49124c9d33b0b664c8c1da87712b3a1f0c2f184b309b6264c9d6832f290e2ee498c8bc4a75b28bc50b91a913e1264e92f9597065e3fccacf833b132650843a293ad203950865c794211855264e63f89931735567e03d959eab2f05d450b809d015e3d1a8d4c09d056605441c8838323514cee1da87712676283c1979487177e57043e19597188e498406d95c38b6a5262acbc6c70966138c2759596ab8316c47f98c470e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x225c426833d188a0e5c96a810f119e2efc567887d247a4dec8e88bca988b233c59542cb961a0b2c2aa9425112e2134581838b02090b2e5868555284a2234935886305962e142669352961b304c2aa8b0d111622340588c450162515c5d74c45ab5e4b5c39f8b4d17dd2c36a1285cf0b4e2fb24c9d42523462f22466c45f0121219e1c0857e8e0313eca19465584a2428a2bfc2950785134615480c8886f04c4117432d886e4d3c62288cd0afe15544af888f1112222c05880ef195a195438088cf161a0cb44c984d0865b0cb443351c5a346174426b8c7c8aff10dc9a78c45119a15fc39f92d70aaa257c44580b1161a1c022bfc437188a4d3c2aa895f111602c465687010aaa257c446926b0cbe222c2dd88cf17964cc41f88387238a1ec42bf86a70ebe54c2586c8cf0e8a2f2a4afd4252346321243ec87d247a13444678b0c90fb30f44678bb88f5f50c417744d1977248f4567443981de56aa21bd34f188a10dc2aa843909a250949d68c9489a34b3c39f8cf507e2223c2688c95119e143c5eb44d189a24f8232acbd7119e325221cd5b10b7630f4467887d177110de2aa8437284a1eba21bcc45269e03c4ad892cf0e7e33d41f588cd12be18ac2dd850f086e54c422d84dd2a26123c35c833d0ea250dc3054437911e217c67a83f101e215942dd85550976105421b84390caa015c0b892a302964c649835531978a233c63954c9867a0bba4afc5bb0aaa30f44af9425119e222c5dc81590eb2308c2bf8c74a9871cfca42545381362cb28e6c491091a116c2794c458aaa473462281072986514a21bc85f1112159421b54c3911602c4a2bd4151675514e9a780ef0b76041cad58baea86f06d4ab851cd919a4d3c19e810f01de044c2dd810702e2055ca1b8be300da4732a27c067239950de5f1894d129e4734033801ca7b30aac1e253cd89ae17429a7c1070b9205d40d2533581fe333242ac7f710a94cc62d28504a65713fc27e82d8a5d70e449ec52e588b6553c25852e1857a446251ec7a30d5e28f295ac3870d5e458a953c3812b6d27be26095b4919b4a9c2aa92b5174204241928395119a27ba95ac10718254a9e08392a7256a4b0616588cf16e54ad62aa9425111602c495a93cb175d4ad62aa9425111602c45b3941516214a9e0ba85c9020e0694656c0ef104931d61c391c4988b134c2e8464d8cfa112a287c0f9104909de22d9436820f09dc2e4819f076a05d408386e90a1e1934507475989f2171422d84dd2a2654c2326c55504ee067c51a9425111a197c2d4864d0eb1306e2e292e48aff130404e882b0162160c2bf93cc8c9b067c32688258b7656aa3acc55517fa5092234d12f2276094c859427781fe17240cf83b502ea041c374850f0aaa1d642348b8518b64c4c194942f284a307413b8c4688d31d6407f81070aaa16ec23494251116223444780b10cbe217c40092fd104a56ac0ba83b32b4a0ad41a583df18362cac9b38b72981b171422d84dd2a261d7c35d86b9258920962d4855501b603e41d692e1298511a63ac855508d21eba3acc0ff0b92067c1da8175020e1ba428785550672209462d896f12e616a4a12888b111a223c058865f1002573497e815928a60b341d0957315de0dec18a81d102c2166c3d392c505e20bbc3ac80db25c2311a412c33901fe041c2aa85bb181a0e8441285a9284a2234447865f10024bf418b95ab01b603e49708afc862f0b341bb81b302b20dec18b801923ad209616683770366269418b8824981b16ec07f81070aaa30342d494251116223444780b12ba6197c42f880125fa56941a08c1b1656026c0bc814b02e2036c07c92e11795306e07f8151282a05e404a809d1692116c8df84dd15ee2cf4256841309a60174382843907e21d7a606c55526561eba412c5550f5e2c34606888e8f5f468c2e8945719090c5e166831502b20dec2dd816103a20bc48e98625104909de13b888e820f067c0838a2f0b92067c1da8175020e143c3d78c5517364c4c1948c39062e31fc8d1888b01624d9c5b047af820e1ebc2aa9425111a197c44580b10ee217243e085a916c250545eb95a3280d1ebe0838c948c97116c26c944e87d3134c02e9330820f067c2aa87710b92041c1f4864b0b5250943e0888b111a02c432f87af171731d44f147afa80e193606d80f925c22882325c64d07d3041c1f48b8b0c9656742aa9425111e222444687af234e2d345c24b8b87d2041c2dd864b10fa2e2a5c7d1570f56461a5c5c555284a223c44481590f5e469c95a8b8e8f5f1554a128745111602c4975936716a5192e26b85550ba20fa4234c88b01622e8421ed36716c90fa60838159033e15543b885c90742514c166924706721f041bd8377062a4b9ca0383df0f3e166c3d2920101b603e4178873f0eb61894315861f09220fa42d49425111a197c93592e10f5e1ab462343e981fe1724622888f1002048c02b845118364d3421e410787d2067c08394c90c95041e1f4855501fe5724a12888b111a223c058886324d6222442f88011716135c97e934f069611a4ae592a701f21cfc8d392c116fe2e1492683f1020d11a699a8b8508d22dca5c5c5552b9250943b885c90f820fa426b8b8b2b2e1cfc446888b016252ccae64b8b86721554a12888b2ba6135c44b87f3111a197c05885a92b8e4b841ef8293016232b45c5534f9596) (ReplayFast.packedGroup 6 0x1eec18b89e7013a13040578f8a862f02c407f831726ce2caa18bc557111e2004446865f062e0c7c1ab8343024e016c56043178ada19e43dd94290f2a15043b4873f08960c5c5b544079436037c20391a324ae2eca203c0df13e2037c0ba85c9034a0a3c20384dd08b616ec2ab80ff0f762ee4269805d07d2143c72f831f012a01ec255867b143f14bc9cc4407880e106250dc513051d27962b187bb09ce19e41fe8191089e112c2a0804b0f360d5c9ea49e1a4ae17442ab89e4883320ac05889f1177256545e244078982134c5d8428f8596101c50d828f13c2222ca58841894370b2c06f8407143631c432589e11116106492b919b1869278616580df13c1101e06f82cb080e0a3c4f0888b234652c450e49e181622f6ca0a8b62880f0b2c06f8a1f0c9628ac0ba85c9034a101c2dd859f28f5101e20384f908b61374a8985bb18360594245848f07d61ae419c943713c128ae5ed8a2b0162222c92b8c3a94574f2c5cf4a1f81be0b2c6388a1b898228c444580b117b602740a8817901fe28ca4acc09d01362d1228cc09d098225642e885790aea14640be93a128e526064c095b118bd27be20a94c693b32134082443d911602c421e4981a4ae30824bec4dd09152566260849d26a2222a48fc7210e2a123248ec8430209037e65680de91cf0e541cb8b1891b7468c445888389824d4243ac87516e92096260809d0aa622c420a888b298e20ac46d47b79162130461142d785ae1eda411c67b0f351f5e1308ea48b034ac409141b9905602c405181790b0206e23bfc7a50f4e1edc8e987670f311d861f783eb09211d6673980c11ecd1d1e1c3877e829b0cfc0a64743a53a5092366c5570646516a18bc3f126610a3e2d485a51901070602d8760829f49fc8cd414d8ed20bc43ca87970c4614cc2b6831b25da4b0a06fc3170d9a05d42e481a507420564166837b0f4e165c19c92e7062a55cc92382cb029e222c44b80b110561fcc06f8a330ed2151c08c89d711ee28bc04d874309ae0a849e480cb03b6272c50b805f0c82555450240df912e1fcc4478801111a197c445882b104602c40ba85c9034a0e84166837704660ce418a81c102b20dec2cb92e72ae64b2c92385bb059603fc2ab80df051e1da428985470232053441281db01b603dc2ff863f0c82048c707879900b602248e1873f0eb22bf20a6c1750b9206941d09573248e0ce416692e702b20dec2cb87690a8e04643d387430032266c05484d7029a30944bb428f8136324c26b82a1279236f41478c7118761b24aaa40df8aae0e840ac82cd06f6165c19c92e706ee0c54ab992cb248e037c3b485130a8e04643a3882503b6036c07b85ff0c7e19040918e0f0f32016c04491c30e7e2ae43accaf126991d1e1d08159059a0dec3d383390e860064a374743859a0c540e892cb02c24a4c17840df87420b341bb8339062a17243e0940707be036c07c9201169e530c178405980b2037c09146cd862e0b2c0a7888b01622e2c1658317029e222c05886cd09ae1b2a366c55701fe0b2c18b814f1116223c40080b10e8e016c3668abf26ce2b2a366c2cb062e053c447880111164c6407f855701621b2c3a3805d0b7605344459319016216ec36689d926ce2cf42b6867f237e107426c809508a6015c28746cd96fe2e1c3ac856d0cfe107426c92ee829b03fc289888b105602c49e4891d16ca2d4c48f82ad02991b2e5b093671735053e8d1814f0832144c4ac84d71435106651884d71455053e2ab919b284a47142898c90829b152c44b87f3111a197c445882b016202749e388db0d9a1b2c4f780cb02f21064010814f029a56ac3eb80db0e8652123b0c327024d1d6607f888f10021d1e2dd812301b656aa3a1c7430e8e220a287c0ff111e200444580b12ac90d0604e8340862f0c5c3b043418aae03fc4478801111602c402d9564862f05d42e481a50742491c19c82cd062a05641bd87a70f4a0d0416583170eb10d0619c87bb0ed24aec1a0879b0eaa4fd218bc3a1059a0ce40ac837b0b360b2c2878317104a28cc06d888f1002223432f82cb01fe155c091805d00b62c2457d8ae10b52139ca154761859605d42e481a502b216ec3b091a30eb21eec1a7851312b212cc2608c6108b648f49b48b1313024b044734959a346174424e85570b52287a3acd1a302b216ec51884b30982134c983845b26d21d644be939d12b11d66a858759184d1d860ba85c9034a05642dd82cb1116225c3f993190f760d3c289876108b613749b4923d1626004400b800901524ed44ea523d8f4e1b6491e5369802600641f680a909552c4ea899537252619bc3ca476182ea17240d280af0ec213045c389d981624d9c5a447618f7620ac05889d902124d9c5a4809d0ec23e2c2738b3c93b31eec4ec838b25462e1c149809d13de3e2c7c082690e3e3e3a4ecc0b126a22c4c4fb89d8a6a320ac058809d02fe05f42929350a6334c645cf534f81fe05fa98cc0b126ce2d8a983cc6f14264b062ab94249463174424e85570b5228c2951c7bb069e0f7a91ec5c508b61374aa792d2a3a3135c94085d0988b520c5a14b678a5614b4acd4b0d81ee05c2165c107059617240ba9558865b0e745b342cb865a041c2e48175034a2c341658b6501360a742aa8c5b119f169c26685cf112e1fccaa4487d8b4e4da4a0a42cb961a0b2c9608555284a)) (q (ReplayFast.packedGroup 6 0x43e62d78476a05343e487e86eb21f52c6e12a9028962317c4928449f9636291c1cd8b1088cb1a7424f8464a5b31c9c15e52c982b20dc4acd527b874e49ea91fc5b523bd1a0e34286830ed248fa8d2d2c9234a45443759152a59345548ad86f722bd4aae00382d8a54f459c3ba915ca04707f40f89022a5131b649f2449b882a12f404e849aa4ff061c05752798de60ef432c8337027b20dc452412f827a04bc2a34137826e00cc112944aa4e316d49524cc587420d3c94b8769059a491c95d879b0eaa056431f8cc4a45b0e8c0cb83e08e871d0c46b5225842a55a28e7c7bf28c947163d183852ac546fe96e83c287830e0c1c783c0a3270684042504da6de182a822c19924e540f63b49278a057014c0ed45e18b6a06642f04bb58b52155c96e8bb4853f0a7c1c783c28607037c1814e738ad64d526e0c10b1b7b03bc1aa92889b1f0b2c0424d7d874e0632092c103065204926a1d16320ba093c8614d058d76182a419c553082a20ca4fec7550c3a1e521dbd2d91b1e0edc7f446218c7e4852175c2eb0c4227f2656cd431ff9320600181be98c348b40d34c29801a001403b4c2781723a22610cfe71e8e02dc74d4bfd801a00140394bdfa05653ac13482531d3d2f0630a81a68bd70bf42f54bb58646194a5d9c32328f92ec62b385dc973f156c9644b8b82a6064a070c0d101c12d1658993c509e92c667268433229d2c4e2b6856909e90ac615782b11669003e00780150159209e37986f923250326a6c80c88bd7206c41395270bd60b2257ecdb31afa1dd46e04af1a2221dd488c4ac195824444378910c95831bd43799184947b184c44d83f710a62072518c225027201ca515c04500ea22c600280ac8faf22c43eb4a1b8a3a149421d4161874205824f7c1eb2a95279e2e381530e0127962aa85d08ef71574197877a93c315a44d1c5b50bb9268634d869706f9260625484ad084a02a24afd1f3001a076a49bc04304e6072249ad03b209a07bc81048b1916224d412b82591e0924d64588ee704c640f2458c26504ce096c76e47d791621f5c750826920791f5e12f87d691634114756825d20b122be351823a912b13546de483589a654f23dbc4cd27ae4d9a3d7c1992765172e44585ca8f4316d40d185e08dff06648d046d78042183c23886a988660fda348c3571a09194e1c692de8b830acc97a945c8a331ebc179417d82a20e440be40598a3201640cf925723462f8cad88c008a33222c0588519282a01640cf8b3a8a33037c02c819f175d026628c91a300b202642608981234613042d487b72b62318228cc09900b2130428c85c10c970e4444b884d254d170644b884d01be02642608059033e170228cc19f17f113de1c885848133016427b8519284e3184ad88c730132308a28cc0df00b2067c27b8519112e213432592a717f1192e44b884d01be01640cf84f70b8314645e180df00b2067c0828ba48a332f141c88bf889ef01640cf84f70b82509c32585190722144c600464b8b82509c27b80df0a262f2a2e5c17f02fa1474a4d45c180b2067c44580b126a21704a0a83911675170606f8059033e222c9a88895175d15ee157942c8a1f16a424e44f780b2037c1658bdb0a1e130427b450f859631c227bc2cb033e13dc287857a8b0b4d442bdc88b0a31143e9a884f78722304220bc11d00b1101e008801701510ffeaa894168683152c9984317861e0da48e79225047d0a3ea1b940082c306bc0b041b9897a15ea0bcc22125d90376938848a813316a445840978aa6134c04e89ee80b3037c14780590a2628845fe91a280b30a3c18b81b900b2054407f8513012e466c44580b102f2027404a91bf282a2d2204bcc7f2346222c0588179012a02748df8c6c80b3037c02c8a0517fa495a02cc2cb02ea17240d2828f062e06e41ff8513080e054407f85570ba2222c05881790132025c04e93cb282a224445a888f1002217c1da8341024e048c27b8c3d1346268464280590b4a03743e687d1106a22bc19a82b10ca610ec37f85cb082e1aa436b44f7862e06e41ff84070aae1744446926b083316a451e44078aae0ffc2e8888b016250545b043ff89ae134c61c4341a82a50d20dcc317051e037c2dd83ff13e22f5c07f85572336135c445888d0162197c1a08bcb0b4a06e45e2845b237e1364a15809527f906e644580ff03722caa1a0c88f1002222c41580b10aae03fc2b680df0b76192c1fe8191178a036c9d283410246104c56780570cfe11421ffc31701be16ec2e083ff13c2222c4478891100222d450d89f1126e24d45e58bd71772106407f855709ee169402e849500b2048c06d80dd0a1e025c04c809b0fa222bc5ee82ad0d5e3274aae86330dae1e843488171029616121ffc4d709a62ed218bc28f02ea17240d283171116468c1ff89e512be155c51043ff862e222c92b91a3051e144c4fe8557284a30a218bc28f02ea17240d280df0162286c18b941527960ffca288b1887ff0ffc8d1925718550ffe9e5941502a21eec447885f17be03fc2ab83ff02f2116c26e809509562cf458c852f0a82104c269805d06864e7c3cd43ffa82a054407f8b1f02f10c5e50d828f02ea17240d280df080e139c33c8ce90ada0c5c22d9513237e5554653945f0db20ffc200944b0d120d5c00b92ab28510c5e18b91a313d22f042ab9528862f139c0ba85c9034a) (q (ReplayFast.packedGroup 6 0x49be05b8f80956b00e40df47b58f6a3a52458c0b71b8d217600188b0893310541f98459256e217424c49cf939e26ec02e8ab4939f016c02f89cea49b4c0c95f5245835218dc3ee4d01a11234048b251fb820601742ad832323e34eb4093440188a6113c2009182a3df079487148238ed20d1c41150178ed219ec1a3879a904715a43dc88228afb042c9b74529867250220dcc1b90a5215f49fc4895813a12f420a80ff27722e7a09fd01726e604fa0c0c0ff013622540c048838ab601749d845cb836206bc1154097813a025c44185ca9c1338b470b81e31c1132dea7682d905ee001c65b4ce799ce0bc244ad1ef11291ede2d387b68d53009c35451df8026006c08d94e283f741f40fd9072a3b3408c70c51b581de50da80bc03b0815070608181c09ff7065c1f14ff389c24f927e7c61f0eb617f43434fc7899a47625a3c05b02a22d1a360d2b11765195e309842f0de20fdcae0865683131a5438486c0810f06240438fc3930202ba7d5c4ab0dcd380e31a81f3008609f40e44df1823e008c0314d7d8c66196c450881b04fe226a68bc63503ea196ca9191f0999b1c9c3e54cad910e196a2f5c0d10bd53116020863503ea072a322c6a70ed900c61fd80310a061912581c225056d2bbe10a92c294570344ac347e990b21fa403147e580c61f943f48853110e0fdc358865a8edb1db47468e8704a63a5a50dcfab1f66094c7d74971995a09949f4496f8e32490a4b6c635039123ce6f882511bed235601a8d1690f700dc9f8485590aa3eac1318fc690ab09441268fae900b0b9c0b4480384321e523e6c0f927f51ed67e782511ff51ece80b91b520251db63b68fd104a23ff23b6c26904aa3f1a3aed01d202a1dd47f9474b8e961d7412e82471f8d1d7674682451d0d1d2e7e18e8904a23f6a329c6010d89191642a80e68b6310ac03a45758a0600c4068874a8a9f03fc2ae832f0c9e135402e88028a4705246bf4505844a01ea1e0c05d065e135432783c5108e217c40080fd94362e7a03fcc5b00fe03f4623407f878201fc62781a1010a2a4c0a9927480ff363c549850500fe348c5074505832a0f0603f8a0e81fb01fc507854f0e8a03f462791a3111a223c93588892a8a2d2c5df8b851afa363c54940fd80fe283c0d08085152615ac0778a110782380a03fc771076a0cbc2ae80fd188e1d142d694571526148c5df83c12a8a01fc46b88d5189e201443d8889286a14149cd851b183a10cc32240fd876a03f42ba832f033231145494575823a1dc41da8085152615d4a1a86c70b6230743e184e30e4e0174a409381170a045c8ed8b4314560a746f94575876a03f2291cbef0a46283c2ba819901fb313c07e95be8aeb148c507855d065e522c9398c47170a1d143b191a728ce231c06d929d2b8656fc627452382be06546be8a1124ea2e146278c470ec60c949228142820347dc28a40fd911e200407e80db01f2148c62340fd81fa2e14447880110be22245f7832f0aea194c62381010b72307402e84d3173e4dfc9cd40fd911e20044448bef0aba2d2c5d993130e7e036c60e91fb01fa311a2bacbef0b9204742ba4653911e20045f78889065e1dc403f833b15de4bf4293814318b5148e5f7855d065e1dc499a8bb302422a4c5c2805b00fe0cec577410181f2223c4448bef0b920cbc08e91fb249a1cfc31591a70ef62e143ae8523020215d654981a5010904062dc856109f2225c426888d24d6222c415897312de171c0a981170ca61db499481931886025426084990aea115c2d091d3177e4a3462d407f98b201fc5c280fda85e316a03fcc5917de468c44b884d111e2004446865f0b4a0cbc2aa897312da25bc4b881130f66036c07b8ccd261e51c428380fd020219241f8802708661aa460e88510f9a016c329807f15de00743bb853128e91ece446926b18b22fbc62d87452a8a2efc1d38b028ca70e2ca1983c487832efc62d831f0ca6313c1e08a93290e49bc507833d1709194e18f83830b5a1e8c8d19283111a0e349358b850f660cfc3a28c5887830c7c3298b85067e31643a283c12a89194e3d183830b5a194c422926b0f661ed43a285b5033231648ef88f28783236442683c11685515e1978c4581fe3112a1ac5670f5e1f0c2f05433853a2d0aa18c3812ac539ce0d08e72a7ff15b43b4834727fd50b67dc8fad03ce37ca0b5d38902d550ae9b08546a82f05441c1817aa80f03c42b2814488eb024c35a847488ef116423b41478fe621341e280cb063e015c0a3518d8b7203c48c65401864a194a9fed1db0026006405653658e8a4d929c7c373271d4be697c8120a7c30abc06553d78ae20d540a253cb89923a4a9e4c4b928b14f1e0358144a78b032424e53c1812a02dc0c9838b07853fbe02e8fee9b8306546e053b381f247e29a9c88d10c613349359352a75b20049e040a1865602829d2c5cf2b72225a993c51d2849471699391c4a74315b422944a5894a1b8a9cfc5bb176e12429cecacf073a290a9ccd4b729714dee0da81b106291aa630986a8a6df06548ed41c98392548c32c50c9a19210cc713534d85960002998d165218609fc84452e58b8a16ec972531980e2051a93cc20524f1219e1c78866a61f4c3c2e75307a3ea1a6c920823ea5df0d4c9f952ed853a2d72605c00118154b7615482a5055a2b4a928ce89016a37ca87ec60105b1) (ReplayFast.packedGroup 6 0x6450d80ab12ee13042e4800b003617fc0a38ce31e7a336c0ef8f31012e1514490828911fa070c47c83591a1e3cd427982ff11da0ec479c428992ee248449584c1073e161204bc9771436051c0098019015617fc6718cdb03be3cc42b886030dce538c7a18cef11f6130414489111336025c25f896091f723ec48b84c11e8e1e1479a82ff0b09051e04e81468d1702b46e1464d91ee267c481864d0ab2004c00c896103ba1564326868b1226495a345c64d12121a2a489c9131256223c4008103173e0c8c4a749138f760d3c9164903933e193425f89031213172430185f7032e1f1c35f899b1212458c4d28387129d242635789a49207193425f868b8b76279c2ac801900261a2c46fc3a3118302b49df468b8bee180c35f85c90f8e4064322837106ea4e42326c013003202ac4bb84c10b92002c32680750d16230427993e71221230626088c1013a376c02e89609183241402e8dfd1c021eec3938903055237ca345c68b0ab119362ac864d0d17037c488464d8c06156425f85bb02b2004c00c80ab12ee0fac00585f71222027435f8f4102da3cdc12f82651e663cbc17681bf05ce23549ad455980fa24e225fc4e719d10d9e02d93e083f3006400981dd815a4ba203ec36700fa267a0bec74512f101f603e836706ba25dc0be8559097e19342da87bf0346178c25986070bee46a43ad818b24be17fc00988c107ca05a41a582e70d0e0ce434581dd03f123062da87bf0346178c0058603003217dc15a871f047e06fc0db41f98016004c03a82f503f2036c48993bb11bd19364ca817d0ab225dc4d295bf1116230447b44bf933625dc326817d0ab223dc25f89e5111623060588d788c9b26541b391a90c0e17dc3ad87ed0c991fc6474874511e11fb64c3874513491d764bd8745133101e68d486070bee1d6c0d185b507d6002c009900d28c634643ae9015069601e470082eb08661df63a2895c8c9b01f40d189770c0617fc36e8d132035174604e8f448ab3213c03e417d922201f41ae897709f6006400985c702a60e940cb8a1b02fa02b48ed85331b4234f42dd89a50a3f24ac4ca88f712e6261c3b18329096e1d1492a44f7a172426412b903082fb49c403e4147813e23ea03ec51f129e25dc03e899b013a05f4058884325d501f61b3807d028e2444a1a899487830c941e241478a3e0f0403e894f12ee15642aa84c10ba2225c4cd82b3028e13dc488455991ee0f044a7832f0a3e266c4a783c10aaa25dc25f85d1112e2134490838f2521147e1e0807d129e25dc2ac864d19f2155426085d1112e245428f884d25aa051c1c889108c9b23dc3268977129e0f042ac81530b8e155426085d1111a49ac1ae84fb134a34f42d4877d0b72261a326c94f078215643f689108ab3156403e818b1329156603e950d1329147e157891483170fac00583ed0026159c32684eb2865051e0a9810b031a06540c5838b012a051a25dc909093700044b2438d89e6275203ec4bb0a3e253c03e838d07830d9c4cf438d933606649f488c112c224ac47b82b3071a0f0203ec51f13360d9c4cf8911129e147c1b38d1912ee25842ac807d12ee006400980ab11ee193c0d0809d1e7d01f603e880f0fe203fc0a88391097a017404e849b235e4ec406586f3132d147e4a784bb0a3e2582485c4b5082a2f7a28fc5b512ee10541b3835d0016180c303801b0032004c3d489e728ce147ca38945d070625aca2d890c8a3f25a44ce851f121551c62da860706ba180c3d489e712221724000808503422392a33c5b507d60fbc274848aa8bb5424488545b896a2f7a25dc4bb12c1249e1f585bd124d12ee4ca89770976154c4a785d1112e21344338920a8b31c9c38e93faa8af430c87b824922c516f607c85bca8630e3ca18543380e611325a3c55d06622d1aa0bc5611b414ff63a28940a353157c6d0464d87d60fb42b384eb0c992f7e0a880ff2a7d19862a58660907b23c402e895c86cf20f41b3897711ee2654260835d0c06181c2898987284e222c05887a9134a2f7c4b985bb13ce24446bcc15129752f7e2609427111a218c2d28476836f06dc5ef4a1b821600640098a1a86cf0d9c427894e9a1f01c433f8d0e91db1eec9ee483d86ce168e933894e86cf26941b393fd1222168c4bb883d070605441c8851f11ca4f6ca4a88ec907b0d9c9fe891112ee2b5c8d4880b8f72266a1b3c36713291f4e2e384fb0b6a054c69e4367a7fa50cc4d2891106ce04246bc892a86cf16a41c187a3072205449349417101620f493587d306cd50ce2d188f6a7fb168c6e088f6a7d3045c9fe4bb589d633a22d1c9a50b462ed29edc5690f724ae25dac91101fe0e440a89487282e20c4191832b132a24ac48a882310670acc4cd45a38c0e0d7430189a50f520e0c4bb89e70b4616d42dc85bb132a261c4b98bb512564fa42b6943312c2335494193db023e20caa19c38f12414dbe4ca892b022e4dbaa04c0b51c994fee1f583ef0b761222380c5c30b6a0564380536f8ed24dba460c19b02164ff20a1c1430e8a230493595449af335e466d53f98b8e057c380536f8b8615a4a714a1b815a4dba4b8c97114354fa63b485c7022e538a9dcc5970b22151a064c0c90b994eb65ad838f17a14e061418b2aa6ff0e445eb53358b661772441c0ff11054b0e3b487c8a57f4844950528d830e1a22939c5bb02dd)))) (q (q (ReplayFast.packedGroup 6 0xc6c48488109247056408781870b1a059c1bf80890fa620446c18144923702240544523879e061c1d8833b056d021e0c3927f079e244c39287230e1a171404385b5075e17740ac852b0a5e12a42cd84630a45021e0c383cf010e162c1d784390349021e0c383cf034a021c21c83ae810f49fc0c389130e1a1c944c08089079e021c2c689179afe0eba48ac5bb091d244e1e782bc9223473427a4909801a005c00c91fc92071da41d848fb86e233ea47cd4bf1dc123b604d8a0291d301e4472c4e30b6a4daa328c7450ca1237e00c801301521a9243fc095171520ce41989470542246a412c7132951127e1ff849e9017009c51e43e98ab60fa2092c55d024905de2d781768fa7022494645758c3215d20c5c55b03151df62d38fc68e030e8c7fd46918f761a42330c5a70cc114a600c85288dbb1184944451f87de147a352cc2500f1023e04786a48d17352403c45e1a42a17ec91845d78206465a147c33b051d07569bd81d48ba3155c95945858b4e33c22acd00b046114a600b94048a3f4da403c44bf8aae4bfa24dc0f9263511de0a89415073a47121d6c2b302f60f0c28e91d086b305442d48383275d07ee2dd85b9082107b6a1681ed03f63ea20f6c1ed03d638220fdc1f71f75078e0f181fb236608141018e1a83f7078c70b9073040e41f20f1c1e303f607b40f78e3c83f7078c71681f521c5078e0f581f303e238d20eec1e303ba24d40f581f32085078e0f181fb03ee07fc83b41e3a042407c102902483bb078c0f491ee822306cc0028019011204420bed00f08e2401a0bbc4b908ed041e3b487c081573adc774828b1cdd028e5418a7b0e8a2a0204bc541274101f60be898c80f305dc2ac807d02ea025c4bb8019002601e442780a3015626542dd8555020e526406d81dd26ca0d64a4588e886b356fc44788010b76041ca4c80db0aaa4d943b886070bee4d8c1d68125063e249c96383a107c251643e041dd8aaa1dc4478809d0982062c79e8f4712ba139c3e040a38ab201f404b81dd020e522c30380970ee217dc3ad807d03ba041c0ba89770032004c05585d100fa213c0098175003202ac30380970ee217dc3ad81dd020e15542ac897707d614a40518a45111e20041ac898311e224a404e8ac70a063cea1acc097109e01e403e81dd0ab2181c3b885f70eb6041c294851f12ed077603c807d0936025a03cc559142201f404b85c9000201f40ba80970ee2156430385ff0bee46a43ad81a30b6a14a43b785c323be159c2a4949901b625dc03c88e512a2062e25e93ba80f305d43b886070bfe17dc8d4875b034616d4294876f0b86477c1f583ef0c06473c35f84890bae01e480e417780fa05d404b877112ee181c00c85f7002605dc0ee894b128a46a43ad89410e8a0004055893d013a3e443e184e91ce63e240c584bd127507760bb899502ee01f404b8001232646a403e8175012e25dc00c8013015623dc19780850c0e1dc42fb875b07d6002c1f68013013a22544b987ed12c20aa47bb856709ca11345188f6e82ef025c3b885c900fa05d44bb801900260b2c055809d0f8a3d1a03ec91100fa05dc0ee87d312610a2627d8d3c83bb07740bb899483bb244400c801303ba2444144809706b214cc0cc85b51b42526406d89a5125623dc3b1832928d2261a1acc911033212fc4884177922205dc50d809700fa16141ac88e1125a0e9498989228b471d8c081887e8a2f0b8417185168b0b0d6404b807d11c224cca0b892f074a50bc4914177922215640bb80971b4215841f58cf50032004c05692e911ee2584989892a82ef05dc04b894f0fda26949fc879f18ea025a0bbc5bb129e25cc4bb80970aaa291444788890032004c3f68b4b03ba24aa059c77d12a5028e4b5892511ca50bc4b14097812e05dc48840978146253c4cf9267012d028e4cf80970b86028c66d817712ee180c00c85f7002602cc37480ab013a130c4d2858512e61af43568f851f1e176c7a0458591ee002c00985b30b0a13944b0807500ba376c2ed8dec8b0b0fac1f786030bee1afc24440b38b86336c47b899b176a208c4b0891506562252051c92b1242004c2ff81df003205dc0598395076a25dc30180a30b0a0ea411f8f551eba09fc3738f828b0b25dc0518395076a004c2ff81df003205dc05980970c061b9c1d88f831eaa09fc38091d71eb9025e04b899482ef025c0bb899483f3024c78e4177833205dc04b899f00fa07e449c936f134a1a2c47b8323020616d49fc879f070e0acc1e38845108e49ac4008b9f12c24c8c4b985af293907e62b4880b0bc105de4cf85a3012e25140cb809700fa237c4984147840a07fc7034097812e267c4bb81f9028e269448885a9098225cc49086dd0b0a0e7c495945112c2154c41281772a691b76260894f072e16120a3c5c909e2004c00c80ab12ee180c2ff86dd028e13046898f8683f3267c04b89a500fa24e40fc85c909e225dc26088ed11be1f1c80848df8032004c46f48ed832e253c2fb860303f21af42e484f1076a25cc3e3933713351a2e08584bf8032004c34541f9897e253c4bb807d127216a4260849d03f2223c40083eb07da25cc50d88f70aae24ac08183231f8e2e7c093891512c2015c33d88c18ada1142326c29d07264a6225fc55906b3006400983a3032e230204bc99f0ab2193404b80df0513286c48840978026) (ReplayFast.packedGroup 6 0x3c84832826322b134ce0d191ce9a633c2c8b18255218534be2ab930e99f7163c1bf44f789ee33ec12b82591e1133eea7f90f489ef416c823825d1d61090e27b8cfb0496090a67dccfb20a9347e12590969a3338bc1258e1e9a2714bc29886469a1339f46e6811f1db52bc657890e68cab327c87b86551dd933f68758ee104a2425a64fcc9f2186097476b4cfb89ee09148204243a172090c8764cf99fda33e4a6b90f699f351fc122904899e30fb41f784a900f133be6778cf11db6097c77c4cf184d209748724cefa1c23bd4130912c94db540c52f920714d933a635086e699c712a466dd385283612aa664d46d037d32ee77e8edf04ae3a9a65cc0ff265d106e20d8aa8995f42846578f09048e4302657c25d048a3b5264fc247048a3c2a489c9131aae32fc1288d309227244c69d825d1975244e1238245199124264848c9f195e091c4894caf993e42f412e8ed0993f097c13082491d8d31d63228ff08a4719147e8449f8a46127a62cc45b2a252c6e3b492f10639127e24f8c5904ce2c6a62ccea1049e3b02612c76906392f7ea578e5e8a7b14f418c4bb5a5ce12c25cfc293018e02ec3ac4b098be24e1a57dc15906f928ee02e8a3a95cf133c5734ae989ae13345744ae1a73a2afa52cd567157d273616e8168938f0434a27473d85aa1cf24dec5b70ac64a7a04bd4290cf2025a2ebc18d1399050608581950281127e291937887ff0a741c99538824b20042eb80db0249058e11e941b0476058c2d0432d87fe127c1968399073e299a196c32d14b10c864e389bd06560c844ef4ad586a24f1a1fbc617005a0fda561c0890159271e56189bf137a271a561cae115860ca456a4ae1864626f45644ac78e1a1c4c2294a81967a0e5c5454a5b8c522354241920923ee08742294a458ac6103a51ec5630a8d05f60be8e9294374ddca44854b0aa2289221fc43f0ae528468a3911d06ca430a030c061265d280e0cd951e8393010c31a8273039127be9d19088850b09f4142908681bb037436144a389b64cb2043c4a3010e36a233ac3530ce9071e13a81c693cb110c9b9497b84c2362a4bcc25d1b2925de6d68db90eea35ea492c2751249258e3d58db089f706cc27e84fb0d3618a4305493583de24d24a9c837103d09c613889ee92731a549b844a388da128a49bc6330c2208143ba921a924b07ac17e81c78c6e071a48bc6e90d8515d62ba8d2f1a72097465c4575922e34242cc85892a5e15d448b8d0909f214d42958d4b124e24940f0820b0432087468f8d351a8218443ba89372012482422984831a7235141348cb8926f350431a8c9f0082245c6848d3f08661974450881b03960bf41708d32924b245c68480391a96327c29a85370a5647dc17381bf1a7e34d43118d410f3211443ba8209124915d62ba8d35122e342410d85370a5624e41768d4b11aa557c2f886291a821e6469c8d450eea1eac49b8b08927333f42ba8d35122e342410d84f90a6e14ac46a955f23ee17c43168d411a7e352c3cc85030eea2bec49bc1f32ade347a2bac9171a12086c1748d4b05ce33f446a91f70c520b6c69f8d451a7234cc3d58574926b18d449b4933806e4fb2498c42b00f524be30e87170d09202e219880a925b1624295871d2879249e2cc858902e124962198ae0924708a415b49179972098c69c46d58c6e550499d86d49227091478249099212244c76082531db9244e134825521252426773909d04a243c2291c52304b2098412390348a47148c75682431da1148e124825b1d3d129e4948bee868b1544657430b8e4e13d2043c4711b45005e1e781870762021c0c38311079e49fc18585230bb6244c38e8711068a166c1b895131302005c8e982b7037a06da1a2c08702b2244c3888345030e49fc1e784a71afe506c25445d98be217cc36f4523810e061c1e781a50f8a15c41a480ef021e0d140c38908894711bc6d24345810e0f3c2da87c7030e0f3c2c7858d0b16021c93f87270e22260404489168627134c26b8c18810f061c1e783b124fe148c04383cf125d04be27c8a5a810f021c0c383cf034a148c93f84a30b8a0c341a28133245204bc2c48926810f0f3c0c38523010e069408783af02b249fc25085c512461684295892c810f0f3c04382b68617061c1e783ae810f061c1e780870432082c18585310a660c6c1b683ae8617021c10c81870a4649fc2c683cf057a138c0d2810f06150c46009801901510c2e49681a4810f49fc29184a3010e24c42ec830b045a0c4418993b88bb3061c291858d079e14c429985d9034a0d1409a8925075d24c629181872a8e0f3c93f8045126204ec0c3927f079e551c2918045126204c40878a310b1a2422498c1a509be01d2497c4e30579248e166892286170c2c18693b8924f061c1e783b124fe148c27181a5021e0ebc25085c5056e0d1448481590a5614c449285a09023133c26b8c168a47061c28f83cf24fe0ebc1d88523124e06942da85dd0a5e14c429994a1059a0c6c4088089011638a425495210c82082c8e982f10c4a06da492d54706da2492495c92b1e3245e4237917e924f061c1e783b1075e0b3449344a78b8a14d425385a0924f061c1e783af0762148c4938923021e24b60778908925724ac8c3846d1e5124ae23584711e3d24a603f8c589213551c0a289090d11249e491810f030e551c2988135124b)) (q (ReplayFast.packedGroup 6 0x9f6118827d16b615f47c08a3b151227cc8ab871322ca0a2c8448213150d2a2603d8a879c9a292605a8f0a94773e0404f8c671f0213844ffd15713e702e478549bf80f627144ff8e4c8d5b2c648ae4505a29e3ea4785427d846209f4263c1991ffd09f635682310a0a09f46018b55137d09f64f99157098e10742828a3b275a451c7ff81871f0246ec255846123ea2d6c36f90c30c8209f2263c4c7183d242e282890a898f131c4084a3b899e2f9a4f9c4f50a0a365448581171a7627cc3b48b13265127ce48589f316aa43dc15f8a29191a0cbc19d912e93e72ccc15089bf857a43da485c3ab0732451a356c4f122ae1ab462484b918c51ab62789157099e407a282c1971ffd0e665e88b9707322d6a118c6ad04623fec2da8ad7259a408417c8505104601ec7268f4100f639347c18a048a0b3fec8108505137e242a494c001125126fe1d7914720560e5c0008b62921716d49668ad71216208c03d8a891c9a27cc02f89be921716d49668ad713ea2fa45f58bab17c2242c26484e322ad14162da8ad70a0926be51d89af00be269a282d2cd150a0ebc8a38a931492138c2824a49a59a2a0426491568a0b02bc7c091cb0a0a208c03d8e4d1477016c51d4505815e3e048e58a95065e44bc282809f14920174726807b044a43dc525c0b71e1514160578f812396292c543829d00ba43dc2828e4c951b2a3404d9576951b29e404f8a4692172fac5f0890b17e92a2603d8ad11c99297e6278001191915665c08001172509b65f38001180908c6356826d0ab2499c20d9147076651441a1912f1ffe067c6d483cf1eba3fd433d856322ba08c48a78a5f1682305c04d8b191c123e0252fcc7b07e630ca2acd267151a106c8a383b328a20d0c544912f1ffe067c6d483cf1eba13247fa91570ac6156452f426da0362aa47ff826d19193d7603d8e4d04062714770c05d15bd27fe02f89fe94bf3b8454d4a3f947e016c7268a3f14be2934ab6931c985f312c63b83f3185d302e0a88f5c97d300045f74b2f98162fa24fccb2f00022cda4fac9f5000227e213ec27d211127be80a8a0884df0934785426da69a313a135c26b04da09bc4f7501f89e230fc2619156983f13d460b84d522ad13be60f84ef22ad1ab680f86aca06301ec812c0c11c991ab635686c322c51ab635690250dab2ab49bf8c0e8d5b0ebc8a390310d5a1b5454146ad8d5a2a4a818d02b0d5a1b54609502b97de0e445df5025875e451a810c3af065a451a80fca2d2037068c7ff4a2d8d8628b48b14c87a3ea4862516ca2d190e1ac46265017834a3ffa80ac00114493fee1d78ffaa02317d430086bea01b1a8c3d4500b8c8a3ff27d7c2591f5d32b67fe8cad1f5d36c677a904b04ce44b2516c6af0d6a3122329c5f50ca5282e6d88a2d0d6a282a6d8c6af0d6228325c8c6b51e510f368058db1079a2e42805cfe9225e0f4c89250078f7e4ae258fc09b163d3fee20d914695a3017402d8ad09b6336c48a34ff58f76405a7f6c3d707aa3ffa7ecc7bf2599116604f84589fa3438412c904a9f8f51ac55449efa2ca27bc7c044379c5e02d47b2415d82ba064a099c133086d3e160028f849f774aa49054fa988e2458a7c8c29d15793e26159829d16c13e1e922882090db066c2b5886c9f0b117c4ea4a03a8221394a09840090db16cc1fa87c31405203e436880e9f07017402f89ca86b30e441ac44658b2a11920b0c33b02c1115667884548ceb1d5433a4321876a0c821fbc47107ed1cf63d2873c92731c1449c4529801a14a236ec4e10db93dde31992789afb07d46be44658b1611922d1c55d0b4517ae0f885ea910712f444148b1a8c2494405d88b0860f0acc18341d183a20c5236acb65071e2f7224bc49705161b52436c86d08b13dbe05b8dec92b3256454aca51013e2a5225ac2cd2649116622c84b49b070fb41f78d829ebb0e440bd41198232073c18d4f558b3e4e527a2c05b1be912d625a93749e8729941c98a549e83016c02e8ae510462dfa093c05b0656049a79fd1d32099127625b849d294d3cee5eb8b2b0d9e2f1279cc769067e1e62798d2fb25ed12769e7849c9e5f12ac03c41c58d5a07122a6d2110d7d12662a684b509313b861f9914e9dab0a745ab4ed1872e0a548df4eb1a55a54b242dc85b063932b61338e8c994f0e4c2bf4bb38cf215b46534ad590b60c6a527c5b3094528ae26d92d290b7151c321902a905f0acc97646fd8be219cca62465781e62b52265cc9f21ed0ffe3198656860f0a7452741c589961bf20e0c29d0aba0cbc1c981030ec647ec1e283ff10b6210c423882f1112200418394f3176607040e28611195a28aa756c05d097a032a656ccad10591dae3b583189d4f0a5c1528ab89d433bb473c80bf1e3d3a7e35a86b118f938f6a4f8c7e9c5b56a427848599dea0f6478543f990b20fe270dc59b0b3a0dea70bc6f121dd3826aa393a69b5336a487b83cf228d36a61e98da89a8315546a04ddb871e15fa4c3c58d0b36122a4c2c987130a00726e1c0c11fb136c61ec8ff49b530f6c8744d058d7234126d1c6230c5a1e626c1c4b100f1355e02681829a974bf4293930c9a93151429983530cf61e626a2d0f707b23f6a6a0d3cd25024f6269fc5b50332178a69ec2b325e934ee0ca8ffe812f139c04b4d398d622bb269acd351a72415c1348eaa9a7309941338f029a6b) (q (ReplayFast.packedGroup 6 0x3c2c7268021004a189c0df87cd0416086413543f7804a3c2c82e8e4d049a430ca8b8343816a3e02012c273229e020c78580250886455c13682870c5e2352136d16304da3c2a012d1631e163934012835684d703e41359089225e0b8c7d287f50bd64472012c273229e3c2c041826d0c5e00f40fd9009035e39341f5842b004a17246ca8d990542455c220915d0c1e29247c0882522ca1bac16b90c31afa422402680f923f90b5e044814885430a84785426b8a02126c07c912f04d63e92139cf0b060e09cc87b82610686458a139c30705ae09cc8b183bf8c522352139c30705ae086c0418f0b04e60efc8ab8449088e457412a88d5218618b4591920122ce311c84485031f4a0b9c897879503e64a9c57543bf84aa235486185f3246202e47c043079e164174183825921ed0c1e785826d22c6417412690c32a2e3e0405c830685af3c2c72682d706af030487b42d79e160d5c16b83be86af0d5c7268f0b010610ac8b1861707ee215c45382552186480484483bf085a45740fa8635016a196c7c086eb270a4592216c725079b087415d43bf84f239321abce4d1e1609b48b180c3060f455c16bc71f0d85020e04182d7060e0d0e31484cb0d361b12183c08329f90b5e785808322c6098487b4287818a43da13ed0f7204a3c2a041c08305ae21ec8a780831e160a1c16b871f22ae09f438c915d0e12009421780b909823e0460a9517060e430c126905c85af0a1c0418f0b004a17248b182d722ae1c4c276826d060f086c01a807b00ee012c02284b10b1616740b7813102e10b5e13e802509a63072143c0831e1600942e484f522ae09f418940839e163934143808322c61c7c13c40838dd2393401285c90186455c392871322ca020c24a84ec810745747268083229e482c136c26720b9020e34786330dae214444286d08103020c040826d21850a860618e4c850f393478580250b9213d413c427d88de11b48b1887b229d09ce237847122ae110c8a7426b823e039a0f5c2ff268d009601281eb0b6a09cc966827d21ee2b5c1354285a1ee458c1308f0a84fb406c15b42798186455a139c2bb21ee406c96e426ba0623c2a118c0c11e1507ae012823103d6131c2da826b04e6479414384e30bba14bc9c982790d8a18a4a7e4279a8ae336c396427384fa09ae2da92cd098e0ad41428fff04d609e48b1871f0bba14c429982730676496a13cc279051b430c12a8f0a84f336546cc814901123c2c7c0826704f20d5a142c5b5259a131c0ac8fff04d6451c14291630e3e1c644d086c522ae45743138a81085e453a142d14715023c2c1338279a0ba482c146426b8b6a4b343748d951b32005c9648f81218609ac8b1871f13fd09ae127905d04360874105920b1c9a45748448b190c1e345a0f5c025068647941a190f7004a131c2da826b10ca02bc7c08a8d060e07ac9ff8929105d07ae26385b510ca02bc7c081eb151909ae1a190f7106608c401284c70b6a05646ca8d9909de09ac1e6827925960a841df85690ed20d1c3cb879b0c3e19ac8e985a106f6118416b427989de20cc26385b502b236546cc842d0ad227843b483470f2e1e6c30f866b04f23e0420384a110ed09e630f81591b2a366413c85a111f61e9c8e990c30dbe06c4142891884f305646cc846108c611948b2924304f2458c3778b34885b0efc54243cd9f1243da150ca47054229fa1dfcb2f054227e21abd45314e90d0e1a1802486a30b3470d4343a0360af2146c21b043a1ab2135c02504d6131c1394287815e2a347c042738762451c43a8a8484d7131c0f5c3b50762451c4738f42804b07ac1188025027f0e9c97481592885042e21584ec804b07ac11880250746065c91689cd2721009660481eb004a042c6e08353225e2e5c1918a28804b28b40f58231004a042ea0582b721ed00960ac8025225e09cc085819524ea4c6409f914f04d60c94617402586a21ba4012827d855243da012c31f03c2364c6cb8293044a086411382111c9a41748ae90890082009430a86351782205440c881b110e4d1c44d86590cb60e4c2198435085a0efc42188450b46218c5048475144d09ce4ed8a2506462e4a136d5171f0107ae11881eb145909ae5c0922716f107ae13e90f71b2a36640f5901704e609ac1d8810f051a09b414e83cc84d7293414e8a7c83d709f414381eb07420f7c1a18a5e83d709f41438fff033e09ac8a383df0ab20d5c0f545598ab20e7c1e6cb4100022d5a135c27d050e3ffc0cf90f707160f3448181eb0cf62d6c13590c301363e040579517249507ae48586790ada07ac7c09547015e512ca2f4903a1ee15644f78329052e2d5a143ca4d052e43da13ec27d04e63ffc00b8f811552026c554827d202e09cc143810f1b2a36645a0800116ae0a3648183490ae24f741668ad4850f0ec4139427d85260ad47ff819f07aa0f3c6d4890b225e4b2c13e828728a22c0452f89b506622a92143c287073e2e5a143ca3f136909f64908abb050e274c1938b1484e7451c7e38c0883d743dc0f5914707be0d0c13e41eb9b2a36641c583a1079a562c844827303d62aea143ca4d168200046628b5684fb2d6c14682871a0108c611884c704f926fe3aa8410921726fc03d8e4d00b63b8213ec23104fa43dc48589f394963e0213ec23104fa242e48593ad13e5242e48583a5181127ce8a381871ffd) (ReplayFast.packedGroup 6 0x1eec977415da4ba057411c4ad38a9616949d2483b9f3e441428191128e8706cca2388ca8af316a43a194b48aef15e42bb883b28612b469a988d295771354abe4ab98c8a406220cd24f0831284e35a8f26867b14ac0a488af23d505160008a1281e708943cd4025867a043c079806d0289008e01180248fd7369c6dd847119bd134604e93510fd6024c2684ab79ede3762559c09317212aae3b48b84954b156c02e84c92671125624a8fea91071da4087834906351dce15e91108b7f225494a88828373105425e85bf0aba03fc04e889511064e0c3b981b88b5f16b42d74a4d8b42235e29b87988947128c3828a2a892b2934422416b82a61254009816a892b054c0b589190006004402284948287157419788bf0286235c2939402952b26e40008a0e9513356c65180c31979234606080c71e191d1e7ee8e8f018237e2155cdf51b863a2a0bdc6af05561d1c0bd857911a12a1e1958f4494ff0d2498f4a7d8e8a311a53ac38f14a9297e26786b103f1294e555800118a503f6197864f00ba135407e49d981fe302a46cd1e313b22362526d26b23c516be2d78c46949702fc0628dc49493030c73749f593ea26b251fc98f146928f62da81990dfe14cc2ef4a3b8b6a06649ae85de946f30ec25e8c70944b28942574a2d8c8a37fa512c4ad0a5e162c2ef4a099f062b924afc95f1d9a02f4736495f816a030c7af433392a60cca31dc63b12bd27fe2f889fe940327f4956927c93ff17ec36249f98d3618a4664424d9eb609347a6492f925e373a4f7c4b9099a2fca4edd491260d257e8a88e4508664522497ce21049a382a485c92f1216257a4e9c2471e01270604994a2936b16eca10496d87da0fbc797492f925e39c24afcf65017243b2497cedd017e3c0248cc00d2891242e06280b71ef1240e1d0823a91cf16ec8d848db9a22355412c8cc68c7f18fc0b448bd9cfe3bfc2818f08840f081c71788a79dba030c8764899832e05a2442c04b0961220682b8f03049a42ea43dc8551d1918fe0b88153034906ae107862300a30144ac44053835643bc87082091c5d014631f956900a60142320c64112bd21de2f885f32b06076a43ac2050561215e02e8df6905f42e4a748f00808f011c8e0482591aa557c316879489e712c427948119bee3a343f3c0c31ff11f4e2b1856d24111f462c688bc8e8316349d546838b1e4f7a028c0510d051c1e2b6807a8dcb388472482551b9d1b5e97194b88da30bf46b646b789aa2042349c69323b241ea349c69303ce408c82546939c16079471d468f8b7605c42948599029119ae56d805d138118ee31d914b086a390a31dc42f0862391a310c4c9099a2b7a30fd0b520a6093c8a1460d85ce0f540b445ef83b2075c2f88c808b473df473882671e9915660eb81d9001a5642298c8ed14a513be27c8a3c89db454c82a82671e01132e26984bd187d131e74f8c46886f18d432c42b1886e3b72103c449040d0a6e263829b0561131e7c88ad2894b0aa414b82a5156512862899008892f171ca154495a6c2476a230d3610325112606380c11e01111e31c86230d0d0fee37286a123ea3eaa1abc3750e760b621a1c0352ad50a36515852f264109b601e8490840f373c0628e5c840b08146e780b71bc9081605d80c11ce107a63478496835706ac7238203225506ae10382051c7506a651b8abb156e236c55c40e1a2861f4c7fe4025823e0382010c02500420d5c34a87090bb21afa012c26d004a0d5c01081a91c9a086c0d591f7091906ae10d8713057506a678582791e160d0c1ab812d004104ee45088a710361f9ca938df105fa3e94170911c825b1c4c25240818d423322010c357004a119c0d481e9077e3934010915d0102422478580b51f02545c998880b229e120c13c408186ae06a40f483bf1c9a082c78580c308c2455a010c357035207a41df8e4d0c5245940128467043a3c2c0df91f70102008401c914f1f4a0f9c09d90c303561a4c0969089266218dc020828d103a554c0f8912f05d20b6c8b3911d0c32111a146c1ab07ce214c3e883fb01a228048b3412d83520d5c7859239025a3e020f4c1a920ba07a47c0951729a907a682e844922ba0a3484481e90c2a4594785802b18c10a3682e94d503520d5ca8b8f811e165024109828d08c31c7c15d4449a0ba04eca6a43f784520aea09dc3570352545c7c08f0b025b1c646ca8d99016a02e472691571ffe08a4224892f1a4e01ecacc813b025a18ec1ea9300851b02e48ab41a9a2ca0d5c012916307ee0a348b1868f08ce09b410d955f11aa48048fb915d0be618343169089229e18cc918916703520f9c7c08043051612540f9912f05ce0b6c2308fa4892b06a437586330d1e54ec4b6881d113222043a086b687ef45948b1826d051a39348b18357004a119c9009089092a457430781f507ee3c2c26384a10685131e2408278894336546cc82d6892b0d5c012821d23ee123439282ba88df458c1338f0a87ef39341fb914e88cb16ec60d4461a23a111e1fd87330bdd10b62dd814886af3c2c87b926f050a0d5c87b4217842e1882118c23121ed0fde58c86a92b82020a1abd517193d0c4e0268ac2860f532ca6042878e0e4f0a139c4cd062509ae05e8f8081071bacaa140259e16020c139914f004a189c135844322ae0c1c46a828684d73934785835704e6453c1fb9009007a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26141f58745230246544b98d83012a33c4259847127891a4614a81a112d22674568807c852b01e434886030bee1afc14a46a58b4a16a44c14295834217343e580790bfe17dc14a875d27f6136434086a50c9e267495a89488d4b20cc3b94295834217343e586070bee1d6c41992e080fb06842e686070bee1d6c4c5898d00fa0a544c487cb0d4a1abc8ca46a5852a17dc30186be852b17344b285bb0342262c03e894500f20fac3af8921052a06842e686070bee1d6c4cb86a52231265e0d087c48b9b17344bf81a1131601f430385f70eb601e430185ff132e20f435f93fb09b235824cbc5cd12cb25fc0d0898b00fa181c2fb875b0c06259436280931e4d25fe4c686af0d6a262441e89648b9b180c2fb85cd0d7e26940d087c112fe259c474497f8c0617dc35f860703421d6c03c83eb0bfe004c9fd84d90d02266c8ca917f231e1d74327897f12b6140c2198fa71cca03bc9c4464f8c9e02ca3aec1a10eba265a4cdc6af1335284e3ba911291d3180c00c8f2922c6094411e90d88b9b269430381a10bee1d6c03c800b07de180c00c85cd1fe6138411e883d0d8a23a44848969188e1c4415a8745037e2ada2e6c83d0b9a284a25dc1a107d625fc25d89688b9b068469b85a909a61734446897310c617dc30186c5001601e41f783ed01261ad44748ab308ea2bdc390884f1e424e9c2198dd69427181c0d085f70eb6180c4ad80b3107a1b144a88093142523a603c83eb07de0fb46788ce31256227e3888908907b01e4348c3eb07de1a42380c5bb091512ee0498d468617054c0cc93b68513068425d898a834306844ca88e90e01068618582890e022ecc5f0807907de0fb44b0894f00ba134ca5e88970fe6068457b809522f624820d0c701176625842698be100ba0684005801300ea01e41f58e5b1cbe13742898cd48617068400580130e022ecc03a8079061613744ae883d19e24fec269889e8617144c4b58983099a343c5f081a10016004c3808bb300ea0fac6a9805d07e6395c6fd8e5b061638c414e89209aa71c044ae8bb380f20fac5d94d0f8512252a5f0c1a111ed279e2178e528ec30e0c6ed47018c0617dc35f828912da12cc4198761057a1c046bb952a92db25b467882bd12fb4e1448447618c06006411e82890f8e0af469346a58e3e1c2467842898d4a0a240cb807907d6002c1f786030bee343c0df8d930d8a1afc348c5bb12f90a263b086a524ce180c30382890f521a4439282bb11be19fc4f385bb09e91a46678870d17c10a26009801b0032002c3b0958d0d4a0a2400586030bee343c0df89711aa61b12144c7610d4a499c03c85c507d6002c30185f702a60a242dd86c51b2606fc46a8691168a2f823b0c6a507d6002c1f786030bee1d840df8d930d8a1afc2dd871f09151d8630180191a1e08f40cb83a327311a9630180190d4a365a380c5bb0ec11a9603c85c50c0600642fb80130d8a1afc2dd87bb0d4a02a40a987010511343e15a88de8343348c0ca81a101de0d541f5807907de180c2fb8d0f0b76369e3b0848b09ba1afa687c6030bee1b146c98d0f0a3d364e3018019047a06da687c5f70c061b1400581bf1a1e13d400585f7037e19ec3018019047a0c4448488251b25365e11e89089b2715c491d951c9a4f349ca2b90a304a64452352c0790d4a13744b64d5380f2237c26e851e9a972634266896a9a8b2cac5398397175d29d61c88a749a871d546d182f6898b131499c40618656018269dc2f72abe3ce24ecc38313b1349ea2b824504be436221bc1f3086d345e6a18d1720d6094c81c4d178496099486c4ac19582445c8c886fb23110c2e2ed830a9a03340473582691e9d340613282631ce9328e651826504c63a5a651ce8304d23eca64fc2451cf6140c7654c8784ba09447ca8503212d320612890b298cf098c128941898c309a488a4c2d84a242525dbce891d1a095c7414b678112506c8eb85a090f70dcc5b3451585c6145242ac85529a621ea55bd06d232a099c795487d8b162eda35bc4d5221909ce13986b7185a132462448098a9621f2198c33127364bf205dc809156e02ec0608e78873f0b2c531412596b20e7c09293669447321c11f480d80d2288a092c12510190c461f683ef00f20c4457b476385ee0354178452d8ec6223ca1c852c919731842a18425119531868e184b10b3a1182287c4d70a1d3136833913903fa398a532c5a70b4a311a3beca6513721df45214c2f93da0b2c4d54c1f954e00046264c1ba9ba448260bd19b2562352a54aca95146530567338e5b0a0637ba605cf290f563caa25fd55b097d1df63be8a9282030bdc08082f2980b2d0c1cf8b848b03155c07f8581296114561708fbb0a290406170810098071cfc32b4beb9aa629525f4c26121d9195e01a803305ed174e2b285d30cae53325f0c5ff0c061b7c6784bd9a41232841784bab836a4c0a5c8cdd91df608247914b819c022de67f380c11d351dae168876a96af3c8c77d87751e552d56953912e96833fb46a2452d911e222419493090c924fda19ec52d0679134625c84d0894716cc25149e588be567a206c40d13c9296e4b691ac8107183c0414343841a0d0a24ec5a7093907be52d9008839307bc0e440258ade009259ac64520012cbe5ec82cb14e12c666c78bda962b043c81e4b1389822f92572c4b30982134c9c98c2295b7) (ReplayFast.packedGroup 6 0x44d445e82611f4645342819160921b1a8430548cb8ed2227c18e400b8016232a483c00b2691174e00585d28e87002c3a1490580162802473c00b11cd125e005849688c3002c230490180163ac247ec00b1e7d23de0058a0291e3002c68248ef80164ab2475c00b26c123a60058cc482c3002c0b048e3801630323bfc00b0efd238600592c491bf002ca9b48dd801649623a9c00b0ea5227e0058e0e851f002c147489d80165042432c00b25251d36005874c83ab002c0ea483d801647f2419c00b23911fc600591d28fdb002c8ea460b8016182a00ec00b00391dee61a800118311dcea2685d92446293a3afc2e106ed1d768878a1321c918162fc860483fb09a4827902703e238420f3c26503ce38fc0f28e1c83cf07f40f3907e8d7b368c55a44ed89da09946eb81fd1df113b66e48e9d03e23a8a1f7c4ed07de09941348ea88403313435e81ff0402390235ece1320a11a961228e048c9f4394327910e8d17443c87782691dc91a0612990968c9f07cc83c46079536000463b460384ca09a475145ffa3e606da2fbc00b0a8e125c0c291c683bb55d40ee45cda1b63e6c28190ca8b7b002c9b091a085073a6474382831d1d15e65408be28a4f2dec51344bba06e098c769426f8976092c13744bba0ba0944759446f88de4174759826920d511be23782650975147e7ff8fb504963f52267c3ed1156215225dc2631e510fbe83082631e390fb66518cac87d73fe41348e9287d32e6c35886af17050eaea808bbb0d5e2ef2188c3ab062212e42608c488757130c26784d7187d0c4663184cd18810c1e84d8ecf04ba42ea14ac76907550a2669e93cc838b1c7c0db41a18f161f120bfc1b3035e523a072c5b5033252aa066c5f101c902ce04a8366810b024c26680cc80fb210c42580b1253a4c9c0bf40798b1a52b200dc00b0366511a00cc2632065004ea77924d255606fa005c29500fa0fac00c8079001625ac4a58cf51b4216e48d488f10ac226346a5832f233225741f4888f0a4e222442f88012aae1dea005c07d2352265403e83eb19ea23dc0098295001601f4adf88970fe621340a98da10ac214cc14a832f12420a741e2838b0326025441a8960802701f42dc8da10ac20fac67a807900320a5449e893b11c6132492b888d111e217c40095572965002e03e83eb19ea002c0098da10ac201d48d4801b00320694042893b0166238a042c01900fa0fac67a91a9052a069400580131b42158403a801b010a237448280b38622568200dc07d07d633d403e91a90bee01e400c829500fa06842ff87cb003636842b080b304e61a0427a895d17322662059c07d03420fac00585ff0bee004c2a4856100ea09cc34084f5230a45e472f8cf1113a10cc364895112ae0acc0e2401b834200643e585f700f2180c35e807d1296251449e8947266e505c27a4019803201f40d083eb0016180c2ff85f7002633d46d091a907da25fc47585610512255441e80750d7e1a0444e805d1cc1006614a807d07d633d41f6801911ba0b2c4d285550b7a522c39f80b311c1006603e8da1134a0fb4183888f11120a542aa83eb0016006c00c80130b7a1cfc8d380b307de23f4923890087df0a5403e82cb2ac10fb6a07807c860f2694adf829480f301f403c83eb07de180c2fb85b71b4d0a560d0899e81670e142bc407d80f201f414a8ad70016004c2da886500ea17dc2ff830703421a041f6875d0a3e02cc02e84bb1cc6193c4ce40b3852a01e403e85b510ca0684059895a89770fb428f83070eba135402e84ba8a3f0a5403e8ad703421fc447744bb87da01e403e829515ae002c00985b510ca01d418386030bee397c72684db0f561af473243ed80fa0a542fb83070342181c3ad901d0332237a183c07900fa138c183829580fa17dc03c83ef0c060fb428f86c5052a138c671889f19e10a5614a83b50a3e35dc2fb86030d8a01f44b684b309760e1ca8844bb80fa17240d0800b00360064009899d12d60004185890c852b01f403c83eb0c0617dc14a894b1306147c362896b09761efc4cc8d770126297c78b84df07e6257228fc07d0c0617dc34594670d7d12ee14a894b00fa01e400583ef0c060fb42fb84bb09c6519c67186c5121206dc15a81be897701f430185f70d7e1a2c6bb88e8852b0a5428f807d0c0617dc35f868b0d4a1d740d080790b9a12ec52f84df12b5173603e85c90e8a000418589068a3f173403e87bf0a3d173614a81a127fa252228fc07d00f2138c183cd3f0a3d0a5603e807907d60fbc14a830709c617342d9848a8b9b01f430381a10bee1d6c3018019127a1efc11e86c522ce436c1299194860f0c1c03e80790c060fb42ff86df14550a562338295060f17dc30186bd0c0e06843ad801912ce08f48b090d704a23c9a14ac07d052a1efc4a7429580f201f427184670c0e06842fb875b07d6180c8c0918b08d61b148ca407d8342173414a8307129625244a0893d0e8a1d7c3e2807c8ebf1734183894b034225244a08745052a24f430385f70eb6180c35e87cb255e251a352c1a114fa25a2183c295060e25ca348c1951a450c1e35286910b9a06843e287ed00fb0a540d086070bee1d6c03c83eb230201f48c584e119a901f6266807c838b0c1c0e246a58c0617fc36f89a50342173403e86a50d221f2c2fb82950c061af4303875b0016006c00c80131066)) (q (ReplayFast.packedGroup 6 0x5fc0c188f1291e1d4490444a3a36e10742514183a89a16cc27485c303051d462af875127651ace0628dce8a63467c2ee852f23ba551c4ea41b981622472091c1b90246093c05785b309d2304c63987bf1fb23e2c25e8c3c837313a49ed81230371093e476853083732d945588c971ce628fa091c6b309d239cc52989a90f7e02bc091824f037226e45428a9914aa017419782a9013e27420dcc0af163e23dc0dc84bd13f60e1c7bc48f797f2285c4c78b48849f048c2748e7314a626a405788f7146e0aa452f8b1f1eca1c8c1274a5f946e0aa447b812309d239cc52989a9015e2a645458a550cfa027c1274a3791ee048c2748e7314a626a43df80af151a2cec5f182970cfa093a4a6c113003923de4d487bf070e2f8c4d487bf070e0e1409184e91ce6294c0578567129a2ebc0ac8d7f0f4e1e942cd809111ee044c16983b128dd1ace2748e7314a626a43df80af27b6256451b8123187619f454d8a5f049f1ba47ad8f7b1eca1c4438e8f7f1efa1acc1278f4d0436082c5408d7d1ea52a6e1548297166d2a066f282531bbd28de6088387085625640578a371ef126a605793db135225646998f8114bf0e1c60849a98b6613a42ee856b28ca26a452f81a313f5297e09189a90b6613a42ee856b236e02bc6998a53151a297c14b8a8100ba2f8a52fca5f148d2a067b88f611bda086c7a8824b1f0127464e88a811bc23d8c7ab821f04963d22540ca811eb2378c125821b1e952a0610c82251bba092c6ef49d19eca37941128f72935316cc27485dd0ad602bc52982a9070e26a48ab90f7017a1a7c726832f044a44ba476c8ed2b1d26a61c38f808d3f1a7c4e889a894fb015400e4a5f966206e45964a5394a6157c2b3852b1a6616cc27485c3056e3e144cc842d291d294e27485b31332297c1fa84e90b664ae44cc8a5302ca1c74a478a7d01f23e140944a7da5721c74a47871507ea13a453e8a8117fa04a2540c47f25721c74a47817f0e2a1ae435d85b309d2170c2298535083e485c47088ae94fb113c225804b27a9297e247941b036d294e294817102b21a0c38e9496933347dc246848b29be1674586496386ea403212dc25b1a1a345412f8d1084b7096c12b82651ac5096e6c5825b1aa91ffe6948d2d0f563492347c5970b2a26644b18d868247506c2d984e9091e04a409185670abe3e12091c4e9283616cc24792b90e3a0fd480381291156170c04493db1ce61a3c0cc80db018e242c1c3959d182227ec542855d01fe048c3ff865f2b7a3002527ce4d1cce1eac7324a4b97de13245f14183a836338c2568535084a060c5b34a49808a006a433c867149239a40628f32949302fc613499da83647cc4c04929818e39744ce89288e7b219439e43218642022427185c30b6a237a3acc75916c5237ea0d81490a6a338a190c4e30b8606cca0d84ab095a14bc2a185410a6a109435091f3299e00140468e730b6a2394964883d0bba566c46f87110e0a0dd43eb82e7037a0c641908cee9253260c6f0475992522952063c759018d28ae07b80eb0039284e22d86bb11bd280e5018bb704ba3eba501cbb71fb6098c7d64a0181d603dc00d42a18542455a4f5cf1d04be3b8a4d2c4af095a14bca1d499f811251bc92e499d932e2e7c72e499b9932326c2d049999b5e36b42d04997973e292a486c6391219265616694c88d133fe474982631f61118e34480af08c63fcc48c43ff88da0ffa4c6d107085e44324c5cc47099a12e462e4983817e02e46e64759817a260a063c759018e29224c4c4251065224e242926490cf3f8474980b71e7915de0a8839110ce210c2bb88928ac716e42b146078c0e311a3a6d2110c4e1b122b1c5630e9a47e206cc0d900392616307863503ea196a4c1cb9f0eb202d4771493b930624ec87d8245218924ee12f893a9307450c85a824921d125fe314922292e7365466f825d1ad125b645591c692d743a477e8247216925a63e286548ef7184c21786332b890d0693183408ee7056446f457f82a649ca03ec397013601f42bf47559b461d5417845158b764a92080c5630eae040417982f70cfe145223bc1b5035e03bc1aa82ee82eb32240ba830b155905d664481a30b6a499c0ba89690bbe159c4b684771922294c61b81b90ee631aa23bc96d1912068c2da89690bbe159c93384770ef632244b4896d08ee068c933896b18a2024c9e54477834616d42ef856724ce25cc61a847717a61dcca4c8c6901b6062a4b9c567187206e43b98c6c92db32244b48e73145d25a66448969145e03bc3fe4969991225a4000896d18aa139461c496d991225a40dc896b09b631b24b5c00118a925a69338c9288ef11dc5ae496787424a3a4b2cefd1dbe32ec12f95051e1d258617182e111790f1e1548381078d0f061c983c092bb23bc3cc495b99160e145e64957859a0bc24aace8904be3a5a4a8c94f1db20914761494f84ba0944847494b985e27aa4a3c9471283250412e82451b95251e4a5825d04a2251a4a5cd09048a3b1408f8e7a9293393471582511bb1251e848811f1f2925167728251213525066e682511c3d24f6896877522b124ee12990949243248449d910e9243091412f90d291f33364484483b924220ec12e825f1e2e3c9c2818e80917b32bc49e9135117a091c7cb8503216d20ee41d826911f124f66438c9f11f124ee129909a9243) (ReplayFast.packedGroup 6 0x5a40498edd1d82260c0d188992a2a32bca4786e915b6286c02f8d092abe08344a28ab50eea380c4678c7680bf28644d982cb1439007e00c948f0f9a545480488bd188e024c657801f006a06ec7538d0919fa39f46e680e71386186402f83f90ff5006600c824b0c522a0415a86c28497215400cc3d1033e065c1ea83cf003227fc36182b529ee1c7c38c87090c520efc8fb89d1037e113c14c80032a8e2bec0ed8a5f04962e44570424b9e22374475d827f139d06261b09380803306241ea81a3165a09440cb83d10d861c2415a87190e3e00643628699166a47dc4e881bf0f9a00144c085cc8033094413186290c4e202c817824b0032342c01683fe83130f3c312818902b226843624189879e18940c481a3165a09441ea81970fea0aec38c871f166a0efc8fb89d1037e0b8c4ff86c5089e000c00295470d32076c4c08315066610a45368ae512be389a59ac29318cd1fd61e783d1165a0f540cb87f505c653da3fac25129ee0efc176820b062a0ccc0498c0515250cce1998f99215e388c85385eb0fea008a596c3d100412c363dd8654960b33f4123825d216d2bfe1af89508dbf1b7c616496192c2523a574c25d04a2424219ac9511ddd04f63ba8937027a0cd255acab51d692b5e67e82451d9528f651e8ed292c73b3c4b18f02959b0f6432a4ab59d6e091475c4a3d947a3ba252fc95f1b9528f61228f06945b25ac36f8ede93a70a5c67f49539a3634742d048f3997a095c658487b96aa2d5c131880ba0a241b43ba90668fd31fa47e8826304ba40ea3f4cedb1dea095c75147b5a1da098c820477b85e20da4a774751800a04a2236c46d0ef512ee85c89d321d9092e25d825104963aba352c75104ae1a9237bcaff070a2b32352c6a51c0d173686885cd13151b7e12e82451d9119161e8948e828f08240a345238d8a16e49084423895612b421187110dbd0f6e558838514e50f4613d83db10aa2b5c29183d10d85148e13d83db07d90fae139937d06210f5e37b86f114790f4613d83db0e3a0fb213dc3d107b609ec38e876d056a2ad2141d12d04aa3bd213dc3eb0576086c1ed827b145a0f5c1ed83d107d60aec13d87b50416086c10e81e10a461fa41298c751f7e2cd402083b50c8a0a0a3f4c3db04f60fac805452387b60fac13d85228fcf10cc35480270fd11ed610e85232016094c8094333a1020944837428385fe0ccc0f5405590663f0c02a427b90f6119c15d820b043608740f083eb07a20f6c1eb83b512fe254c3da827b1d0a371c74782831d3201040f582ff0906207c74988370de20cd452f941c84f723cc574846704f61f9c7e5848301863f323f3c2511fee120c3f3427b901609ea574cfb704a23ef2405c6a910a2206c405804103d609fc7e4427b9f823f4c801827b1015254e7f48fc504a23a2a141c2831d0a371c74a880b1d2121ee3618ae88f67451443d91248c8b277417683b50c8a3fc459a8a2d1f7e148c80987b305fe010431a827b066a254c0e649dd8c8a2772574c3eb07b61db255accd902d20b8436b43eb95ae4ef41e883db156a05a4a0d82e10dae533c92e8e2d15660fac55a925d2836533c5598e2d201d2ad62da8ab5276d2b9e79087751e4d2b5e1ed8ab6822346ac08888ea956f16ec9398ab5a972055c11c4ab389660c448dd8272951b2ba45738c889503294c0df4a7d9af607cc6944a5f8b9205d2529c03902d1187e29c853509fe29f202ac52f0a660152276c4ed0c3d28fe78e8251219d284e0b49273006620ca126c24d142526a62dd89a893a318a455a488191023b3c13490d29103094c1288f208c07180c6d840199102006412889d0947b3c948af826320d128de6c58cd704c63452510cb1f1532027c52a4a139cda39ac1258e7093a3092c75549a9906605ba3d0d41b11f61a4a1b7c1a30b6a1e841f0816f06de0cf21cdcbb916fe0e6c54549978ca64c420e2c1c5291d260e7628edb048a3bd24b1c2451dc9180e3018ef904c6413a4aec2531e5124763578d388d27506c45792410471079e0f3869280330064767490d9f86138c05745a39a02168a276c4ed04a6092c82f44eda05a099486241fda1ee318477641e789da079c0fe48f78e4a1c5c3eb44b7896e4cca360c5570d824b02476cfff203209947da48cba65a48f450943c1ab7e4a041e0487b8eea4502436d2f90789215e7c381cc8eff2eac3bf473d8c121cf23bdc6f10ef5203e9bd88ca8e772eac4ae46bd85ce1af2363c37510f516ce11d849e8a9312cc4cb44e9817a260a0f5c1f303d5128e39d896287eb06cc486417b870e05ea0c1cbab19cd05ae407934e8247163467d40e5a7b6048c0c1886d07ea27ec1fa84a309d24f6c091818302d61b1c60980e501b60e146088baf180241142d6874516ea53c41948b0482d70fd4251932327b6048c0c1886d0b6605ac42b8be287eb128ca3283f50a9214ac99184e90d8e4f6c091818310da16cc2e188ed147a054c154838b11ee24747ed871d16ce402a48ec2a9070e0e045ee8c3d208a47ec5d048f781ca036c47b9045146a28cc51089e328ee494a47bca3513e2036c5198a210e8a22fc2d68d6491db13a451d81228ea3346470345319d8239b405f8ecc89470664091435186a247d20ced48f0e3a06da0c1c19d239d048e09184a308b616cc2748531094613a422d95130b664cb4245871d0e0a))) (q (q (ReplayFast.packedGroup 6 0x402429a852b0416083c10684530906249c0e482ed04fe335a1b1c5990b1205ba011c02305da249a011c02305ce249a19ac53509f214ac00f81ef23ee046c33684fa860f0dbc6a84023804608de1708926804708dc149802303920c1c12f8cc68047007c29b91f7246a08dc14984f9201214d429c852b0906008c2ba84fb0cda114c106831b0c8e0d941b78363066a0bf46b6825d19810dbe6ba825d19850d9665a825d1a490d8e382897903e50cd61568b9a860f0a4c143c1c919ad08de00f84f90a6a14dc29c852b046e47dc91a830703de060c1058d7b1ae225dc18d82871a510c1e00f823723ee07842158d671aa2353c6b18733004615d427d86310cda357c3ba86110cba22ec3a44237846e0ba66ba8269198508de27c801f201218bc29a85370a7214ac8fb9235046e060c46a820b08a60c6c27281f304d2365413d8ccc83e733746608cd303e632d2143c2fd173908de353830683e70bf43ba8b9c805314dc29587991b0a36446ba8d87198e3494238877503e62baa00fc92705c20bb417385350a5600a40c18451077e00a42958535124e0b9c17682e10306114410d85370f32007c11b828704d209546c28d911aea361c2ba84710eea480457581f31a490a1e49382e705da0b8401481831b160a1c19992010ae9060e3118182850f249c1738d7b05c235c469482fd0a6e14e418d82ed0a6a14ac228879912ee36b410d8a7d159108de49382ed00520b84173801f0a6e14e466e8cc71982330c6678cd706661eac2ba9201063632d417e83e917064cfc2358b9d19a21dd43928cd28053249c01489d102f307246638cd704be32f2014c5370a56249c17382ed02f214d42258451004615d401c801f09fe06f4a3a820d003600a40e4828709f507260e4897b1aa9072612e82691ac505e60118575124e0b8417682e70072007c0d784fd0a6a14dc29c852b2abe188c1fa844d037e0ba491a820f02f219f444e80230aea16642c4816f0392077418584df06c6187c11b83af06690d8e01185750b32165c93f9585066b0cb46ac896504ba36020e4c5990b1205bc2ca81a31c5a267c1e981c88667094c1288cd6860f35546b1826919790a1e143864685d31c5ca8242c385b61e6213fccc70f56337200fc5990b12007c0b8420384a2337a00fc5950b12007c24841dd8f9607266dd8d9504be35a200fc2e105ce0bb40d784fd0a6a14ac31489d1003e114444e81830d36046e0118574803f007c27383bf004651042ba402999ba333c6618cbd196a334c65586190eea0ab40e440238046331c1228cbc804709441238d54803f14d4295844d2abe112a00cc6c300321a6c00f81dd0046194c36286250051008e01183d1003222ac0ee922d06de04a4002815928360ad400f871f0d3625bca8b83e1033e2ff4010820304fe4fb4227800d002a046c384871f095a25bc4ff86530d8a10a431289fd05ee21ec2b9876f02ce25649dc82810b4233941318caa84ff0064ace88aa8407008c0ee8019115604a400682b513fe076c94b41dd803222ac01183d50792273436b414784ba2bc2073c8f311b5008e01180190d36194c36186c50c52189401483df0f7622ac34d86c50c521fa431284f70c3a53e43ba86c313fe255c37e8b0b03ba051a014c9030ef5008e00f94fd003e0f64501401fa77a006600c948f003e0ba400c948f003e0bb417182c312a209fc0148e7b1d8205a40d188992a2a18a41da898301ce36d44a089470046080c4e289a70fb20b2c41c833681cf0064a47862901ce0b1634a86c481cf0064a47801f05da0b8c161895104fe00a436181bb03c21ba44c18ec12a2a18a40bf8a3d01ce20f42dc81fb0ca61d6c56b87710cf6258c31986130cb23ddc450894710360d0c4928ab481cf1b0c0148019291e007c176829905c60b0c4a8827f02d2068c44c95150caa0f4c3dd871b145a2bec1af894b128e011429840298d86006432a82c30032007ca4782ed05c609741748ae912a209fc7ca80d1005205a41e987bb212a265c1af82fb0a02039a161c27f00323b1c84990c30d861c6c06284ba84ff0064a47801f05da0a64171816903462264a8a8629060e09fc19a82451cfe2164068865512720f4c51e86c3145a2bec3dd871505f60d944a58963058a047c31987d51b9e207c6da820d04e22ad213fc3070032523c00f82e31db21b0c00c948f003e0bb41838edd02d2068c44c9515161a523c174898306c60b0c1768169053218a4489817f0d8a265c34c86950b7256740978a3d1296055c0aa8947006a36d4106883d156a01a417e827f11ba2c3a183c019291e007c176816904a2091c7ce8b4121ee36a401490e10d861eec1718997060e140406882fb06ca039e3e782c4803f1b0c00c948f003e27440f087cd2012039c5828655005b00b438d87150e0a0ccc1fc825d097642ec23690be87f300b484c909b08da427a199c02d04a2091c25d90f308da43ba183c94f21ba091c852413d860e094412390ee81cf00640738655003e059c0b28019291e0b9c4c182e1066a27440f08caf0c52244c1da83d30e2a1c145168963147a1b1417d813d197a4842073c0190e95007e00c8169159a0064657948f0f9a402445e8c47012618a44c1801f037e039c14b86c315b62d3c125c7750caa1c544b140e78032523c314801f037e1f3480488bd188e32bc67e86190d86) (ReplayFast.packedGroup 6 0x139c8fb867d07a2046c317803d03f60b3c1e9816506ee242448984fd0cd90b3e075864505c20d2c0d783d107ba26a4006880d00d21d4c11783b303a605643f6411987a2242432280eb007a18bc0fd82ed05c247dc1a583d10236482480481af0f7e1eec3829555122602bc16783d302ca0ddc06b88cd0cda106c00e87390232041a167c3d107ba52e49398f5507650a3e35e82e3036a124c2139009007a47dc90485bb0a520a3c16682cf0cfa139c8c18069067a114a249c2e10d79109e35e87bb05c61efc01883d1059a08e492e81692a2a20ec294805f188e181c0499199111a49ac2138a6b11862a82213c2cb13a62d3a20cd41b0472533c92e8cd9037600342948e2d246e0fe603a892885a3017c20b8a6b15422a7c20c8a9c8497016452841ab8e2a1c1421388f0820f2c9c1658bea81af25ac36f8a2c80631af401891f7007a0064241847f090e0b8416d82e30c5206d41e881690a521ff4ad5889902e220f41e9830501ae32bc08382d920221eec38a87051f8626040ea81ab121507564c181cd049625620d5c13d15d209741288775164e4252083c2d103aa56b435c810680631af417082db00320b8c23383d10a2e16ec0b495150a521ff4ad58899136a05c41e9830508fa1c6c06b8caf12c225fc80882d90f8206ac1fc8493101e150c69d9547096221d471e894708d628f434f803104a23cb20d5c5930b3206ac1a18d5723fe4a1c29784f28a2f16dc28b46d1935e037c56f46bd8c8a128c34a869b003216ec1e8958101ce058a358d4790e8a524a34ac3d10fad187e814861f0df21bbc8b9461f8c3e45c2309c4b3091a2aca12ace2504aa374a2bac6130ae91a3ea0d8ce315851a364f78be68cdb485c3a6465d8b1616ec7164637a75a3022300c6010475187e37991748c3305642dd88fc86374b0c18d46118c22098412e91628c233ca412f8f0a8b9b0a9457c4575886618d40f9865c8a630d549eb955f05ed13f634b87a8871f3514aa6838f0eb113ee0d781b3093d13de106957489bf1ed477144718b7605c2076c9a901da05a2236c1a51c0111ae5828ad68517274414544298be608fa1ffca091f06016c50243f9867e30921fac7270e3a0fba1f3c0bd0172375c1328dc887c3418c1318f1e873f31e404c8aa0873745dc12990c686ff0a64907427f86aa09fa1b7cc6f070e2fd21b2ca6301322e5219acc9705962ac2199c39f17390c1e6408b5685d344ec1348efa851b140c623428ba3ee16ec0b889990e3e573a143c7250e4e1e52141c7c508dd09fe07782f684f7098c66f4237800a06fa101c203046e095413490ac846f3b141298282841f2084443881d10a610cc35486b11309080e8588ef904a244b20f9c8a310a6024c35441ef8c261844307917c83bb2d540e5825321a907367378e71048a39b20e5c469039346543ba918e81e708a407940e781ce236c12e82631a1906b60728a2e82db0f841e883dc810f16640238832808715c41a487691a86043c9eb82cd132a220c1068db480531a843944023808614ac13d84f90052008c2cc85370b1205c417682e10f2e060c57e8c828087010c27c801f241200a415e84f90b2a16242488c47010e1c9c3f54087810e333c66b846b19a1010e01484f9003e48242ca85350b120af4384892d0e3e12a424584f9188e262c0498cd08053249c014836300861a54384921c808706bc01483bf00722744105816d035a010c00b853700522744105821d0a6a191c2958539035e0efc01c816d035a010c2ba802305c20c6c176879901b6007c2ca84fd09f216240e489d511e212cc0e582bd04f607340578b27051a0e641cd8db323ce10cc45c41cd8b124a920e5c5350a6e14e42958d8104a2332a0e4c5750d861c741018d94808716642ca8042835b082c10e85350a6e13eca67864682db14dc17089d1041608742cc85970a6a0dfc27d86470e125102048c3d125b100a611b80288087024430f4029805235c42c485991b1607742ba8171240234a40e480231af60bf40d684f9003e48246d283e705da0c1c30c873302da0d74163882d0faa207c3ee80430d1a48c467b41c989fa18dc31a8db71b5a188c1fa40439a52010c00f85370a5607340e5828b03c229f46db86bd088e36b20b6c73305fa533c92e8db719ee18dc145804310ae1a3411d4029805248040ee8574805300a449385370a72008c18d85950b1213e400f9209092216640b681c905d20bb417e81ef04d23614652847116ee2e0c21981830d1d07be27c801f2412333c13f8b8307e62df2014c9270a6e14e4011831b0b2a162427c801f24121244295821b05da557c17486bd00520c1c13487ab03e507266b68269198105b669282691969008e10c85890b320b9c0b683d5056d007e49382e7003e47dc00f84f9201214d429580230392087410d845309ce0af20eec3331b16095466341c98392007c27c90090b2a16240f781dd045e110c24741dd803e07bc01184f9201219fc33e935903b907be0e485350a6e046c19a9441050e13ea011c927003e008c27c85350a560bb410781ef04f6008418387ab1b750c1e66e82691b71083e29b801f039213e480481af0b2a13f429a85890236083c1178443091e510447882878c8e1c144b9420f860e14dc29c81c905c20c6c17680230cfa0cd43ed87ff050e1abc3d586d11735072601184f9003e)) (q (ReplayFast.packedGroup 6 0x141c724802b0fae0fb4581402b87b24164896802b03ee07fc0f290f122b248e4842402b87b2141c724912d008a41640158fa3005e06dc06780e1034e186c8a68445006e01dc11487d681c3141c72483d9042e421482c8815103648cc07040cf836e41640158fa3005e0f642838e49008a454c3649159234a18543198bc1102e206417b87f7110e196c215842f229a00dc315840f2752006c280811d019e038a015d12d0a0e3924285915905ca205429085071c9200cc1ec8045042e006c84280cf01aa446c17e80e921e2071c40e802b105217a2074c0450066006c11480e900e50b9628591590a0e392401983d9008a206c290821700364214019912d07b21434172911b01d22494a25822921e1148624f83ed1245143602287630a19142e8a990590c92185431986f10056206444386590cb624f42859160805741640d3802b1e09143600d81b68a1710ac2178ca12299141e8a980c31e090f661ec87d709eb0fb496c9162884f0adc1f6c3d122c50f667be8f050172454a1cfc0f920110d163369160866f4ef40729440824b0f64a6840df81be0f7c17394fc81bf00641bb869b2596068406d86a7067a05741788629288227440b0842725461c6c28a920f02b2067c1a288cb0f3e286c1f8812500be0e7c63d80df284a2a7c2968a5c824b286c19b8365024a037c8d18c970a5a26da092caa719160494513433791fe16b4283865f111a173c64641a18c4a0bb40bf948f2b02039c34d93710d8a068419b83ed05ca279427a88fb25462c243f8920e89eb0bb40d083ed29fa137e018833d07a64b8a1f6c2ed1156523a1a2c71b13ca122a19bc2ed291e1a6c9b894fd0e36189436280e72b021434285898702c50686176948f0d364dc4a7e871529f21c6c31286c501ca1ba4073958102fe1cfc35385bb0476506ca8b8ab7029205f4acd870111c2544c006879f194214343e281a10856107c9d087e929fa1f143b8835d01b64f540f085e71146229441f883712160f641f684df09ea0cdc1a2838889eb0e1c64744df98f20e1c5fd43ed916e130462f838717e10f6626f825704ba3aa21bccba90a422e8a18cc1b70fae506c040846f0e221c9c18583190b4612b45104319a83602249c2890c81030a540408282862f0da487e823a85d7068c9db42958fae09fe1e8846e84cb28dc1328269196107667e1845b015d05761ec833c81031f5c0ae87b9010204020bec58f0b320564349415d8fae11bc3dd82b70e4606dc1a9827f05e20bdc6a484a301ee05741b4831704720a54116800d267e01d20aeccb3036e0fb40b281a502ce0574acd86c711ad0406003879481030d3c1a982b6800f19bc33d8101000e1da42e687d7036e32cc17b87230f2e14ac3d0816707d9001e0be808109ea0404337867b12121f5c0df8039000a001c45982f282fb0404337867b0e4a23dc48481bf00720bcc1b4801281031eec08080810cf219bc33d817d0e5a23540db8763185222cc92640818cde19ec386890901021f5a0bec7bb25e2040433c86630cde19ec39683cf03b24db41bc82eb063205f43b743199502079a175c48d23ee0fb20bec17d23ee4a1417b417d8cd618840be41018cf2198c337867b06320bac3dd83df25e21c940ec86012abe06fc8fb8039020214c424687590ede24ac335476fa45e293c57684c915c51d6630091f700721eec3ac476da11609a475d4759891a24ac1508c471f4230540f886f99d7e09a484646018f7611ba18cc66f0cf61da42e687d7036e1c8c9788b1b06324894166800d047117360df803905e60b3400942eb85d61f5c216c72308dd0bae33786790cf6557c0df80030072040421684f505d61c840fe42eba3ee20ec2468929188e246c6e084a501260bac6e644f58cf60ada263cef7224a09a4898442d836e242410e82b685831fb41bb815f07610a1e2e681f9a1b209a476b40138c4607e40df8003098e0b0439192f12ad214c415b81bf000a08e414385fd23ee123400985690eda0f3c58d94e7113229b42668c050ef90b0626381f905e6188c0df84f515de10b465b82c107a22c6c1e78a52858307e416084c68b9b09444ae44f5898e07e4311856d0582004e1e892bb0f2e1d9400944c783f223e216ccc47098e024c23d85cd1dcd07e610e89090c020bcc0dd867b0cfe087408081af03fa1e0c0fc84f5067a0f4c0b8883d02aa56b416c44f5843a249c484957b0d2507e6904883b03f216d43e341f98f7a16ec13984f5098e07e462346ef9cca45fc8c78f29211a07242ba42098412463a375c6eb2322463c37791108dd7209c88a86eb0df2445a3a9d0ed1c2e43ca3a4c47b188d1ce623785db07d900a601489088e671a6c37e92a123fd1bf631292048d0b0e2c0b6461183460cf20fec61103f917f64178a3f04d2094c76645f5843a200a216c5f50bfa1a12184c309085a394236fc3091cba10b68b4843322d90c261848e4f086a45aa184c43113cd096e184825b08590a9e153864e8cdb43d41308f088c8b386c8fa451784ba375a27ec25f04d23732279d09904a643b2258d0f122b21bcc8af41cd839a3d5c1288f64892742641288ee2884f1efc35f413d827a258a1eec04512350cf61e8874b07a20b3c00c85bb02de52e40ab8304859f0b3c7fe8fe504ba3a5a167c2cf04d22552167cfdb04c23a3208cc6452012482408c864505c2) (q (ReplayFast.packedGroup 6 0x35c1478107039e0c520efc013006207e41038053069607740cf81c9037606bc00c85bb12fe4874a2087c105921a6406b851302ca20cc0ef81fe840f004c10382d191561952103c053069607740cb81c90376004c0d780190b7600c4103852905e60c1416887810f121e1c41e89271226011c117804d10e90b4649c87c10e3614a40ec890a840f014c1a581dd0392004c00c85bb02ca0b243dd820685934874a2086970d32244c08d85a0840f014c1a581dd032e067c0e480130f821c1438d820708c6242a147c053069607740cb80130032068429483050caa07e420d80d680a7004c0e48629003216ec4e891f7150236d442792a50a5226d4182865502ba07e4018871b01ae49343e0878703fe014c570427f876a271402c89a683ff16ec95283b5128e2bfc29380591355077e0ff8045110907260ef81c9291d077e0e4801300320c1429481a103be057401882f083bf53f40e4c01311560f44a7b412f8a6e0c7499540138026057409781fc830746640498778816f13f471b4013825e24243eb8cd9025e1f5c0dd81fd067a065c484818303f205e427d884f002607243dd810703be161c2dc8167016e0a3c17941df8472003441e869305c214fc29e41cb837606f40fd900901f220f20e4c9090472003492e94cf23ea07240e58e2c825f0f44140828708de08cc01181df037a086c10e81bb004204bc3494253862205320efc28719b211ba097c1fb025d072e25987d7037a06ec48491f509f616ec248883d07e2036c17680f91172103c1688441088648d491b822f0ece077a0e4c14d122a0faa0a6c14d03922fa478041c984d227aa0a6c02b2216097478e40818b2605f2009c1c9010232240e5834f002605340eec33d07c9053600987d7029a065c009841b030707e41e483d2829b05340408c890392072c1a7801307be065c1d9414d8306067c0098081191207240e581dd08320b840a64183802602040e481dd032e32240e581fd03f21e1ca6782c88027020464481c903960d3c0ee83d104fe48040108253079e065c00982e3062a0f64536876d098e0bf488f82691de1004e3ca80130305094e1e8816919b20bb42fa41dd85ca25c41728081191207240e581dd04a60f444128021069a149c4ee82ed05c2060c3ca401385c2004a172c1dd07a20f3c0cb802108360e6a129c1c9010232241a781cb9916256c357802a83930a543b8808106720d2c0dd81bd0396533c92e825307a20a04011821d004202dc3498b5703f619741348613039244da129c77103fa02043e041cb83960776693833d03f2065c17241cb86720d2c1e884690672086c1a683d100420874105834b03960ca40ee41cb86720f44010821d06961dd41cc81cb04a6436a1ccc33904360d341e8802104160d2c194c2ed05c6149c4ee8329079e0c541ec433981020aec47c408181020ce415a839919b20a1a19cc39901020ce40cb8e5507d90ce619c839907660f8a1f6ccd91a4d0f8e1f1819714da451c1e4c24103cd0e6619c833d03f2065c6478a6d074a0f4a120c26904ba43ea0f3cefd1dbe097c78740818d2a14ec19c81e7069e020424f83c9073213b2040c0b70101079e19c8d170fae0ad41208239109e2ff401081e70ded0f665ca838516d902de8fa80b686730ce41ec87d7079e133a1ecc33903f207f419c81f9056a0f3c66c8ab880ef1e545aa807686730ce464743d387a600aa19cc339074b0e145e84339867205b41d2802b08360f4e6d482611df90e3678182610d150d0e777826121b90bde5ca8a270652322a172c41b12750b2620d861e850f0a1c6984275a2ee09a4789424da1a2094478f42178e123fca107c9f321ed082686490cc83ff05c441e859d00d20e320fcc3d3067907de3ba90da83d70bbc1bb83cf0341079622f93d0838f24bc05e824c834f06d417a415ba9ee1a6c06e895304c6338466f8892825f04bc90081f8825f1834013c2e9004e2e4413482091cc9018e0f0821d0416086409782e9004f056c0d382691cca45fc8c7908d0dde009c219804105da018c7d387e30bd60b8c89141a79e323ca47918dd91d7e185c2198027008218d43f2415b82b609a478c8f231bb23afc020820f1d3607ac1e78f1282b73994377811f05da3e9a097c0190c52119c90289491dae432c859907101c61aa4020857510a21f9c40d8329188903a678c82512195038e86a82511e45038601080d101c210c471582451c710386883824521950346886824521a1033e1338dce816f08ec4578239271a02340974077815e25647c0402f923201ec10d8149036d00ae03b802b22be25f4017807787da00ac8af82bd0e22458a015c02b21e202dc8a980c51e0900ae0158e49016e141a015c077005502de05b8e4909ea43c40608f04816f13d4878802b0d9202dcaaf9159096203447be80e1068642148b1815d019e44b2070c19f067a458a068c4f5016e01144849163067a065c48d40b789ea242401584f521e21b24aaf9159096218cc05b821f041a44b484280cf1efa03448b089371142206c13889252286446c1b4925c81a300ac01a955f22b2087c896820d210a033c7be804500360bb4171815b1235033e13a8633005624d440e88211052221c420893722c20bb47d182e322360bf406882c90bda1b4a05bc4f5094a43c203bc21b084d00be7be90f1016e3c12015c7d709ea) (ReplayFast.packedGroup 6 0xd3c0fc87bd00620d445da81ba82db014c09a802d004e0d3c00c8029023e15640f14029869e1eec01487951b2e18b411b411f803200b409a8053004e0d3c8fb81af02da17243de85690f2a1e6c31688ef0d42047a0b6cb45151a0532016c13500a6009c1a7802d23ee36d42f886290c5a33bc3ca81f90f7a1eec01880130c8a4b8c179943f092204c427b816d160e0ab448e847b21be43ec17d8ac482db05b41938a0b054a193a0b6cb9b07d20a9a0b0c05d0da104d601381610f7a07e409a4161805a014c143801913a2068c0ff8470826b004c0c083768267014ca2082bb03f9009e09a805f0026056401681612a6605b402f8013004e00c41bb402780a6017c009816d026a041c0df813302ea17bc140802307a2188c314802d02c2067c8fb8027029104ce099896682eb05b402f8053026a041c0df86230c5200b40b081970bde07240f18d2102e9072652c81e7161609043d94175805a067c0298bfd02f20524484416d805a017c029813503f20f2c1e78107037e18a40fe41618026059c018837f07960bca09ac05f0026056417182ed02320dfc23881f9003207f2099c877252d041e01c803105e5017e0d1802c804f2ff4013402d900a0cf40ee81070059009e013802080a7014c02f81f900420f3c083ce9b04d2094480c82071fa9017e02f834b0346077202fc34b03ba067c083834b00a6004c1d183a1026607e40ac959d0b7656ac16480db05da4fcc02f8c8d14362aa409a8b59172a0bdc94d8a26826b31ecade887316b64d2c5cb405f80260d2c0ee8159020e014c09983a30b760b240fc95ab05da4fcc35c83b50caa0dc4a8b805f0176083c14b955f04ba2d5c12541338032041e0838052825702247e1411f8dd605d206fc251213d018e23e91f51211014e02994db0256014c08f80df00620d2c1ef802104360ddc119959d2012018a095c11f01be00c497183772882386c248848f00a60d2c1ef80210502082c10d802302da058408c85152b3a0b5c176920909b2053c0e4836517361abc6058a4f016a3e3a08fc01301bf0d2c0d1816c80a718440ae83d1035e004c018811f037a0ddc9718e1b0d46014c95188ef243a0a64176877f246a1f4c248891104e60532029c01300624b8c02982ed2b55014e0de8013035e047c3f887c10cce1ba4318803106ee1a8c2c8859725c605841ae81df067a05741e882f301b604acace80df19de014c1178057026a074c015825d03ce3af47798ae71e4e0c040998c9683a7097c13083431e12079c75c82c7240609c209accef0d1604d40e98269046a3bac3ba8c9683a7183c1a19075068a0b1c3ba882d110e10da09ac02b0eba437c88990fb192e0bec099c7ad13be2e4c2c08a6080a7004c01892e301be199c37486311c360ddc0b0835d03c20ed4918820d1152074c8f0872b291a190c21f85730856014c34582b103de196c05b88a3107e0e2411a8269016a3daa029c053040a076412f8ae712b104ae09a81330256190a11aceeb1dce1eac76e41df832e0cf20ecce7504be39ba08fc031241e004a02fcd691ad6058a018c11f00be00c40c082e305b60b8400982cd03fa0a1c900837306d205b40a7959d245a05c4a8a85bb05ee40241998235039309d417f86f8829f0ba4897406380c60aea08fc03105c2004c08f8281040e07240ef411f80320b6c17082cd05a60f7c18b836b06da046c4898893242e26d202fc2db03b205b400982d3059a0b8c018814f0526060417081592b3a48b40b895150b760064804823505d2302c1348fa7232a45fc281805f0c0e311c08f8182846b459c8a78fa50a0a0a32103c62928821a6c15a8cc883bf077c0ffc1590025077e3148019296e008c1be854d0b360ad438f91f70915076600982d3059a0b6c018814f05c207261e781688063060417182db05c2004c1e88031121233bc1b981c92b3a05c444c85bb201220ec3038c47099a024c0a68721190a1ad45738c82839306043e041bb89e2094a0c0c51305c20b8c0c083d100621eec009890906e607240dd81bd0f760f440b885bb03f620ec3a48c7e839347dc3fc883b02e216ec16c418185b606040e482db05c60aec0eac7950e3204020e4c013059a0b4c0a7418185c60b6c00982cd05a617d40a7c3df062e195208cc169079e0dfa083c1f903f9016602b818280a70974130802a805b0cf40104013802600642dd81c90c5200b41e882810046008402982b50a9a054c1ed81c9002618a401683d1077e00841a68023050200642dd8053056a15340a9814b0c1a25fc1498059020e28d420b816d071632540a79314820f004c00c81c90c5200b414983d1077e0d340108053056a25fc01182810b7615340a5815300b218341c289f107b6105c342883080b3149c64483a5179e2a9c5ac839d046a026c0c0829118621b3caaa8c6480a707240098629005a0f441df8021069a0064540828b2882014c29386f700b62522029c5bb254a0ed402c894900a60e1451c805b1355014e520805b136d00b600982d10026081c029834b03ba065c0f080190b76077c382871b0f76041c0b881a1023211fc22f845b13ca11ac657802d03b2075208cc1df00a60d2c00980190b76041c0b880f90e36122c45581dd032e0462083c1df0f76004c01881f900a60d2c0ee8197039206ec0d780190b7616642c9859d0b3e059441989db05e6))))) (q (q (q (ReplayFast.packedGroup 6 0x67438e88ab02c20dd41a980188077085401d80530026007c15c921680a70854102803b842a121c35c8627090605b40a381f929fa084410b805311de1fc40b8803b040203cc0ff4217915653da108c14700a6004c10a8627028e53f4a7b88ab09461fc410b8b030421085e178951b1611084610a8483028e189c0fc94fd29ee22ac3d28129000a1c240b6848708fe56744ea875b046a084417841f98e3207e20a3c215090e11fc313848302da08cc9049533002619f40d786b901ca241410b872f12d24e1411b87a50eb6051c7508a9b1ee202e4886423780261cbc07294cf12d1051e5ab814716a9085e35c81af120a19f4072820b11aa1c2410b823511e21fc4455894904821cd40fb8236848309e47854237802609341b784c112b507de5ab8b5504a20c1c0fb80e2846b344c915423381f20a6210ac2150466139c90480e50902007c11a801305720a1cace8692846b482428981e68467004c3e882150572007c11985bb2b360a1a119c0130fa2085415c801f007a06bc0b680e50b7605c40f280eb01f20b841738a2b17b2460c034867d27421f1210ac1b72836245400987d725b211ba0b6c01323ee05b424182b70fad05b68fb816d040e08542378205840a338468e82631b31081623f8204842b1c740ce941b1229083e3b482cd067e227c56a4207ab021f5c0739216840b11bc243921712a609ec6ca416d80260adc0b642018ada29120ffc793245632820b6c7d10c4e47dc072817f291e07e409488ab001a00143f8837502c253f40b680190f1e49cc9ea922b2b3a103a0fcc7d103df1c54a7e41eb8cf60d4c39d41e780261f1200fc4f9003e48220f1c73f246e04220efc1c51a1507761c3802a82bb05740ecc44f021106ee23b81ba83ab004c15b41c980261f2c32a81fd288253f20ddc5f9035e18243ad81a6805b0d4c016407180e204220d4c15f074e4a2a0c8c1910211068e22d81a1a7ca04260098109187206840dd8c3283432cf40d181a9034215dc5dc41a3951606a40d18a050aae06845dc8c3d0706509444b884d1bb62cf20d1d18d185616942a585cf111a49ac0d18dc11875068e0d4918d185606845dc88bf187906860d481c90342068a0e9c6c303030e1c0c041c9821230e400981bb8352039460e81bb247e23940cc8c23151615e426841bb8026039460e9127140a30ec23c830b151506b61cb89f6821330f400981ad16fe1ba40d4838702122a2c1858c330f8e3ffc2d481950b820c8c5024109835206b40848b7e835b004c37481ad0f8e06a461e8387004106b600981a9187a06b45dc9127208a281454580ff0af205ea0d6cc3d03520e0c0d68a8b167a0a7c425929d0616143c61941ad82a206a41c8838305660eb44ec8c33224e2812084c109072a05ea0d1c1a3187506a60098be2820f041c14341a39866144c0d1927b187a06a4615404381de010a0d4ca8b0b52152c1c38ed11679068e61981a3140a30f45bf8197a5820c8c0cb41a39b82144c5458c2b16fe0c0c2a58c1d0f6e2cf20d0c771034230cc61e813f16fe2cf414e83c0834330ec6198d8f1515067e00982bc832f4bcc44b41818d6a00aa0bac0350fad006600c816d85ea1e2c177416180261f14a7e415d848653ec21a86a50c75056e32986250a464c4206cc83301b104d600985bb0c7d04ce009868d099a2c4a08fc2a306b10466195932e820f17f439389088203004c6094077a24e06b4506405f80be01da04bc5bb2b9e05c203bd48f0dfa1f5a02fc0130f8e18b432a920503f900c600983a880530854108879a804f163489f401983420bc2009c02700261af40ae83d1012d004e009801907aa009ca7e4019804e00c447640138052009c00c801301ca040437e88ab05e20dcc1754013802600c600c8027156e53da009c031004e017c0098159003216ec0b894fd29ee0f3c34d920f0f4a01dc9b882f080ef1aecac9405f8026056400c85bb033e009c080869b06d20dd41ef923100be1c7c15a823d28362ff44a9802104c60f8473c80bd1335017e00980190b76065c08083750d3648c40ac802716224a849b8924925ca506c0ad80768063041c018805f056a0f444fe92050203009ca7b405f80be041c0188013004e523c588869b02024a84073958109be1e8435e811f2989041e01382948063004c0838031004e04640fc86bd06ee1f5c37e82f0823f50343994119820e00c4013948f0fae27f4902410780620aea080c9fd0d7d00c6018805f80261eec1ef802700be0da404bc2ef05e206843eb405f804e523a018c84f0061014e0d994f6806300c400c87bb0d721c7c38c8053012e07543ab801300be23a44fe89010e121d3c3058d132af2156450f92d3004e48b4100801314b206a408083cf04fe05846f34101804e147a02fc0310f7607540098027036a06cc0f5851e80a7287c03d856d120a112c008934080631eec014c46f004f009c1a7813500520f4402f80130302081c018810105da0462018c029026a0f44099402d8f2a1e6c3b388648053014c0148623037e04d4013802d000a04a40fe402d869e1ef43c38106805304d40138053005a00c44fc8028806347dca20811f03f21ef401880130c8a4b8c248411fa8820d3c3ca862d037e27942dd826c805b00b409a8053004e0d3c00c8029023e078c320816d0bc205d41ef83a119b105d600c8135004e) (ReplayFast.packedGroup 6 0x482c1168077144237920bec1230d5905b60678e0a82471c8c72687230e4a0902088c2ed0fae1894172402782d2009c01980ef28960bfc610886703da0b3a02ac8ef03cd009e0eb812302a605bc2c488b1004e05fc0b480ef05ce03dc3eb948f1bd6022450081110352013c0be8b8100aa1e3c24b412382460aac0f882ff02d203bc0b6833f03ce2de416841f1916205a417382dd0fae523c36b8dea83db1c6c10b41d78556048e15c8df3063e05a407b8363054a07b445882ff02fe0c040eb8fb903e2048c04483691fae0bf456582df041e079c7f3412382d2523c170812283af05a402681d714020c3c091430182d222c492e83008247048ca5c41ed82d207b4180c90913a2523a0f6c16901ee0edc458817f011228042de804d06020b840f6823e860322c402686d706010bfe17f93b686031d1c18a82b485ff05640ab8169292e294c4e881bf0852242217dc71b05ef176c10b42f5886643aa179d0ed21de10bc87542efa1d61a0488242eb889e18ec08442e988660422172c7d715ba523a034c06902110b8e27f8496858f085c01041d186f607443f8419181f20642160d2d126bd0aee20e810883bb1abc0ee41b197620422095c1b100060034026846080ab0c343c2817c805f00bc02a81b705760424185812b07ba506c9da42bb88560b0409584e3224e0c2c48c899c8257015427180e50b920b04190812b224e239418582bb02120174163920c825704ac0178055083a159c56387d682570b04271830b283604aa160c02f00aa06da03bd12707fd00be2da802f00ee015427182c103aa086c93684e300aa01dc01780e50582075410d80230b86042490582d704ab18ec2fe8881085e10d412a8e58858325f4395402f80ee0154271802f0e561b64484892919b608f420e91271231004e00982c085b7004c1bc42d9802618da169c01306350b46009846c8507004c14142c78026292a162c01312d10afe009954c857b004c6a242bb802627d215cc01309490ade00986d48537004c14d40a38026028a15ac01306590ac600984a6854f004c23c42a580260ae2151c013127d0a7e00989428533004c15f41a58026069214ac01316e90a460098bee851f004c5f2428d802629da145c01317cd0a1e0098bf88503004c598427f80262e9213dc01314f109e60098bf284eb004c600427380262e9a138c01317ed098e0098c0684a7004c5ff424b80262fb211fc01315b108de00989fa846b004c5d4423380261f0a10bc0130f8d085600987c88423004c1d7420780262ce2102c013166508060098a7a83ff004c53341f98026291a0f5c013150507960098a848337004c4d6417d80260d6a0b6c0130761058e0098c1082c3004c59d415d8026303a0a3c013181101ee0098bae80eb004c5d6402f8026138c01780750046170c51d81592b4d01d62cd87a70956108ca2a402f81ca01d403d920b004601dc02a84e30b8601ec084936b01ca17248938a3b005e058203dd2cd0e2246f203ac07709c64dac02a80e50b921cac36c86db12120fec11f852f084a107400285df0212482c03d912700ea058203dc4e303360fe203bc4e326d6051c03b807b04460874494407b8c461a1c223863d095d01de03b808909c6170c46f4077812a051c31184e326d601544848723043a178c2ee8687002e15aca89807b0b3616741be830b09c64dac8cf814700aa3f3c2ee856b0212039437483ff1cba293c3b784c9152201dc5de8b4718ad051e966870b09c6107425484af0b3a4b34385856701ca449c185817108c6551c17694451a550156271805501ca18740a393930d89051e27180550e2a14bc4d1405582ba166c2ce85c901ca138c02a926d0212051c8cf8409061627840b085b50bba14bc9c9852b0b86058c0098d7e82c3004c1d7838f0611057627181470b6a1774297939313c20c2c072805524da467c20481090b9212a42558709080e4e140ae86290ee6004c1d7838f0dbd051e271871d0e0a05fc0a38015291d04ae09584ac828f0394271805524da1c74a8c81090d36523c09e920b0c762504219846a80ab138c0a380550e3a1c142ea817f02c200540ce416182fe138c07285c30c5200d419b86c502364e4c4c4921080ab138c072805502c20efc162872e82c3015407282c509c6058202ac4e30c5201540b0c9a52a2e53da0a3c4e301ca051c2f285e30a5e162c9c984a90d8a01563148054828f138c38e8705144a051c3149517291d051e27180e50d8a4e4c2979354802b1a6c11e9517000a005422a40558e1253f2016cb8f2315006600c858f0b32164c2cf803b00aa1ae40168163291d00b602a86b90c4e120c0a391f702c219ec3e9802d11de07ac382875710ca482420f922b041a191a0b0c01300aa1ae401d80190b3e164c2cc858f01ca058c4b44055802600ec00c80e50d061f5c273862f007a103c28987c503f900ee009803b00321a0c96c859302fa0a1a01dc1470032167c2ce85930b32163c07284830c4e1ae438c87090e3a05848fb803d0416235401d81e502a6015201dc013007a47dc2cf85930b32163c0f2815502a620cc200840f2ac200ec0d241618b2616642cf858f02c653da0a3c1af036605fc02981af036606da029c71d29ed00ee08685d28033004c072816d042a189c35c8487007600643e287d32a5e07aa00cc03b01ca05b410a871d040e)) (q (ReplayFast.packedGroup 6 0x1b408441db88420422067c41f021102462b68108811b08ec2fd8239001a076c1098003115a48046598265011a22bcacd846f244a17cc00281fb0122033a153c33f1a750a8658c807a85374b042ab81030646201a012c15d004a449c5178c95155a2d840dcc397037206b20d4c387000500a60ae8c9503a63152012c15d004a2ab46448d8f19250096556851318fe32248d1888b01621b2c0ae821705360adc19f876902ba085c1089147200a44cc0d281a9077a00942b8802921fd0a6e19f8043034a067c9a14285826220f2118c2311cbd09f62cd859d011e0df2135c67f0211047e275810882271394084402581de15c423980570226144c23b8c890536047c0848025138e0074294826b04fa31f45ea880918a509f6644838700f909ae5af83591649047e14d84d324ae225c3f980cb01362d7c55e811f164909262e482b1152a29cc1538bda8057248401590ef049242ea133c71b0ca9098625d849304ba091476641a98352069212cc595003e1222123d0c9085e10d47124017889e04241238259002e38ca12cc42f086a38c2123c44f048e0422126c00304ae09746e44247a21238d42189102816f02dc0014107848653ec21782f31a3e40fa074c1070e3a1c7c12640e3800603a40718433129109060e591f6846b0f848ab403b8076506c3804231a30a10cc8bc420ba31e3994219917e8407008c13241f58702000a0f9c3d71a6902de05b84fd0a2d07c610d81d481a303448ab41e99e2a375478d844f05d107862798d8882d702749f7889502d621c41dd87f31d59077ea7e93bd03f9075e6a481e682db049c4348366827705b409d41d18ade04220d4c211118905b61c08387179d04ee13183850469033e69a83ef0006113c0848435085e033a08cc30903b1033e6e982691cb102f605e82bf0579030600c898680c3018405eca750579018619f838b26f6144c3b482cd162a0564947903d252e483c973940d1f8e03ec35187a50eaa07449fa8f390e7e02f402b80c1154626e4521834100c20fc4460810881830e5cadd805b157d02f605e83972b762d4c08c8abe817b2a8c4dc81191485020e219813c808328ac41e4017a20210cc884400382da005c060813b00061c9c2374003802e04ec0608003085a0baa00bc0030182005c0b6871f0e320baa00bc0c1033e000c06782eb01821c4c393802b0082005c05e81a9229e4574785916503e6020a067c0c100ef08740ea40418182082c0ea4017802e24bc37280030182075410e8040802f030400b869b00ee1c6495040778006005c060804185d61c7c0cf40179b9e000c060802b1c9a005c04882ea802f03041338e0b0e460f32001c0c103ae00ac0ea81e10006005c6e782671c16082c10c80771c75005e00180c103aa07840eb8017036e082c10c80770405005e00b80c103aa07840cf941b03bd005e00180c103aa07840eb80c30082082c10c801700ef01dc0cf40418e720fba00bc603225200f40cf803b09d6005a001c0c103aa075c02081b700060b1a020c0c103aa07840eb802b02da506c001846f07ea010413381df019d010675280c31c15000e0f0820b04320874001804083bf3c2c39187270e22000c7818f01086a07a40848ff306250106020912e83af04ec0b6c19f018104ee060871f0275035e228810880630ad401880d68183077c11881df02da075c09181f1042e12cc2ed952501823a320ebc12304fa0b3c2ed821704fa24240b688750246137418981d682db048c120816d059e0bdc142416d84821f5c484802b03be21d4091827d0e42075c1c6831309c205b20ebc1d70056077c0918721000607d41c642418d86077c120812282db0424905816d0866030477f42418e3608c20efc1231c5e373c0ef8259048e00ac7058e21277a51040f8c4830e2e1c6c0f8420f89ce04220f8c4e70d5a04220b6ce2f05ea43ba001c0030e361c9c01581f10212077c393871b00560e34219820f018205b477f420fa1d605b600c816c83e300ac1c6860f0dd210ac273816d03ae18d432d88a11146206c42981df11360a5c4e086a921d5077e71782611b9d075e70c907501823ae20b6c7d7201247dc24d822e8007000c091c1230892229a091ce2f0d66391205ed15d1c9a07d4844400383aa0bac01d80030212482c00b8005017a1c7409494f4817b00ac1f78d35086a05b200bd20b27e24d5c18c400385d600ec02080bd1022005c00189910ac2100c057800f101a06143a1812302771c741504123836e08641014003a012048c0018005080a02b420e86dd0d1e1b140db4123a0124fb4208862b063102f6175803b0246402409d81c707de168c05e80b91b9d071e3a893ec8277071c0ef4123885626442b0880d02461c74726826b22ad048e020802b02461c44897821908dd048e37481d703d204ea020c31f0246010417581d5007608b443790092416158440681ca82773914841915522a2020c30788a11afa206c85c954115863de2020c123063e1c9c38f871322ba3934844802b22ca010431a81d5045a06a409d8082835310ac356803b241501de03b87270e221c7401581a9021200bc37487af015e075c0f881e91ef107c60178a2083d302f40618e7083af38647258e4503d237920d4c07702461c9c17580e5063e10ac905817d845a075203bc02f01ca048c18f85b506164b34057810902fa) (q (ReplayFast.packedGroup 6 0x15a403d806b0656014c01f8b73008e06644308a7280eb0214289808d00ea225a046c06b0aae264a03ac06b00f601d405984cd010a02340a98557054a0abc1958053007e21343f083c5024e04841c580fb01b605c449385bb16d21da419f885a8167155c157832b26be0b044478897071620043f9812706ce03ec43f408d855e0cac299809109a6495c160889707161fcc0598b8a80eb1724042851300d601ec1958053023a069403a833f008e1c1c5434075807e01ac5b58cb914ad011e152832b023a1da419f8a871a06011ca72807280b333b467586930399014e0298bbf00ea006404280590cf60d1c3b4808d0122083c17a91ed03b2150c0ed806f29422532046cbdd00f6021402c8075104601ac5e89257112e2134446926b068e1da408e838703520414046838b0d4e1ddc3d88c030b6102360358bd124ae225c3f982a91fde20d442684d3003216ec08e939f092212340d295cf23ea018c08b80e9278101d65ee806b004a01d45e8919b112222d4446926b09ae021402c83472afa192403d80250d5e0e1c3d8873f042e1e5203ac07b17ba02142b48025055a01641c3830b00ea02f41e140758d5e0d1c422884924d622d43d8873f23fe192455d826a80b300fc5b94053807e2dcc042851300a609cc5e48ad103a6208c5e84053810a144c049846700a6402402c8075004a0eac0cf82ad1dcd01d623380850a26014c804806b0aa219ec4118bd1099a55fc4468863011a01d423a94b307e6078a046c06b2afe225c3f98093010a2b44154831716523fbc04f809102ba2f0a02cc5ab00d615440498467010a1a9c04686c280a7119c02c8052811b19ec4118bd12afe1614679888d07e6218c048815d021a2b445e14059810a0d1c03588ab0fae0a4c0cf808d0cf6208c116805917a1014e0db948f00a61b0a01fc07b02060214035803f064616d43dc830b005e03f453988951789040e03d810314e60c2c01f4103804a01ac081807a821b119c13f82db260903f608f81b0810b2f74035807b010a2f449608897109a3fac1978bda812f16e4a3d4085810a0094035811d06160394124408580f60214374823300d62f6c2ae832f0566025c0cc8bd1007e16a426b919b182e35041448b73111e2b3c1c5811710be200419d8b8b01fa439c8b7812d227a062479d90b305ca545c99e807e812f01ac08e81a514e616d4124854f010f044c0d8408580f61ba411988f480d727c4035912717a101f6072802480db1c8c14c406b8b9227c403d810d00d6370403e808480d727c40868dc113e2021c08687690ae201ac15280ef124e011a035c9f1010e1724035810d00f601f45688a7080d701ec086806b00da172403e8a6880db1da408784770ae2015c2dd80ed026205c441e89270a52239c2c9806d006a00dc25985470aa6495c04b8413111e217c21d864926161c6c14c949680d7043402b807b00e2495c26988970fe604e423b805700ca29a4a118b1c80cb01ac03285bb050a03b209cc07b24ae225c3f984d30fbd043634882a114e5021e2e489f100f600fc043814b16de2dc46c795bf021a295c446918d0cbe2dac07786510271052e03d8691283e06a4597408793e2052c2e4808700f5043652b810d16d1052e07780988283009415b815c827307440a0410d8b760c32078c153034902662b88a7e810f00fc0d48b70810b07fc01f8a5680fb02141aa847717a20e1c00182a900fa021c04c80f10b7603bc41e88e700d6195c26e81d500bd03c622d80670096011492b84d309564f4c44884dd0d9222d464e8024810f11dc6de810d01d901f61c38ad100fa2c72042c51301de11dc2b88bd1007e2dc45e48d4d0ed211cc8d18057111a225c32f87f305520a9c04380851779021e39f85a50a9616ec04c850902e21374043805f00d6075201fc03f070e2f7201fc03f061e16e40a9947a807f29cc078831317a21b3401f89ec81e30c3c0788003027203d2078c30f06262f448da92cf0e7e03c42b285b905f205c40a581550e6e1b8441e810d280e019c2a992571116223c0588889233a2d2c53743138a260c3e187832306260c741c583930bad0c761878325063a2f445698bc6863b2f44189830f064637044f4854b0b4a21e48df431397a20c4c5e48a6b00fa2c82189cbd12346225c4268ca716550c3e5e58bd125060e4c59541c386560e4c32681c31e620c4a0aec2df05760bd2067c0cf05e9040e1ca83230206520c0ae417b857612ba0aec17b165100a604882bb021100960ae802502a611c4014415d863a036c0128195145e0c3c644815d192a1b049608b9b112e213418f813f17ad0c7e0ae876116c10c76187821702ba0aa40cf8fe68637029451543178552233a189c3230206016c15791f085d3042448782e8861f0c2c012430d82a6065493b4309857612aa0e5c1af039506ae00881aa84b704a412d430787ce000a16bc0812b35021e2c98086826b039409a401583660052011c02305ad074e23381d28607169c25b43018eca1cf217fc941000509662c4825880ff01fc14841a7835e069a17ec42b081d0bde215840a8213114c08442f588960422174c44d02110b9626c810885bf138408442d188820422163c44302110afe1fe8108857b19f408442b78cf20422037c06f02110ad63328108855719c408442658cee04220fdc6690211019e033810880db) (ReplayFast.packedGroup 6 0x3dc00585d9244611ba01cc04d004606cc00f800f022a063401c80bb01ee296c389800a809b008c007811514010116011800f022a2804011835d299e0d7400f800f0a8614e40a9818f02ce008c2e391c3144500e601985b105be296a011c30b001e03dc00f931711d606bc011819d042d008e00f800f022a04e498b8a2a803f008c027808902a601ac0c7804f06160134011801f001e15142a185390a66171c0d780390bee09f401f82e1008a151429982ed05ce0422022c045142101ae026804f0616008c00f800f022a15142a18533031a054c0c280ad02de4e642dc803f00d61c9c0e282e1011e2842035c005011601cc40882e905ee023c0ce81b70e3201aa047c2e105da0b9c084804481170224170821b043a402405f4089833a53da027c19f009b008c00f89090d86008ca4789090c52007c007853902a6171c0268167024d0136a47830b001e009c1768d490589008e0078115158606cc185801f011e003c08a811701a615142a185390a6606340a985c7031e059c2d083570046077c026804f03aa0224237821d048201aa044c7190e9a01ae05580d6809f00cc0398a31043603cc237810d05e101360cf81de80470134011800f02a6007c047818f022a0634027803300e616c415e806b01f6072c3eb80f9126501ae0078115031a00cc2d88073057a14e40a985c702ce168435181b30a8a150c38d870f0fae08340de823b0c8e2382027c04d0046003c00f830b0a8614cc027810b0e361c8406b839f0fad013e06389290fae1c5407c80f727da093400b404d8046003c0a9801f0b8e063c1858115031a0c4427880c70222013490f8e32809b059c2a285390a6600cc039804d0fae484c33a8214809b1514299821f04461e6410a40238616085c0078115003e0c2c0a9818f0b8e059c011818d0e3a1c8c393853902920fbc18c85a3000a1e7418385b101f5008e176819f03ae075200fc01f02a616ec011804d03fa0b24a7e404d803e008c0cf404581aa01aa011c00f027215fc0c28115031a006451585bb000a4fac8f6871f041e16c405d401f8046006400f8153031e066410b402382a6007c0c781990b76008c9f581ed23d9008e011817f001e23ac01c948f02521f5a011c19f0e4e1c7400c848c804306bc30281b6803f003c0c2857e801f2e2c00f800f026e2e2c00f8033031a512c007821f008a02f200dc75322a21bcc8aa400f8042006c00740219716007c022818d006616c4a2580210dfe03a200dcb8b003e01140c680332896083410980bc801f2e2c00f8045003606bc18d8023031a006c00f8b8b0066512c10d80450042003c38d8a011211003e00f8b8b234200cc0c6944b043606bc022816702a6171c0078a49003a06f4484808b023648442d080c10d89008e0c6801b003e2e2c8d080332896059c0a980eb043600cc52482c91211006e8d0801f171600cc0c6944b0456171c0b38021008a067c393819d0112006c46f800e803f008407c91a102ce1bfc5c585c70296007c391804f0046280402680c505ba05f2084c7230f32079a062c14b003e2e2c37f91a102ce03e401080c5009f1c8c38e872701ee067409781af05c200fc05f90090c5e123c22f82fd0082013c084809103cd02fe0ec811905d60d841af82472151007e5c591a101ee052c01081670dfe054c2e3817f017e007c0ce890905ce0bb438a81230256079c515808b1c522932091c22f29bd007e05f80f7171603ac8d0817f120e052c01081670dfe054c2e3808902521f5c17082e705da341c01f8a2323ea14ac29b801f0922079c3cc872102462a240aa88d1195105561dc835f026635ba05fc0f7171603ac0bf89070296008407c86ff017e2424097871b0e2a00fc09180c127da005c0ec811907720d8409982088297008437f8216825f1d7c0ce412d856e0b7c01440d58296306a010c0f72342059c5c581530b8e008406a808916ce04a4101897281ab054c5c591a102ce035401f815506ed03562e3835d01aa36540968a1121860b8413740d586ba0354789812f04a2431a097cd9f0b8e04b60448a2281ab0d742e3815b011203540968a2281ab02242e380d50e860b74026812f1445056e1af83612156055617094f6827306d40d992cb007e284409c814b86c20d7c8554139836a06cc965803f18362842096cd7306be367a062c153133d02fe04491d681730764055c10b04621324265406d85c60072017c02f00490146259802509aa130c09c812d00da02fc05c80c50dda1bc40288f2107ee3b9a028c17b02960a647728cbd197e187402880ab1691052e0cf814b1dc9031605c80bf033e3ba2036c06d1cee03140cf8f6c80db009409c812d0dea1bb437881551f1e3e347b5822900d9055601286f10dea135409c812d02aa0a647b4861d240a07320aac19f1ed2052e1118265240a523a09cc4b3033e031a096c12d033e13a2096c549033e3782093d2110d890436152815a82071ba40cf40fd8dd61ca401240fb8a66150c17a40e9857a09ac10a40cf8992134c14540bd9402523a05ac0b51f9a3fe41288e92816b3a4c05e8f3d10ce02d46fe81f10d1102f67498ff92a2e09a480740b386a6079a046c7310049021615e802480f70b3c50193bd0e9501d6395802480d70ddc01f4053856e0092023c1fb019d00fe035803f00a6016c567403f80a62b3c03a8bd1010a)))) (q (q (ReplayFast.packedGroup 6 0xf402080c280271a6ca0d80dc800f00140038013009e009c0a68915036e0454010404f80260014019c0190919009e11381d4802716ec003801300c6017c0cf802705ce04ba009c61d000e0014156816f030e48840b88167002602f401981d500d601446b481b08067089c1108cf8802718742dd8007000a035c01981bb010d001e0098103000d004e0278007002616ec00282ad00a21adc0434051855a001487b910d09ae04ea027c065000e013c30e817300a200140444065800e01dc02781870236019203bc5c30179019602780070c3a05cc2dd800502b6054c05781a309aa0222027c013000a242408a8914800f004c03e8027000e079a013c02703fa009c002801923da061432a402780c603f403b846e8027004c0c78026800f017c3c38006804f16ec03e815f02aa0692009c18f000a004c02780e725a604e42a18535014a01dc07e806303aa345c013823d012e01940d585b71f25013e0c78013000a013c04780ab0032017c0d180152abe0382047c08f0026013c0d7818f000a06f4311811304b21192041c4fb05e21d8c05d890714b5013e0c7819f0fad004e0278013031e0014062801901ca020ca7e955f01c253f40029517125103960c7801902b9031600c8063000a1232027c18f01ce02ac31c80e519d2349a009c5bb031e06fc0c781b500a603140098111022650dc9b18baa8027063c04281b500a60314047807d026a079c0ea8005010653f40b2813f13f2013c00941bf818a023c2e3800501ce02ac67486e7093e096434e418f831e0086010818709aa001424682bf2a1e040c061c2ad000a1f5c05b892901864e1477386ed1dd1008601081b70c3a059c0b781030236244c0d841b7836e01dc484418f800a0ab40818d5d1ab6063c12181e1035e188c0b3816f0361063e0818005029a061e30e818e81d3061c00540898dd203a2012c089004904b6096802480431ba401041bd98b20092028c6e900a100fe25a803e83771ba470a41b585560092060c0c1004900ee01d802482770d7409d41b18c3200fa021c043007d006600c802483570c640124007800e00920cfc1ef004906761ae82d8833306ac012418f8dd248120c6c3f500490626ad9803e830b0d74182417d860200fa0bdc19d004905e6374897e82e71ba491141718dd2181209fc13f007d05be3748b1082cf1ba4808416591e200920afd4b9007d037637480dc82bb247c012415b8dd24afa0acc8230049055e01288e3007d055621c803e82974e4c012413984ee009209bcaf7004904d66c6803e825f56ac01f412ba5ae00fa093d5130049048e0b98024823f4dac0124119a5d200fa08ac35d23e9044e3f8803e82231e9401f410d8d720092084c7b9004903f6391802481ef1c7c01240f38e3a0092078c71b004903ae388802481cf1c3401240e58e160092066c7090049031e382802481571c0c01240978cf60092047c15f007d020e396802481031aec01240658ce60092031c7190049017e38a802480b3056401f404f85aa00fa022c2cd007d00ce374823280630e9c01f400d81de06ea002c005033e1c7c393846f000a067c00c820f0e4a1c9c38f81f10006082c1348f231bb210cc78c4005808a00140d78030800b0114006800512120bfc02780e50065013e0328908800b0114002804f04710116006948f0fae545c45882fb29f900c6018804502f2013c11c88af054a16ec8f4404f808a506c2dd8159092218bc040811305a2013a022c00d2882545c0474031801a000c484848305fe11ac01887170106083a018c9090c5206fc241800d00060bfc24282c90066017c0e489bd02b207241a98655007e0e141c0815302ae20cc129803112c2073c44f82d2806712141648025055a044c26d805d0616056489380af0d3e0162013d41b0b8e1a4c3d0938f02be267c055400d8b76009c022815902e200cc098800f00c6523c073825b0f42003400585b102260692031c04502b2009c2dd955f00c6039408984db0bb60b2407e80cd0101018eaaf80270b7601140ac81710262003c019804f0b620034075801900c604a4032c1ed0ca9018e2dd874102f20b5c484404f841e0b94164804e808b0114031890929c2523a031ccd911561f5a022c063007e009c0bf85bb00ca025c00680050a5216c408982c7034a1244022818712d9025e0bf8065004e16ec11c94971212025c13382c8812f2424314815302ca069409a85db018d009e0bf85bb24e652e40b48a13156e009c0a98157292e0124018821f05c2084418a40818b762424a0d8081092209b404b40eb8592085c0fe40df81be28f2074c1252882098206bc7910f1a4cd206ac48f091a117c8fb85ff03e60fba069c98d2221025e04b82fc808f024402340c7a40a1952020c0690081031615a802481171cbc04540bfaac203c404b40bd8dd2085a05dc49f06d216ca056cb5107262e32055c5c711f64e2a047c71b0175006e00d87530df61bd48ad408b95820092035cdab1ad61bd46df404f804a085c37186ea801f171c007404d85be0092009c013007d00e63938024804751049de871f0075007e08f8024801f170c0d2400b801e150c00f830b008a00fc026800b0046386c57b82168047054c026818f02ce008c0d9800f022a045c06985390b8e0d5c8f48a2a8017008c01c800b2882067c0fe400b8072013401181b3003e) (ReplayFast.packedGroup 6 0x6c00f801d1552000401580330086009c002801b13920414422926b108602c46278b9723c6160c9a24033800a009c00d87a300660e4401ec8d9189d0006002801b189e00cc000803b80363232019c01b155100ae00d8c8e803b007c013801d00562b4400282b08057001400f80330056009c289803b188e00f40218b84807b192c8d1403b803e00745688026803b00cc015802701de00d401d8513003a010c5d0401d91a6223c42f888b105602c426685a702a20e4493493c92a0e2e846398c850a3a026400e8057098900ee19a8d22806b001462d4033800a00cc62d8033005610f44694033804e00ac56880050066144c1584033800a311c9f191a28057009c0158ad1156100ae0028a92804f009c014c01b028d009e0b08027005200bc01588d28053009c014802f11a6222c05894150086058a017c005052100a6002829102c2001401382cb0aaa00a453285cf111602c4a0a802f04ea04ac39f866103a24af2017c005004e15540148a650b9e00ae44580b126ce0a52014c2cb01e900762b8804d0039009e0028029111a0a3426681eb29661cfc9678027014500a600288d30519009e00281eb051a13342898201284e2234431847502ee0fc41f9800d04f5008600285a90b4e092a00fc237003e006c514401f8036069401080b5004e02bc34f801f1e6e3d1c157829d077a26ec0598f34804f008400d81a5004e26e405a804d13ae154c04d8316804f00145074021800a1334507401f80360694057869f1e6600e47a3401b800a449c2da801b023e0c2c2e48a95000a172400f8021000201fa010c0210b6a006c08f8c968043009c01085c9003e00042da801b023e06e45b140278b6a006c08f85c9003e00840008162804300142da801b023e0ac200fc0050b6a006c08f830b003e01fc547401f861607941858ab1003e015c0d4401f86162ac42da801b023e2abc00f84b9004e2a8c3a28020804f007c25c9481004316d400d811f06162abc197802f015e29545108de9053a45ec7ba8f670fde089444488010662290a00fc30b005e2a642da801b023e00bc6388005003e00bc2e48001004e0a3a00fc0050b6a006c08f9127061600bc2e489b1028a281a00dd127005e006c50b801b061600bc54c8021003600bc014801f02b22e1c19186ab1691007e010801b01fe007c2ad84b3005e2bd458f816c8053006c2e48029000200bc6384029800a006c0178c42804f263c59f401b800a0c2c0138a93004e449c18589b90042006c00f805d004e0c2c0178a2109322a8a00dc0f90035009e00f8415004212cc89385c9013a009c6cd800102d621c440987f325b615ec01489e302b2272a014d1271465009e00282b1000a008400f9127021215a450788950b7e0c8c5554021800a0a440178287003e0c2c01093ef08b207e2010c01f224e21c44098027046e35e4010402790d6217c00f8415224e0c2c0cd855b00ba2a9495b8d9d040100860c580db03110076002810f05761714029800d00521da41a491ff006e13bc4df401b800a157c2da81890a222c8c20681f4803300140ef8654802f001403d401382460342008c88d10c6222c415849d23721b24209807505ea1a9c1f88302801b02440a04009800a098409293bd0299001e03680a8800b002408181d5000a00ec003821b0049001e00481030032001c00281d904aa03cc07140098036004c00c8007000a16ec8f6801d002e002400682f301a60e1415280110096012401080790912165416b81e1005610bc177402180fa001c040810d018e01540cc864702fa079a008c059145611c2006c005002600648f6800d025200140098032801b00140098019000e007400b80090b7601f4008808d09124e5c24f845d001a079c003800501f647b404882f50a82012c515886505860362006c07d000a0032008c0130032001c0028009003a005c8f685bb0022538401a80408023004c0bd94fc801b011c0f34009800a004c00c8007003a005c03e8011001206bc0d994fd020e064400680730166172a00ec01300fa0014154801d035e06cc27d829f29fa090c06384d30982068c151401d855216ec00d8013003201f40038005003a0764175825d070a01640ab802109a612f413c4021800a001c0f4401d8552004c03e801d052e081200ec01300320014010803d05520a5c8f685bb05720a04037806900e2130400e84ff016a003c0a4826080430014009801923da0084269848d02520982010c01305520a5c03e82048037004c03e801b00420aa413184c1007a09c2010c01b0b76004c03e8019000e001400b80570042009c1318a27007a319425e80fb091626d42ce887d01b60694074819312160e2c09d886d02320c8c5ca403d800a16ec00980190079009e0028013003216ec013803d88b6122a013c01b09a613040108005002600640038017142a09c400c800500ae47b40138af30656064462f85a51a5e036c4da402792ea16ec03780408043004c00c801b000a001c00b802119ea00340028007002e03b47f18fdf085e019a00dc027003600146ad80130b8e16ec06082d704c1009e009807d0032001c00280b5034a006c00b8021826226d200dc2970552081a009c2ad000e001401080890026523c09e81790de2037c00d4013800a00842dd8012804316ec0bf8007000a053448a87d7091a242406a84d508be)) (q (ReplayFast.packedGroup 5 0x842e788970fe6016c0658161013e0a1a00ac23f0017002c000811d003602fa005c005004600042ab8a650b9e222c058800b002a06b45b24015802a002c5584015801600d400a80230002155c15483170306025402b81f50231005600a800b1741008e005802a802b002c00d8c8f000a0004005855714ca173c44b884d0c9a2d92005c0150036008c6468023002a002c00092c1112e21343268b628047002c0008197000a006c0118c4f070e00ca011c00b00460004191801b16022d6c1a9829d070e4382011c0010036016c0e1829b16b5002e00581a900ae006c5cb8005055200040c18b8480170e1c00a80010046002c01d92c1112e21340188b0a8017001401180150036002c62580250066006c0f390f6804b006c76a400b855200142d78001003604740118a1b237e002c0d281e71ffd002e1c580012582225c426833b0046005408b800b0ed61464022876116c5008e00285af0002006c3b4833f0046154401292c1112e213456893a500c200fc3b08b42806302840004025804a00c4019c181012603cc7854031800a006c6274025800a0aa419f87690002047400d8fdb034a00fc3d1819d0079008e0028c4715a2006c63d4015804600940fa8014804b00cc01181a9000a036c000832f0aba047400d8025034a307c5328d2f0b9e12fc02e888b152220ac26685d1016a14940268a97049e46e2012c00500020cbc2ae800b071600ac53285cf112e2c5c5b2402380020cbc00d8057006e036c09080231002211c0188039004a49845c49401002900e6018800100ae0cbc01b80db02422004423802300362e543268b588063000402b832f006e036c011801b191e000419780db02422004423802500160e2c96f8030806f001401b803300ae000419780150f46050c24a8c46806f006c647800500020cbc2ae8a650b9e225c4268033078e0052019c001023a006c0d28168804b00143b880010036008c9308606804700140008a651a5d005600a88c7253a000400d8023258204fc5ad81c1172d008e00a88c9109a00041978023078a0a745b24023802a231c94e813f003602b48d18c8e802b1dc400d81e7000a04fc000832f0ee2006c00c803303aa192401b8997019a03dc011887b004a08940e380150171008e00c81d50432008c0fb4037803600640ea82830432053a019c001065e53cc358851a804f014c0ec401f831a08d200ec03903e203dc23740018002007411b4001800a00cc00f8001004e370456882b080670004013857d012a007c01a918d190a152c18b4027946a00145078ad1003f006c00e8a28800f0aec048812d001a00dc003401d81de00040ca81688003) (q (ReplayFast.packedGroup 4 0x6400481a501e2042c0ba89090b62029c025941b026d003610d801d003d000e002800100ba002c001829303060a42001c0050002017400d800b019e000c71c800d1c65000e002801b0016033c000805d0006097c12b82451c1a0034a7e8e65277a38aa006c0f1016d001e002800708ae00042ab800b0042173c446886302020a4426690f8800f001c026800b0042008c00085570b9e22344318024800f00140058291002a000408e801b099a02d40d2800f00220c2409381a1014a03a40098005034e0aec0a580a7014a054c00d81e7018e04b4003800d0ac605d43c290090105004626680010aae002c01085cf111620ac00d810102c20a1c04f94a50d920044016807500a6079a008c00b050e00042ab80210b9e222c41584cd02c2027ca5286c90036009c0f3805f01220042013c001023a3e2c0458bdf10ba0214a2540158002155c00580210b9e22344318015019a03dc0d08023004b0094080401580160054080800b0042013401180010aae173c4468863004b05dc1434023800a002c1484015800a002c00a80230612025401284cd0521009600282930002155c0058021005a0324049824a80470014005801b026600b4080401581d60684002800b003604cc0f38293004600540c6821b0942009a011c0050016006c09980010aae) (ReplayFast.packedGroup 2 0x180050002001a001c035000600ba000c1030001001600289170001001e23d800080070014000891703b9000600280030002001c2ab800b0042173c446873f05222d340804007801600a2001c00b0036051c00380050036002c0678001023a000c498800d002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32917 : (runProg 6 (evenMask 217) (s32917,get4 s32917 0) p32917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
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
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h64 h70 h78 h87 h90 h94 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32917 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R Z7373 u16 16),(R u1 Z18 1)⟩,⟨Z1005,Z5025,Z1005,Z1005⟩,⟨Z1770,(R (R Z5778 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3718,(R Z7531 u94 94),(R u1 Z195 1)⟩,⟨Z1162,Z5274,Z1162,Z1162⟩,⟨Z1980,(R Z5860 u126 126),Z1980,Z1980⟩,⟨Z2675,(R Z6913 u70 70),Z2675,Z2675⟩⟩,⟨⟨(R u43 Z521 43),Z4212,Z7667,(R u43 Z521 43)⟩,⟨Z1371,(R (R Z5411 u63 63) u127 127),Z1371,Z1371⟩,⟨Z2155,(R Z6244 u16 16),Z2155,Z2155⟩,⟨(R Z2866 u64 64),(R (R Z7003 u70 70) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z750,(R Z4686 u126 126),(R Z7832 u64 64),Z750⟩,⟨(R u22 Z1521 22),Z5682,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2310 45),(R Z6570 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3079,(R (R Z7144 u64 64) u94 94),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,Z7401,(R u1 Z36 1)⟩,⟨Z1030,(R (R Z5046 u63 63) u127 127),Z1030,Z1030⟩,⟨(R u107 Z1819 107),(R Z5800 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),(R Z6809 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z317,Z3793,Z7576,Z317⟩,⟨(R u8 Z1211 8),(R Z5301 u126 126),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2026,Z5980,Z2026,Z2026⟩,⟨(R u113 Z2720 113),(R Z6934 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4420 u63 63) u87 87) u127 127),(R Z7711 u64 64),(R Z586 u16 16)⟩,⟨Z1418,(R Z5536 u87 87),Z1418,Z1418⟩,⟨(R u43 Z2218 43),Z6356,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2883,(R Z7027 u70 70),Z2883,Z2883⟩⟩,⟨⟨(R u78 Z816 78),(R (R (R Z4729 u63 63) u126 126) u127 127),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1599,(R (R (R Z5707 u63 63) u126 126) u127 127),Z1599,Z1599⟩,⟨(R u109 Z2328 109),(R Z6628 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3113 45),(R Z7256 u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,Z7428,(R u1 Z91 1)⟩,⟨(R Z1094 u87 87),(R Z5206 u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1875,Z5819,Z1875,Z1875⟩,⟨(R u113 Z2614 113),(R Z6847 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3859,(R Z7603 u94 94),(R u8 Z365 8)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5352,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u8 Z2058 8),(R Z6058 u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2783 u86 86),(R Z6959 u70 70),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z613,Z4568,(R Z7771 u94 94),Z613⟩,⟨Z1444,(R Z5561 u87 87),Z1444,Z1444⟩,⟨(R u107 Z2238 107),Z6430,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2947,(R Z7064 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z936,Z4944,Z936,Z936⟩,⟨(R (R Z1648 u16 16) u64 64),Z5732,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6710 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3311 u126 126) u127 127),(R Z7317 u16 16),(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨Z161,Z3656,Z7475,Z161⟩,⟨(R u22 Z1111 22),Z5255,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u109 Z1930 109),(R (R Z5842 u63 63) u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2654,Z6874,Z2654,Z2654⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4080,(R Z7643 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1341 90),Z5387,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2081,(R (R Z6100 u64 64) u70 70),Z2081,Z2081⟩,⟨(R Z2836 u87 87),(R Z6975 u70 70),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4620 u63 63) u127 127),(R Z7792 u94 94),(R u109 Z663 109)⟩,⟨Z1468,(R (R (R Z5583 u63 63) u87 87) u127 127),Z1468,Z1468⟩,⟨(R u107 Z2270 107),Z6476,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3007 43),(R Z7106 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z989,(R Z5000 u126 126),Z989,Z989⟩,⟨(R Z1674 u94 94),Z5758,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2484,Z6736,Z2484,Z2484⟩,⟨Z3339,(R Z7337 u16 16),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R Z7378 u16 16),(R u65 Z22 65)⟩,⟨Z1009,Z5031,Z1009,Z1009⟩,⟨Z1778,(R (R Z5782 u63 63) u127 127),Z1778,Z1778⟩,⟨(R u113 Z2519 113),Z6783,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R (R Z7538 u64 64) u94 94),(R u65 Z232 65)⟩,⟨Z1166,Z5280,Z1166,Z1166⟩,⟨Z1990,(R (R Z5865 u63 63) u127 127),Z1990,Z1990⟩,⟨Z2679,(R (R Z6920 u16 16) u70 70),Z2679,Z2679⟩⟩,⟨⟨(R u43 Z531 43),Z4236,Z7673,(R u43 Z531 43)⟩,⟨Z1391,(R Z5415 u126 126),Z1391,Z1391⟩,⟨Z2178,Z6298,Z2178,Z2178⟩,⟨Z2870,(R (R Z7007 u70 70) u94 94),Z2870,Z2870⟩⟩,⟨⟨Z764,Z4696,(R Z7841 u64 64),Z764⟩,⟨(R (R Z1542 u14 14) u26 26),Z5693,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2314 109),(R Z6584 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3090,Z7161,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3555,Z7411,(R u1 Z40 1)⟩,⟨Z1034,(R (R Z5050 u63 63) u127 127),Z1034,Z1034⟩,⟨Z1833,(R Z5805 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z6815,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3800,Z7583,(R (R Z347 u72 72) u87 87)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R (R Z5306 u63 63) u127 127),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2043,Z5998,Z2043,Z2043⟩,⟨(R u22 Z2738 22),(R Z6940 u70 70),(R u22 Z2738 22),(R u22 Z2738 22)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4508 u126 126),(R Z7735 u94 94),(R Z591 u16 16)⟩,⟨Z1423,(R (R Z5540 u87 87) u126 126),Z1423,Z1423⟩,⟨(R u43 Z2225 43),Z6386,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2888,(R (R Z7033 u64 64) u70 70),Z2888,Z2888⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4923 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1619 u87 87),Z5712,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2332 45),Z6658,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7293 u16 16),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R Z7433 u64 64),(R u65 Z117 65)⟩,⟨(R u22 Z1099 22),(R Z5226 u87 87),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1882,Z5828,Z1882,Z1882⟩,⟨Z2628,(R Z6852 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3864,Z7612,(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1278 u26 26),Z5360,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2062 8),(R (R Z6068 u70 70) u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2787,(R Z6963 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z617,Z4580,(R Z7776 u94 94),Z617⟩,⟨Z1449,(R (R (R Z5571 u63 63) u87 87) u127 127),Z1449,Z1449⟩,⟨Z2242,Z6440,Z2242,Z2242⟩,⟨(R Z2968 u26 26),Z7070,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z959,(R Z4950 u126 126),Z959,Z959⟩,⟨Z1656,(R Z5741 u126 126),Z1656,Z1656⟩,⟨Z2435,(R Z6716 u70 70),Z2435,Z2435⟩,⟨(R Z3315 u127 127),(R Z7324 u16 16),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨Z177,Z3680,Z7483,Z177⟩,⟨(R u22 Z1115 22),Z5260,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1949,Z5847,Z1949,Z1949⟩,⟨Z2662,(R (R Z6885 u16 16) u70 70),Z2662,Z2662⟩⟩,⟨⟨(R u90 Z488 90),Z4100,(R Z7652 u94 94),(R u90 Z488 90)⟩,⟨(R u90 Z1348 90),Z5393,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2089,Z6120,Z2089,Z2089⟩,⟨Z2840,(R Z6979 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z4640,Z7797,(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1503,Z5655,Z1503,Z1503⟩,⟨(R u107 Z2274 107),(R Z6490 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3035 107),Z7113,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z993,Z5006,Z993,Z993⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5764,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2492 49),Z6742,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3359,(R (R Z7353 u16 16) u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R (R Z7387 u16 16) u64 64),(R u65 Z26 65)⟩,⟨Z1020,Z5038,Z1020,Z1020⟩,⟨Z1782,(R (R Z5787 u63 63) u127 127),Z1782,Z1782⟩,⟨(R u49 Z2524 49),Z6789,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3761,Z7568,(R Z244 u70 70)⟩,⟨Z1172,(R Z5290 u126 126),Z1172,Z1172⟩,⟨(R Z1994 u70 70),(R Z5869 u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u49 Z2693 49),(R (R Z6925 u16 16) u70 70),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4252 u63 63) u127 127),(R Z7681 u64 64),(R u107 Z551 107)⟩,⟨Z1403,(R Z5522 u87 87),Z1403,Z1403⟩,⟨Z2203,(R Z6314 u94 94),Z2203,Z2203⟩,⟨Z2875,(R Z7013 u70 70),Z2875,Z2875⟩⟩,⟨⟨Z775,(R (R Z4706 u63 63) u127 127),(R Z7847 u64 64),Z775⟩,⟨Z1575,Z5698,Z1575,Z1575⟩,⟨(R u109 Z2320 109),(R Z6594 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3098,(R Z7172 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,Z7417,(R u1 Z44 1)⟩,⟨Z1041,(R Z5054 u126 126),Z1041,Z1041⟩,⟨Z1850,(R Z5809 u126 126),Z1850,Z1850⟩,⟨Z2575,Z6822,Z2575,Z2575⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3823,Z7593,(R (R Z351 u72 72) u87 87)⟩,⟨(R u8 Z1220 8),(R (R (R Z5312 u63 63) u126 126) u127 127),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2048,(R Z6042 u70 70),Z2048,Z2048⟩,⟨(R u22 Z2750 22),(R Z6944 u70 70),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z602,Z4536,Z7744,Z602⟩,⟨Z1433,(R Z5544 u87 87),Z1433,Z1433⟩,⟨(R u107 Z2229 107),Z6404,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2892,(R Z7054 u16 16),Z2892,Z2892⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4930,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5718,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2356 109),Z6682,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3180 u64 64),(R Z7301 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R Z7452 u64 64),(R u65 Z128 65)⟩,⟨(R u22 Z1103 22),(R Z5232 u87 87),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1887,Z5832,Z1887,Z1887⟩,⟨Z2646,Z6857,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R Z7622 u64 64),(R u1 Z414 1)⟩,⟨(R u90 Z1284 90),Z5373,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2066,(R Z6078 u70 70),Z2066,Z2066⟩,⟨(R Z2808 u63 63),(R Z6967 u70 70),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u45 Z634 45),Z4592,(R Z7782 u94 94),(R u45 Z634 45)⟩,⟨(R u90 Z1453 90),(R (R Z5575 u87 87) u126 126),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2246 43),Z6454,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u90 Z2982 90),(R Z7081 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z971,(R Z4972 u87 87),Z971,Z971⟩,⟨Z1660,(R (R Z5746 u63 63) u127 127),Z1660,Z1660⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6723 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3319,(R Z7328 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z187,Z3688,(R Z7500 u64 64),Z187⟩,⟨Z1153,(R Z5266 u126 126),Z1153,Z1153⟩,⟨Z1962,(R (R Z5851 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2666,(R (R Z6892 u70 70) u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u78 Z498 78),(R Z4116 u126 126),(R Z7656 u94 94),(R u78 Z498 78)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5399,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2099 u72 72),(R Z6136 u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2846,(R Z6984 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R Z4647 u63 63) u127 127),Z7808,(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1507,(R Z5661 u126 126),Z1507,Z1507⟩,⟨(R u107 Z2278 107),Z6518,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3052,(R Z7117 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z997,(R (R Z5011 u63 63) u127 127),Z997,Z997⟩,⟨Z1731,Z5768,Z1731,Z1731⟩,⟨(R u113 Z2506 113),(R Z6766 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3395,(R Z7358 u16 16),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3496,(R (R Z7394 u16 16) u64 64),(R u65 Z30 65)⟩,⟨Z1026,Z5042,Z1026,Z1026⟩,⟨(R u43 Z1802 43),Z5792,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2530 49),(R Z6797 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3765,Z7572,(R u8 Z305 8)⟩,⟨Z1206,(R (R Z5297 u63 63) u127 127),Z1206,Z1206⟩,⟨Z2018,(R Z5954 u70 70),Z2018,Z2018⟩,⟨(R u113 Z2713 113),(R (R Z6929 u16 16) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4382 u87 87),(R Z7687 u64 64),(R u107 Z558 107)⟩,⟨Z1409,(R (R (R Z5531 u63 63) u87 87) u127 127),Z1409,Z1409⟩,⟨(R u43 Z2212 43),Z6340,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2879,(R (R Z7021 u64 64) u70 70),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z807 78),(R Z4716 u126 126),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1583,(R Z5703 u126 126),Z1583,Z1583⟩,⟨(R u109 Z2324 109),(R (R Z6600 u64 64) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3102,Z7219,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3586,(R Z7422 u64 64),(R u65 Z69 65)⟩,⟨(R (R Z1089 u86 86) u87 87),Z5197,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1859,(R (R Z5813 u63 63) u127 127),Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R Z6828 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3831,(R Z7599 u94 94),(R u8 Z357 8)⟩,⟨(R (R Z1249 u86 86) u87 87),(R Z5334 u87 87),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u8 Z2053 8),(R Z6050 u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2763,(R (R Z6950 u70 70) u94 94),Z2763,Z2763⟩⟩,⟨⟨Z608,(R (R Z4552 u63 63) u127 127),(R Z7762 u64 64),Z608⟩,⟨(R u90 Z1440 90),(R (R Z5549 u87 87) u126 126),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2234 107),(R Z6414 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2930 113),(R Z7060 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4936 u63 63) u127 127),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1627,(R (R Z5724 u63 63) u127 127),Z1627,Z1627⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6694,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3307,(R Z7308 u16 16),Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z156,Z3641,(R Z7457 u94 94),Z156⟩,⟨(R u22 Z1107 22),Z5248,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u45 Z1892 45),(R (R Z5836 u63 63) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2650,Z6865,Z2650,Z2650⟩⟩,⟨⟨Z455,Z3879,(R Z7629 u64 64),Z455⟩,⟨Z1306,(R (R Z5381 u63 63) u127 127),Z1306,Z1306⟩,⟨Z2076,(R Z6088 u70 70),Z2076,Z2076⟩,⟨Z2816,(R Z6971 u70 70),Z2816,Z2816⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4610,(R Z7787 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1459,(R (R Z5579 u87 87) u126 126),Z1459,Z1459⟩,⟨(R u43 Z2250 43),Z6462,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2992 90),Z7097,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z984 u87 87),Z4995,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1670,(R Z5750 u126 126),Z1670,Z1670⟩,⟨Z2479,(R (R Z6730 u64 64) u70 70),Z2479,Z2479⟩,⟨Z3326,(R Z7333 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z191,Z3712,Z7508,Z191⟩,⟨Z1158,Z5270,Z1158,Z1158⟩,⟨Z1968,(R Z5855 u126 126),Z1968,Z1968⟩,⟨Z2671,(R (R Z6900 u64 64) u70 70),Z2671,Z2671⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4192,Z7662,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1360,Z5404,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6160,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,(R Z6997 u70 70),Z2853,Z2853⟩⟩,⟨⟨(R Z746 u16 16),Z4676,(R Z7822 u64 64),(R Z746 u16 16)⟩,⟨(R Z1514 u94 94),Z5675,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2301 45),Z6552,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3074 u64 64),(R Z7139 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1001,Z5018,Z1001,Z1001⟩,⟨Z1755,(R (R Z5773 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R Z6771 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3418,(R (R Z7364 u16 16) u94 94),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3436,(R Z7374 u16 16),(R u65 Z19 65)⟩,⟨Z1006,(R Z5027 u126 126),Z1006,Z1006⟩,⟨Z1772,Z5779,Z1772,Z1772⟩,⟨(R u113 Z2516 113),Z6779,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3719,(R Z7533 u94 94),(R u1 Z200 1)⟩,⟨Z1163,(R Z5275 u126 126),Z1163,Z1163⟩,⟨Z1981,(R (R Z5861 u63 63) u127 127),Z1981,Z1981⟩,⟨Z2676,(R (R Z6917 u16 16) u70 70),Z2676,Z2676⟩⟩,⟨⟨(R u43 Z522 43),Z4216,Z7668,(R u43 Z522 43)⟩,⟨Z1383,Z5412,Z1383,Z1383⟩,⟨Z2175,(R Z6254 u16 16),Z2175,Z2175⟩,⟨Z2867,(R (R Z7004 u70 70) u94 94),Z2867,Z2867⟩⟩,⟨⟨Z752,(R Z4688 u126 126),Z7835,Z752⟩,⟨Z1523,(R Z5685 u126 126),Z1523,Z1523⟩,⟨(R u45 Z2311 45),(R Z6572 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3083,Z7149,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R Z7402 u94 94),(R u1 Z37 1)⟩,⟨Z1031,Z5047,Z1031,Z1031⟩,⟨(R u107 Z1827 107),(R (R Z5801 u63 63) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),Z6810,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z3794,(R Z7577 u64 64),Z320⟩,⟨(R u22 Z1212 22),(R (R Z5302 u63 63) u127 127),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2029,Z5982,Z2029,Z2029⟩,⟨(R u113 Z2725 113),(R Z6936 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4472,(R Z7729 u64 64),(R Z587 u16 16)⟩,⟨Z1419,(R Z5537 u87 87),Z1419,Z1419⟩,⟨(R u43 Z2222 43),Z6364,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2884,(R (R Z7030 u64 64) u70 70),Z2884,Z2884⟩⟩,⟨⟨(R u78 Z819 78),(R (R (R Z4731 u63 63) u126 126) u127 127),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1601,Z5709,Z1601,Z1601⟩,⟨Z2329,Z6630,Z2329,Z2329⟩,⟨(R u45 Z3115 45),(R Z7261 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,Z7429,(R u1 Z100 1)⟩,⟨(R u22 Z1096 22),(R (R Z5207 u63 63) u127 127),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1876,(R (R Z5822 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u113 Z2616 113),(R Z6849 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3860,(R (R Z7604 u64 64) u94 94),(R u8 Z366 8)⟩,⟨Z1254,Z5353,Z1254,Z1254⟩,⟨(R u8 Z2059 8),(R Z6062 u70 70),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z6960 u70 70),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z614,Z4570,(R Z7772 u94 94),Z614⟩,⟨Z1446,(R (R (R Z5565 u63 63) u87 87) u127 127),Z1446,Z1446⟩,⟨(R u107 Z2239 107),Z6432,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2952,(R Z7065 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z941,Z4946,Z941,Z941⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5736 u126 126),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6712 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3312 u126 126) u127 127),(R Z7320 u16 16),(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨Z165,Z3672,(R Z7478 u64 64),Z165⟩,⟨(R u22 Z1112 22),(R Z5256 u126 126),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u109 Z1931 109),Z5843,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2659,(R Z6877 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R Z483 u26 26),Z4084,Z7647,(R Z483 u26 26)⟩,⟨(R u90 Z1342 90),(R Z5388 u126 126),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2083,(R Z6108 u16 16),Z2083,Z2083⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z6976 u70 70),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u109 Z664 109),Z4628,(R (R Z7793 u64 64) u94 94),(R u109 Z664 109)⟩,⟨Z1471,(R (R (R Z5585 u63 63) u87 87) u127 127),Z1471,Z1471⟩,⟨(R u107 Z2271 107),Z6478,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3009 43),Z7108,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z990,(R (R Z5001 u63 63) u127 127),Z990,Z990⟩,⟨(R Z1675 u94 94),(R (R Z5760 u63 63) u127 127),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2485,Z6738,Z2485,Z2485⟩,⟨Z3351,(R Z7338 u16 16),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R Z7379 u16 16),(R u65 Z23 65)⟩,⟨Z1016,Z5032,Z1016,Z1016⟩,⟨Z1779,Z5783,Z1779,Z1779⟩,⟨(R u113 Z2521 113),(R Z6784 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,Z7542,(R u65 Z233 65)⟩,⟨Z1167,(R (R Z5284 u63 63) u127 127),Z1167,Z1167⟩,⟨(R Z1991 u70 70),(R Z5866 u126 126),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2680,(R (R Z6922 u16 16) u70 70),Z2680,Z2680⟩⟩,⟨⟨(R u107 Z545 107),Z4244,Z7674,(R u107 Z545 107)⟩,⟨Z1392,(R (R Z5416 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2200,Z6300,Z2200,Z2200⟩,⟨Z2871,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2871,Z2871⟩⟩,⟨⟨Z772,Z4700,(R Z7842 u64 64),Z772⟩,⟨Z1572,Z5694,Z1572,Z1572⟩,⟨(R u109 Z2315 109),(R Z6586 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3091,(R Z7162 u64 64),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,(R Z7414 u94 94),(R u1 Z41 1)⟩,⟨Z1037,Z5051,Z1037,Z1037⟩,⟨Z1837,(R (R Z5806 u63 63) u127 127),Z1837,Z1837⟩,⟨(R u113 Z2556 113),(R Z6817 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3811,(R Z7587 u64 64),(R Z348 u72 72)⟩,⟨(R u22 Z1216 22),(R Z5308 u126 126),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2044,(R Z6030 u70 70),Z2044,Z2044⟩,⟨Z2742,(R Z6941 u70 70),Z2742,Z2742⟩⟩,⟨⟨Z592,(R (R Z4512 u63 63) u127 127),(R Z7736 u94 94),Z592⟩,⟨Z1430,(R (R (R Z5541 u63 63) u87 87) u127 127),Z1430,Z1430⟩,⟨(R u107 Z2226 107),Z6392,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2889,(R (R Z7036 u64 64) u70 70),Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4926,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5714,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2334 45),(R Z6672 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3176,(R Z7294 u16 16),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R Z7444 u94 94),(R u65 Z118 65)⟩,⟨(R u22 Z1100 22),(R Z5228 u87 87),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1884,Z5829,Z1884,Z1884⟩,⟨Z2633,(R Z6853 u94 94),Z2633,Z2633⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3866,(R Z7617 u64 64),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1279 u26 26),(R (R Z5362 u63 63) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2063,(R Z6070 u70 70),Z2063,Z2063⟩,⟨Z2790,(R Z6964 u70 70),Z2790,Z2790⟩⟩,⟨⟨Z618,(R Z4584 u126 126),(R Z7777 u94 94),Z618⟩,⟨(R u90 Z1450 90),(R Z5572 u87 87),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2243 43),Z6442,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2971 u26 26),Z7072,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z960,(R (R Z4951 u63 63) u127 127),Z960,Z960⟩,⟨Z1657,(R (R Z5742 u63 63) u127 127),Z1657,Z1657⟩,⟨(R Z2456 u64 64),(R Z6718 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3316 u126 126),(R Z7325 u16 16),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨Z181,Z3683,(R Z7485 u64 64),Z181⟩,⟨Z1149,Z5262,Z1149,Z1149⟩,⟨Z1955,(R Z5848 u126 126),Z1955,Z1955⟩,⟨Z2663,(R Z6886 u70 70),Z2663,Z2663⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4104,(R Z7653 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1349 90),Z5394,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2092,Z6122,Z2092,Z2092⟩,⟨Z2841,(R Z6980 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z4644 u126 126),Z7798,(R u78 (R Z719 u70 70) 78)⟩,⟨Z1504,Z5657,Z1504,Z1504⟩,⟨(R u107 Z2275 107),(R Z6492 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3041 107),Z7114,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z994,Z5007,Z994,Z994⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5765,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),Z6745,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3392,(R Z7354 u16 16),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R Z7388 u16 16),(R u65 Z27 65)⟩,⟨Z1021,Z5039,Z1021,Z1021⟩,⟨Z1784,(R (R (R Z5788 u63 63) u126 126) u127 127),Z1784,Z1784⟩,⟨(R u49 Z2525 49),(R Z6792 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3762,(R Z7569 u94 94),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1201,(R (R Z5291 u63 63) u127 127),Z1201,Z1201⟩,⟨(R Z1995 u70 70),(R (R Z5870 u63 63) u127 127),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u49 Z2694 49),(R (R Z6926 u16 16) u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z554 107),Z4280,Z7683,(R u107 Z554 107)⟩,⟨Z1404,(R Z5525 u87 87),Z1404,Z1404⟩,⟨Z2204,(R Z6316 u94 94),Z2204,Z2204⟩,⟨Z2876,(R (R Z7015 u64 64) u70 70),Z2876,Z2876⟩⟩,⟨⟨Z776,(R (R Z4707 u63 63) u127 127),(R Z7850 u64 64),Z776⟩,⟨Z1577,Z5699,Z1577,Z1577⟩,⟨(R u109 Z2321 109),(R (R Z6597 u64 64) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3099,(R Z7184 u16 16),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,Z7418,(R u65 Z63 65)⟩,⟨Z1042,(R (R Z5055 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1853,(R (R Z5810 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u49 Z2576 49),Z6823,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3825,(R Z7596 u64 64),(R Z352 u87 87)⟩,⟨(R u8 Z1221 8),(R Z5330 u87 87),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2049,(R Z6044 u70 70),Z2049,Z2049⟩,⟨(R u22 Z2752 22),(R (R Z6945 u64 64) u70 70),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨Z603,(R Z4548 u126 126),(R Z7747 u64 64),Z603⟩,⟨(R Z1434 u26 26),(R Z5546 u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2230 107),Z6406,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),(R Z7056 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4931,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1624 u87 87) u127 127),Z5719,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 Z2357 109),(R Z6686 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3181 u64 64),(R Z7303 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R Z7453 u94 94),(R u65 Z130 65)⟩,⟨(R u22 Z1104 22),(R (R Z5233 u87 87) u126 126),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1888,(R Z5833 u126 126),Z1888,Z1888⟩,⟨Z2647,Z6858,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z434 65),Z3875,Z7623,(R u65 Z434 65)⟩,⟨(R u90 Z1286 90),Z5378,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u8 Z2067 8),(R Z6082 u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2809 u63 63),(R Z6968 u70 70),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4600,(R Z7783 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1454 90),(R (R (R Z5576 u63 63) u87 87) u127 127),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u43 Z2247 43),Z6456,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2986,(R Z7086 u94 94),Z2986,Z2986⟩⟩,⟨⟨Z972,(R Z4974 u87 87),Z972,Z972⟩,⟨Z1661,Z5747,Z1661,Z1661⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6724 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3323,(R Z7329 u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3707,Z7502,(R Z188 u72 72)⟩,⟨Z1154,(R (R Z5267 u63 63) u127 127),Z1154,Z1154⟩,⟨Z1964,(R (R (R Z5852 u63 63) u126 126) u127 127),Z1964,Z1964⟩,⟨Z2667,(R Z6895 u70 70),Z2667,Z2667⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4117 u63 63) u127 127),(R Z7657 u94 94),(R u90 Z499 90)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5401 u126 126),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2100 u72 72),Z6140,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2847,(R Z6988 u70 70),Z2847,Z2847⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R Z4648 u63 63) u127 127),Z7809,(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1509,(R (R Z5662 u63 63) u127 127),Z1509,Z1509⟩,⟨Z2294,(R Z6530 u64 64),Z2294,Z2294⟩,⟨Z3061,(R Z7128 u94 94),Z3061,Z3061⟩⟩,⟨⟨Z998,Z5012,Z998,Z998⟩,⟨Z1742,Z5769,Z1742,Z1742⟩,⟨(R u113 Z2507 113),(R Z6767 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3399,(R (R Z7361 u16 16) u64 64),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3498,(R Z7395 u16 16),(R u65 Z32 65)⟩,⟨Z1027,Z5043,Z1027,Z1027⟩,⟨Z1807,(R Z5794 u126 126),Z1807,Z1807⟩,⟨(R u49 Z2532 49),Z6801,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3767,Z7573,(R u8 Z308 8)⟩,⟨(R u8 Z1207 8),Z5298,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2020,(R Z5956 u70 70),Z2020,Z2020⟩,⟨(R u113 Z2714 113),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z559,(R Z4384 u87 87),(R Z7701 u94 94),Z559⟩,⟨Z1410,(R Z5532 u87 87),Z1410,Z1410⟩,⟨(R u43 Z2213 43),(R Z6346 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2880,(R Z7022 u70 70),Z2880,Z2880⟩⟩,⟨⟨Z810,(R (R Z4720 u63 63) u127 127),Z810,Z810⟩,⟨Z1584,(R (R Z5704 u63 63) u127 127),Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z6616,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3103,(R Z7226 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,Z7424,(R u65 Z70 65)⟩,⟨(R (R Z1090 u86 86) u87 87),Z5199,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1862,(R (R Z5815 u63 63) u127 127),Z1862,Z1862⟩,⟨(R u113 Z2603 113),(R Z6839 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3843,(R Z7600 u94 94),(R u8 Z359 8)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z5335 u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2054,(R Z6052 u70 70),Z2054,Z2054⟩,⟨Z2772,(R Z6951 u70 70),Z2772,Z2772⟩⟩,⟨⟨Z609,Z4556,(R Z7765 u64 64),Z609⟩,⟨(R u90 Z1441 90),(R (R (R Z5550 u63 63) u87 87) u127 127),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2235 107),(R Z6416 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2937 113),(R Z7061 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u90 Z923 90),(R Z4938 u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1630,Z5728,Z1630,Z1630⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6698 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3308,(R Z7310 u16 16),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3644,(R Z7459 u94 94),(R u8 Z158 8)⟩,⟨(R u22 Z1108 22),Z5249,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u109 Z1918 109),(R (R (R Z5837 u63 63) u126 126) u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2651,(R Z6868 u64 64),Z2651,Z2651⟩⟩,⟨⟨Z459,Z3881,(R Z7632 u64 64),Z459⟩,⟨(R u90 Z1335 90),Z5382,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2077,(R Z6092 u70 70),Z2077,Z2077⟩,⟨Z2819,(R Z6972 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u109 Z657 109),Z4612,(R Z7788 u94 94),(R u109 Z657 109)⟩,⟨Z1464,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1464,Z1464⟩,⟨(R u43 Z2251 43),Z6470,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2993 u126 126),(R Z7098 u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z985 u87 87),Z4997,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1671,(R (R Z5751 u63 63) u127 127),Z1671,Z1671⟩,⟨Z2481,(R Z6732 u16 16),Z2481,Z2481⟩,⟨Z3327,(R (R Z7334 u16 16) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3713,(R Z7522 u94 94),(R Z192 u72 72)⟩,⟨Z1159,Z5271,Z1159,Z1159⟩,⟨Z1969,(R (R Z5856 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2672,(R Z6904 u70 70),Z2672,Z2672⟩⟩,⟨⟨Z512,(R Z4200 u87 87),Z7663,Z512⟩,⟨Z1361,Z5405,Z1361,Z1361⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6168 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2859,(R (R Z7000 u64 64) u70 70),Z2859,Z2859⟩⟩,⟨⟨(R Z747 u16 16),Z4680,(R Z7826 u64 64),(R Z747 u16 16)⟩,⟨(R Z1515 u94 94),Z5676,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2306 45),Z6554,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3075 u64 64),(R Z7140 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1002,(R (R Z5020 u63 63) u127 127),Z1002,Z1002⟩,⟨Z1756,Z5774,Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R Z6772 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3420,(R (R Z7365 u16 16) u94 94),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R (R Z7376 u16 16) u64 64),(R u65 Z20 65)⟩,⟨Z1007,(R (R Z5028 u63 63) u127 127),Z1007,Z1007⟩,⟨Z1773,Z5780,Z1773,Z1773⟩,⟨(R u113 Z2517 113),Z6780,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3733,(R Z7535 u94 94),(R u1 Z207 1)⟩,⟨Z1164,(R (R Z5276 u63 63) u127 127),Z1164,Z1164⟩,⟨Z1983,(R (R (R Z5862 u63 63) u126 126) u127 127),Z1983,Z1983⟩,⟨Z2677,(R (R Z6918 u16 16) u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u43 Z525 43),Z4220,Z7669,(R u43 Z525 43)⟩,⟨Z1384,(R Z5413 u126 126),Z1384,Z1384⟩,⟨Z2176,(R (R Z6260 u16 16) u94 94),Z2176,Z2176⟩,⟨Z2868,(R (R Z7005 u70 70) u94 94),Z2868,Z2868⟩⟩,⟨⟨Z755,(R (R Z4690 u63 63) u127 127),(R Z7836 u64 64),Z755⟩,⟨(R u22 Z1528 22),(R (R Z5686 u63 63) u127 127),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2312 45),(R Z6574 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3085,Z7159,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,Z7406,(R u1 Z38 1)⟩,⟨Z1032,Z5048,Z1032,Z1032⟩,⟨(R u107 Z1828 107),Z5803,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),Z6811,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z341,Z3797,(R Z7579 u94 94),Z341⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5304,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2032,(R Z5994 u94 94),Z2032,Z2032⟩,⟨(R u113 Z2726 113),(R (R Z6937 u70 70) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4484,(R Z7733 u94 94),(R Z588 u16 16)⟩,⟨Z1420,(R Z5538 u87 87),Z1420,Z1420⟩,⟨(R u43 Z2223 43),(R Z6366 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2885,(R Z7031 u70 70),Z2885,Z2885⟩⟩,⟨⟨(R Z828 u72 72),(R (R (R Z4732 u63 63) u126 126) u127 127),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1604,Z5710,Z1604,Z1604⟩,⟨(R u45 Z2330 45),Z6638,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3150 109),(R (R Z7264 u64 64) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z7430,(R u65 Z115 65)⟩,⟨(R u22 Z1097 22),(R Z5224 u87 87),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1879,(R Z5826 u126 126),Z1879,Z1879⟩,⟨(R u113 Z2617 113),(R Z6850 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3861,Z7608,(R u8 Z369 8)⟩,⟨(R Z1275 u26 26),Z5355,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2060,(R Z6064 u70 70),Z2060,Z2060⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z6961 u70 70),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z615,Z4572,(R Z7774 u94 94),Z615⟩,⟨Z1447,(R Z5569 u87 87),Z1447,Z1447⟩,⟨(R u107 Z2240 107),Z6434,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2958,(R Z7066 u16 16),Z2958,Z2958⟩⟩,⟨⟨Z954,Z4947,Z954,Z954⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5737 u63 63) u127 127),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6713 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3313 u126 126) u127 127),(R Z7322 u16 16),(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨Z175,Z3675,Z7479,Z175⟩,⟨(R u22 Z1113 22),(R (R Z5257 u63 63) u127 127),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1939,(R Z5845 u126 126),Z1939,Z1939⟩,⟨Z2660,(R Z6880 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4092,Z7648,(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1343 90),(R (R Z5389 u63 63) u127 127),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2086,Z6110,Z2086,Z2086⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6977 u70 70),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u78 Z698 78),Z4632,(R (R Z7795 u64 64) u94 94),(R u78 Z698 78)⟩,⟨Z1477,(R (R (R (R Z5586 u63 63) u87 87) u126 126) u127 127),Z1477,Z1477⟩,⟨(R u107 Z2272 107),Z6480,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3028 107),(R Z7109 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z991,Z5003,Z991,Z991⟩,⟨(R Z1677 u94 94),Z5761,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2486,(R Z6739 u94 94),Z2486,Z2486⟩,⟨Z3352,(R Z7339 u16 16),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R (R Z7382 u16 16) u64 64),(R u65 Z24 65)⟩,⟨Z1018,(R Z5034 u126 126),Z1018,Z1018⟩,⟨Z1780,(R Z5784 u126 126),Z1780,Z1780⟩,⟨Z2522,Z6787,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R Z7563 u64 64),(R u65 Z237 65)⟩,⟨Z1168,Z5287,Z1168,Z1168⟩,⟨(R Z1992 u70 70),(R (R Z5867 u63 63) u127 127),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2681,(R (R (R Z6923 u16 16) u70 70) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z547 107),(R Z4246 u126 126),(R Z7677 u64 64),(R u107 Z547 107)⟩,⟨Z1393,(R (R (R Z5417 u63 63) u126 126) u127 127),Z1393,Z1393⟩,⟨Z2201,Z6302,Z2201,Z2201⟩,⟨Z2873,(R Z7010 u70 70),Z2873,Z2873⟩⟩,⟨⟨Z773,(R Z4704 u126 126),Z7844,Z773⟩,⟨Z1573,(R Z5696 u126 126),Z1573,Z1573⟩,⟨(R u109 Z2316 109),(R Z6588 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3096,Z7163,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3561,Z7415,(R u1 Z42 1)⟩,⟨Z1039,(R Z5052 u126 126),Z1039,Z1039⟩,⟨Z1847,Z5807,Z1847,Z1847⟩,⟨(R u113 Z2557 113),Z6819,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3818,(R Z7588 u94 94),(R (R Z349 u72 72) u87 87)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (R Z5309 u63 63) u127 127),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2046,(R Z6032 u70 70),Z2046,Z2046⟩,⟨Z2748,(R Z6942 u70 70),Z2748,Z2748⟩⟩,⟨⟨Z596,Z4520,(R Z7737 u94 94),Z596⟩,⟨Z1431,(R Z5542 u87 87),Z1431,Z1431⟩,⟨(R u107 Z2227 107),Z6394,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2890,Z7040,Z2890,Z2890⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4927,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1621 u127 127),(R Z5715 u126 126),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2335 45),Z6674,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3177,(R Z7295 u16 16),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,Z7448,(R u65 Z126 65)⟩,⟨(R u22 Z1101 22),(R Z5230 u87 87),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1885,(R Z5830 u126 126),Z1885,Z1885⟩,⟨Z2639,(R (R Z6855 u64 64) u94 94),Z2639,Z2639⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3868,Z7618,(R (R u8 Z379 8) u16 16)⟩,⟨(R u90 Z1281 90),Z5368,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u8 Z2064 8),(R Z6072 u70 70),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2793,(R Z6965 u70 70),Z2793,Z2793⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4586 u63 63) u127 127),(R Z7778 u94 94),(R u45 Z631 45)⟩,⟨(R u90 Z1451 90),(R Z5573 u87 87),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2244 43),(R Z6448 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2975,(R Z7073 u94 94),Z2975,Z2975⟩⟩,⟨⟨Z962,(R Z4968 u87 87),Z962,Z962⟩,⟨Z1658,Z5744,Z1658,Z1658⟩,⟨(R Z2457 u16 16),(R Z6719 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3317,(R Z7326 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z182,Z3684,(R Z7488 u64 64),Z182⟩,⟨Z1151,Z5263,Z1151,Z1151⟩,⟨Z1956,(R (R Z5849 u63 63) u127 127),Z1956,Z1956⟩,⟨Z2664,(R Z6888 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z496 78),Z4108,(R Z7654 u94 94),(R u78 Z496 78)⟩,⟨(R u90 Z1353 90),(R Z5395 u126 126),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2097 u72 72),Z6124,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2843,(R (R Z6981 u64 64) u70 70),Z2843,Z2843⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R Z4645 u63 63) u127 127),Z7803,(R (R u78 Z720 78) u94 94)⟩,⟨Z1505,Z5658,Z1505,Z1505⟩,⟨(R u107 Z2276 107),(R Z6498 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3045 107),Z7115,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z995,Z5009,Z995,Z995⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5766 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),(R Z6747 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3393,(R Z7355 u16 16),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R (R Z7391 u16 16) u64 64),(R u65 Z28 65)⟩,⟨Z1022,(R Z5040 u126 126),Z1022,Z1022⟩,⟨(R u43 Z1789 43),Z5789,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),Z6794,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3763,Z7570,Z300⟩,⟨(R u22 Z1203 22),Z5295,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z1996,(R (R (R Z5871 u63 63) u126 126) u127 127),Z1996,Z1996⟩,⟨(R u113 Z2708 113),(R (R Z6927 u16 16) u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4312 u63 63) u127 127),(R Z7684 u64 64),(R u107 Z556 107)⟩,⟨Z1407,(R Z5527 u87 87),Z1407,Z1407⟩,⟨Z2205,Z6334,Z2205,Z2205⟩,⟨Z2877,(R Z7016 u70 70),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4708 u63 63) u127 127),(R Z7851 u64 64),(R u78 Z804 78)⟩,⟨Z1578,(R Z5700 u126 126),Z1578,Z1578⟩,⟨(R u109 Z2322 109),(R (R Z6598 u64 64) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3100,Z7215,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3581,Z7419,(R u65 Z64 65)⟩,⟨(R u22 Z1044 22),(R (R (R Z5056 u63 63) u126 126) u127 127),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1856,Z5811,Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z6824,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3829,(R Z7597 u94 94),(R u8 Z354 8)⟩,⟨Z1245,(R Z5331 u87 87),Z1245,Z1245⟩,⟨Z2050,(R Z6046 u70 70),Z2050,Z2050⟩,⟨(R u22 Z2754 22),(R Z6946 u70 70),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z604,(R (R Z4549 u63 63) u127 127),(R Z7753 u64 64),Z604⟩,⟨(R Z1435 u26 26),(R Z5547 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2232 107),Z6410,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2924 113),(R Z7058 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4932,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1625,Z5721,Z1625,Z1625⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6688 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3182 u64 64),(R (R Z7306 u16 16) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3637,(R Z7455 u94 94),Z139⟩,⟨(R u22 Z1105 22),(R (R (R Z5234 u63 63) u87 87) u127 127),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1889,(R (R Z5834 u63 63) u127 127),Z1889,Z1889⟩,⟨Z2648,Z6860,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z440 65),Z3876,(R Z7626 u64 64),(R u65 Z440 65)⟩,⟨(R u90 Z1287 90),Z5379,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2068 8),(R Z6084 u70 70),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2810,(R Z6969 u70 70),Z2810,Z2810⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4604,(R Z7784 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1455 90),(R Z5577 u87 87),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2248 43),(R Z6458 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2987 90),Z7087,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z982,(R (R Z4977 u87 87) u126 126),Z982,Z982⟩,⟨Z1668,(R Z5748 u126 126),Z1668,Z1668⟩,⟨Z2477,(R Z6725 u70 70),Z2477,Z2477⟩,⟨Z3324,(R (R Z7331 u16 16) u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3708,(R Z7503 u94 94),(R Z189 u72 72)⟩,⟨Z1155,Z5268,Z1155,Z1155⟩,⟨Z1966,Z5853,Z1966,Z1966⟩,⟨Z2669,(R Z6897 u70 70),Z2669,Z2669⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4119 u63 63) u127 127),(R Z7658 u94 94),(R u90 Z501 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5402 u63 63) u127 127),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R Z2101 u72 72),Z6152,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2850,(R (R Z6992 u70 70) u94 94),Z2850,Z2850⟩⟩,⟨⟨Z724,(R Z4666 u126 126),Z7812,Z724⟩,⟨Z1510,(R (R Z5671 u63 63) u127 127),Z1510,Z1510⟩,⟨(R u45 Z2299 45),(R Z6534 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3067,Z7131,Z3067,Z3067⟩⟩,⟨⟨Z999,Z5013,Z999,Z999⟩,⟨Z1746,Z5771,Z1746,Z1746⟩,⟨(R u113 Z2508 113),(R Z6769 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3412,(R (R Z7362 u16 16) u94 94),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3500,(R (R Z7397 u16 16) u64 64),(R u65 Z34 65)⟩,⟨Z1028,Z5044,Z1028,Z1028⟩,⟨(R u107 Z1815 107),(R (R Z5795 u63 63) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),Z6802,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3773,Z7574,(R u8 Z309 8)⟩,⟨(R u8 Z1209 8),Z5299,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2021,Z5960,Z2021,Z2021⟩,⟨(R u113 Z2718 113),(R Z6932 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z565,(R (R (R Z4417 u63 63) u87 87) u127 127),(R (R Z7704 u64 64) u94 94),Z565⟩,⟨Z1411,(R Z5534 u87 87),Z1411,Z1411⟩,⟨(R u43 Z2214 43),(R Z6348 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2881,(R Z7023 u70 70),Z2881,Z2881⟩⟩,⟨⟨Z813,(R Z4724 u126 126),Z813,Z813⟩,⟨Z1586,(R Z5705 u126 126),Z1586,Z1586⟩,⟨(R u109 Z2326 109),Z6620,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3104,(R Z7229 u94 94),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R Z7425 u94 94),(R u65 Z71 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5202,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1863,(R (R (R Z5816 u63 63) u126 126) u127 127),Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z6843,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3848,(R Z7601 u94 94),(R u8 Z360 8)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R Z5336 u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2056 8),(R Z6054 u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2781 u126 126),(R Z6955 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z610,Z4560,(R Z7767 u64 64),Z610⟩,⟨(R u90 Z1442 90),(R (R (R Z5558 u63 63) u87 87) u127 127),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2236 107),Z6420,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2942,(R Z7062 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u90 Z924 90),Z4940,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1636,(R Z5730 u126 126),Z1636,Z1636⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6700 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3309,(R (R Z7311 u16 16) u94 94),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3652,(R (R Z7460 u64 64) u94 94),(R u8 Z159 8)⟩,⟨(R u22 Z1109 22),Z5252,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u109 Z1924 109),Z5838,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2652,Z6870,Z2652,Z2652⟩⟩,⟨⟨Z463,Z4056,(R Z7634 u94 94),Z463⟩,⟨(R u90 Z1336 90),Z5384,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2078,(R Z6094 u70 70),Z2078,Z2078⟩,⟨(R Z2834 u127 127),(R (R Z6973 u70 70) u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4616 u126 126),(R (R Z7790 u64 64) u94 94),(R u109 Z659 109)⟩,⟨Z1466,(R Z5581 u87 87),Z1466,Z1466⟩,⟨(R u43 Z2252 43),Z6472,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2999,Z7099,Z2999,Z2999⟩⟩,⟨⟨Z986,Z4998,Z986,Z986⟩,⟨(R Z1672 u94 94),(R (R (R Z5752 u63 63) u126 126) u127 127),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2482,Z6733,Z2482,Z2482⟩,⟨Z3328,(R Z7335 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3715,Z7526,(R Z193 u72 72)⟩,⟨Z1160,Z5272,Z1160,Z1160⟩,⟨Z1972,(R Z5858 u126 126),Z1972,Z1972⟩,⟨Z2673,(R Z6905 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u43 Z516 43),Z4206,Z7664,(R u43 Z516 43)⟩,⟨Z1362,(R (R Z5407 u63 63) u127 127),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6182,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2864 u64 64),(R (R Z7001 u70 70) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4682,Z7828,(R Z748 u16 16)⟩,⟨(R Z1516 u94 94),(R Z5678 u126 126),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2308 45),(R Z6566 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3077 u64 64),(R Z7141 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1003,Z5023,Z1003,Z1003⟩,⟨Z1768,Z5775,Z1768,Z1768⟩,⟨(R u113 Z2512 113),(R Z6773 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3432,(R (R Z7366 u16 16) u94 94),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R Z7377 u16 16),(R u65 Z21 65)⟩,⟨Z1008,Z5029,Z1008,Z1008⟩,⟨Z1774,(R Z5781 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2518 113),Z6781,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3735,(R Z7536 u94 94),(R u65 Z231 65)⟩,⟨Z1165,Z5278,Z1165,Z1165⟩,⟨Z1986,(R Z5864 u126 126),Z1986,Z1986⟩,⟨Z2678,(R (R Z6919 u16 16) u70 70),Z2678,Z2678⟩⟩,⟨⟨(R u43 Z530 43),Z4232,(R Z7672 u64 64),(R u43 Z530 43)⟩,⟨Z1385,(R (R Z5414 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2177,(R (R Z6292 u16 16) u64 64),Z2177,Z2177⟩,⟨Z2869,(R (R Z7006 u70 70) u94 94),Z2869,Z2869⟩⟩,⟨⟨Z758,(R (R Z4692 u63 63) u127 127),(R Z7839 u64 64),Z758⟩,⟨(R u22 Z1534 22),(R (R Z5692 u63 63) u127 127),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2313 109),(R Z6582 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3089,Z7160,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,Z7407,(R u1 Z39 1)⟩,⟨Z1033,(R Z5049 u126 126),Z1033,Z1033⟩,⟨(R u107 Z1830 107),Z5804,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2554 113),Z6812,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z344,Z3799,Z7580,Z344⟩,⟨(R u22 Z1214 22),(R Z5305 u126 126),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2035,(R Z5996 u94 94),Z2035,Z2035⟩,⟨Z2734,(R Z6938 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R Z590 u16 16),Z4492,(R Z7734 u94 94),(R Z590 u16 16)⟩,⟨Z1421,(R Z5539 u87 87),Z1421,Z1421⟩,⟨(R u43 Z2224 43),Z6384,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2886,(R Z7032 u70 70),Z2886,Z2886⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4921,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1610,Z5711,Z1610,Z1610⟩,⟨(R u45 Z2331 45),(R Z6650 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3151 109),(R Z7289 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z7432,(R u65 Z116 65)⟩,⟨(R u22 Z1098 22),(R Z5225 u87 87),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1881,(R (R Z5827 u63 63) u127 127),Z1881,Z1881⟩,⟨Z2626,(R Z6851 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z372 8),Z3863,(R Z7611 u64 64),(R u8 Z372 8)⟩,⟨(R Z1276 u26 26),Z5359,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2061,(R (R Z6066 u70 70) u94 94),Z2061,Z2061⟩,⟨(R (R Z2786 u86 86) u126 126),(R (R Z6962 u70 70) u94 94),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z616,Z4576,(R (R Z7775 u64 64) u94 94),Z616⟩,⟨Z1448,(R (R Z5570 u87 87) u126 126),Z1448,Z1448⟩,⟨(R u107 Z2241 107),Z6436,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2963,(R (R Z7067 u16 16) u64 64),Z2963,Z2963⟩⟩,⟨⟨Z958,Z4949,Z958,Z958⟩,⟨(R (R Z1651 u16 16) u64 64),Z5740,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6715 u16 16) u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7323 u16 16) u94 94),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨Z176,Z3677,(R Z7482 u64 64),Z176⟩,⟨(R u22 Z1114 22),Z5258,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1943,(R (R Z5846 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2661,(R Z6883 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4098,(R Z7651 u64 64),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1347 90),Z5392,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2087,Z6112,Z2087,Z2087⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6978 u70 70),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u78 Z710 78),Z4636,(R (R Z7796 u64 64) u94 94),(R u78 Z710 78)⟩,⟨Z1490,Z5653,Z1490,Z1490⟩,⟨(R u107 Z2273 107),Z6486,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3033 107),Z7112,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z992,Z5005,Z992,Z992⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5763,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),Z6740,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,(R (R Z7342 u16 16) u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R Z7384 u16 16),(R u65 Z25 65)⟩,⟨Z1019,(R (R Z5035 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1781,(R (R Z5785 u63 63) u127 127),Z1781,Z1781⟩,⟨(R u49 Z2523 49),Z6788,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,Z7567,(R u65 Z239 65)⟩,⟨Z1171,Z5289,Z1171,Z1171⟩,⟨(R Z1993 u70 70),(R (R (R Z5868 u63 63) u126 126) u127 127),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u49 Z2682 49),(R (R Z6924 u16 16) u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4248 u126 126),Z7678,(R u107 Z548 107)⟩,⟨Z1397,(R Z5521 u87 87),Z1397,Z1397⟩,⟨Z2202,Z6304,Z2202,Z2202⟩,⟨Z2874,(R Z7012 u70 70),Z2874,Z2874⟩⟩,⟨⟨Z774,(R (R Z4705 u63 63) u127 127),(R Z7845 u64 64),Z774⟩,⟨Z1574,(R (R Z5697 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u109 Z2317 109),(R Z6592 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3097,(R Z7169 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,Z7416,(R u1 Z43 1)⟩,⟨Z1040,(R (R Z5053 u63 63) u127 127),Z1040,Z1040⟩,⟨Z1849,Z5808,Z1849,Z1849⟩,⟨(R u113 Z2558 113),(R Z6820 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3820,Z7589,(R (R Z350 u72 72) u87 87)⟩,⟨(R u8 Z1218 8),(R (R Z5311 u63 63) u127 127),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2047,(R (R Z6040 u16 16) u70 70),Z2047,Z2047⟩,⟨(R u22 Z2749 22),(R Z6943 u70 70),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z597,Z4532,(R (R Z7740 u64 64) u94 94),Z597⟩,⟨Z1432,(R Z5543 u87 87),Z1432,Z1432⟩,⟨(R u107 Z2228 107),Z6402,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2891,(R Z7053 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4928,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z5716 u63 63) u127 127),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2337 45),Z6676,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),(R (R Z7298 u16 16) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,Z7449,(R u65 Z127 65)⟩,⟨(R u22 Z1102 22),(R Z5231 u87 87),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1886,(R (R Z5831 u63 63) u127 127),Z1886,Z1886⟩,⟨Z2645,Z6856,Z2645,Z2645⟩⟩,⟨⟨Z406,Z3873,Z7619,Z406⟩,⟨(R u90 Z1283 90),(R (R Z5372 u63 63) u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2065 8),(R Z6074 u70 70),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2797,(R Z6966 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4588 u63 63) u127 127),(R (R Z7781 u64 64) u94 94),(R u45 Z633 45)⟩,⟨(R u90 Z1452 90),(R Z5574 u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2245 43),Z6450,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2976 90),Z7078,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z970,(R Z4970 u87 87),Z970,Z970⟩,⟨Z1659,(R Z5745 u126 126),Z1659,Z1659⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6722 u70 70) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3318,(R Z7327 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z183,Z3686,Z7493,Z183⟩,⟨Z1152,Z5265,Z1152,Z1152⟩,⟨Z1959,(R Z5850 u126 126),Z1959,Z1959⟩,⟨Z2665,(R Z6889 u70 70),Z2665,Z2665⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4112,(R Z7655 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5396 u63 63) u127 127),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R Z2098 u72 72),Z6132,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2844,(R (R Z6983 u70 70) u94 94),Z2844,Z2844⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R Z4646 u63 63) u127 127),(R Z7807 u64 64),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1506,Z5660,Z1506,Z1506⟩,⟨(R u107 Z2277 107),Z6510,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3047 u127 127),Z7116,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z996,(R Z5010 u126 126),Z996,Z996⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5767 u63 63) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6763 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3394,(R Z7356 u16 16),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3493,(R Z7393 u16 16),(R u65 Z29 65)⟩,⟨Z1025,(R (R Z5041 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u43 Z1792 43),Z5791,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2528 49),Z6796,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3764,Z7571,(R u8 Z302 8)⟩,⟨(R u22 (R u8 Z1204 8) 22),(R Z5296 u126 126),(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨Z2006,(R (R (R Z5872 u63 63) u126 126) u127 127),Z2006,Z2006⟩,⟨(R u113 Z2712 113),(R (R Z6928 u16 16) u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4376 u87 87),(R Z7686 u64 64),(R u107 Z557 107)⟩,⟨Z1408,(R (R Z5530 u87 87) u126 126),Z1408,Z1408⟩,⟨Z2206,Z6336,Z2206,Z2206⟩,⟨Z2878,(R Z7018 u70 70),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z806 78),Z4712,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1580,(R (R Z5701 u63 63) u127 127),Z1580,Z1580⟩,⟨(R u109 Z2323 109),(R (R Z6599 u64 64) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3101,(R Z7218 u94 94),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,Z7420,(R u65 Z65 65)⟩,⟨Z1088,(R Z5194 u87 87),Z1088,Z1088⟩,⟨Z1858,(R Z5812 u126 126),Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z6825,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3830,(R Z7598 u94 94),(R u8 Z356 8)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R Z5333 u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2051,(R Z6048 u70 70),Z2051,Z2051⟩,⟨Z2755,(R Z6947 u70 70),Z2755,Z2755⟩⟩,⟨⟨Z605,(R (R Z4551 u63 63) u127 127),(R Z7758 u64 64),Z605⟩,⟨(R Z1439 u26 26),(R Z5548 u87 87),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2233 107),Z6412,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z883,(R Z4935 u126 126),Z883,Z883⟩,⟨Z1626,(R Z5723 u126 126),Z1626,Z1626⟩,⟨(R u109 Z2360 109),Z6690,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3184 u64 64),(R Z7307 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R Z7456 u94 94),Z141⟩,⟨(R u22 Z1106 22),Z5247,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1890,(R Z5835 u126 126),Z1890,Z1890⟩,⟨Z2649,Z6863,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z449 65),Z3878,Z7628,(R u65 Z449 65)⟩,⟨Z1293,(R Z5380 u126 126),Z1293,Z1293⟩,⟨(R u8 Z2069 8),(R Z6086 u70 70),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2813 u63 63),(R (R Z6970 u64 64) u70 70),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4608,(R (R Z7786 u64 64) u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1457,(R Z5578 u87 87),Z1457,Z1457⟩,⟨(R u43 Z2249 43),(R Z6460 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2988 90),Z7095,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z983 u87 87),(R (R (R Z4978 u63 63) u87 87) u127 127),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1669,(R (R Z5749 u63 63) u127 127),Z1669,Z1669⟩,⟨Z2478,(R Z6727 u70 70),Z2478,Z2478⟩,⟨Z3325,(R Z7332 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3710,Z7507,(R Z190 u72 72)⟩,⟨Z1157,Z5269,Z1157,Z1157⟩,⟨Z1967,Z5854,Z1967,Z1967⟩,⟨Z2670,(R Z6898 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4120 u63 63) u127 127),(R (R Z7659 u64 64) u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5403,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6154,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2852,(R Z6993 u70 70),Z2852,Z2852⟩⟩,⟨⟨Z736,(R (R Z4672 u63 63) u127 127),(R Z7814 u64 64),Z736⟩,⟨(R Z1513 u94 94),Z5672,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2300 45),(R Z6536 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3073 u64 64),Z7135,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1000,Z5017,Z1000,Z1000⟩,⟨Z1754,(R Z5772 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2509 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3417,(R (R Z7363 u16 16) u94 94),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3503,Z7399,Z35⟩,⟨Z1029,(R Z5045 u126 126),Z1029,Z1029⟩,⟨(R u107 Z1818 107),Z5798,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),Z6806,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3774,Z7575,(R u8 Z310 8)⟩,⟨Z1210,Z5300,Z1210,Z1210⟩,⟨Z2025,Z5978,Z2025,Z2025⟩,⟨(R u113 Z2719 113),(R Z6933 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z579,(R (R (R Z4419 u63 63) u87 87) u127 127),Z7708,Z579⟩,⟨Z1413,(R Z5535 u87 87),Z1413,Z1413⟩,⟨(R u43 Z2216 43),Z6350,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2882,(R (R Z7026 u64 64) u70 70),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z815 78),(R (R Z4728 u63 63) u127 127),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1589,(R (R Z5706 u63 63) u127 127),Z1589,Z1589⟩,⟨(R u109 Z2327 109),(R Z6626 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3105,Z7234,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3599,Z7427,(R u1 Z89 1)⟩,⟨(R Z1093 u86 86),Z5203,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1874,Z5818,Z1874,Z1874⟩,⟨(R u113 Z2605 113),Z6844,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3858,(R Z7602 u94 94),(R u8 Z363 8)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R (R Z5339 u63 63) u87 87) u127 127),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2057,(R Z6056 u70 70),Z2057,Z2057⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R Z6958 u64 64) u70 70),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z612,Z4562,(R Z7768 u64 64),Z612⟩,⟨(R u90 Z1443 90),(R Z5559 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2237 107),Z6422,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2946,(R Z7063 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z932 u86 86),Z4942,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1647 u64 64),(R (R Z5731 u63 63) u127 127),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6708 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3310,(R Z7316 u16 16),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3654,Z7464,(R u8 Z160 8)⟩,⟨(R u22 Z1110 22),Z5253,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u109 Z1925 109),(R Z5841 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2653,(R Z6873 u64 64),Z2653,Z2653⟩⟩,⟨⟨Z474,Z4060,Z7639,Z474⟩,⟨(R u90 Z1337 90),Z5385,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2080,(R (R Z6098 u64 64) u70 70),Z2080,Z2080⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z6974 u70 70),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4618 u63 63) u127 127),(R Z7791 u94 94),(R u109 Z660 109)⟩,⟨Z1467,(R (R Z5582 u87 87) u126 126),Z1467,Z1467⟩,⟨(R u107 Z2269 107),Z6474,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3002 43),Z7101,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z988 u87 87),Z4999,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1673 u94 94),Z5757,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2483,Z6735,Z2483,Z2483⟩,⟨Z3337,(R Z7336 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z194,Z3716,Z7527,Z194⟩,⟨Z1161,Z5273,Z1161,Z1161⟩,⟨Z1975,(R (R Z5859 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2674,(R (R Z6908 u70 70) u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u43 Z519 43),Z4208,(R Z7666 u64 64),(R u43 Z519 43)⟩,⟨Z1365,(R Z5410 u126 126),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2865 u64 64),(R (R Z7002 u70 70) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4684,(R Z7829 u64 64),(R Z749 u16 16)⟩,⟨(R Z1517 u94 94),(R (R Z5679 u63 63) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2309 45),(R Z6568 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3078 u64 64),(R Z7142 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1004,Z5024,Z1004,Z1004⟩,⟨Z1769,(R Z5777 u126 126),Z1769,Z1769⟩,⟨(R u113 Z2513 113),(R Z6775 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3433,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32917 ok32917)
