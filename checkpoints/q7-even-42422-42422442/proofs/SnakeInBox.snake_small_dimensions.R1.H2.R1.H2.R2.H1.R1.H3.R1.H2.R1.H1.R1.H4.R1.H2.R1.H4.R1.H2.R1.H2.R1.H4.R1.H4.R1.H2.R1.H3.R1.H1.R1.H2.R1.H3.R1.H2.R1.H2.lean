import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s42034 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980599027) (lf 57349) (lf 57349)) (node (lf 10994736881380318601250) (lf 12482797626) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 99135164195684672269221896) (lf 100059182383128) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274567) (lf 17181597756) (lf 7047274567) (lf 7047274567))) (node (node (lf 40133852209157) (lf 3318163) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879678120) (lf 136352529055790) (lf 11879678120) (lf 11879678120)) (node (lf 130306960629901) (lf 100067101376566) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 936825693676208140) (lf 15772246187) (lf 15772246187))) (node (node (lf 46730922074117) (lf 3359031) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015642742935) (lf 12214255640) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 1080973869248479296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946257) (lf 828755793951522858) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 30239724216359) (lf 3195245) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705591) (lf 113262180548666) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369941) (lf 116008409333780) (lf 8389369941) (lf 8389369941)) (node (lf 16443662549) (lf 1062963868517138492) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1597575) (lf 14020088513050675216444) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 14228414548) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013001) (lf 112156629106712) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129454243913) (lf 140753864646772) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1006739467) (lf 3293453) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 107214866743354) (lf 12550824083) (lf 12550824083)) (node (lf 114912858267791) (lf 1080980470345105492) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307900154029) (lf 1071934784022216718) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237139) (lf 3408193) (lf 1237139) (lf 1237139)) (node (lf 66524816023577) (lf 109962437656616) (lf 66524816023577) (lf 66524816023577)) (node (lf 974871) (lf 1135023662652194900) (lf 974871) (lf 974871)) (node (lf 132507192107185) (lf 1153035865225297962) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 31338833174565) (lf 3195253) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047702576) (lf 112163608428616) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843877) (lf 1062965521677123622) (lf 843877) (lf 843877)) (node (lf 8523800691) (lf 8707800059272789360708) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 4630814725) (lf 14093884496544902398014) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060971) (lf 17046683715) (lf 61026184060971) (lf 61026184060971)) (node (lf 13758980235) (lf 1144006672784932904) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 792708305234821128) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1207006482449645572) (lf 3522841) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16443023509) (lf 1080973874818842696) (lf 16443023509) (lf 16443023509)) (node (lf 62128917192783) (lf 1117002666804314158) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007367613317292) (lf 1153018272636338212) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220749) (lf 3440975) (lf 1220749) (lf 1220749)) (node (lf 33539064487963) (lf 14228488276) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901717) (lf 950373879711924232) (lf 8120901717) (lf 8120901717)) (node (lf 141303419117745) (lf 140749434224690) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 57728186064937) (lf 3506557) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747322053) (lf 13825212494) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 950360688256548912) (lf 1892547) (lf 1892547)) (lf 66528306077753))) (node (node (node (lf 4764803079) (lf 141304359002353) (lf 4764803079) (lf 4764803079)) (node (lf 61027123585039) (lf 1135014319756378152) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344827939107644646129676) (lf 1144006672785080360) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052578913616040) (lf 7674728314962298044424) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9961593105863866925062) (lf 3244331) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93696104730989123407855654) (lf 1144030866671910996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 131955422757064) (lf 1116992771199860790) (lf 131955422757064) (lf 131955422757064)) (node (lf 110621361574202983892762670) (lf 7010555472807673069606) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1400995) (lf 3473761) (lf 1400995) (lf 1400995)) (node (lf 137451504287914) (lf 16912449582) (lf 137451504287914) (lf 137451504287914)) (node (lf 1007691) (lf 1098994316951322636) (lf 1007691) (lf 1007691)) (node (lf 2007157) (lf 8560226100085774745656) (lf 2007157) (lf 2007157))) (node (node (lf 101716168319113) (lf 11274838056) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503843527) (lf 138555109113976) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 950367285863284792) (lf 7852564517) (lf 7852564517)) (lf 141303956185273)))) (node (node (node (node (lf 548871) (lf 17114816747) (lf 548871) (lf 548871)) (node (lf 102815948431499) (lf 548928) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147973) (lf 100059853537304) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1044951125180874820) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205152082650513412) (lf 3449251) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16107577512) (lf 900819991971561526) (lf 16107577512) (lf 16107577512)) (node (lf 8707854109071898132620) (lf 954865387127341114) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722712141) (lf 140746884087820) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1243039678253408260) (lf 3178809) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 9076626847213796245654) (lf 13690830872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 1135019264605519936) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856716849) (lf 882798990016872490) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88859811120682653817520134) (lf 3342701) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11732696719620923932726) (lf 136351925076026) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1810645) (lf 1098994317488193556) (lf 1810645) (lf 1810645)) (node (lf 136905641205973) (lf 1071984262045827132) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1597587) (lf 139105067245805) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 786499) (lf 130304007577765) (lf 130304007577765)) (node (lf 7969930299079227113608) (lf 136347495694360) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 7674485120582419595272) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2885804043) (lf 3293455) (lf 2885804043) (lf 2885804043)) (node (lf 133603213631667) (lf 112163272884288) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532684431) (lf 1117024660526923888) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091597) (lf 882786895388966932) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12282159239) (lf 3522881) (lf 12282159239) (lf 12282159239)) (node (lf 11511308765289750265880) (lf 11275075624) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2023641) (lf 1144050653250650208) (lf 2023641) (lf 2023641)) (node (lf 141303419363537) (lf 7010591507102250238000) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 26940786663433) (lf 3342709) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 131954818023496) (lf 565315) (lf 565315)) (node (lf 876647) (lf 950360687853895722) (lf 876647) (lf 876647)) (node (lf 7986798647) (lf 1153055658179723332) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13221568645) (lf 141304358985919) (lf 13221568645) (lf 13221568645)) (node (lf 34637904994319) (lf 109962102112280) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679437) (lf 9150404808059149271080) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 7674647250169005228040) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 147339658502148) (lf 3227941) (lf 147339658502148) (lf 147339658502148)) (node (lf 134152365310100) (lf 927853686511222860) (lf 134152365310100) (lf 134152365310100)) (node (lf 62128917192777) (lf 139646433230894) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574799) (lf 936838887815741476) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14765162636) (lf 3391829) (lf 14765162636) (lf 14765162636)) (node (lf 34638576115755) (lf 16912842876) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 140751649439752) (lf 6510288921) (lf 6510288921)) (node (lf 9445818464107209818288) (lf 1153049059901898802) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 101716168335525) (lf 3441023) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172896167502018) (lf 14227865684) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 1062965522348212272) (lf 1990851) (lf 1990851)) (lf 13872496543862660726840))) (node (node (node (lf 9597689991) (lf 141304291885304) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122137102) (lf 112161730093132) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886871749) (lf 8855364989270316662824) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742763) (lf 8560226073697495678984) (lf 7315742763) (lf 7315742763))) (node (node (lf 1204243) (lf 3359023) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 139651063988320) (lf 105015777091763) (lf 105015777091763)) (node (lf 942163) (lf 918836583665762362) (lf 942163) (lf 942163)) (node (lf 132507192058063) (lf 855775192826740774) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1315106069458231330) (lf 3162467) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1423205656265465914) (lf 109963377180726) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1810643) (lf 950357387439915022) (lf 1810643) (lf 1810643)) (node (lf 68727597867093) (lf 936853181466918972) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 128105521225897) (lf 1409091) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259987013) (lf 837761893560287256) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1071972722139840568) (lf 15638241477) (lf 15638241477)) (lf 9445854497302812360888)))) (node (node (node (node (lf 1106053) (lf 9372081034555501134010) (lf 1106053) (lf 1106053)) (node (lf 837764100167843978) (lf 13422362691) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128106595147913) (lf 102258876825624) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1071972723750453328) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261111943) (lf 3211529) (lf 110512261111943) (lf 110512261111943)) (node (lf 11289668611578869858322) (lf 107214598307894) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 61028331806735) (lf 139649520484416) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788193594314408036) (lf 747675607495917582) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1220741) (lf 3178813) (lf 1220741) (lf 1220741)) (node (lf 35737953558569) (lf 16643981336) (lf 35737953558569) (lf 35737953558569)) (node (lf 9002984002601856041108) (lf 954873078608461896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129454063665) (lf 1071950177185005610) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 127005875298439) (lf 3285391) (lf 127005875298439) (lf 127005875298439)) (node (lf 17114325175) (lf 13690830912) (lf 17114325175) (lf 17114325175)) (node (lf 794719) (lf 950352991003951142) (lf 794719) (lf 794719)) (node (lf 16980549861) (lf 140753326932028) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1409359877) (lf 9445872513900345131228) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907620) (lf 16107724912) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262142083443753096) (lf 918828893258481704) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751456828358694338600) (lf 1153011673687425032) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476770955) (lf 3195157) (lf 11476770955) (lf 11476770955)) (node (lf 12416606357) (lf 136352529055808) (lf 12416606357) (lf 12416606357)) (node (lf 1071971074416623758) (lf 1080963973643681838) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139104127590573) (lf 1153049057888632852) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330428896601853558792) (lf 3227973) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622825) (lf 139649252048936) (lf 16711622825) (lf 16711622825)) (node (lf 1728663) (lf 950350789967396872) (lf 1728663) (lf 1728663)) (node (lf 132507057856721) (lf 936845484885508144) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 57727112241161) (lf 3424633) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 113263388508236) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 936842186552115242) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16712130743) (lf 1153052362060709992) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11074183301) (lf 140204578824383) (lf 11074183301) (lf 11074183301)) (node (lf 25841409253391) (lf 13087014936) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 9150422822457658785832) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 936823494652952584) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11610988677) (lf 3162407) (lf 11610988677) (lf 11610988677)) (node (lf 31339772796967) (lf 1117004870861127756) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858317001) (lf 837769592691966006) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438324271) (lf 1098968476816998436) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12819030159) (lf 3424599) (lf 12819030159) (lf 12819030159)) (node (lf 94905178124558541550600218) (lf 524334) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368585) (lf 950356287794053132) (lf 14564368585) (lf 14564368585)) (node (lf 8255348851) (lf 1044936275599523896) (lf 8255348851) (lf 8255348851))) (node (node (lf 97318121824393) (lf 1335363) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172895966150788) (lf 139652204838996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 950367285460631602) (lf 7315726437) (lf 7315726437)) (lf 141303956299961))) (node (node (node (lf 10134610055) (lf 3162371) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446959) (lf 136352529481848) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306155323589) (lf 1144006672785342504) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 1153035862943596552) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 3244337) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091751) (lf 1135039060579942512) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 1135009369000771642) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017742) (lf 1062940778772791334) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 95119098552453) (lf 3309923) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 12214599734) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 950373880114577422) (lf 2056403) (lf 2056403)) (node (lf 13724918087124272316500) (lf 1098982770468175932) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 8560118009301034123428) (lf 548910) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874309) (lf 1116985074618007576) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 116011630624828) (lf 15906676901) (lf 15906676901)) (lf 9445854496202495295672)))) (node (node (node (node (lf 1597573) (lf 68727329366077) (lf 1597573) (lf 1597573)) (node (lf 1053944578863022218) (lf 13691805772) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107668906181) (lf 136347495432216) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 1099005866588143720) (lf 16577781927) (lf 16577781927))) (node (node (lf 900812293645844612) (lf 3178765) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 92487031319406406267060242) (lf 900822190994817082) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 100949364644900102929432590) (lf 1080976072298594380) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091627) (lf 882783596854083598) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1677910023) (lf 3326269) (lf 1677910023) (lf 1677910023)) (node (lf 66524279136297) (lf 11274666024) (lf 66524279136297) (lf 66524279136297)) (node (lf 729111) (lf 9372062992111659581512) (lf 729111) (lf 729111)) (node (lf 13577312604388730732592) (lf 9002866885365735079978) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 8486322021408760414342) (lf 3482023) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356228145) (lf 16107044928) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 116009617293350) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2023543) (lf 7674728344649111994430) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483134469) (lf 1139548161054703836) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693858444) (lf 16912769148) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5167996939) (lf 918826688060964904) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404873) (lf 1153012773199069192) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624500363) (lf 3375385) (lf 13624500363) (lf 13624500363)) (node (lf 16443138197) (lf 918844288233209928) (lf 16443138197) (lf 16443138197)) (node (lf 53331750412365) (lf 6442975278) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167084) (lf 765702100633337892) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10330573028832560971784) (lf 3375433) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638710399019) (lf 1409088) (lf 34638710399019) (lf 34638710399019)) (node (lf 1108004269683425430) (lf 950360685572194312) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 132507057660081) (lf 140749300006960) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 31338833158153) (lf 3219847) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734143692805) (lf 136353133035596) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876163) (lf 1071972721200316458) (lf 1876163) (lf 1876163)) (lf 17114783927))) (node (node (node (lf 1105927) (lf 1153061709118554302) (lf 1105927) (lf 1105927)) (node (lf 61026049810447) (lf 139651063988248) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947140) (lf 954855485616947240) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579048063144) (lf 140746615652360) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1171471) (lf 3309863) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 1080980471888609364) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912791199944) (lf 9150485880549023481910) (lf 114912791199944) (lf 114912791199944)) (node (lf 110621361578709332567834670) (lf 1153052357497307172) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 352291) (lf 3318163) (lf 352291) (lf 352291)) (node (lf 138001260109995) (lf 14227767342) (lf 138001260109995) (lf 138001260109995)) (node (lf 761931) (lf 950367282910494732) (lf 761931) (lf 761931)) (node (lf 16443662515) (lf 7674701319752812838968) (lf 16443662515) (lf 16443662515))) (node (node (lf 128104447402121) (lf 286744) (lf 128104447402121) (lf 128104447402121)) (node (lf 6912794631) (lf 17046683744) (lf 6912794631) (lf 6912794631)) (node (lf 7852630117) (lf 1071972721737187378) (lf 7852630117) (lf 7852630117)) (lf 141303956283577))) (node (node (node (lf 13356032135) (lf 3227907) (lf 13356032135) (lf 13356032135)) (node (lf 1369155862660497448) (lf 112163272884270) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 130306155323533) (lf 102266124582958) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846282987) (lf 738667308729532428) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013723795) (lf 3195187) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 1144052856904466556) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327672045589) (lf 9298059835337991585850) (lf 64327672045589) (lf 64327672045589)) (node (lf 1144046262788341966) (lf 7674701309857208188966) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 11611185285) (lf 3228009) (lf 11611185285) (lf 11611185285)) (node (lf 35738356211759) (lf 139650191573046) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321749) (lf 950352989795991572) (lf 6510321749) (lf 6510321749)) (node (lf 136905641320661) (lf 1062957271447273532) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8560118009301034107016) (lf 12214362166) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57730333810761) (lf 116559775957016) (lf 57730333810761) (lf 57730333810761)) (node (lf 9003074085041038983332) (lf 129756532932668) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 8523833459))))) (node (node (node (node (node (lf 90117) (lf 16980599019) (lf 90117) (lf 90117)) (node (lf 10994736874783047434250) (lf 13087752250) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99135754527527676485877768) (lf 109955994992664) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 17180647484) (lf 7047274535) (lf 7047274535))) (node (node (lf 40134926082057) (lf 3326211) (lf 40134926082057) (lf 40134926082057)) (node (lf 131953275011240) (lf 138549404860462) (lf 131953275011240) (lf 131953275011240)) (node (lf 8707854109071898132676) (lf 918834391085056054) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 1044912086343712780) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1243006692703223812) (lf 3408183) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 7010591510958326464662) (lf 12482723864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974708232082422267924) (lf 1117002666804314176) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856946225) (lf 7674674290458467172394) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88858040197222780681601030) (lf 3244397) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705583) (lf 116560715481146) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389369933) (lf 950373880517230612) (lf 8389369933) (lf 8389369933)) (node (lf 139104933028069) (lf 1071971067906097212) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1204363) (lf 14020088513050138345532) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 14227767363) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 1135019264605519896) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 630578718649188360) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812045835) (lf 3326221) (lf 1812045835) (lf 1812045835)) (node (lf 16308986035) (lf 1080971125435793466) (lf 16308986035) (lf 16308986035)) (node (lf 131405666967695) (lf 131952938975328) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091621) (lf 140747018305550) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282159251) (lf 3440961) (lf 12282159251) (lf 12282159251)) (node (lf 66524279021593) (lf 112161460944936) (lf 66524279021593) (lf 66524279021593)) (node (lf 103367511432038938879508502) (lf 9298276022413756923988) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419363561) (lf 1153049059365027882) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 22542605918217) (lf 3228021) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047669808) (lf 113263120072776) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 1098994318696153126) (lf 876645) (lf 876645)) (node (lf 7986896951) (lf 9002947964452679057476) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 9463472261) (lf 14093884496544365527102) (lf 9463472261) (lf 9463472261)) (node (lf 34637904994343) (lf 17047249022) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772278987) (lf 6863008542915004121128) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803301) (lf 7010555456314998652936) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1207006482449645572) (lf 3293467) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101167016476820) (lf 1117002671837872200) (lf 101167016476820) (lf 101167016476820)) (node (lf 53331750395977) (lf 112156629106734) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 828752495416639524) (lf 1957999) (lf 1957999))) (node (node (lf 1810581) (lf 3457359) (lf 1810581) (lf 1810581)) (node (lf 67624059232307) (lf 1409120) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385241) (lf 936823495659749384) (lf 5973385241) (lf 5973385241)) (node (lf 9445818464107210014928) (lf 7674701316454277955634) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 57727649128457) (lf 3359103) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377215173) (lf 131955220676686) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 116010288382000) (lf 1990891) (lf 1990891)) (lf 13872496543863466164312))) (node (node (node (lf 2617368583) (lf 141304358969585) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169894) (lf 107214598930486) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 9150485872852442087464) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 8781532959386884407304) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 3260715) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 131954482479200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 1135007169977778230) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 1153018272770555942) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1466531) (lf 3490145) (lf 1466531) (lf 1466531)) (node (lf 1126004372998078634) (lf 17046683694) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 614427) (lf 950340894765252622) (lf 614427) (lf 614427)) (node (lf 68727597867123) (lf 1153049060304551992) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 128105521160357) (lf 13087604776) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893165191) (lf 139654620758136) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 950373882933149752) (lf 6778560549) (lf 6778560549)) (lf 141303956054201)))) (node (node (node (node (lf 155659) (lf 17114816699) (lf 155659) (lf 155659)) (node (lf 129205167038635) (lf 1597504) (lf 129205167038635) (lf 129205167038635)) (node (lf 110514274869385) (lf 900819985864507416) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1062965523690389572) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605869319544422404) (lf 3547567) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131953275011240) (lf 900827140072210486) (lf 131953275011240) (lf 131953275011240)) (node (lf 8707854107422429315212) (lf 102266124894266) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930661) (lf 1153049057351761932) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1220755) (lf 3211577) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651826838) (lf 14227767320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 1080977167783411776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695761) (lf 936842186350624810) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88859811120685952352403462) (lf 3162479) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819325111) (lf 138550948364346) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 950352990869733412) (lf 16980353229) (lf 16980353229)) (node (lf 16712114405) (lf 140753058463804) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 7158066364012550996100) (lf 141304224719085) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 1597536) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560226109437932765320) (lf 138546787385368) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820872) (lf 7674512142180183867400) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 2885902347) (lf 3326223) (lf 2885902347) (lf 2885902347)) (node (lf 133603213598867) (lf 116561319460928) (lf 133603213598867) (lf 133603213598867)) (node (lf 1071971074416656582) (lf 1135039059036438640) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139104396091565) (lf 1062930883168141332) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13745439023113) (lf 3547567) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639145) (lf 131952670539816) (lf 12416639145) (lf 12416639145)) (node (lf 1777815) (lf 116009886015530) (lf 1777815) (lf 1777815)) (node (lf 141303419363505) (lf 8560118009296671146032) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 57727649128487) (lf 3252619) (lf 57727649128487) (lf 57727649128487)) (node (lf 581699) (lf 136352864600136) (lf 581699) (lf 581699)) (node (lf 942183) (lf 116009885728810) (lf 942183) (lf 942183)) (node (lf 16712130803) (lf 1153049061915164752) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 10000375941) (lf 141304358953199) (lf 10000375941) (lf 10000375941)) (node (lf 61027123601455) (lf 109964249595928) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928551710789) (lf 837761893963087912) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899561) (lf 828737102253850632) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11610988683) (lf 3260709) (lf 11610988683) (lf 11610988683)) (node (lf 134152767963284) (lf 954875284275494988) (lf 134152767963284) (lf 134152767963284)) (node (lf 12396716465226540220488) (lf 837769590544482358) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826572574767) (lf 1044925280483246116) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237135) (lf 3490133) (lf 1237135) (lf 1237135)) (node (lf 94902964506261946789871642) (lf 17047060606) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901705) (lf 950340894631034892) (lf 8120901705) (lf 8120901705)) (node (lf 9445818464106941382832) (lf 855785088431390776) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 92919941079177) (lf 3473791) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 131955623329876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1597603) (lf 1098994319367241776) (lf 1597603) (lf 1597603)) (lf 13872496542763149099064))) (node (node (node (lf 10134560903) (lf 141304291885296) (lf 10134560903) (lf 10134560903)) (node (lf 1450033) (lf 112163273670732) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 9371873823335123632168) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960491) (lf 8707800026287440527368) (lf 7449960491) (lf 7449960491))) (node (node (lf 1543675923) (lf 3522863) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 1117024662070427760) (lf 101717107957927) (lf 101717107957927)) (node (lf 679955) (lf 954865381221597242) (lf 679955) (lf 679955)) (node (lf 140203907735759) (lf 882796790993616934) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10773348921001831055364) (lf 3195235) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1423205656265465914) (lf 112162400469046) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1810635) (lf 950360685974847502) (lf 1810635) (lf 1810635)) (node (lf 66528306045013) (lf 1044939574134423612) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 128104984289417) (lf 1597612) (lf 128104984289417) (lf 128104984289417)) (node (lf 40136939708425) (lf 92363272028184) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 1098994319904112696) (lf 15638241445) (lf 15638241445)) (lf 9445854497302812229816)))) (node (node (node (node (lf 1138821) (lf 2072701) (lf 1138821) (lf 1138821)) (node (lf 1053944578930204834) (lf 13423370312) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119311039013061) (lf 900822184887795736) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 1098994321514725456) (lf 16577847527) (lf 16577847527))) (node (node (lf 92368171745412) (lf 3227913) (lf 92368171745412) (lf 92368171745412)) (node (lf 11289920815357227327522) (lf 1116999922186387510) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 100949364644900102929465414) (lf 927853684967718988) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429734148749317144652) (lf 765690006005432334) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 14295408773) (lf 3195197) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558553) (lf 16912449560) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 9371900862525073948744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510992464) (lf 140748897353770) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 819747502366670982) (lf 3342703) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 139650796044470) (lf 13825065024) (lf 139650796044470) (lf 139650796044470)) (node (lf 778319) (lf 950356289538883622) (lf 778319) (lf 778319)) (node (lf 16980549845) (lf 1099009158747635772) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2483101701) (lf 1153060609606975724) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 16644333688) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 954857690277511208) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 6272640657369000624136) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624254603) (lf 3227925) (lf 13624254603) (lf 13624254603)) (node (lf 16443187379) (lf 138551552344128) (lf 16443187379) (lf 16443187379)) (node (lf 1071970524325265550) (lf 900822184887795758) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 130307497500845) (lf 6272640672762163413028) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330573011789929414664) (lf 3260741) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 136351858475176) (lf 1409070) (lf 136351858475176) (lf 136351858475176)) (node (lf 2023623) (lf 950352988990685192) (lf 2023623) (lf 2023623)) (node (lf 132507057856689) (lf 1044931877553012784) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 31339370061861) (lf 3449251) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663171) (lf 116561923440716) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 950373881993625642) (lf 1892581) (lf 1892581)) (node (lf 17114783987) (lf 1153055660595642472) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221666949) (lf 140204310388927) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 131954482479128) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 9297996775047603634216) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789159081) (lf 1044909887320457224) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13758472325) (lf 3211559) (lf 13758472325) (lf 13758472325)) (node (lf 34638441930791) (lf 1135019269370642508) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595533) (lf 9297996782744185028662) (lf 132505178595533) (lf 132505178595533)) (node (lf 61029808201775) (lf 140748494700580) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 12751913102) (lf 3359067) (lf 12751913102) (lf 12751913102)) (node (lf 105015911276715) (lf 13422362670) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 950357387305697292) (lf 16711885013) (lf 16711885013)) (node (lf 7852679219) (lf 1062950674377441336) (lf 7852679219) (lf 7852679219))) (node (node (lf 128104984289447) (lf 13086605347) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 16107044960) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 950373882530496562) (lf 7852597349) (lf 7852597349)) (lf 136905775456441))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446953) (lf 107214597963822) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912724033677) (lf 9298239969427482083368) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846266603) (lf 1153051256106614792) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422773267) (lf 3309873) (lf 3422773267) (lf 3422773267)) (node (lf 101717107859607) (lf 1144046259834699888) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 1144016568389730362) (lf 1728659) (lf 1728659)) (node (lf 1144046262788374758) (lf 1071947978161750054) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 125905692598437) (lf 3342691) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244535) (lf 131953610063926) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056395) (lf 1044951121556996110) (lf 2056395) (lf 2056395)) (node (lf 13724936101522781798484) (lf 140750239547452) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8560081976655523119240) (lf 1597486) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120437257) (lf 100067101294616) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 114354779979836) (lf 16443547845) (lf 16443547845)) (lf 2056315)))) (node (node (node (node (lf 1138823) (lf 68727329235005) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 13825065027) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502109321) (lf 138546787123224) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 1071986467847127148) (lf 15503777959) (lf 15503777959))) (node (node (lf 109962438189190) (lf 3195149) (lf 109962438189190) (lf 109962438189190)) (node (lf 12550856883) (lf 900827140340645946) (lf 12550856883) (lf 12550856883)) (node (lf 100949364644899552838074382) (lf 1117004869317623884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873069) (lf 936826793187835918) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3691192343) (lf 3162431) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 100066832859176) (lf 66524279136281) (lf 66524279136281)) (node (lf 778263) (lf 1080976068271931468) (lf 778263) (lf 778263)) (node (lf 132507192107241) (lf 1153025969620500522) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1035927981061849222) (lf 3506545) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738222010417) (lf 16643981376) (lf 35738222010417) (lf 35738222010417)) (node (lf 1585320401457348696) (lf 950367284655325222) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8121147507) (lf 8560172060188781084734) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 4630618117) (lf 1153060609204256988) (lf 4630618117) (lf 4630618117)) (node (lf 26941189349415) (lf 16912449603) (lf 26941189349415) (lf 26941189349415)) (node (lf 7181295691) (lf 927833887449923624) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404841) (lf 765686707470549000) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 909820592747806859) (lf 3408153) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12416491669) (lf 927851487487967304) (lf 12416491669) (lf 12416491669)) (node (lf 62127843434573) (lf 131948912050222) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855504637150434525356) (lf 7674611236765148987428) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3959644179) (lf 3424585) (lf 3959644179) (lf 3959644179)) (node (lf 34638710399003) (lf 13423181896) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 116007604027400) (lf 1777753) (lf 1777753)) (node (lf 141303419314385) (lf 1153055656837546032) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 57728185999397) (lf 3375485) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 138552156323916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 1098994318964588586) (lf 1876131) (lf 1876131)) (lf 16577781943))) (node (node (node (lf 1006706695) (lf 1153061708850118846) (lf 1006706695) (lf 1006706695)) (node (lf 34637770711055) (lf 878301994170105896) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344237589254090412032012) (lf 1080956277062369320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855486620552901755048) (lf 7231979435594699227144) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1215997189164187654) (lf 3326247) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 30239992635415) (lf 1117009268907638868) (lf 30239992635415) (lf 30239992635415)) (node (lf 1080978823360118984) (lf 918834385984782390) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 110620845065368920025317422) (lf 765703200144965670) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 417827) (lf 3375457) (lf 417827) (lf 417827)) (node (lf 104466155454634) (lf 786478) (lf 104466155454634) (lf 104466155454634)) (node (lf 1007709) (lf 950373879980359692) (lf 1007709) (lf 1007709)) (node (lf 16577880243) (lf 8560145035292481929272) (lf 16577880243) (lf 16577880243))) (node (node (lf 101716705222821) (lf 1335320) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893181639) (lf 136355548954736) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 1098994319501459506) (lf 7315693637) (lf 7315693637)) (lf 136905641238745))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369155863667154990) (lf 116561319460910) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 130306960629957) (lf 11543248942) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 747674507984289804) (lf 16040943819) (lf 16040943819))) (node (node (lf 945853788350218387) (lf 3227955) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135802505322675) (lf 11274616856) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327135043605) (lf 1116994970223116346) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144045712696983758) (lf 792726996932493354) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 15369347237) (lf 3309929) (lf 15369347237) (lf 15369347237)) (node (lf 69823350956087) (lf 12482773050) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 950356288330924052) (lf 6510321741) (lf 6510321741)) (node (lf 16712114419) (lf 1071964470836232252) (lf 16712114419) (lf 16712114419))) (node (node (lf 1400875) (lf 13087719478) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 11543511064) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 130856044576828) (lf 1892455) (lf 1892455)) (lf 8523833451))))) (node (node (node (node (node (lf 90119) (lf 16980598971) (lf 90119) (lf 90119)) (node (lf 10994736881380117200906) (lf 524323) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754527527676485861384) (lf 6442827800) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 950373883335802942) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740061028098481635332) (lf 3350935) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131953275011240) (lf 138551552344110) (lf 131953275011240) (lf 131953275011240)) (node (lf 8117504253868195217548) (lf 1116992774689718326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1062926485121630220) (lf 1941613) (lf 1941613))) (node (node (lf 10182981044251920580612) (lf 3424567) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925158) (lf 524312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771141) (lf 112156629106752) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856913489) (lf 1153022671085568042) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88859811120685952419553314) (lf 3260781) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823216672815) (lf 12483035194) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832804045) (lf 1044951121959649300) (lf 14832804045) (lf 14832804045)) (node (lf 139104933028053) (lf 140751447654460) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1335435) (lf 14020088509751603462204) (lf 1335435) (lf 1335435)) (node (lf 130303739125901) (lf 14228676692) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906121) (lf 116554675683352) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 7674476113383164837896) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885787659) (lf 3162383) (lf 2885787659) (lf 2885787659)) (node (lf 16308920467) (lf 1135014320964337722) (lf 16308920467) (lf 16308920467)) (node (lf 113813078204559) (lf 136350985551968) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057823949) (lf 738671706776043540) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237127) (lf 3473729) (lf 1237127) (lf 1237127)) (node (lf 11511056563710617518104) (lf 113260972589096) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1777875) (lf 1117024657037197408) (lf 1777875) (lf 1777875)) (node (lf 132507192074449) (lf 1153055656434892842) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 57727112241189) (lf 3277173) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187618913452080) (lf 116561655005256) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 942181) (lf 950356289807319082) (lf 942181) (lf 942181)) (node (lf 8523800679) (lf 1153035866970128452) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 10000343173) (lf 14093884494345342271550) (lf 10000343173) (lf 10000343173)) (node (lf 26941189316623) (lf 107214597963800) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 819747495453573160) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388489) (lf 7674638242969750470664) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 147339658502154) (lf 3178789) (lf 147339658502154) (lf 147339658502154)) (node (lf 134152768077988) (lf 1135017070347386952) (lf 134152768077988) (lf 134152768077988)) (node (lf 62127843418185) (lf 136347495694382) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574827) (lf 855774093315112996) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1810573) (lf 3211601) (lf 1810573) (lf 1810573)) (node (lf 33539064422427) (lf 16107536496) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288969) (lf 1062965519663857672) (lf 6510288969) (lf 6510288969)) (node (lf 9445818464107210014896) (lf 8707718984583891894322) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 57728185999369) (lf 3383707) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111478853765) (lf 136353267253326) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 950367285326413872) (lf 1925315) (lf 1925315)) (lf 13872496543863466164280))) (node (node (node (lf 2617434119) (lf 141304224751857) (lf 2617434119) (lf 2617434119)) (node (lf 91277957880799342247591950) (lf 13087637568) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912724082885) (lf 9150503887250951602216) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 9002893888271801679880) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892706439) (lf 3309867) (lf 13892706439) (lf 13892706439)) (node (lf 93696104703966975552176150) (lf 136352529055840) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 696403) (lf 1144014369366736950) (lf 696403) (lf 696403)) (node (lf 132507192090831) (lf 828753594928267302) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1351717) (lf 3514795) (lf 1351717) (lf 1351717)) (node (lf 68723839311931) (lf 102266795671606) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007643) (lf 950352989393338382) (lf 1007643) (lf 1007643)) (node (lf 66528306159701) (lf 1153052358839484472) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 128104447385737) (lf 1409059) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486430125394151096454) (lf 139654889193596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 1044951124375568440) (lf 15906709733) (lf 15906709733)) (lf 136904835801273)))) (node (node (node (node (lf 548875) (lf 16846315707) (lf 548875) (lf 548875)) (node (lf 129204227498123) (lf 13422362659) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107132035271) (lf 100062001020952) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 1098994320709419076) (lf 16577798375) (lf 16577798375))) (node (node (lf 9740205152083657170950) (lf 3383707) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1466419) (lf 918841538581725238) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 1116994973712973882) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 1153055654421626892) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295408787) (lf 3277113) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 786456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 139646433230912) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695729) (lf 1044928579018129450) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100616656707719) (lf 3211631) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551866551) (lf 139650460008506) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810637) (lf 116009483075620) (lf 1810637) (lf 1810637)) (node (lf 16712114389) (lf 1071986461069115452) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1089541) (lf 141304224719069) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 16107462768) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 139646433230872) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820840) (lf 738665109706276872) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5033517067) (lf 3424531) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 13087014976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 936862535504150670) (lf 900819985864507438) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507057627309) (lf 1071938082557100052) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 31337759301653) (lf 3178821) (lf 31337759301653) (lf 31337759301653)) (node (lf 16711622839) (lf 136350717116456) (lf 16711622839) (lf 16711622839)) (node (lf 1728711) (lf 116010825539640) (lf 1728711) (lf 1728711)) (node (lf 132507191877809) (lf 855780690384879664) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 31338833174537) (lf 3375481) (lf 31338833174537) (lf 31338833174537)) (node (lf 614467) (lf 138551887888456) (lf 614467) (lf 614467)) (node (lf 942187) (lf 950363986388828202) (lf 942187) (lf 942187)) (node (lf 17114800375) (lf 1153051260938453072) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 11074117765) (lf 141304358953151) (lf 11074117765) (lf 11074117765)) (node (lf 61026184060943) (lf 112163272884248) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710733) (lf 7379535391378320605224) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108474212521) (lf 7674674271766769500168) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13758472331) (lf 3309861) (lf 13758472331) (lf 13758472331)) (node (lf 1499191) (lf 112163273048140) (lf 1499191) (lf 1499191)) (node (lf 12396716473473078771784) (lf 7379535399074901999670) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856700463) (lf 1062939679261163556) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1564823) (lf 3539285) (lf 1564823) (lf 1564823)) (node (lf 94905178124558541550665770) (lf 12214255662) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973286937) (lf 950350790235832332) (lf 5973286937) (lf 5973286937)) (node (lf 9445818463007429755056) (lf 882806686598266936) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 128104447402149) (lf 3506559) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 136353669906516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 140751649767472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 136905775554793))) (node (node (node (lf 11208302727) (lf 141304291852528) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622121) (lf 13087637600) (lf 35737416622121) (lf 35737416622121)) (node (lf 130305886871693) (lf 9150539916047970631720) (lf 130305886871693) (lf 130305886871693)) (node (lf 8255266859) (lf 8781587002582412951560) (lf 8255266859) (lf 8255266859))) (node (node (lf 3422724115) (lf 3178801) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 1135039055815114787) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 102261024358458) (lf 1745107) (lf 1745107)) (node (lf 140203773485263) (lf 936839987327369254) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1315106069256880132) (lf 3228003) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 173731159187514) (lf 113261912113206) (lf 173731159187514) (lf 173731159187514)) (node (lf 2056413) (lf 116008006680590) (lf 2056413) (lf 2056413)) (node (lf 68727329300565) (lf 1062953972912341052) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 128105521160329) (lf 376867) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874311) (lf 954855485616750616) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 140751649833016) (lf 16443613413) (lf 16443613413)) (lf 9187586568371679461560)))) (node (node (node (node (lf 1204357) (lf 68727732084845) (lf 1204357) (lf 1204357)) (node (lf 1053936882281627786) (lf 13691543628) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035269) (lf 102261024309272) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 140751650029648) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960357789828) (lf 3293449) (lf 109960357789828) (lf 109960357789828)) (node (lf 11289920813158002606098) (lf 1135014320695902262) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 100948774286038799349235726) (lf 954875282731991116) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788191944845590604) (lf 792711603769704462) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1745045) (lf 3244349) (lf 1745045) (lf 1745045)) (node (lf 66524816023607) (lf 17046683672) (lf 66524816023607) (lf 66524816023607)) (node (lf 729159) (lf 1080973869248675912) (lf 729159) (lf 729159)) (node (lf 13577312605488510795824) (lf 7674701312056231444522) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1035927981128999074) (lf 3375473) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738356260921) (lf 14227767360) (lf 35738356260921) (lf 35738356260921)) (node (lf 1040479) (lf 950357389050527782) (lf 1040479) (lf 1040479)) (node (lf 16443547861) (lf 140753461166140) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630585349) (lf 1153060609606975708) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907596) (lf 16643981379) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302231115) (lf 1116987276863143976) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205353373736) (lf 747672308961034248) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476787339) (lf 3277077) (lf 11476787339) (lf 11476787339)) (node (lf 12013838485) (lf 139651063988288) (lf 12013838485) (lf 12013838485)) (node (lf 1712209) (lf 102261024309294) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 747687702123823140) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330573028832560988180) (lf 3293509) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1531963) (lf 12215222326) (lf 1531963) (lf 1531963)) (node (lf 1630359) (lf 950356287525617672) (lf 1630359) (lf 1630359)) (node (lf 141303419347153) (lf 1062946276330930224) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 26940786647049) (lf 3506553) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 13690994764) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1044951123436044330) (lf 1925349) (lf 1925349)) (node (lf 16577880247) (lf 1153055660864077932) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221798021) (lf 1153061709118619886) (lf 13221798021) (lf 13221798021)) (node (lf 34637770743823) (lf 136352529055768) (lf 34637770743823) (lf 34637770743823)) (node (lf 59929625468997) (lf 900812289283194920) (lf 59929625468997) (lf 59929625468997)) (node (lf 136904835670185) (lf 1062924286098374664) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13758734477) (lf 3227943) (lf 13758734477) (lf 13758734477)) (node (lf 31339772698647) (lf 1144026468625399884) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178595529) (lf 1116992771199598646) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826438094895) (lf 7674701308757696561188) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 303139) (lf 3391835) (lf 303139) (lf 303139)) (node (lf 138001528610995) (lf 13690830894) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885001) (lf 950360685840629772) (lf 16711885001) (lf 16711885001)) (node (lf 111830139851395719213236274) (lf 140749836877880) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 101716168335497) (lf 107214597963811) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302198343) (lf 16643981408) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 1044951123972915250) (lf 7047258181) (lf 7047258181)) (lf 141303956283625))) (node (node (node (lf 13355835527) (lf 3195139) (lf 13355835527) (lf 13355835527)) (node (lf 1369129474381430824) (lf 13086752814) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 130306960662733) (lf 9372026945722454507560) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 1153055654153191432) (lf 15906726091) (lf 15906726091))) (node (node (lf 82814444134824463330082835) (lf 3326257) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669479) (lf 1135043458626453624) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 7822320309438543102010) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796814) (lf 1098969576328626214) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11342749829) (lf 3178857) (lf 11342749829) (lf 11342749829)) (node (lf 35738356244527) (lf 136351656640566) (lf 35738356244527) (lf 35738356244527)) (node (lf 137453719142602) (lf 1062965520066510862) (lf 137453719142602) (lf 137453719142602)) (node (lf 13724936103172250566740) (lf 936856480001851452) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 8560118005452542083208) (lf 12214255651) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745221) (lf 102266124582936) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 116012436029500) (lf 16443547813) (lf 16443547813)) (lf 8523849851)))) (node (node (node (node (lf 1204359) (lf 14020088513050675347548) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 13826023502) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 954873077803057176) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1099008065611399276) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 109962438189188) (lf 3244301) (lf 109962438189188) (lf 109962438189188)) (node (lf 12282388627) (lf 918841538850160698) (lf 12282388627) (lf 12282388627)) (node (lf 131405666967755) (lf 1144026467081896012) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127639757) (lf 1044913185855340558) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3691175955) (lf 3350935) (lf 3691175955) (lf 3691175955)) (node (lf 35737953443865) (lf 102265856147496) (lf 35737953443865) (lf 35737953443865)) (node (lf 974919) (lf 1117004865827766348) (lf 974919) (lf 974919)) (node (lf 141303419363565) (lf 8781532978078582079530) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1384489) (lf 3506547) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568176) (lf 16912449600) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348688) (lf 950373881725190182) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8523817079) (lf 8560226103384309628990) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2483200005) (lf 2089087) (lf 2483200005) (lf 2483200005)) (node (lf 34637904994347) (lf 16913031292) (lf 34637904994347) (lf 34637904994347)) (node (lf 5302214667) (lf 92365419561000) (lf 5302214667) (lf 5302214667)) (node (lf 136904835915977) (lf 7231889363602151653384) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 3424537) (lf 1155085) (lf 1155085)) (node (lf 16443187365) (lf 954873085252239432) (lf 16443187365) (lf 16443187365)) (node (lf 53331750412361) (lf 139646432968750) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368015970476) (lf 792723698397610020) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3959644171) (lf 3391821) (lf 3959644171) (lf 3959644171)) (node (lf 67624193466427) (lf 13691617356) (lf 67624193466427) (lf 67624193466427)) (node (lf 6510288981) (lf 950367282642059272) (lf 6510288981) (lf 6510288981)) (node (lf 141303419314353) (lf 7674674294856513683506) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 57727112224777) (lf 3391869) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 139651667968076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 140751649718314) (lf 1925351) (lf 1925351)) (lf 2039929))) (node (node (node (lf 1543577607) (lf 1148555360443678910) (lf 1543577607) (lf 1543577607)) (node (lf 61027123585063) (lf 107213658783784) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827885064449117683724) (lf 1116985074618204200) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150634525732254580904) (lf 7674701293364533772296) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9961593105863866925062) (lf 3162411) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34638307581975) (lf 1135023667417153620) (lf 34638307581975) (lf 34638307581975)) (node (lf 131955422773452) (lf 9298077847537477845046) (lf 131955422773452) (lf 131955422773452)) (node (lf 110621361578709332567638062) (lf 6789194543922755797030) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1351843) (lf 3408225) (lf 1351843) (lf 1351843)) (node (lf 137451705688242) (lf 16107044910) (lf 137451705688242) (lf 137451705688242)) (node (lf 761883) (lf 1044951121422778380) (lf 761883) (lf 761883)) (node (lf 16846315699) (lf 1153025970560024632) (lf 16846315699) (lf 16846315699))) (node (node (lf 97318121808009) (lf 548888) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503794375) (lf 138554572243056) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 116010825252920) (lf 7315693605) (lf 7315693605)) (lf 136905641238713))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 1369155863667154984) (lf 13087014958) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 121509793800333) (lf 112161729380398) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 828739301277106188) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 3277107) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 1409048) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632900) (lf 1144016568389992506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 7010564482205951082538) (lf 1974385) (lf 1974385))) (node (node (lf 8412490009117514285188) (lf 3342697) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956079) (lf 109963645616186) (lf 69823350956079) (lf 69823350956079)) (node (lf 8389402717) (lf 950357387842568212) (lf 8389402717) (lf 8389402717)) (node (lf 139104664576213) (lf 140750642249788) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 58827831894059) (lf 12482723875) (lf 58827831894059) (lf 58827831894059)) (node (lf 57730333745161) (lf 131952938975256) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 134154579509308) (lf 7449944167) (lf 7449944167)) (lf 8523833403))))) (node (node (node (node (node (lf 155655) (lf 17114816755) (lf 155655) (lf 155655)) (node (lf 90068884532267569981440010) (lf 1335360) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455614661) (lf 837769590141796376) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 950373883738456132) (lf 7986798631) (lf 7986798631))) (node (node (lf 9740205143286557491204) (lf 3416479) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16107577516) (lf 139651063988270) (lf 16107577516) (lf 16107577516)) (node (lf 8707800064226900869260) (lf 102266124632122) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930667) (lf 1071933684510588940) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1243039678052057092) (lf 3522871) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651925142) (lf 13422362648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307415701) (lf 1080976068271767616) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913457) (lf 855777391849996330) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88859811084653856798556166) (lf 3309933) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 96114251527134608856891438) (lf 131953878499386) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 16980353237) (lf 1062965520469164052) (lf 16980353237) (lf 16980353237)) (node (lf 16980582645) (lf 1062977062656868412) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1597579) (lf 141304224768245) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 1335392) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443769540) (lf 1117009263874179096) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 639585917903945736) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5033271307) (lf 3211535) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 109964249595968) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532717199) (lf 139649520484448) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823917) (lf 747678906030800916) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1499287) (lf 3506497) (lf 1499287) (lf 1499287)) (node (lf 11511308769138242404392) (lf 116559507521576) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1777863) (lf 1135043453861691488) (lf 1777863) (lf 1777863)) (node (lf 132507192074417) (lf 828759092486406192) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31339370061863) (lf 3309941) (lf 31339370061863) (lf 31339370061863)) (node (lf 1597507) (lf 13422559304) (lf 1597507) (lf 1597507)) (node (lf 827427) (lf 950357389318963242) (lf 827427) (lf 827427)) (node (lf 8523800631) (lf 1153049061109858372) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11074084997) (lf 141304358985967) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060967) (lf 107214866432024) (lf 61026184060967) (lf 61026184060967)) (node (lf 8634004080183119200394) (lf 819747497601056808) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388457) (lf 1153018270757289992) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1207006482449645572) (lf 3195173) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 134152768077972) (lf 1144024269602144328) (lf 134152768077972) (lf 134152768077972)) (node (lf 62128917192781) (lf 138546787385390) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929871) (lf 882795691481989156) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14832279693) (lf 3293521) (lf 14832279693) (lf 14832279693)) (node (lf 67624059232299) (lf 16644407416) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120967257) (lf 1098994316682887176) (lf 8120967257) (lf 8120967257)) (node (lf 8892402629997261095088) (lf 1153035865762168882) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 97318121824421) (lf 3408255) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377247941) (lf 138552290541646) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 950373882396278832) (lf 1925283) (lf 1925283)) (lf 13872496543863466033208))) (node (node (node (lf 4765048839) (lf 1157564759124410608) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122169870) (lf 112161729380387) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323595) (lf 9298077839840896450600) (lf 130306155323595) (lf 130306155323595)) (node (lf 8255283307) (lf 1153029265873731592) (lf 8255283307) (lf 8255283307))) (node (node (lf 113259295359110) (lf 3326251) (lf 113259295359110) (lf 113259295359110)) (node (lf 93696104730989123407757334) (lf 138551552344160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680003) (lf 9298276005921082507318) (lf 680003) (lf 680003)) (node (lf 140203907735783) (lf 1153022670817132582) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1315073083908046852) (lf 3539297) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 173727132655674) (lf 12214337590) (lf 173727132655674) (lf 173727132655674)) (node (lf 104576584825608356753915930) (lf 950356287928270862) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329415253) (lf 882809985133166652) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 101716705222793) (lf 1409187) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 819747494782369816) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 1062965522885083192) (lf 16443580645) (lf 16443580645)) (lf 9445854497302812360920)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16846250171) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167022219) (lf 13423108168) (lf 129205167022219) (lf 129205167022219)) (node (lf 114912455614601) (lf 1116992771199516696) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 1062965524495695952) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740205152083657170948) (lf 3178761) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 32439284424723) (lf 954870335600754742) (lf 32439284424723) (lf 32439284424723)) (node (lf 1695823) (lf 112161729380416) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630988) (lf 738668408241160206) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14295408787) (lf 3359035) (lf 14295408787) (lf 14295408787)) (node (lf 1515577) (lf 16107044888) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 1144046255204073536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722499121) (lf 1062942977796046890) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 127005875314855) (lf 3244399) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325179) (lf 13422362688) (lf 17114325179) (lf 17114325179)) (node (lf 2072797) (lf 950373881590972452) (lf 2072797) (lf 2072797)) (node (lf 139104664461525) (lf 1099008059235991612) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 872488965) (lf 141304224653533) (lf 872488965) (lf 872488965)) (node (lf 792728653582860428) (lf 16107044931) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8560262142083443769480) (lf 94569274802216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 7674584199774221926408) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9597722763) (lf 3178773) (lf 9597722763) (lf 9597722763)) (node (lf 12416606373) (lf 131954482479168) (lf 12416606373) (lf 12416606373)) (node (lf 1071971074416656526) (lf 100062001020974) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 139104127590605) (lf 140747420958740) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 31337759285257) (lf 3195205) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614297257) (lf 138549740404776) (lf 136901614297257) (lf 136901614297257)) (node (lf 2023635) (lf 950336496316022792) (lf 2023635) (lf 2023635)) (node (lf 141303419347177) (lf 882802288551755824) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 57728185999399) (lf 3408249) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 139651399532616) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 950367284923760682) (lf 942147) (lf 942147)) (node (lf 16712130791) (lf 1153055658985029712) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13221601413) (lf 141304358887615) (lf 13221601413) (lf 13221601413)) (node (lf 34637770743847) (lf 116561319460888) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928820162629) (lf 7822257249148155150376) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803273) (lf 882780298319200264) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112711552835723) (lf 3326245) (lf 112711552835723) (lf 112711552835723)) (node (lf 34638441930803) (lf 1080976073842098252) (lf 34638441930803) (lf 34638441930803)) (node (lf 12396716473473078755400) (lf 7527109351664846848054) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826438324303) (lf 1071946878650122276) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1564815) (lf 3359063) (lf 1564815) (lf 1564815)) (node (lf 94905178124558541550665754) (lf 12482723886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901657) (lf 950352989259120652) (lf 8120901657) (lf 8120901657)) (node (lf 1990771) (lf 936849882932019256) (lf 1990771) (lf 1990771))) (node (node (lf 101716705222823) (lf 3539327) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670170696942895236) (lf 138552693194836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 950360688390766642) (lf 1876069) (lf 1876069)) (lf 141303956300009))) (node (node (node (lf 13355786375) (lf 141304157634800) (lf 13355786375) (lf 13355786375)) (node (lf 62125695688745) (lf 131952938975299) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510062301381) (lf 1134999473396383784) (lf 121510062301381) (lf 121510062301381)) (node (lf 7181262891) (lf 9002947931467330224136) (lf 7181262891) (lf 7181262891))) (node (node (lf 1812127763) (lf 3211569) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669491) (lf 1135039055815114819) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728707) (lf 1116994970222854202) (lf 1728707) (lf 1728707)) (node (lf 140203773452495) (lf 1044926379994873894) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11611218085) (lf 3260771) (lf 11611218085) (lf 11611218085)) (node (lf 173731159212093) (lf 116560447045686) (lf 173731159212093) (lf 173731159212093)) (node (lf 1728715) (lf 950367283044712462) (lf 1728715) (lf 1728715)) (node (lf 13724936103172250681444) (lf 1071961172301299772) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 6789194545579406164104) (lf 1335342) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259986953) (lf 92365419511832) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 116011227922492) (lf 15906676933) (lf 15906676933)) (lf 9445854497302006923448)))) (node (node (node (node (lf 1335429) (lf 68727732084797) (lf 1335429) (lf 1335429)) (node (lf 8633913990596238000266) (lf 13690830915) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455598217) (lf 116553870213144) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 1062977069569114216) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812293645844612) (lf 3326217) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11289920815357025861650) (lf 1144021519950659638) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 100949364644900102929465358) (lf 112161729544268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314358860) (lf 1153022669206519822) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 14295408773) (lf 3277117) (lf 14295408773) (lf 14295408773)) (node (lf 31339772715033) (lf 11544100904) (lf 31339772715033) (lf 31339772715033)) (node (lf 974937) (lf 9372026963314640552008) (lf 974937) (lf 974937)) (node (lf 13577312605488242360368) (lf 8707718980185845383210) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1035920284480454790) (lf 3457393) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 35738356260913) (lf 786496) (lf 35738356260913) (lf 35738356260913)) (node (lf 12986944728738600517712) (lf 950360687585460262) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9298276040563618513108) (lf 140753863868476) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1409392645) (lf 1153060609606910172) (lf 1409392645) (lf 1409392645)) (node (lf 1062944631225090188) (lf 16644595832) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7181279307) (lf 92363272077352) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803303) (lf 7674593206973476683784) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624270987) (lf 3293461) (lf 13624270987) (lf 13624270987)) (node (lf 16443138213) (lf 918844280247222307) (lf 16443138213) (lf 16443138213)) (node (lf 44535523156041) (lf 113254932676654) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368016167116) (lf 1153012775078117412) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10330573028832560988168) (lf 3342661) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638710399027) (lf 12483657786) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023575) (lf 950357387037261832) (lf 2023575) (lf 2023575)) (node (lf 141303419347121) (lf 1071953475719888944) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 57727649128485) (lf 3187075) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 131955086458956) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1062965521945559082) (lf 1990885) (lf 1990885)) (node (lf 17114783975) (lf 1153055660998295662) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7231862348606289805445) (lf 1153061709118619838) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61027123585067) (lf 138551552344088) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928551661581) (lf 918826688061112360) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063176) (lf 1071931485487333384) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 918828891447050372) (lf 3260711) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424767508519) (lf 116561319559252) (lf 65424767508519) (lf 65424767508519)) (node (lf 132505178579145) (lf 1135007169977516086) (lf 132505178579145) (lf 132505178579145)) (node (lf 110621361578709332567834702) (lf 1153049058962374692) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 319523) (lf 3440987) (lf 319523) (lf 319523)) (node (lf 138001528610987) (lf 13825065006) (lf 138001528610987) (lf 138001528610987)) (node (lf 761939) (lf 116007872462860) (lf 761939) (lf 761939)) (node (lf 16846332147) (lf 7231979461982978293816) (lf 16846332147) (lf 16846332147))) (node (node (lf 128105521160359) (lf 136352529055779) (lf 128105521160359) (lf 128105521160359)) (node (lf 5302181895) (lf 16912449632) (lf 5302181895) (lf 5302181895)) (node (lf 7047258149) (lf 1062965522482430002) (lf 7047258149) (lf 7047258149)) (lf 141303956283609))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 11216124835161333678120) (lf 109964249595950) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 121510062301325) (lf 9298275998224501112872) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726059) (lf 639588116927201292) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 3162419) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 1144050657881211000) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327672045637) (lf 8855337977568157040698) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144046262788374734) (lf 140748628918310) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 15369314469) (lf 3211625) (lf 15369314469) (lf 15369314469)) (node (lf 69823350956091) (lf 138550679928886) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810525) (lf 1098994317085540366) (lf 1810525) (lf 1810525)) (node (lf 139104933028083) (lf 1044942872669356092) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8560118009301034123400) (lf 12215148598) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259970569) (lf 11543248920) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 127557509644348) (lf 15369543845) (lf 15369543845)) (lf 8389615675)))) (node (node (node (node (lf 1335431) (lf 14020088513050675347516) (lf 1335431) (lf 1335431)) (node (lf 130304007577771) (lf 14227767331) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668971721) (lf 109957605818392) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 140753327775852) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3260685) (lf 1138699) (lf 1138699)) (node (lf 16308953267) (lf 954870335869190202) (lf 16308953267) (lf 16308953267)) (node (lf 114912858300559) (lf 116559776055380) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639725) (lf 1062927584633257998) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3691175943) (lf 3375425) (lf 3691175943) (lf 3691175943)) (node (lf 66524816023593) (lf 11274813480) (lf 66524816023593) (lf 66524816023593)) (node (lf 581655) (lf 1117009263874277460) (lf 581655) (lf 581655)) (node (lf 132507192107217) (lf 8781587021274110623786) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 26940786663461) (lf 3178869) (lf 26940786663461) (lf 26940786663461)) (node (lf 1441187619047702584) (lf 17046683712) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457315920) (lf 1044951123167608870) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8121147447) (lf 1153049060707205182) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630683653) (lf 14093884496544902529118) (lf 4630683653) (lf 4630683653)) (node (lf 26941189349391) (lf 17046986878) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893214411) (lf 1080956277062221864) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915945) (lf 7674611221371986198536) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 147335430619140) (lf 3490073) (lf 147335430619140) (lf 147335430619140)) (node (lf 16443187349) (lf 109964249792584) (lf 16443187349) (lf 16443187349)) (node (lf 62127843434569) (lf 954873077803057198) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298226494919463764140) (lf 7010555471708161441828) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1270046982567772170) (lf 3359055) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 33539064487979) (lf 13825835086) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385289) (lf 936823494854443016) (lf 5973385289) (lf 5973385289)) (node (lf 132506789224625) (lf 1062947375842558002) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 31339370061833) (lf 3416479) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115943859833552900) (lf 116562057658446) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 950357389721616432) (lf 1990887) (lf 1990887)) (lf 66528440393833))) (node (node (node (lf 2617319431) (lf 141304359002361) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 1116999921246863400) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 1134999473396121640) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579047833768) (lf 8560145008904202862600) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1216014783430647814) (lf 3195179) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 93694038668630720082395158) (lf 1144030864524427348) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 131955422773448) (lf 9150512902146787754038) (lf 131955422773448) (lf 131955422773448)) (node (lf 110621361578709332299202606) (lf 792724797909237798) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1368227) (lf 3440993) (lf 1368227) (lf 1368227)) (node (lf 137451705688234) (lf 16643981358) (lf 137451705688234) (lf 137451705688234)) (node (lf 680011) (lf 1062965519932293132) (lf 680011) (lf 680011)) (node (lf 9224480056519836713138) (lf 7674728341350577111096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 128104984289445) (lf 1597464) (lf 128104984289445) (lf 128104984289445)) (node (lf 13490512007) (lf 139654083887216) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 950363987328352312) (lf 7852564549) (lf 7852564549)) (lf 141303956185305))) (node (node (node (lf 40133852209159) (lf 3293443) (lf 40133852209159) (lf 40133852209159)) (node (lf 132503030833321) (lf 131954482479150) (lf 132503030833321) (lf 132503030833321)) (node (lf 130305886822541) (lf 131952938975278) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 855760899175579660) (lf 16846250155) (lf 16846250155))) (node (node (lf 46730922074131) (lf 3326259) (lf 46730922074131) (lf 46730922074131)) (node (lf 135801968418983) (lf 376856) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 9298276008120105762874) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946281) (lf 8707664936990316838954) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1368103) (lf 3178861) (lf 1368103) (lf 1368103)) (node (lf 34638576148527) (lf 112162668904506) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 950360686377500692) (lf 6241820749) (lf 6241820749)) (node (lf 16980549875) (lf 1044949469739221052) (lf 16980549875) (lf 16980549875))) (node (node (lf 10994520702000933650442) (lf 12483584058) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99135754527527676485877828) (lf 136350985551896) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986815079) (lf 17180549180) (lf 7986815079) (lf 7986815079)) (lf 17114833147))))))
set_option maxRecDepth 524288 in
private def p42034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21dc44d88b1122626044d087750ede13d427d85ad1cc20ebc02a85f707a2112481a86951cd540e61a986f8a06b3944224847f1c4a0dbc01b8e4d0626040c817c00b01811a7671b848d1c56407463e8e4d206a06740ef8e690ba61f04301869d09ea13ec73083af00aa17dc1e883cf08920f9c3188e5112ee21dc4c08e71050e1bf439b872b1cd639b440c86650d1d1a7671b903503be39a4301901d18fa39343e085d3033a40bc7248761091a38ac0ae8d41207239841d780550bee40ec31686310dfa0f9c1e783cd0b0a143c29385290aa61a74193890b10ee26843ba8cdf902621bc738469d8dfa39441d78e371cd2180c72687c10ba61d840ab8e71072a21bc4368e5d102621244278775107239b430e899f08d21a7443984ab053e234466f86cd030940ee0ab897512ee21cc43b88d1116210c4000903aa07340d40ef8e690c06407463e8e4d0f82174c0ce8157091a38ac01f90390dfa18b44ba897710e621dc46888b1086240ee0038106a073407414350378aa6144281ad01d050140c644088b68d83123471285f11cc2177c80e88131ce21cdc81886c11c7e1124052901a992b38947308d411cd6121c22b8c950b12144a819c9b711b940c633b86b9105e0522817c157091a38ac80e8c7d1c9a03b43a982d1052a23dc439892d133e40bc5348e610752177c01f84fb0ee20ef43de87c107ce39a4738873d0cc140be80e8c7d1c9a0b440ab8753091a38ac076829511ee21cc4ba819d03be39a42e987c10c0618b4618c6fd050d123680e8c7d1c9a0574028848d1cd617c40be819d038e077c15a82c11c6e39a47288e491cde055c30182d10ba61d4c61888131ce21cdc35c86710cee39b471f8253067e0614149902d91a6409e4dc88f899370b340ca4c8382b6001c02c8295059a0662618c75302b6407463e8c831c99123624681411c4912362468e3f00a2407463e8e4d056a0b047288e491cde20640ad87530bb230c45348c83833a071c0ef8e371cd20b443e0876f133e21cc46888f70862001c14a4c319cde392405e8685203a31f4726815d1cc2121c22b8c3102fa071c0ef8e371cd20b443e08c8319361ec4184852b0fd930c680e8c7d1c9a05742d985b50bd605dc7348c31035e38dc810c197203f006c10a448d814a407c7284487891a15ac243501da03a39842fb82291cd639441138e25043638fc0bc80a50cd2407c71590211c920adc73785d91cde20647158037014a19a46a090270d2a40ae0639029930e22864ac88a0a04f0ebc22483cd07a240962a890238b12143a810c037075e02940ac833f01da081446e8873113222bc0638107089213d41e8501f8cd2056415d82b5058239347248e6f067e176440c8753040a2374470887310f624444cf88fb06d21dbc18a8292a03b089c712821b1c7e02941148e6b0cd2056472885db08ae00ec80d8e49067e0814808d01111b9406e01d83a9056a0adc7158e6f09f6031c1df9019913a404e4d58930a02321cc8094c7d83b605745348e6118fa004c01680511c560abc15e8e491cde39440ad80ed0ea613ec08388af10e623dc14b8335067e084471f4c9d814a031a63ec1db14d239840ae817d05760abc15e85b50b9e17c47158e491cde394473580ed09f6056c3a988190ee6267c43988f7052e0cd419f82131c7d29a60ae80550bee05f2533c2531cda299c3958e7094cf02947128227050d083e63e8a6904a6097c71f8e29041e02d4108420f8cfa39b433b8e6b0cc631f41078e37202209747228e5d06a63924533838b1905299e53382d10302393461881db03d238bc73485dd0dfe1a4c0b48c939306323e4d588c8841f19f43408c7d1926083c73686771cd6198c2de8a6900e6066c0cb838b1cba092c72281c703a638bc73485dd0dfe17f4349897f10e6039c647898b091e0df436b4c939cda38a425782611926397436a838f1939405e2ee803d02d9405634080b9042d404e44c80c692db21ec4b685b0a02338dc534826b18fa398c1228247201f38a473680b5201b19f410a500b91ba26dc4bf46bd8d7a16d4360500982b2018c1288186a00f402480384c5096e2f0a804d007175212ec5d14be7863e0c541908be698130c641918c08a00f2ec45db84bf1741401602f8603030d39961d48041077e0eec73283f109f638aa732ce6f07e23992801c17902220b2a800c0b90ae93ffe05a867704313ff61d18ffb936226cc4914ff9867e31e2731ce371c8a08ec71f4e3d9c7a094c73683f11cc538f671f83f11c79198633085b30cbd3fde3a082889feb106420485389fe719f437a4ff186a60ab42e182189fdf19fc10a4fed8cf21bc27f5c3611fd3203c40685cc8863180c0c4442b8862149c2154fe7875e14242f983d08cf319ec33c85749fcb110c2ba867909653f8e4ae8635937e2522319c6350b4218ca7f0c9bf12b93f7e22284b28a37148428d88409fbb0f6c21f84d109593f6e1ed84b09fb3202c42c4fd7900a20e27eac43f09051be633e82188def1be42de86f69fa7085433f86810ae9251649789b912893f4633486909f9f17f433586da9f9b04840a94fcb8dda039a357c5e70cad1a7634e86af0b993f2634f86b10b993f1e2a7831b0f8d3f1638287011f0d3f0e2c8853d0af2166a7e0ce6d1cd61c0c7224fbf8a92165a7dec0b30ae93eee0ac8257067208027dcc15502d5) (ReplayFast.packedGroup 6 0x38a2835c2cd05a238dc834c193032a006c2de8218a0cf1a7481782211c4a05442fa822320aa39140ae82c1057a0adc7158e4d1c9200dc1cd815b01da0d9c4888913122a21cc43b887b11ee25dc45986e1052e040c16682d10b4a16ac18b831b1c6e18b4832c19520c71844734502f8d3a17d40a88e4502ba05f416082bd056e004c7158e4d1c920e6c0ad906106ce2444439902f11ee38dc16886e0a0c3057419a82108d3b17d40a88e4502ba38fc0ac905d0d3a05f415e82b7009a39347248e511c4a0e6c19f85ae8d3b417471f815902a23914728869d1c7a237415e88731c9a244482fc39b06cd1a7671f833f0d39417671f81511c8a398c11f905d00e638a282ece3f02a239140ae8e630482065c30b8e6ca0b7226405f4989910a2622824d04904ed41664db88d0a0af40cc10250559cd6391437e870d1f8239a473890538c1641463ea8658a09f25fc349504d8892031a825c71d1ce14126478818511ab21ec46a497391ce18562d8888512e50f961d88075095218541f250478cd20802822c6fd20871bcc4278e70a0831adc81fc6730cea15d281ec8671ce1407671f8e451cc608f417b8e5ca03723444db88ec8323173401581910b9a00ac3dd900f82520c2a71ec87104023894334822d1cd521c605281fe891b234c1b5c9b911bd054680e815d02a2071c8108e3f06d63974438817d0022064c17b8e49091a31f619f8e50891b40740a890211c7e071c1b58e5d02ba21c40be8011032e185c736866b03260bdc724804d1c4a0294166903d091a38ac37088fb10f62384102436b82a240f471e836a90e3123471585f51cde40740a881c714d217ac215903518fa393473487c10b9e16cc8108e3f207a398401f83a902ba06540cb805900e638a4054901b0d82397417b8e4901da1d4c0078771201e21c280dc2cd091a38ac2fa8e6f203a05440e38a690bd610ac81a8c7d1c9a39a43e085cf207a0dac72e82f7203540860e3815d205e05f42d985b5204140f60e3901d02ba05640ad8e3f1c9240bc0be85b30b6a065414d8212a05f004400981970b7a085271ec1c7203a057419a86c11c7e084c10885b5002605f2360c3391ca10dae246901d02a2071c5348e611c7a39bc63e8e4d02ba1b04026817d0bd617c47348e6b0f820dac728501b9c921d4c370877111ee403e4db899e86d738ac27d85df1c9a0e5440c8775134621ec48a836a8d831234715901d02a2071c5348e611c7a39bc27d815d0d820b3464a85f102fa00440c946c1891a38ac80e8151038e29a47308e3d1cde13ec2ef8c7d1c9a403c7288395192a17c4360836b122a21ec4d187750f7a1f0473486110e661962807ce2b1cde13ec01f8e4901da1b8447b8873115e041a71ec48d1c56407463e8e4d056e392472880ed066e0b3c1ca829111ee22de43988b192220d9a444c677042905460a88e508dc303b41484455849e22c471f415182a2397422a8e6f0dc20cdc34e46e1a03a05444448e3f08aa39bc45b8e37203a31f472681511cba0b4c22a8e6f0bea055c2468e2b02ba004c05a817d1c5206740ef82b700c639a4724843101da1b82533c87d11f922de0ae82111fde0adc1ae48b184ba096c8074889a03a31f472681511cba0e5471b82d308aa39bc2fa8157091a38ac0ae824f067216bc712804d02fa06740ef82b71cd2392430180ed030a1b8681682908b5f02941b381ff041f40cc48841519c6e055c2468e2b203a31f472686e11cd639440a88e3f041e00b402680551c4a398405285db08ae406c0638e49113203b4168833f10e623dc148420f88aa39bc3708e511cd6054471f86690bea38dc0ab848d1c56407463e8e4d02ba05f40ce81df056e39a4724860301da0b4419f829111f223ec43b887b11a623840c28a670409054622a8e6f0dc217d471b8157091a38ac80e8c7d1c9a0574107817d033a077c15b8e691c9203b41688151013e02d40588e291c4a018c01b843111a621dc43a88f9001e16bc14a41519c563924076860302ae350410a82110b8a19f419a8e6d052223e443b88d3030a10c412f80591c5200ac0a880fa841f39ac0ae8013009a015410a8e251cc2121c33e8457041e39b2440c7371ce11b86738901d0dc11a7615b8e4888ab38dc2468e2b203a05743b0869d08aa39a40ef85eb14d205f4730804d09f6325439982828ea340cc44c4455a03a394422a88191cd639c4370c737050d115680e8c7d1c9a06bc30187c10ba6123471588b10c620f9c81a8775133e21cc468901d18fa39343e085d3091a38ac0d78603116218c41f390350eea269c44088b7134a21f449989a310f6227431682d705aa0b4c3b0902f0a2211547304511875e01542fb83cc88ab123471583e7206a407463e8e4d035e1f042e987611a8634fc6a083a9076a00fc1fa83e9077e148c4a78951111a22244ad8941139214443708e6b08aa165c64f46e1931625a437e86030ba6055c6a185f10d76198c33886770b6239b471f8e3d0ea2402442086e1086a1252288c5130a2215dc2c385530b32349a817c48d1c5611248178e61075200fc1df502f8892407463e8e4d05a639742468e2b1a820ebc02a85f7079e16142878553207a39ac23f8e25006e40bc083503d8dfa1bfc7388e6d2077213c436503589ea13ec73089a1875e01542fb83ce9163407463e8e4d0f82174c2468e2b12ee)) (q (ReplayFast.packedGroup 6 0x23dc439897f133e1a5c3b988178892221a397c61702ba1cba3e7c6650bfa1f3a3efc69d04f639bc7288e6b103217640828e4d02a217ac3f08659055e17ec3058e491cda3f040ad87530cca2bbc3e7c6910b6225fc4db89688d3b09ec7378e511cd620642ec85a71c56041472686fd0d3a39a43f087231cda0abc3328e490d22056c3a980ed12fe21cc47b8295059a0cca34ec27b1cde394473588191c56041472681511c8a187c3a382af1c92056c3a980ed0d3a1f3c72e8337072e0a5c1b4906711ed1f3e42788688e5f326c14a469d8ea6056c40c85d90f7a0cb4431876f133e21cc47b8297066a0cdc1c98e5c8b4f041415d8e4c841f20cc2b6883a820b394413d8e6f02ba35040828e25130a17c410785a30b4a169c2e985df1cd2398453482231c7e4174052820311ba2384439887b113223ec34e8e2b056a392419f82931ce20b34168872f0f9e38da34ece25014a16be01b80be841f261413d8e6f02a239146a08e710b5e01540288e611c5613ec3ef8e690e5e35040a88e4504f639bc2d780511c56015473084fb0fbe39a472883a9005a00641078e71102626142f8839b02ba205c0d38e370f9e184432d865907ce1ef41de893112661a7443d887d1c9224544d282f706ce1dc472e874f0672173433b8e3e902f014402a817918661af42c285128fbf014402a81c10f8205e461a45af9ca209ec7378e71130a17c40a88e45073605746a0902f044638fc82e81590b5e0ad47248753067e38f446e88e110e621ec47688fb05260b341688e37111a1f3c73481c1186d1f3e30881990cb201dc03c87df0f9e14e22d7c1051c4a261481782231c7e02940ac905d1ca20544722839b1c5600dc2d78339068a205c101889f91ba21cc82d488d8dfa1cbc13b81c11cd1221e27a84fb10370f4473048179cba04147128e2b006e3944052827b1cde083c738881b102e204c4c285f10d0a0544722839b1a8634fc2d485ad0cc619ac3378e6d0ace1c74427895312aa1adc4468887089226544e380c71086226c44e887710f625dc45989a3113e04243b8832318c1227e0a88e45206a1da41f38d0f0e260704318420f930a17c40828e2502a23914728839b04f639bc1078c95205e088c15a8e3f20ba38ac0ac80a5006e0dbc4888915122e21cc43d887d11ba268c44f8203018e16b4224877309ea13ec7309055875e0f4264ac98502a23914728839b04f639bc016805500a2398471583a909f60dbc48a887b1262268c1de877507ce1ef43e08e691ce21cbc330420f861e09ec724820f205e0144163420f82b626140a88e451ca20e6c1118e3f20ba083a4c2d06b00aa0ebc0a88e451ca20e6c13d8e6f1cd6206464a817b0bb2261422483d10a2213d42a89079056a39243a990550ee541f642786f2a0f33504811498582a23914728839b04f639bc7358819192a05ec2ec836f122a245c43d887d1346261434a86970b5a41e283dc3af04f639bc7288e6b103217640a88e4502ba350434a86970cc61bf43868fc11cd2182c2e686590f561d7c40386f2a0d705447228e51073609ec7378e6b103232540bd85d9020a389473083a90076115c8358e2b056a39243a9907b07760f9c83e887d130a1a5c37e870d1f8239a4305865aa0fb39841d481051c4a00ec735845704f639bc2ec81511c8a39441cd8819192a05ec8358e2b056a39243a9907b07760f9c24389a50ede1ef43e08e690cba184462b81a71c6d41ee13d8e6f1ca239ac40c85d902a23914498893310f621f44c189a50d2e41e63b786fd0e1a3f043de8e6920ef182c32c5075926626444d2506b88ae00ec1d488190bb213ec1b783bf2026245264ac10504f639bc534902f1cc2014471584fb192904160a88e451ca20e6c13d8e6f009a40bc110822d1c7e417473581591032041471582b51c92083e19f8e3d041e0da2833c9b712210416728804d205e08b413d8e6f1cd620640bd85d9044238fc334815920ba041427a84fb1cc20ebc1e884490d2a25fc43988dd1c7a080c19c80a91cba41260a78e28820b05447228e5107360134817822d04f639bc735881902f617641108e3f0cd2056482e90490382069c7348e3720ce1a444bf898310e621ec46e88b31346080c3ba800300160c8c08250678c2209ec7378e511cd620642ec866902b2057437e86590f7a1dd44cf887311ba080c05490731c51412613d8e6f1ca239ac40c85d90cd2054472290490dfa1c347e08e690c1619643de877520ab268c43d891506dd41263488277206f41b44c0502f82a23914728839b02ba05f42f58e69038230ba61acc33206e30d234ec0ed0ea6056c496893310e621f447b88b5134a0a543b8831b020909ee728869d0bea0544817822304424154712906704f6054472282c1057a0adc7158e4d1c9200dc1cd815b01da0d9c4888913122a21cc43b887b11ee23bc45986e104ee0c5c081427b866a419c0a885f50d3a40bc1119055044239140ae827b016a1be410c8e6d0b7a41cc71b81570c0a0af415b8e4d1c920e6c0d3906b209141ce039819684f738940a88e451c52028416082bd1c56393401b839b017e09ec838c89b20db26e447750678d3a0544722815d20ce0cd48388e3720da065c00d80730df238a41268e6ca0e30544722815d048e0914837ce6d1c5202d437c506d82a239140ae85bd0c2e086473680b5049a) (q (ReplayFast.packedGroup 6 0x414717887b056639ba2d3c5ed020a38bc0168041007a00e47308e2b1c4a0ebc28485a690f705542f08168870f38dc7228163020a38bc0aa838705620acc7158e511cde21ec6198e3f192a0ce472e8e71111a39b4302866b193513e60828e2f02aa00f40b388cb132226942f08d431a7e3fac10185a90b5a19bc0c281870ede1dcc032879f09f20b8c2b38903137e25527f5c1051c5e17840aa8005014a061c71285ab0c061dcc73484fb0bca3f9e730804f118130ce0828e2f02aa394401e8167119226ac4c185e11fd619f433b8c331fcd3fae0828e2f02aa00f40b388c9135622747f58e251a1e38a405a82189fd702c410c4fe79cd639b47e08e3d8cca1a42687c0a1017d21ee0828e2f02aa3914715803d02ce23244d589151c6e0cd464a8c7f1c7d0e1e48d88dd11a2058c0828e2f02aa0b3443d82e9030617ec2d085a90c0a3974000800500c639b4714816b0406231c71f89b90cfa02d44778219066a39441cb8277070e1bf441e86f2992b2374468820103fe16a4002818698ff0cd41a98e5d072e0d9a532ce5d111a39c24d4c8c9135624541b3491982aa07fa442c2191c7d21ee0828e2f02aa0b341758e37033e06123f8c0a5020a38bc01c8155118a1fc410185a302d91fc646281051c5e00e472e815511c221ec47d87f11c6e05b40b385a50bc206847378e4d1ca20ce41598e4905b20a4a439c5510a711fc646281051c5e00e472e87f11cd221cc3e68e4890fb1c6c32d47cd8c22057c0828e2f02aa35040b681670b9e17742f085e3033a39ac7378e610eb20ebc2e6869b0cb2196c3e68ff505fa01dc0cc48738fe239a4308815f118a0414717803902aa0d240b681670b4a173c2ee85e10bc6067414982971cd639bc73082cd059e03b40cc8e4d1c5600443ee8fe70d5a19623f8c8c5020a38bc360c0390d3b05542eb816c83fb01e40cc415180a63f9a082c10502de1b04082887d0392393434e8e3f02a239143f881fd10e64074728839b14c91fc6728869d1c7e1b043348e6b0be219ac73686630b5a168c082887d039a39a40e48e4d02a239141cd87f11cba0ce482586b91ce2204c41583691cde24643e0876f110a26a23f8c87d0d3a38fc360866b1cda185c3348e6b0cc641148258c7e8fd31fa429487f08d831b047284c61840600342d846c1820a21f40e48e4d02a239141cd8c950d82318472e4cab91e225e64d5897898c321f417b8c7b10e721f434e8e3f02a239140ae8c608d831a7471f81511c8a08f43608872992b0544722810510fa0724726839b0d3a38fc724833f14ca21ce082817702a2391443e81c91c9a0e6c0e68e690d3a38fc0ac819d0402237443988ed122209dc1b486fd0e0e1c344098e6d1cd619c435c4a65820a05dc43e869d1c7e0544722815d048239b430b8c8714ca3faa630c241047e39b4537ce290c2e25be039819a90fb32541578e4912de3184470887b11f6325434e81511cc629bc19a887c98c338dc0828c9503c639a4301869d02a2398c71f819d18c232ac19a8a6e9957056410081ff0b5a00140058187205a0a5a64dc15911a223740c380050405226e4dc889a992b04140b78e5102a2393434e8e631c8a0e6c63d4c7d9cd6206434a4c618d3a38fc0ac8c7d1c7930d647088d5201122de45b88dc986720647354a6f8d3a38fc1578e511ff2392234ec1511c8a1a747268a6f07363942537cb3912df05bc08248fd9ce223e6305872320f91f3e46889b711da09d234ec7cf0cfa1a723e7c105039238dc0ab81e31cd205447228e6d0e0e05bc15e82af1ca239bc72485d30ea61a7433b8e6b0e8e206453787ce8d3b1a74082816f066a0574109487590ea003a43bc7591cdd1a7643b869c91ef17c435c487790ee21f608281c91c6e055c15e82bb1cde38ac3a980ed052d21de08281c91c6e0544722815d10ee09141238e291cda02d433e816f042921de43b82bd1cdd21de08281c91c6e23e443b88d302ae06740f18e690c06061c0318e29016a002447e887d12de23dc439891102ba174c3a985b10cc608541118e511cd62bbe40c836c95db1c1c31649a78cfe15d24c2c9ab130524ce81f86be918313d427d8e610e5f0ebc2d3c47f07a111a61d485df09f60efa13dc47b08d215d2082c27b1cde0414726872f0b4e0144715827b1cde015473084fb1ca200b400981051c9a05e41578e4902b603b408388af10e623dc14b833f20c238fa445c9b711ed221e09b87df911623022d3ce7104f639bc0828e4d0b4e1cbe3a9869c8b4f041472685a70d3b0abc72445a78e5e1a7413d8e6f1ca239ac40c85d90b4e38ac0a88e4502b60a3407687df10e623dc14b8295066a0cdc1668e5d110e17ac2fb8e691cc21c341d487cf1cda22364278392910f39442d38e2b01da056c14687df10e623dc14b833f1c7e09ec737872f1cd620642ec815d02fa08847128037106613d427d8e61075e0f442c588390ae61222419c773020e40c44d347df84f639bc728872f1cd620642ec85a71c5625fc4cf877309ea13ec73083af0bee0f44224907a8e5f169c71581051c9a394413d8e6f02ba17c40be8223055e38fc82e8e4902b20cfc3a980ed052e38f447d89ab11c11a762d38e2b020a3934728827b1cde05447228e6b0bb2206434e87df1cd21c345778cab15da31cc57882af02f606ac7248e370ea603b43e78e6d0e5e) (ReplayFast.packedGroup 6 0x19ac10288e11356232444288c1807a0ac47154885820a1a74717465f82aa05b223ec387001238fc27c83350cbe389423e8287070d197e6a0858f1f7913e671f84f901ae389227cc1051c5e002419a838702aa00e4052865f0d7a1ccc3908e691cda175c27c465f820a38bc01c8e5100120cd41c38d41102611f432f86bb0cea1a262c785748cbf002419a81051c5e05542e7816d119226ac48a836c88fb02940828e2f0072055439086a30d3239b423e84f98cd63184102448188da12042ba447d820a38bc6a085e30bae3984734827b0e661aea235ce37039e064a174c1051c5e055446888dd030a062c12e8e3f0df239b207cc46b0ae900260828e2f056639bc2f082b11c5600f4728838702c605540b688c5136e234446e84f9001203e415682cd05d20bac72e8e37031638fc218c21d05db02c4108418b849e0ce410081ff0b5200140c540f9820a38bc0aa85e1007a05b44658991116a058c074829d020e00a400a80231a8213d427d8e6105da03e471f42ed843a10c480a85b50cfe0f4423e857481f313ec73081051c5e05542f0803d02da23244d58915130603e42f485ef1cd239ac40c836d1c7a0ce45328e6c81f313ec73084f5005200540828e2f0bc20f4446084491cd62064006c6690d29002627c81051c5e05541598e6f0bc20ac4715803d02da23344ac89351196264445a88c9135622744c18e51070e058c6a08e2500121a2471b865f034a39a47fc82ed055a005401480e901f2041c27a84fb1cc200342f483cf1fea0bbe30685cc801b16d4006844907a10bb60828e2f056639bc2f082b11c5600f46a0832d05da0bbc33083e71fea34fa344c16305d60ab400e81928cbf389400482b11c56394427c81051c5e05541598e6f0bc200f40b688c9135622744c188c5136e23441c381630d12221463e85fb0c0618147348e6d1ff23fcc10c8445004602d425682ad07b60cb432f4c7d82c6041471781550432008c05a82ad1c520b340318188910b389471f80a5017d1a2671282b11c56394427c81051c5e05541598e6f0bc200f40b688cb132222d446489ab113a260c46289b711a2003422480bf0b8a16d40828e2f007a058c0aa8005001602940838e3f09ea13ec33e8e611cda0f44302801503120b34156400d8cc6041471785e1018e029471f867718f900261588e2b1ca213e40828e2f02aa0acc73785e1007a05b44658991116a23244d5889d118e26e44bb88c5136e25a41c38163033a07a40e7832b1cd238dc1568603002a00a4074810709ea13ec73080090b6a198c1e883cf08920f9c0638631001a1d942d8400989f6398427a8603020a38bc0aa85e1007a05b446489ab113a231c4dc8977110a031c22483d1079616cc2f783e71cd618c431788190eca39c437e800889f304147178155056639bc2f082b11c5600f40b688c9135622744c18e51070e058c2db85bf0b8617243a7875d20ba06740f481cf1cd238dc7388feb0d1239ac27c88130d6e1ae4224821f045640e227cc163070e0ac47158e51056639bc2db85bf0b8617243a7875d20ba06740f48e69039e38dc73886891cd6041471781550bc200f40b688c91356260c7f5829f119626444d28915113a23144db88dd11a20c3c14687731fce38941b68885018e112435d821f1c7e0d1c19c83451cba13e41c98253109e39b2442c09f014a22127f3c4fb1fcd1a260828e2f02aa178401e816d119226ac4c18feb0c06232c4c889a5118e26e44bb8d4110321dcc27a84fb1cc241940048e25009e0f44224847d0d2a3ef43348e3f0863087410b4009820a38bc0aa803d02da23244d589831c7a39b43018915113a23144db896911a20db41b78431001200142d88689018d10c60828e2f02aa10c41b9907d1cb94196317869707ce11241e44e3d8dfe38f27f5c1051c5e178437e872b0e6e3faa82ec387056238ac72882b31cde41743de829f066541861ef802aa0bb1d3c2e185b7020a38bc0aa85e1007a05b44658991134a23244d5889d0ede1dc4409881909f639c47358e610e6e1adc35c844908fe087c81cce25193a38fa7fcc1051c5e178437e87270e663fae7368e6b103238f269fce6118ff0ea427d83bc870f39140828e2f070e067c71b819d05d6058c0db906498c3238448cc9ab119205b21c3ce45070e318419a82eb02c6041471789190326066c0eb86171cd239b42eb870718fe38fc1a98e511cba092c7fc4c7f820a38bc0aa82410cd630ce10088e1135623240b44919866a041471780731c52394461988c5119226dc4d588dd122a31fc71f823f01522462630c38705d639140b181051c5e055469f8feb2062086471f90390b7e1d3c3ac819b032a39bc02c807303ae17847148e69015205a446289b711ba22944b4820318c219a47368e6b20961bd482dc48f01c140e67f5816305d640c410c8e3f1a7e0ab400e8e510326066c61981d70bf6185c4628e691cda26dc383866b13163fe436c8e5d206b20f41c9503182c616f42e1819b003a0ab2630c66b0bfa3182817ce6d1cba3eee3358fba9ff330cc1cb88c720da09da7f5c2eb1a87058c6a14d3f82c634fc6a1c01b0046066c2df82ac9a7f058c69f819b003a01cc1568e290b8608fc4424d3f8b7a185c10c8e6d048238fa1c3ce4502c638dc1c382451cc6091c1218e291cda397405a9038870f0e1c4db88c51867)))) (q (q (ReplayFast.packedGroup 6 0x38412a82591cba39b430b877304fe410a070c2e91c7e02a443d8e3702da058c0828e2f02aa39441e887f105ee169c46289b711ba229410186690cd639ac73687210c2e1bd40cd848f00b203822d3c1051c5e05542d347f1820a38bc0aa8e5d067207fc47088dd135626dc46487f102d238942ee822b1cd50f460048e4d020a38bc728887b1c6e05b41748e3f02c605540ce81bb1cd218443b98e5d072a0ce40ff88e111ba26ac4db88c912221fc41e883691c4a01041158e611cd60ebc2f4881910ee173243dc2e91c7e002472681051c5e068443d814f1c5222de031825102aa22dc0c385a10b5205a41c38816916f055446888d3136e26e446288df02d2168c40b487b820a38bc0d081551cba0b4c728847d136e23142d3c16910f6059c2ee8e6f0b4e39aa40dc991122d0bfe30586f282db0ba471f80091c9a041471781550cc60bfc712822b1cd639442ee816d1c6e06840b488c5136e234446e818b1cba412440bc0a904a2080a3e6c2530c0a326a3a7c72b0511062e169818a82db002472681051c5e0bfc7128e51045639ac2ee86630b7a0ba471f81550e9e05b40b48003033a1dcc72e8395067222dc102477382c60bdc0ca474f9ca2198c0828e2f02aa23144db88dd0e9e081419a85048e9f23244d58915118e26e448588c5136e23740048e4d1ca216f40b1809f015238a403981970336067413f82cd05ee39741ca8fbb06720da41938e6d10261ef47e5903c8a0b198c0828e2f02aa081419c85051cb90bfe33182e91c7e041471781550072029417f8e6b0ce2394473683d1118a26dc46e820504063eec19a82531cba38dc282c2f720610f460048e4d020a38bc0aa816d02ce175c0d08e690f9a38da17fc105017a0ba4342823685f71ec417cc5550caa1fb2174c00902c604147178155043e08747288e6b1c4a177401c816d1192232c4d58991130622d446089191c560be417482ad0046005401480e90596086437c81070b6a198c73684f505f61a5434988130dfe1e5c73887d51cd10bee224845710350be60828e2f02aa177401c816d119626444d288c9135622740b185b70b8617243a78759043239bc009809f10321dcc40b80c685d30b3410e8e25020a38bc0aa821f1cd6177401c80091c9a05b446489ab113a23144db88d102c635041748013004e027c10680c70596112422b8e610be60f441e685cd0a0a17ec3dd83dd085e14e4308860b05f238dc73689351cb90ba6166821d1c4a39440048e4d020a38bc0aa821f1cd6177401c816d118a26dc46888c91356227446389b91216058c10c86f90b6a16f42e286630cfe39b417d8813103239bc7388aef1cba0e541748e3705fe217463e819d037639a439e905098fb002472683270f7a21a2174c0091c9a058c0828e2f034218141744aef859a04147178039001239340aa82f71c6e0684302818906df001405f42fb820a38bc0aa85dd007200247268e5102da232c4c889a5119226ac48a89831a820dbc34a86911c7a0e54738844908ae1bf47348e5d1cc20be417d8ff50792195c27a87bd0faa1dd47374919801239340828e2f02aa087c73585dd043a389401c8e5102da23144db88d11182232c4c889a5119226ac4c1816301ee0ae4737881912322bbc72e8d3f1c6e068473282cd053e31f410c86f90b8a39b4015860500b2062263ec0091c9a041471781a102aa087c73585dd043a389401c816d119226ac4c188c5136e23440b18027041a31f42fd85a90c06173434a8e6908ae17a47304e6581ee058c6a082ad1fe21d3c3ae80b90ede15d43de8e710b1e3fac4374d3f82c60bdc1568ff10b7e006c0cd4aef9032041471781550bba00e40048e4d02da23244d58915072a0dba49ac155034209740c24919820a38bc2ee801300a6398422b86950cc60862460c1051c5e05542ee8039001239340b688c91356245419a83531cba0e541b34885816a0852440c5ed09f3163c41a447d91a223740c5402d83d20a22004c02d05360022016c1051c5e23040168e6b020a38bc1598e6f0bc2002419a815502da23244d5891515de39421c3d033118900b60168009070e058c0828e2f02aa19cc1ac880506aa394471f8e5d05620acc7158e6f007a17840b688c5119223344db89ab12b2237444e89351f7639b439084f90456389423e888089f304147178e6f0bc21ae435e85ef0bca11247308e651cd100b61c38163020a38bc6a0802d089209ec2408e611c4a178c020847d09f120be4ac893489f304147178155018e246444e447d813e029471f821f111100b60048335070e04147178155005a087c1158e5106be38fc7128039014a11f427c82050cc6168c2d6866b1cda20bc7348885119226ac48a836d18c3204c35b8a658b66410a440c1051c5e00e405f482f820a38bc01c838703d2179430586b70cb2204c3de87dd017e39bc44e89ab13461dba27cc1051c5e00e40aa88e11356232415984f888fb087c71f822b1c4a02940828e2f0072055439987211cd239b4442866b20ae2312016c38702c635040168677042a02e42ba88810d7a20bc738446ba0b22312016c47d005a004471f8009066a0e1c0b1846b050d13e673785e102d911ae0828e2f02aa1ccc3908e691cda221433588c5136e2374100825308d511f627c809f1c7e002419a8387020a38bc0aa847d0d7a1ccc3908e691cda) (q (ReplayFast.packedGroup 6 0x25944934cdf8aaa193c3f74a6594ca252264dc95b192b27144e14c918f62049c643c29b065a0c1a640c5950f4e0dec4204c7d8a92166a63dc84118c3270c4e2891f073d26f62be88dd14de26f428b89bf12ba166a619c3db085d30c64d28820985f26fc4de4bf789ca14f42808aef9fc63f0a537c5950fea237442089bd14cb26fc4e348bb8a0204d44a489bf117526a6410859b134b3f844de496f8f5a18dc2e688090dc621523c4c4ed0f1219e42e649358eee1e0c2e649198f8e245e4b18965136923f64e2891e91bb1fd441048d18f1a154c3f5416b808205aa464c5510b121432460c5850782143245fc3210a9e04da45bc0b120192206044887791a226dc44746198c36186429c47f18cfa1bca2e3c80b08ab1ee442b41fd82be186c0fe43558b8e16f4036819685db26d40c5c965117d05b62f28658820b17a47fa865c81c3179435d4009820a002422a8e3705da23144db88dd11a23934717815501c238fc0b68e5d031639420b6c7f1209103863f88e2908aa38dc0b682ed118a26dc4c588d1001239340828e2f01c239140d9816302aa0d5405a8fff1cba086437c8fc10cc639b41238605030a1b6416690348fe3115471b82ed118a26dc46880091c9a041471780e11c8a06cc0aa8245116e018c71f818706aa18143018e5d1cda39a433e88fc88ab05b417688c5136e2374070800902c60414717815508aa397417b90311a861fc410c8e291c7e0ba47368617032a23f40fc47f180e612040fc81928b4f19dc0588225042d11560048e4d01c239141cc81051c5e06cc1aa84551c7d0d560048e4d01c239141cc81051c5e06cc2d383548f9b41b446345a782da0384722816304960924837416d801239340708e45066a05b472e83991ca226a4176450585a6181449a44818c2225ba22ac23d06ab0bb446389b911de09d2176c0091c9a041471780e11c8a06cc2d3416d866a002472681051c5e038472281b302aa0d4c1aa8e3f0b4e23144db88dd02da39b4120866b040105b60048e4d020a38bc72880e11c8a38fc1cd81b30b4e23244d5891506d2204c46389b912ee23144db88dd1a820bb433186691cd6412c630816d090208ba176c0e1020a38bc71f816302aa081410080a91cc64074537416d801239340828e2f01c239140d986630b4616a43348e6b0d7216cc2f685e51cde39a43e090450c5903860828e2f02da389401c87f108aa03840aa82ed066a0d4c71f8167014a231446489b71356237444e82050cc619a43358e6b1cda1c848268a650d750bb63f885a7118a26dc46885051c7e0bb473845058fe211540708163020a38bc0aa82110426008c05a85c30cfa0ab469f8e291cda0b3471b825f00c6060a176c4550fe2169c46289b711ba0414717815505da1cac73682e920910bb6070828682db058c070887705da38fc72888811cd61fc42d388c5136e11540b18505118239b433587cd1c6e0bdc039816c9183038439082868a0b220473587f110ee169c46289b711ba11540708163020a38bc0aa8e29015222dc71b82f70a0a0ba473686170e42066c37a801d00f20ab425685b708da1aea440c7f10b4e23144db88dd08aa058c0828e2f02aa19a4460801b013e02bc44082029183115482488c10cd21fc42d388c5136e237422a80e102c604147178155015222dc1018e3704b20bdc73686170336004406b48c18cd2041471785dd0fe2169c46489ab1306038448b48778fe211540828e2f02aa0cd41a98e3f0b4e23144db88dd10ee39ac33488c10409245e2248c310d2521de22a83531c7e041471783350fe2169c46289b711ba055443b81ff118302a482447f188aa002472681051c5e06840dd8e370fe239a243bcd4108aa0d5424083531c7e038443b48819c5209641288e6d1c6e185c17b819a90ef053c714825910ee19c4736487784b209447368e370c2e1c8437986bd0d76213c440447d8aaa14e222ace5d01c20024726845508fa39441ca8c81185e0c5c5fb447d853611f222ac47d066a39740708163020a38bc0aa819d10ee38fc4608e3708aa32544db88c50b4d23060ce81d3020a38bc73485d710ee38fc23e80e105360cd472e8163020a38bc0aa88c10336185c736866b04ae30ca460ce5d001239340398e2904aa31ec1ca8e5090ef11f472e80e1001239340b183591ca20e5414d8c8105a638dc63d8385192221dc736885d04c2186446048778c2e19f480f819a88fb397407080091c9a058c082887708fa07d47288395190e0ce471f8213042240c405a82fd02a5237e33b821288fb06740e98e371ca2058c07084550012393416981051c5e05542d388c5136e234423e81851c7e1814736867d042521de72e88771ca123064b78e2890ef0024726839501c2058c64383391c7e04147178c2f0342084c71b85bd10ed21ee39985e50c22074c32c48778422006c0cb47f182c60bdc30881d303291dce338823685d319ac12c80a9040505b63f8819a81c3058c43d8e3701c201cc0b682e91c7e00247268e510b4e231c46489b91356242c48a877304fe1fc40cd82cd05ee39741ca8339064e0da43de8cde8fe301cc0b685a7118a26dc46e86171cda3eec0a78e5c8ee705b42d388c5136e23740b181970326185c17b902e87a318440e9907282db00247268163020a38bc0ce81bb20c6065a070c87b1c6e05b41748e3f1c52) (ReplayFast.packedGroup 6 0xa420c3c157030d06160ab81848407056410141ff82b207fa102c159040908060ac8200840f056410343bb87520eea1dec3a907790efe1d483be8a071394281416982aa05a224ac59309291406272850089fb139427e459d8b221672420c5951081210e2ca8842907f165441f449b8b26126a24cc5930931124e2c98492892f164c24b416782aa059a43cc9ab10f122ce4d588b2912726ac44948c39372230a43ac9b910e924be4dc892e922726e448948c79372231a4acc9b91301148e4d9852281eb26cc07a4957936626c2441c9bf110524f64df893c915b2714456490f938a243a474c9c511d1247648e899292ab24744be4937923a24da09fc959027d251e4ac894691532564454489592b22252486c991121922d64c888b48b6326dc2d84953936e262a48dc9b7123522964db88a48eab26743aa45b192d216c24a8c9710b61230e4b585b08acf255c2b348ad92a6159a441c9550acd148e4a88522827f230c09f40f5915a03d2007c883001d21e643c800ea1e7180c0c4c1570311165e2c88596a1e315242ccc5910b31142e2a885850a1521162ca88449f8f1e7c7e348c989da2322234c03f08d112060af848085d30564174488582c2221217dc32f05f541ce0af9072916f058445b4fff82c23ffa7f7c6171fe539260b08fee8df3058437c43c9875e0f221e7c3af079d1d7e278875e81f713cc07d417d82ba05f20ccc15f0331066e0af819a84230584108419782be065a0cac15f0329064e0af81928a2713b4289450d89da1432223c3b3088d0f2e1d783ca879b0ebc1e6421982c20862109c1610425085e0b08216842b058410a400980123922156c163055943be1c59092a0871ffc8214feb8f663faa2d3c1610b4d0f460af83d0a02b058480a502184364082876c5550c9e1fb2875c809100e1b9c4b78e610fd141162c78787208a1fa2287c5530b1213b408a850ea1d30f7429c450f8f1a143a873c11b1f7f15242c8813720723efa443c549110e3f0a872c43f0911221e4438966a1c7155443290e18c9e1f9a86fd06f0f8d43760218092a1b7046c17350d990761a6441b50d78efe38aa843c58909da045484346998d3241aa41dc6a30f2220ea86ac3db0a71434e41e87f510d6208432787610fd943462088538a19f0e2c0938306a19b0c5c08d88ba930b13ec6e54931930a24c263ec6c30e2525962f5865a92c7060477b48bd8b2231f44b1895f12ca26cc4da88bd2167153c19180830c5242ca2cdc5910b35118640c8460a19726bc3e150af897a42ba864c8fd0745431e07e8fbaa18b200c40085cc927726cc49d4131a07204c285fc6a3217d430e2a68136a18322f44d98923073d42ce8598136a17f1a642e650838b2a420a85ecebf18f1420e3fe9082a1771f244d689c3938a16544e1884091f726ac47d43818ffa16541c087a7108142e63cf87c888ab0e4422a50b7817a117a27fc4e509fd42d62b78538a16714843e450b1863e0e8a857c3d50805390e2a98e42a15b057416250ab876e0ffa854c90505cd21fe007895910fd40360b0900ca14f139407e8500a14b0f6c80e493f938a24fa444c8050f0e20d209cc161111104c609c85190261428e480891ea14304d484fd0351245390e2768e428a1713b428548c189da23024ccc26d1665265e4cc8996a13b14ac29b87ea9063162c3548830a1371ebc31b87e6a087217c770c7ad10ad3afe136837d0745390e3c290429257390c77081a31d7d23ae49588eaa13324a41d1509789aa3f6a84acc2f124131ee84087c6822f165463d410d822e0432849c12702a542462c38838a11f10fc2ba508d85960bac164508b901638da82bc8051c6d034e0698148929316442be87f520ad0c162c0894886070c0c29b830492931fd43ce84e50a821da44a450898ada0d72843c7930a1d42161b2839e8b8f0e342e350838f3a0ddc63d503d91fa0e824a5c7fd207925262808949129626fc4b289af138e27043e1883f0dfe2072840c635135d41fe3ce8a6e935316442a3857d135140962769024a0f713941db84fc920327144805079935e1f1a837cc95135941b61ea894f938a253c291506b8f661edc2e650679a820e8a811c4ed204524a649589289a7f258c1b28d3ea0cb272c4a1c9991285418e3c98587106941762c8879f0ffa0e0482bc8411936166a828c6230f91165e2a284c90b2d412e2788574a093184432d50458c6e41144008834a08b190c82285cc8a3f147c09950458d32200c41850438b0e143a81ec3770b2a256c4b189c512ca243c4e1892706a2210c12083a0920b26cc482503992be40d64d988bca0631a347da502f8f5e1eac2e6410d821a00aa80fc58f203d34fe69f839ea03f201441a4c6186f6318464048fd91fa270a4d1c9ab1345407637584aa9ff3128c37a4ff19012201c2e64feb89e2201c3af4fe784b23cda7f0c80b071e21727e0c4ed0b0a143a7ddc4ed0a1d142e1e0850a9cdf179435c4e6d89da142a735c96512c539a6092809d87be14e204dc09b00220272732c313073d25be321896e9cc70c4c1d1487d8c16179443e4e618ef61e2c2e64e2f84e20e8a3c1c8630f5a1ddc3c187ff1c5d391614d835a9c7f1fdc1b288209c6f0a6c1ae4e2f90aa38ae37186e70b9926f62ca89bc9177150c27288ba9c53259c17189079256241a712cfc31a870e7c6a0c9631a7f))) (q (ReplayFast.packedGroup 6 0x44d2937c7a7129144de2bc9136a4db1e9c171526ba3ae0eea48cc9190b3549a62c592678d6a20da932c62f0112498e44a897aa4c3128c26e525f8972497621a8496a4b71aac41b52598d922112895c1252255495e1878134a0db164c8364c7d8d0a31f292ac68d0fee208a929c4b71f0949462238574a49f202442e524d991e2272925c22f1ffe08e2924c6ab0471486690c8134984b151c61252478d5608c2922c05320a9490e2ad859aa483326c2cc4c258a82153c612523f8afe1402206c41f081a14e2307c60f0c1a14e268fc5790a01307e29e85430a7e307a613cc270a92347a91ec4d1090948ee0ac816aa4731aa435580d6a46f1e9c4e1c9c30b3122ee29088baa46b1e743cf8b78a467046c09a5231876e13fa86fc7f521be2102917c7c7245b245c2cc522b8a9e255c81a87c90a4204d2724c35d1c920d6a914c0130429489e054823f03fd48961128138a447082c2e652218a821da42c08c7a91930dac4774113878a044c464521f93121a4a7eac6a91fa9270e4e1895aa43b18dc3f4521b8b161aa42415219a06a257c7e152178ed21f1a90ac5550c9e109a875c7ad10ae43ac42d400f926e003a909c6cb1089484605a802aa2c30a6c8b0520f8b6224b247bc67711ed48363fe83831081482e0588214a413134c257520780da4372902c58f1111435e86b8854a4070ecc2ba52018bea1e5a8ffce6b1f8547f688089171f8547ee2bc8598a3f318fc86251f78c163fc28fac53702a547ce1c19172a3e31a0405c8214a3bf1da48ef51ef8f3a1f1a8f6c6410c9a17328f5c5ed23d319c42e651e7922e3f1a8f2c951105e0eea8f1c80b06b947862c680cd0291477e3fa879d103a1f0c37f883ea3bb40641dd47ef8caa1fba8edc58d0ae9327e80983ba97f705f4008819697f32fec5fc8549193d2fee2a1853d17f5476632f91d7926e233a8eac6510fd11bb637786ed0b99474e2f783cca3a31b3438a508189fa42043e151cf8f4e473629189c8a39717cc1e451c9936a471e735859aa38b202c42e51c3a31e05228e0c533085d46fe1ed84aaa1f7255c49d90faa37b2704735859c8d331a8c34c51bb886a22b28dcc04f079546de2f983cea36b0f5486951b38af214f426183b7225d44de89b8500a3630f3c2f78488a35f01cc0cd5183a30620e27eac4d31fa9413e2d8904ea35b217c3ff91ab8f5a21528d4c2a90ebd469e3d391268c97192c2e651a5887e12ca8d1c5f720a946864a18960a33f12e4869519d853e3faa8cdc61f0f8546661ed84dca32f325449f87f50d9220fc28e8498a32b19c435d519380da07c28c8c573107131ee63d8500a31f013c1e6518d8b1204541958fbb0a1a1e541e68511138a07e28c5c0af01ad462626a914a8a3f24ec2004405880a100c27d851ea30f04540a45185824e1ee41c88306a30715cc2455181831e1eec30e517f809202528bec7b90722217233ac8050ce945ee0348094a2f30e3c8bbc80b10ad02764e4811b0a4501c6038809ca2eb43142ba4675906e20d42ba85ed0cea1aea853c761214d45ce3658842a2e314843e3516f8092010c243516b927e32548b5516d8f6a0a7c3af516b892645a62b0883ea2cf3ef406b51658b9a110c37284aaa2c70a6c877916186ba0d6c4078884a2bf19942e8862f0d2645764ac8976a2b71fd43ce883ea2b3202c2ba429d8b7e1e5a091c1230539451e0669146a2af02d480642eda28a0bb47e351558d1620728a9c04301ae006c04a51518ffa453e3ce8840a18f1d84863514d8cf2129c22350b9863642e28a5c3db095945262a89086a137426c8628834a28f1104242514582360c6c09b51438f3a25228a0c62d118625da89fc049079544f62f686b8937f04a44df513b8af21da47e18fe39fc613f289ccc9b0b3544de31a895d0b3544d60bf81f2a2671264898d065108544be27f863512ba1662896c1150f2d44ae090802aa2531e74893c7f5108144962a4859ea0d3155432a906908590a7614e80faa24717cc1e65121887e12aa88fc0d907aa126283cc6cd093126be2a187690b02140445d86350a4241e21f5c79f0a8613943b485811f8e26b44d7894f0c6a0fac27e511d9f721f3413e511b886a125288cc5d71f71445e2bc8769222b16647f18500a227048407d51118c2e066a887c6790de938f671e851286870d0c456510d8ffe2162885c87f12a144261f7894ea20f17a41e6500f831a403a87dd0fb0f8544163468712a2071d847e350f792ae43dc87c83b50ec2144a880c7691f8d43fe3ff8856a1fb245c2cf50fb8a3a0ffa87cc6230f9543de49d89570c460ffc28e87c8a1eb1bac873c7ff10a9434e21a8492a14b0a6c18150698a661fb282ec0530799411e3658385108941162f483c8a02f2334802c8a101913f4e3d887ec9c7b14441654c83806203fc0448875112130261ed842697ef0c5c87349c5808a0124286406f825201bc29c49bf824600aa4dcc81321a51e263bc8788936f219482249b382be320a4d8c1611fa525be431896e935715e45fb499d8a8e41724c9c4d5214905ae2f1816a91bf057c46f499182c241a24c5c5d11c7926060b088de902f055c40b497d863e3022370c15b0dc125c60d8900490e30564438496b82b2411a4b4c155202d060e0ab81828b3f16442cf429982b60a6214ac15b05290a4e0ad8292852f056c14b429182b6) (q (ReplayFast.packedGroup 6 0xcdc77f53d586920ce479f53d3876213bc29c5251804613cc92853d182da17949b553cf82c6057c18453cd885e10a42f49054a73b01a47a3c043012d3c867908f47067e3e126b5cd6b0a711f2e26384bb1781023e272857f110502360468001011d1f163e285170f954cd699a8b8d06f62d92918c57f24614cd61b9837716f14c760af9334a5cf06dc98e52b183564b9a92ac58324a90bb62a782eca29b15ac8a650f98a8a43e28a2c6772739414e2f39052a277011404950478f4e411a88ac5792229309e2eb92b0984b309461350b98a7a44ea3aac54f217113ae2a7914481eb13ac07a44e989d21d521a6c5f306994f2e3fa8c80a40f074490352ad8c164ab29e4c0b50421451e2c69146a1170e34845416b8716415a0aac15502d5237e10f88de8863058421853c7843e26023aec75b0b8616fc37a875d10b90c162ca8304a78b14f42bc912ea7871ff41bb914e9fd70a8c7f55281896212bc1f19280a783165c26493bf92c2265c38c53bd8f6e1ecc7f88e2b10b121ce2768872a77712f41ea8492a77315d48a6c0b722994ede16582c30eb21e5a9dac8050b1615d29d9c3af0b12045428653b186ca4952539c37506e629ca9d7c787041d4eb62a4854315ad4eae4e38c2f10394ea63b48fb2a74f07740be53a594aa188c52552aba5562b8a9d1c2130461486e4028836a42b163c564c3b309de2aee4028574957312d490a921b157212e42618aba95732b2425e8ab8a4370ebc1d9921a8d131ffc1d984ef0d1140761d983b1203948561d783b124294e860ef9386a73f049c185539d843e1aea9cdcad5158e0edc5704c0986424a1a412c16f0589192e43191aa8acb1354604434d8a120f3a1a5c34d0aca0d2a31fc63f0c95207e40f855b1049445e2a391168e5f013c2f7872e98b3317462c876918bd2a0e5418a850b992fee30881c70bd62fea9ccc2b506b94e5e0b1816106c148960589224a72b1a0c2e6497182ae25c29c9c0ed006220ce3a98832a72301b4049538fa4e218b29c6c3a311fa2112954c04d25514e2e2da817ca7134db47dc53878bd64e16026817ca70718440ca53818ea60a5a9bfc61105e206529bec89311c14dde2f59376a6f7234c9bcc89b01854dde0f2804702f94d660ec9358a6eb18b49388fb8a6e7254c4ba5371919a2254042536f81124db644a88cca6d716f435d53698e6e0a0a9b3c49117854d9630b8198a57f10d43fa92bea6c7108c04b5361a66e197a9afc61103314d760a0822e94df160c537535b8b4a0a521c3c3870cbd4d66308806d03314d5e3348202a017402c17453558c2e06529a9c2af06b94d460398192a69f1994349534d89223f3a9a5c2c3044205229a4c06d032d4d1e0368192a68b01b49a1c611032d31a636586c9187530fe61f86d518d14d0602d8088a67f016c042533d991e0c6299dc7d50f2d4ce6235931286870d041a15337a666233299ac19700421732999c8a1017d4cc602f930ea65f0744996c06d2657185c0cb532985a60612993c8c711de09e2992c2550152080a991c05f03114c861fd862ea63f19ac101531d8bae1c1c2fe927302d14c6e38393198bfa18ba98bc00501114c56435878710d94c4e031825f261d4c46036802aa037001480d530f8c0a061a986c0a925d91a8635085cca5cb018c97253078cfa4c1a985c0b50df14c261608148a3f714f48fd53078c2e1bea982c089112623c2981c95511b54bae054823f25d609d2980c61720e50c6601c816685c3189413783191e550b7e170852105bd406601d83bb2032030297fc0331f714bf603c807309594bee33b821f11094be62ee92f125ef324c34952f38bfa4bca97ac0a525d94bce2eb927325e13fe633886170e3e3fe2978c0391f714bbe20b8510a5db19ac120827925d7232410152e780c64b9a974c27920e2030a973c60325cb0914971c2792037406c0c352e18b4216a434952df811224dc44b52dd814a08ec10152db8daa210a96cc3d5097a125296bc6cd0982125a96ac6710d6d4b4e0358098a5a3154c2c387851cd94b3e37483e109551a962c2843f09a61a94966c3c7090545d62c59174a59710742f48049079d4b262a284bd0b314b1e2a2928aa58b15142cf516b8a8a0f5425e86d50b3e45ac4ad51f38ffa47ca961c073251d4b062c680d502914afe26086c90a2a20fc28b851d0b3246842494515939627344a18e6b092614542cc4213842608640588238a57b01242f4841d07994aee33b85f104461aea941c79d25054ae64cb8960a56f17bc2f9820e8133011404c52b585964ace07b82aca56306940b452af834a06ac75e52ad8e3605b2955cae50c462afa954c5f102f9445629e9114a45b48b43e452a78cfa084a8d7c617235d4a9658784c716114a8e21381ed08514a862a3859aa53314d40908125253212b294fc57b0b314a762bd84c70b314a6e072929981c600aa94bc4d9252b1d342518744a527014402a850ca52317042e286f4a51f066c3db861710b943f62c48e6ca18f255c81a90c6a0a3151c26490fd20a14a360ab815b05c94a2e2be8598a51322d408352878a9e04d2863c54f1f8e431c09a52859f9220da941c7c720de20fa940c445005523062a888c0a4ff1544217527d81f600aa93dc04b009e143289ac61f226949e6835885aa4ef1fdc4105275815e039a939c62f24e32554467513580fa) (ReplayFast.packedGroup 6 0x163c08a879323863f5aa89c6452a2554760269482aa3720147eb873510695466195816f0585545e405835f200222dc29791c4aa2b0c7ca6355138c721732a88c32121ed543e22080baaa1b1ad411b520389de480aa85c57d104551c618f9470a403480416155099f862f3aa83c0fd02915406a808b8eaa0b188c38955038916121c21f84deaa0313245cc54ff8afa2372a7ec6a909ae120aa3cc0d528f153ee375886ea7cb058c9f2542d82c650b2257c43f095d53e635a8838a7273f0c9c954f78fee4ffe2be9497134a208a27ec57909f94a4e27984f10559422684493fea41310fc90450f78a8e188ca6b84c912be4a4c87b54f58ec2144c23f84731f5b3e1440c8faca9e720143c994eaa9e34b7c1dd54ef925e25da489c91311a553b62c49186a9d716342769187022a03e428954e98216048aa73c7690f85539621f84d1237d538e967904b8b9a3fa482542a78f2604548e1820e81f70a9c07d451f897a147c96454e18c464f02a6fc3e10a71507e2bd941ea77b4ef442b48eb91d6259aa6ec5ef20a9536e2ee8168a9b30c541908c0c869b014c1a654d78992167aa66c58b299952c64d694b11369535648e88da8a1b14348918fbaa9a70f54962895b127e467aa68d1c7124d47263ce90bb0f92156c8e450bb8f3a42ea658c27304da32c2a67c959131953363548fd6a997151c48f89272963325473594b0a993058c0af830ca98f09b41d154c58ca621b2a61c32b235d53060d49330a97f043481254bd8c4a09cc38b54bb82c605841ad50918f264242418c8610ffe20c2840c79d210139b62f785ed1cd941e61ea90788f031e048b654b98e7a21baa5bc0690055485e2a09216a96b0d9459b54b3979e2eb41db8bbaa963490c8a751b1a3621212a57cc2708d643caa56c47323714e2e2d8899e842b0134058822127160852a55c58129531da471f54a7a0521a4a3cac5b900550f1e3ca83c70a254a4e07e922aa4f7178c32f43c59f7a111a02bc3c5138a49ec9498056a36b12dc8da54a595fe09c458754a38a8e525a8a3c3c11182451c2ac54a18b0238faa4fc271074152766a094968a3f147c4af455982261564086549b8d5a526606a8488a92f15f42cd5495923a233aa49c57d245f151c917517183d2198228cc51922e152462c188230ac21162a47c3e50a71523613983a4a9171fd408b511b8972446aa44c6eb28fd521e1388b5890771ffc41d548585c60a348f153eda7da15d2a41c221283552064378e20a8ff1ee41c691c4a8fb17bc1e4547b8b1e0522a3cc8b706bd51de2c18e3e8f231e443bf85cca1031504840547591aa2272a39c0fd059542de118822f0d0a42daa38c6250f893ff67fe87c6a12b42541cf53ed90164fb4a37c35f28db1a04223546b85362092780cf27043a3c02a34c51d21a5519e0b78332a0c30ec483054658d0a1172a31c32b201d51863b09444a8bf226c44853dfa7be2f72639d3dd18e5517645f89230745516e3558fd6a00340044d8502d8f3e0c543e34c09886a023a45fc32112ae40d448287551f8e302445f82e305ce1d4c076902ca8b32254044483b8b1e218441b8699107540b614b902d12e11e3e08a878ea8af15b40a453b7859617b49db54558ed2208286bc16f167120ee3ff858f10c220ec86b84f88f1f1e5481146a38f1e1a8c41c525b8ffe218492d4559937e1562a29c19b07c2185c25954518c320662a27c5b90b82195a63dc54118f5513625987290959512e10f86bca34701548d1544987960f2428880490bd207e2a23c5230acd51160b782caa56b4ad416251c38b12144c81294212385510e8c9809103f138f62c481151c7951060c9819500ee1862a1fcc95208d50f605c82188ab30f7c43944638cee085a22ec45d0ab2118aa1dc6231f55441e20a9106a873202c1af5437893e15d2a1ac0410bc60ef4a19c82f119a3ee2a18c3df012210b2a17c06901254eae3fa93aaa85b057416445c38b6a170c3cb53858bea089c9c2542b84521af29f4c1f127d207e2a14c21d2835509e2f9804f20a94f9e2c482bd27cd50963dc885aa7574eac894542384561af2a10c5ed0bde144a688c5410a963442a0fc43509721b5428a8844a83b12e494f541b8162035aa0cc20906bd505e2c493e7a04a4f9aa0ac5ed0f2d504e18d879f12ae24147e382e30ec20a3416354118ffe20daa07c5890ae950361ed8872a817162428954098af6166a8c9d19303f118761ee861ca80f0e0c4e154058d3617328c9d1930129500e26a8746a8030b0c1ac8230a69712e45df5089853642249a5835aa7ff0a6c844835b05860524058804d01ad436637587ff21b221529fec2b71e8138166d98e05067237d28ccc42d233210aa9f0c57b09864f829fdd1490e5e10aa922c5ef24894fe60e893f780da025a9f5cc2f0c6a160c2a0876909fa4fac0474fe389860edc7f1859892331e7448c53f5895e12cc1ed84e0a7e717b49f8d2d5249e1ada9f7c58913614fb6405900106bd38f671e8fbaa7d7112c40e4e3d8aa238f29f4c06d03354f9e2888512a7cb057416153e389862ea29f0c3f708c54f7e1388b60a7bb09cc597538d84e21e74365837d27194976366925ca7b742541d050a3a1460b8a9ecc28d05914f5e1bb90c927854f562a783210f913d1631d86471fe13c5e0b781ee9dff3bfc78b8f45067e3db277fd3d51e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x499c2cd894912b625743d287a1192a30bc421882310421b442ec938b0ee13096a428bd116b20df45e78bc92a122dbc093838b190e2f346129142aa132f3ca428bd116b20df4ae28bc8a90b2d64a428bcb179257245b78b0b0a920c4ca8495dd9a82551aae4cbcf2b920d94aed55c9a90a2f2c5e795c92bb7422c5c155c99792571c4938e6b2b7a525aa42cbcf290a1eb4431917916b22e0c1ba95c906ca0e447b955d1862a5742aecc37516b157461bc839ea90b2f345e48bcf29462c2c4b38321125252145c195d516b152165e68bcf16160e3c5ac94852ba1575e28e849aa90b2f24a51895b12020c843cf837902365212aeac36506ea0e7aae9c33102de18fc0f855d1a1162dbaae7d0a11765321e3d88c86ab9b01e40cb55cb83b2025aae4cb6f17922c2cac6c57d0a925344ac655c784e20dd41d055c58f4e56f44a455bb9792570c5e690a105ce2eccae28bcb098e56ec2ce55c5944a28844dbc32d136d570e2a39139278557060b582e6ab7f219444442e7979242845d9857b16de1e9c585854902360c4c2cd895b12ce240464a892905ce21141d1824716b156f62a48b0aa933484c5ac50a1a1422d02a04c11b063604d2630c31318c1499e3ce8321022d4286a4c9267179a42845e88b0b0f3a2f245ca95b929625024aa9526790ca499aa4ccbc921422f445e595bd179a035435a858f0a8e56fc2cf895f29322c2aadfc4b50982122421f8bbeab7b56f43c394f8a90f259c4949487074556f65e480d50d6a42845e8858f0ae620142448b83096a2c2c2a4859f2b77256c64a91f316b1499e35a93aea143163c3ff90a1179a217c9338b40a1432d04add8b6f172a2d643ff858f24b653e45e5827121420dd40b58b82a1432f242a38761258203f458583211ffa0e8c29090a0ab772e545ac87ff0b1e0de418a879f1682496ca7c8bcb0ec209c45e485471ff952665ca94991796255c190854f0f7a20f43ce93d50f8e1d845e4886d203e2e0c9eb87112aa952664ab8b950642153cadd8bd10f3a1f1ca04c761172a163c2a78bc929322e0c0b58fd716de1aa4aa19409176552662c793c32aaa273425a8b411cd61aac2cd88390af615cca4c8bb2ab772894510883a90ff21fc47255b986fa2d6228fc54507aa147aadbc78b0bca1fa28ddc4b9253e46ec4ad51e58752479261acc35102d56d63d6885aa84350842898fbb08fe15448c755b38c2241ca9cac4ef09e215bc2b893948eeb177c3ba4b2796162c9c0418ba4ab6317a41e753258cd24c92ad7c44f07e60eea1e4c415079141d6819896a8eeb13ec63f90750ee956b627d8c7f20ea1dc20ccc52b05e60662868c669040907f621290d0833307f40cc80770a7156ae649865eab53107432e5339a6723ee2ad3c49116ad5696302819f25c9568e00d8013012d56861119376ab3f006c0098092ab3b1c0c9a7559b8e024d3a754d59b007a0104754559b9d4a00fc763528985ea4d623f2d2891195107e3f2841f0cc156663a98294ab2f178401e8fb8a6db00d49b68088ab2b02a417480dd11522392ab4c2d12ad1564e0d08fb8ab23236c473958f830e0014101558d86264212919c313246519762f4865ca0cb126c83292daab17256c64a91f2ab1301a493a5587822203440a455858e661982ac1c0ed02053b8e0d181b51dc54666abc919909c1560672c83f71ef955fe1ee842caafb009c00c80d6aaf7009400b80d6aaf315542705577888612caabacb5d04e62d42ab9c01d0046039aab8d1af0c2e4a4437b86f508aa16d47f8556f8e220fec5d4556d88ae4be29b6d36d02a955ae11888391fae200c10c522d8a8e48b2ab4d05911164c8c2d582948b2f151c3118597122e1f0aa4dc58d087e134ca4d55678ffe218422a556580b6558e0178088aac3174430183fb0e1618baaafc5d512e20eec49788d2aabb079c049555b918e3ee2aacc0b504314fb640593ecaaaf4ee48fa528fa51e4b0c092815280af154402b5329834e4ca2aaad55519364f0aaaac5470b3d125e49f8c95092d554e2a783210f8d51a637587ff0c9520fe64a893f0daa51a441f55518036065a802c693200a261aaa7c1b725e1553605080c2aa97018c1228186aa931e9c173521b8b1e486a8ddc5930af646ea909c37d2425551e1bc8e2eaa8b1ee442e44978932125c28e9168aa87256c64a93c312ce24a4480895f06421e7408d837b05ce21141d18247117d55064058854aa770bc4a9d553f805e174422b953d87ee0eea1a9c3530df154ee0e48192aa730dec81e93caa10b0dcc84255378cee2212900d201058d547e3b489a8a0df41bc9e54e4982520c1a066c0cd01aa3922a7cc58d29f120c63c18830a4bb15f42ce44bb89764972a79d4f32a3d347e29e8d1e89fb14f427e51a98f6a46a2688c5471a2148c629f9230a0a71c8c829543d8d0250f2863c31b218d10162a684048ceb163c33a43eb82360faa875c86321d543ee2a590faa763160c9d855358c2e1fc2a99c1d3051154c6356848aaa5f1ab426b8488aa5b18fc0fc552b87660ebc24555298ca207e2a93c3110745549643185c6a21739aca4b4d238afa15e469149b999be15544dc4fc18aa63f02363c7a90d8e442a5fbc08317ed0206040810102655426a4b950892a31d9c3b68950aa471524a4b5521861e05fc1855469897251a2a58c5472961519605e9464aa3f) (q (ReplayFast.packedGroup 6 0x3f0c4b38929073e3c5c5394a5b861e0c7452d8f1787223c5a52dc5c9256a05bc52d4f17804e0084093965694c3009c010965915210b7e16f958d14550b7e1b983130236287488f854309ca164c3448ae7110e15e47e18e2500fa256c4af8967120240d44948b4924660e8c07e826b25822b4c21a834305be05fc0d48a6106623c5a88fd6632cbe447c3448adca23f2b5c9d687ad2b1a525c547895b024e4f4c1c8893f0aaa509455e81530d8612f488f5663acbe217c4318add15b22b5c9d68365292e259c4949661ab8e29eaa46c31d2919597e2a993b2acbb0c843ce9216acb704549605659824e0e44b2bc0e702a5595661794a0a26f151c89b5653870a49bab28c7b127a7049c9e950af8a8a42ba649c6650bba1a4464992fe8dbf33241ba8cfc8dbb1b742d486dea80b1a9ca02564f923a239a380c6650e01593681f8e6eac97174c1fb8c7eac93086c9d356478cd24b7281cc11b06364a1c81c92a0ac8b1ff48a78c9b2541426e84d83af25a1590ea4b8517224d59063288744a137154c84d563f82ae181430a545d9c5a06a475a51ff8626551a8dac2712079272e8ff89cc9287272c4a191b497ff0c4c18a8bfea7af1e1441a48bf917e248a4e2c31b02361e7c1bd938d27ae5172037c06f138a024a831c77f20c54e36190938ca213046c3cf8755221213aab1ec365210558ee3fa836506ee40f681e8842ac7311ac97f563787225092b1acb3d09862ceab19c42309c158c60ec93449fab162c7ea562d8b0258b2b17cc9302a954f601a953cac5b14fc28055b5976638d28fbc7ad2b6a47dc42b50c38106430ab15d355288215c48d5562985e24d52b13c0530795426e96887850b0e4adc84d5625832a4d543db90e6ac4713548df562188a64be2b0fc0fd2465587681c9232ac37179438d86b8ac33094403190092c2f036c45488d8ac2b19c439086baa20f11cc8834fed8aea1ffc7f656138bd2463ab08c70b0f820fec0e28632ac1f04bc018808aa8a314e417a94509157180c45553038c0606c4455c62f26064022380c7010c0a124406e86db123a22aa07cc04f01f2459ab06c9530db5582e19a82acac131d044375607a0b225ec44b93230c620c6c0454c7f807e31faab4c0ed2ad1581602f860303620622b01c06b0125580620b8094abff074c824538181da4e02afec04f079a409482a40e18e6603829d3c047274d57ee02491d2abf318c4931808aabef11445d04fbd8d7a1aec2c788031f7957d627d82e6abe713ec01f883381da20ca45fc79f117d431e08d90c68fdf15543d8832f0fdd57c68eb8154abdf154404d55ed80e6039aaf5c32127ad57a68958538a2671b5489955e78ffa210aaebc5612bad496e2c7925aa93b0d94a4e83a0a1bf0c5484245418a821da43ce90de9b2737046df82d11b2557966e188191b95578e03490dca5931e749095063900245b2153c58f0f2604542899063054e083c23f9456a3cf479c9505169a5921b544ad893f192a45a49dd51378ed244daaf0c7ad22f13f063c68fc0ab931954ae455df8f5a0be2aeec5870ae9507e1be941ea3f31e1c10784f92b6e47e43f455db8f0e1ffc42f84f8abb30454811467b92ae485a223c67b088d573e2aa90d48a2b15ec25c8514a307162c35a9182ab93155421755c589461bda181c16302be0c0aa9ec5d52a795706405838f06bd56f6005800505a20a54addc5ab0311563e302866b04a6563aadcd059206640242d488168c1f149c29a852d0c1e07ac208865aaa1307a432d54998f3a2112821c38f2085521e2c283c1090552167ca8f1304a63bda9c5c3652b8d41fe2c0876920fd04c6098859aa02b40542ba53618f0e323619891d4804b0d94646401f803e0094073534b8cd230d21b1c16302c20d8a63dc57f18f545ce1388b5e816f02dc073513d87ee4062885c679078b0f142ba50f588ae4062878c5dd26c1438e2e1913ca143178497f4c918e820a1a63cc54d24652f461c58c90979b0df41bb8c788c1b18343078ff5079e154c330447d8cb619643d8847c97972f2c7e28f7f0dfe3e025e5cf831f121c2c7c64bc99eaa3b4c0d08ef6977f3e5c3e08f8a976706e40d68eb4974b47641dd4b958dca46fa5c1c58b0d6a3f5a5b7c0310ba60fdc27d83bd29de18c25acc03326462d062358fb8961701140f3942e944b17749784a23848e1b6a510c79d0b2d287e2a489489063131c2ce4783a2162702173c2e717291dc64d2929e8d331fd48b945158daa10d428a92da85cf1dc45118b6f0d322f441bd82e68d332d6434c8bcb14462dbc50f8771179242845d98b0b098e0c4caee90f08d331dc45118b6f143e2f245128a2110c21e0c3d68699179a151c2cd895f12ae40b43b0820e8f071dc44308a2316de287c5e48783179a151c2cd895f12ae40b43b0820f0d562d023c1c77110c243d45df90e70d862f245128a210f0620c48718bb3174a4d2ca694a238ee2288c5e58b832ace2f42612c6ab10ca4eba511ca2312b632546128bcd27162f443ce9498a717576ca4295d9271552166128bcd06422c2a9c5d487144530963b88b8317a22f3e3ff885f08a92e0eadc8a1f0ee25704add8b829447287c5e495bd0b35287e3b88bc90af6573a3b8cbc9143e288c5e7948517a22d646128b8306ca1dc458551438a8e450a8e3d4d10741321e28b91c68ee30df43fa857d0a92) (ReplayFast.packedGroup 6 0x256c49f86c9233e1474a0f89f294a728dc5278a0b076613bc9da89df0a9228f4a4b895b192a2f444fd93cb1042290a527c08f1405292e3d6886322f1208640583b309de476a28ac79d0a8e1ff4a03443d875e29345258a57149e12dc3b483b71f450e9e570876915f10d0656c876915e10b7e3b48ac4811f28ac04782df0a2a282c50e8341074d0f5e18a83a2874f20842a3859f07ce256c64a93c3074e296c52a43a792b632549e1895d185e0e9c2bc94a914a60f5c54b868915290f5e190857909ca259c494895f206a255c4ad89010a8e164c3cf83730eaa046c2759233129e38941d1928d05c6070c1eb8343087a320a52aca8f149e2b84344958d15b90d064ef82df1416287404788212aaa0c841a04821898228c21a0c341011e2084579868915e1208650582df0a8e2874260859f12ce24a44108f17150d20861ba8e2e86830b7c505851506ca1fdc1d78820811f2874505851505be023c51583af068228f43fb8365104326a43b0876913d60b9a1a0c3af0766163cab394fd1486151c1bb879d2aaa570c4a484b90af22b4c8a48aca811f0b7c28a8a0b143a20845488a5129b2153c2c983af07662954573858f29fa2b3421a854f14aa2b9c2c7811b06e61e7c344920315d21fcc9e19083138e2724482914905c62b5c1a0808e94ab1e7c1d790df1246255c81692170ec227ac56b482185be1454505882113f5294e52b868914b127ae2a890fc9043296c41089d7924e39ac41fcfc305cd208617390df0af2570c5218689147918863b4883e85bf0b7c5058ae5143a145452d8adb1f86256c64a862115ee1ff41bb92db1501188616f8a0b15ca29543448af52b1a3c5c54945158c4214543f2c1150b0e0ebc378c7930a25145650588210c42145416f944f143a17142e089d7157a2b6431189eb0de221b43f28ae093d71a2431049d78c42282c4108515143a275c55f8ac1098247ec4ad8c9527861a2456349d79416208431085151a220b7c50e8a2b0af212f42cc895b192a4f0ca2784df0d1221b4a1d8af28fcb1b247d8451585be28745728aeb15b613048fd895b192a14543448af68d0f137c8d8462185be2084a278a0b143a0e9c43787e514a6298457289d71586348c57a8adb09824b1c3fb836512ba30bc71f88230eda1d9c3438a7113d6189c31086ff14be16c40b788c502d24a4476c4a618b9216e416f8a0b104221bc3f28797289e29849558ae727522b5a530c5c90b72287416f8a0b104221bc3f28a530f2e513c1d784c114c22b1456e862323f63e9c7d9895f09f6295c190922a94c3287416f8a0b104221bc3f28a53098234441b2857d0b3225744b38c2f125238fc3b4966094a72b045758ae315e22b6425e91fb0ed259544ae47e585be28743f28ac115d62b8c57884bd258e259c4948a530642575453f47e585be28741d783b30fca2b945618af509824b1c3fb83650afa257461793b110462b44342858509be120a3f2c7e505be513c9d28a5713d70d947c547e589ea0b7ca2783af064216244f587f706ca0454289876114c21f947b14a6193524aaa4f5c32115ce43dc56247e593d60ebc7d385c90b7244b415982bd1d623d2476b803f01da1f9432f49eb875e3e9c2ef85e31f660af476b4821942628ac4f58a1d14160b7c2a2941d12ba30bc2bd8a61147a1fdc1b28821146e1d8451e83af0ed229741734a61946e1514a0e895b192a4f0c3448a4293d72864408c81113d5297608a940a94b715449d949d58ed22aaa4e9c391212520fe4108c2f219520462c683af07660354a9847df907e29d2367c53d1fc5147e94891ac85bf0b7c505451586ee298216fc9df0b920b7c19a85c50a2a204c4088365143a480c2bb85890b1a1b3c5748ae115aa563454b96510aaa298c563939b1c4a46cc097851e8d9f287416f85c9066a171428a88131022480c2c4858d06ca1fdc3678ad7159a318454896510aaa2afc1ea83b7096e29f41bb87f7066a28741d785c5004e170436a91330df60864b1d823f1e391b3e1bb85c9066a17144098811240616249d6858d0aee0d943fb83a7292e56344a489bd12b625744b385210f4a1e8464a8c2f1252210c96d8a6110460e7c1d086cf0bb20c743ef89d50c2a23d413c47df92ce24a41cf895f206a24ec3de83a72ca215544e98a7714f2297409791b314f5145650e82df066a17142e48a730ffa0ddc3ef8811240616345738ad30a2a2a123efc3af25a229cc1bb87fd143a4eb43ef89cf12ce4b6c1c08a6114da296c5488abf0aaa594252dc3af25a23f0c52d859e94db0ebc96893ad143a29f425e859e8fbf28741d792d114e60ddc3fe87df145629b455e8fc312b6325496d8a7694db0ebc9688a1d275a0ddc3fe84bd0b3e256c64a92db13e529761ea84bd215e04dc20085d5063a4502483c11b239e0e023efc9070fbe24a41d792d1275a0ddc19a85c900521554b2882ad15722a4408d831324660e8c09b954901fa06a43c382c914da05bc52e4ab9875e4b441bb87fd143a2ae488f89cd1cd63f0c2cf84c115b1447e1c08a6116e52ae62aa83af0762219455c864f0b3e10b44ad807d192a210428d8799026e0c3c66f4a7385be290a531c375150d29863fe86c91085296e55c8ad885bf0b7c52d86891e2e2a5252dca1d223e0b7c19a8a611f86257461794a10ec229cc52d8f1714c529ce1b28a1d223e))) (q (ReplayFast.packedGroup 6 0x13b49398d4f00724aa49488d3300be02241f383cb08920322948c4f109da4b2c6da8603256636cc94883e70c5e18c438587bd0f8236f46db8dbb10565052948c56f09da15a494852b39b5615c42768569082e0f2c8db84711b7636dc11b92ab907220645a452a98092014c6998d7900be44ca948d1b1079549fe02f8088a4e7233c4aa88cd112a0684276804f24fe36cc9398db5259656c469983e70066017c946ca7d24d549fe02784ed220e11cc6da94270796180c6dd83e70f8218c2939c4ed0e5e36dc02786030e1618bc31683e70f8246dc6dd526b828235e2920d241034213b493951db834213b48ed88d3118e49ac939c5e30bba36bc6db872f0632353a935d1db11a6231c920d593007a00e46bc92218282353a8edcdad05a6068427691db1116231491090f3031236d42d09593008200cc6d792cb1a6548860d084ed0002017cac991191a66178c6da92cb1b5d476e6d58dad05a614bc187853102fe0c2c0d0857109e213cc1af82ad1b4e0cdc1488293000e56ea8cfc17f061e15c427884f30a5e14c48cf814f06be0c2c6d682ad072a0b4c6d383371995467e30f85dd034205a446290590d0a0c3c278852f0ad214946b2919f00c64c4c6bc90f31b720b3416982d11b5a369c95982b91fae1fb46de872b239f213c43351c9808613bc27980af296d467e01e81a102ce231482c85dd01fa0c3c0b28d6500c64ce48cf90f31b720b4c6d682cb1b7a213c98a44db89b6401c6d951a985020a1c0f58db5233f175c0d093391b721cac6de5169861e4f928aecd81025e34ea8a6cd7b025e34d2899c1a3006604bc9b89592928b0eec4a284caa25b181498994d50db5447eab4888ea203124487ed31311b222a406e50f18bfa00cc0de83fb14fd43663a084e0a1a7115c70350cb8b6616d437950b388a6382a857c4ed281d41ee29f907aa1432e842638ba6a1370fccafb44a58a5a12942ba508392ae40d4859506f874623f442147738de61fc43b9501d815e05227f1c60516b13ede1ab930a891b060c246896a9f6319ac1299331091a080a1abc3570ae91c06031825f01421c027d1c86d10d61f5441c42ef8f6a0bba7d0cb5b04e22f4a7b1c3f114f13d2619895de9e3b15f42a3924122b53c5e0b793e89db3282c518827113e53b5e1fb83bc9d631ccca114e63864e0da4166960a9c5f02bc25195ec9c4b17442fe898b22ba18ba691c72d24c11dd601f8774833314dc0cc4d1184b25652641c03921e131fe12695a6972b00d4aaf4af782be55c257ac547239129e60208a7895e700bc99f4ae98a9e5022572c86521352b8e2ef95f295b7176cad746cf8af61b3a542c5e3150923de11188f695af06e48504ad18ce2586a566c44317292b2e2ef8c7e9593075c9bf4ac38ade453255fc22727412af611692a8957302e4a364ab5a03a023a550c58529e90c0e08d941283230c0c0c84a9790c24362549c011288502062a1808095231514a6b46a38b0e1a8a543c11527cd2a1602083be8e2f1c5c95c91fa950707649a44a81901a46a253fd27302cd29f6097808a94f716342c4905494f3178c935815494ef013c397847f24fe474a53ac5dd1f7129ce11f80a926ad29c6536924d144929b601c8453018529462ef95ac949f12e45e14a4da54a2c32522c5dd25fd28767dc85a12a950806120866b067e080234cc37d0d31147e3b482e6887b1aac90d408f811e147c21e8aa08a3f10f490a8ae70a3e29442a78aad06422874548879f023629145268ad7242e26b44808c9527962ba41c791e3051a0b8c1bc8a7c949b485457383af0b12144c9018761101640b48378ae8948b2944548879f155a0c8457380fd2442045456b4a1d804e008452647df8f3e046c4a7443d887a293a33dc587159110f633d93b30aa210f452192150a3e28743ce87df0afa27cc8b48a128fbf17142e485c10b722b148b58a828cf71f7c5648a6d148a28f417392030fe619ea522c51f14da1f7c2e487bd0b722b243cb843d10d22aac5598769148a29d233dc51f0ed215f43ce85470b36450c4d4895f072a19ea536c43d1485291650e85c50b821b5437d8fb690431b541be88448fbf10f42c687df156a2b5450e851f0a8e50744af8957004e008490a83a7205a293454b47df8b1a147c2a38a1d242a20845548ab3283a1fd43ef895a9043147c3ce8a1d1042147c90a8577004e00845228a4d81ce43ba522c5470b36257c4ab8a4d152a59745224a4d92b632549e5954314ad2086565941f14f50b7e16f8abc887b202c901858910421a242e4851f0f7a16e43cb880b240615dc2a3859b1e2e257c4ab8a1d075e0ec452684b914da14ac29b91791fc221bc36187290e46534c213843d157a2a2c8808ac494db0e3c01380212cad29365698a8d149a47f45654a638106284a530c48501aa1ae228fc51f1455297e2a491ff1a824a72529c4b90af6145c28e85992342434a28fca530a3e28da52dc7ad10c6550252ac3791cc5147e50c851f1462023c5018a1d1496290c50584b90af616744ad8c9514aa485451e4a55a7962f444fd451f943a286425c808f14060ebc2e285b90dfa137428f8a3d0d6e1a347d08a551486202c5058a5b05ce16249014a5b875e0ec48fd83b712c2284c4cb8555084e187c32a871904e6278a52ac57b257d147e37e8a1d14320ebc96882e70a3e290c50584b923f6) (q (ReplayFast.packedGroup 6 0x232c463890d11de09d41928d65049a36e462082311671310627884ef0bca47a2192c6111b5636941cd848120e60b340ec83251a6604bc6bc81411881223606f8da50366059c0b486d30bba36da1b4c0df1b4a06cc6d5839b1b6a175c0b488c711de0da46db870d04f90da61b486d389da010401c8daf0e5e353a1b4c3671b220da4699806d01be36940d98db50bae05a446688a102be13bc27684f30da60124a6e872f005611244468d4e8da70da469980df1b4a36ac6da839b02ca36bc3698c41845e2ce2446c09f018d1b4e1b38d9102be47240a08d790da60f9c1f88db308f2417c6de46d381be36940d985d702d2233441783671b22057c27884ef25ce2b2c6dc8dbb0c2e47aa1b4cdb501be36940d9830f02ca13b403e81f9162e44cc11783f7059f1cbc6d740df8da60d9c6c880df1b724cbc69981b90066185c6d581650ae215bc276852d0ad20b3c1ca8dad1b7a053c395884f095a1bcc64886630ce254cc11b886b10da36dc0b388131072177446789890d2a1124a139198859f0d9c6c880df1b724cbc699861702be0c3c27884ef0a5a14bc29282cf0ce217342f285ed0bde36d46dd87ed1b5e10b43e083f71a050b3e1b38d9101be36e49978d33037200cc6d581651b6e059c59c88cb119a08dc486881b112a36f439595331b6a3104634870b1b6638bc6b2805b059e188c94642cf86d20cd427884f3064e398c166888d059d31a61b38d9101be36e49978d33006606e40b388cf1312177463485a90d21310629681651b562ce411b83671b22037c6dc932f1a6606e46de872b2a6636d40198167119e2624466882f1b6e13b429288191b76310463492e10892509c6d7842d07ee3402620c4ed0e161a346d9953d1b5e11cca1346d38da636f237bc7210ce21bd2369c3671b22037c6dc932f1a6606e401986171b5605942b884f109e61cac37b86f5109e19c46d6835f072a059c465890d059e2ce41568237059a0c94097926a81bf36f4296856f0d861b4c25980df0ae214bc620814f10b93106296856f0966053c6d585711b5a0d7c1ca8cf323520dfc65e46d381be32dc6de8cbb1a6606e48ed8c6b18821b4c3668c7518d21cf46da51db996e1b0c1b38d910ae2476c6da917d2705476e65d8d33037232dc6de85fd18d2473e37e82889977037c65b8dbd0d860d9c6c8830f02ca15c4297806d26924d1c3088db5037632ec685885c997705946358c410d9a31d43a087371b66124458b8d6524ea08da65bcdbd06ce36440e98db5033a07442fe8c690dfa1c1437f8db31b6e14b429284dd09be11c42164c699a6600cc88c88cf12aa175c0b284ed0c5a18bc3e083e707f60fdc6dd8db31b5e1d048db91cb069a013c2388d79046e04bc5fe4c3f8c5e1d041fd8db281bf1b0c6d583671b2215c427884f3107a037c6d6835f072a0b3c1568dbd059a46a461f8c691b6a32dc0dd85fd0d9230dc0e88cbaa3530d9c6c8856f0a5a12cc25583d10e8236d42eb81bb02d2232c48683270f7a21b206fc6c30ade14b48d48dbd06ce36441878165187e36d42fe8c6901be1b2465d806d03a24d1c685c2f722760b0a65dc1bb0bae05942768d330066446446789550c5a18bc3e083e707f60fdc6dd8db31b5e1d048db91cb239e32ea06fcdb503760d9c6c88c3b03a234cc0a780331aca446402d88c5114a037a634cc3f1b6a17f40dd85d706ce36440b284ed0daa1b2c63481d11a6600cc88c88cf12aa18b431787c107ce0fec1fb8dbb1b6636bc3a091b72396342c8e7c04f08e20c8411b8bfc98d306ec5924c3f86ce364430881d30e7a4d2469981b918d230fa8d4c14f09650b3e6d68395061e14bc2988da7060e0cdc1678ccaa33f1cdc6de516987ce0fdc1fd8daf295a36ca899c0330366059c466889506ce364497393411b724c046b24c6387ee318a82fc56f0a5a1364a2684e091f307449a24367834213b492088cd112a0d9c2f185dd0bc2175c6d78db71b7636d439792cb1a9e34cc01c805f011202141f3812f069a35e21b3d1db029e490447c82d11b4e13c416684f3055a36ac19a88cb10360d9c82f8da486cf44cc0d0924124e636bc0208d65267236e46d583671a9e46a41158db7233e36d46de81eb0e9d44ce6b2806306ce353c699913324d523e647c8daaa0fb34cc6d7852d0a4a36cc21483f3164123e61b38d4f248249cc6d78041119624344629059034223e419281411af245a40978d3323923594031933921e6060c6dc8db5048a36943938fa383d60a2247cd24124e636bc02088c520b2476c0d085710ad20e6c6d28dbd029e3594031933921e636e46da8727109e23e43388fa286cf49049398daf0082232c48688c520b2476c0d08165017a4a446d592b31b760d9c166907d064e1f046da8b39045e08dc0f5873305110d9e94881a123b6490446688c520b2222c46592731b5e01046d5830f256613cc27888a12552369c15683351b76206c297852506ce0db41cd8813103236946de8db7029e1cdc6b28289267207ac6dc87ed239d4ace0d09241118a416444588cd114249cc6d780412552369c05e85690572052283ec39b1b4a36f40a78d6500c64ce48d481891b7208dc2fd87210ce241f2954d5bd017d4a4692092731b5e010446688951142476c0d08d3300be022402084ed029e0b9c6b283b72a9949ce4678955119a225445081a102ca) (ReplayFast.packedGroup 6 0x9400b84ed259636bc02085e30cbe233c4c488cd105e228407e80df1b5215a414a814900d20c96021955c852b12d46d7856f0a5a15a46b284ad052a353c1158db70906113c1dd959b07ce36e439384da852b02842d7401f802e037c6d481ed003e0466211809a803f005c27692cb1b5e17942f385690ade120c6db8db3089e36ec6db85710ad236ac41c88191775005e2b7852d0ad214946998119064a36cc00b85e50bd236dc2418daf0852113c1f98ba0802f0464699801f03463644308815f002e369414a83678e661c9c9ca401f864a36cc699801f1aca016c296856f095a005c6d280df1b5204640f4803302ce2c9459488cd097a516200fcd330232005c6d283d11b22068c0198167119e2624466882f064a36cc06f8da903d215c42b784f109de13b429682890e661c9c6db8db909561a0c2ee8adb2b36007ca898daf08924112192c119002e369439f80df005a36a214ac0171b4a037c6d4802d023336d406f8da91a6600cc00b8da50bae06f40b388cd112a233c4aa81191b6600940b2832504ea0a5411b4325823236cc044805f1b2236f40e78ff682330fec044805b00be35946c881cf20e64c042fd8db90e0a18ba00bcd330066037c6d481b502ce231446788c720b2255447783671b66005c6dc870906d209e46c8824b1b5a2b246da85d707f64c6a00bcd3306ce36cc01981b502ce231c47788cf12aa23344a3889501be36a469584e3002e36d42eb871107f60c94317863304fa4d04044808d0a92180c30085ff1aca04646c8894f235e26b445c895b05d6554c94394971f8620cc6d340179a660d9c6d98033036a059c466889509da182c24d8c4102be005c6c8805f01120f9c1f995b11b5d126e69983671b6600cc0da8167119a20bc135802502ca13b429685251b6e08cc56d8daf0bd2013c1e780d527990d9e6998033036a059c46388ef119a2254462905904d612d41b383e70cce36d424d86d31aca016c042854d0f36133c6c8479b84d600940b28d2b09c6552c12286090c0e060c13c811b129e265463e82308da734cc13583670cce36d424d872507ce133625184de893734cc13583670cce36d41f3849b1b710d9e6998033036a059c466889504d6009406f8da902ca4d046b283670466022402f8d910da636d42f2873103ae1844266865886cf34cc0da803302ce233444a93411aca1e6c6da85e106ce1f66392926086cf36d46998033036a059c462905901be36a46dc836906cd1e6e0da803302ce233444a93411aca233c4aa85d7263636e4717927f1b211b4e6d2802502ca353c1198ff91b721c1c9794667804a059413a829504651786224847314f236ba2a5d3011b71133e39280df1b52075c33084cd8fc236f224dc033036a059c46388ef118a416406f8da906d236440eb861107f236dc3818279049a41cc6b243f98bca1cc432d4369848e53021b3cd9103ae56ca192c1b50066175c38883fb268218bc31984cd0112023426785fd0c0217fc2a784350232148c4a0849a852b13b41f383f71b5e11c4a3e42838c16310213ac4ed22d100966de80250bc209d406f8da9052a0c94699803306d207a46da82831f72233c4aa8367050e09d21b4c295162d0d9e37e8c3e864b0a5413a80df1b52079c58b4295852a36f4012876104ea15c42b4819d26d220e214ac02506ce037c6d482751b7a0a546da86d30e6e21bc35e87bd064a11241b48daf01be36a413a8dbd050600942f083f9105e25ec31883e707ee0fac69943f9aa7a0eec69983e707d7079c04d43699b7a09d439b83250d7a1b4c06f8da9050600942f085ef08e21ae46d986711b721c149ba43679b6e2d2440c8daa8507180c2fe8d911b72073c3958282864b09d4159c19d05050a563f094b8820f0fdc5ca4025804a09d48cf8dbb01be36a401284ed1b7a1f6441590e2804b36dc6dd827501be36a415f8d79007a25a446288cb111622d440d85711b5236ec15983611b4e0afc6bc8dab1b7a2ce43ec84ed020e0d940128c8b0dc232248fe9582820f09ac6d48dbd167236ec15f82b31b4e35e40768dab0fb213b45fc810706da0cdc1d18923124e255c7358fc3194a3ff4816879b05290b3e2b4814884eb369406f8da904ea36d40db8b17066236ac59c83971b5a36f42b88569059e36e442783251b760d9c41c871d10d90d9e6de8b4910ce206438e8db6864b36ac6de80df04ea36d40db8b39072e36b41678db9109e175c0b488cf12aa262443487611b7236f4409882b1b6e21b438686910d2e1ca42d486671b6618bc31683f909864a0c65342cf84ea36d40db85d71b56037c6d48b17167205a446789551312232c45a88c5111636f469587070bfa4b9c316832b059e1d8415f82b31af2369c01e832501da2d241b29583020e1b841f582ec859f36f46d58da90ae213b42b48dbb06ce2d241b288190ed236dc6448ca106c21cd41588db302920fc416743678a9636f4695857109c613b42b4883906ce2ff46508b731946046c7e1888712b60fbc3ef436787ce13b4354873528fa36cc1f88dae864b204c415898b1b6d09d66d58dbd01be36a43f082751b22067c58b81ed1a662ce401983971b5a0c946dc82472982234c4638166864b1c8c81d42759b56037c6d481d7162e06d4699935905e236b41cb8b3881bf05941b38d9102be36ac06f8da5073606cc1b48611111a)))) (q (q (ReplayFast.packedGroup 6 0x5742b784f109de13b4279852d157a36dc40c8b391b7636f40bd82bd056e1e5c6d481890faa36d40e0870d18b6032c06a802b284e01b4039907d01be513426c40cf852a36ac00f8da5002e362c0ae85710ad216bc6db854d1b520e6c59c816f02f62e7441c8837056e06242dd8db503821c3462d80cf01be34cc13a8c54819f007c6d28db50e1a005c6c5804d02ba13bc27684f30a5a1494036802b012e033c1f39427084e38943948db88b77414c30893948a9b35e42d780171b160abc6d38571057a36ec2b4883916920a5400b854d1b1516be6bc8295002e362c276872f1b5e16bc15782bd1b4e2b8c6dd45af852a005c6c58abd1b56007c6d2852f0a6236a41cd85af056e369c2f081cb1b220c2416885bb19ad17866bc85af1b56007c6d28da9073634cc0978c1b0b7720ac6de45af9b56007c6d28da907360a54276872f1b5e35e46dd85af09f6305a2d7cdbb1b520a542b884ed0a5e15a4292812f1a6616bc6d7872f259620e46da87ed0f822f822d7cdbb09da57d22a6c4ed15c636bc06a91a286cf0da412381a90f9d0a5600f8da51b56005c6c58295002205e40238175162e2ce469981c303520e6c1cb8db51b2236a46d682f126bd0a5600f8da51b56005c6c582cf056a0aec6d4839b167205bc0c493911a6606fc58f41899b52369c00f8da50a5e14c46c8830902cb069c1688c4481bf13b42968525085a10bc23991a2804b02f4167401f802e362c012816f003e005c6c580df0049007e00b8d8b004a08a46db8dab0ae215a40b28dbb1072206459780171b16009411481651b52007c699815d0a5e14940d681c51b2236d430885eb06ce4e5432c874f0fd5059600b8d8b004a089c2b49308804b005c6c58569004a0b040b293850291059600f8d33002e362c01282c11af200c40ce81c703b6077c6c88da91b6a017c30181651b5e0fdc53e888f20b2062416882b71b4d059602f80171b160b046bc803109da26841f382b714fa447c6d34025803e005c6c5857109da14b42b485251b7600940b2819d038e076c0ef8d911b5236d42e987c1052a468c4d0842f08e236ac9558db6852b36d43018d3300be005c6c58daf07ee18c44ba905903120b4415a8da682cb005c6c580511b7634cc296852f0a4a29a415d817d1b5e36a42f58db50fda10b43e081c518c5009600b8d8b0ad200946d481db02ca36d49c3814882cb35e400b8d8b004a36a40ed8a691b5e13ec2968525003e187c2168d3309da2c9a012c01f1a6635e401880171b1613b40978025033a071c0ef8d911b6a017c30185d30f822dbc6d789a107ce57e2012c01f1a6604bc00b8d8b09da29a46d784fb17da06b40e28d9117f636d200fc01f002e362c012815d23920b3a012c0171b16007c03481dd2275007e0b28da9002e362c0ee85710a5e15a42928025058236ec00f93a726ee16cc2f88db50fda36ac41c8db70f82206414a8c76803f005c6c58025058236ec0b2804702ba15c42b784ef09da13cc2b48227045202ec6d588391b6e00ac40c806d003e36446db8d4f1b52005c6c5856f0a5e14c42b48daf0916115c15a83091b4e0b4466e4025802e362c2b480251af205946d480171b160774276852f0a4a4e9c9bb8a690b6617d46da8daf1b761fb427d87c118da0a560d793491b21059600b8d8b03ba0af46dd82bb1af205949d38a690be20abc6d78db71b56369c40c8ae282cb005c6c580df857615a4012c2270291007e8d189a1082e122200bc5710a5e149406f8da9002e007c6da82951af2011415f82b11b4e0d8401281e716164e446b28d91034a018c61388c520b24c4c8798db9059a0b646d683330726213c3f34025852a35e4012816526b9133e39a86b6852b0a5401e801f1b6a175c00b80df1b52133c0f3809b07ce15346c881a50c06059c4678955239e18ba2a6c01701be36a40f38531268e0bc40a944cf81be36a400b82951aca00f400f8db5004a05946d2822f036e010c0b388c520b2152c2678d908a97180caa54295807a007c6da85d7002e009406f8da902ca14b42928069052a152c6d281b702ce233c4aa822f0086472486e917b02be0f9c9518d912636178424d8db90dfa49822a5c0df1b52005c034801f0a4a079cacf809b01ce1594144429581be36a400b82951b7601a401e84ed009246dc1f3955d003e36d42eb801701be36a46d281b702ce233c2d789551b224c6c0ea854a89b70124a6e4295807a007c6da85d70cbe231482c801701be36a414a8daf09b636442d781e70a9916be00f8db50c06069400b8049119e25544629059004a05942768da52a9635942d783cf07ce105c24d87111b6516be2dd85ef239208ca2a6c01f1b6a180c0d2854d1aca4c4caa58db91b4a1d3c6de454d802e0124a1744db802e012406f8da9099f07549c8449b8bae0694301862e852b009401e801f1b6a175c32f88cd105e231482c801701be36a40b28acb07ce026c0ce81e703aa36946c886032a9635948bd8043045d007e14a801f1af10a5600b84ed259636bc2f1804101be36a40f6809b07ce108c32f8db3119a20bc1dd84512441007e00b80df1b5207b400f81191b65007e00f801709da4b2c6d780df1b5207b401281650ade13c429684b5052a369411782310936359425682e709f636ec3ee92ad0f2e36e4355870926cd126e00b804301be36a40f6942e852b) (q (ReplayFast.packedGroup 6 0x161e25c859d24bd014e33d878d09da2014029858725a209ec7eb47778daa250c96d410f8daa294ca0f40b98f620cb43f64053900a4e5c2c384ed100a15d472192d100a61e142a987771fae043c8e9903f1cda40bc2e68e690c7a00ac3f680b90562447a5fbc4c317ed16768d0859ca76f015421553b1863a09b41d2537f8ca20cc49bf87ec988f0c4c18e8c46a51b1a3494648d18f620cb446853ad849a2d7a9d4c37d16bd4e96195946aa7431ff435950a7a14e0b12855c4c321554e7e1be837b195d4e461be837b16994dfe3d78f1784fe3c5a638cce518e206046644ebf863a3afa9bcc64f0aaa15929b4c32f23a90f661be9368823f21e44b6811f07b2148a948c37d0daa2084aeb92da8f57411c47e92908eef20143d582a30eed31861898c60a6eb05bc41290a7a14e0b0a9b9c5390c3257329b5c27116c54da61bb8cb4a6cf3f0c4ad8c95208e2d82532ca6524614d762f4865a83df057c0ae81ee98030df41bd8c00a6a71794aff51b58d960df43fa91b4a69f150c86046b38d960df48da46a18d661a8299fc37904da549a99dd6251ded45ce8b98bdaa6533dcc1cc8f54a63f2d7c1368b2ca62b2e241ba8b5ea613049c1c887b9258a0ac4186528384fe4a0a966c1e903a64b163dc8391273d4afe3dc839124c925be4b78fe0a4cb216c932885ca3eb439c34f906a9fcf3a547f38efaa2db0e3c7ec4c17982e3a52606d1f510b52fbe8bc896f871e47d2321cbef181918de19688630fd218dc321896f1fe245b2618cc31292d2fbe1888beea5673fc48d552ab96ca0dd45a652a984e62ca2951c27116994a7e1fd913ea52309c41bc83a0a51b131c38a509fa466427caa350c1862643049194c4184e21a3462052838d4e191c3a6527f82de4f6293cc79d06fa522a939c7fd207949ae18a9546a4cb1ffc437468388861a0a920c6cb0e2948de3da83069e2f194478b5229a43a12aa910d3f509b948762b9835c98eb31d49de4ae18946054a56fcae115be00aa715c6471e8a38acaa24917922e40b28f5c4b3011d125e2608496a3d31eb442e51db866207ba8dec1f726a607ca630c37b0a920e7c63091a98ab653428cfc80b071e45e46c88fd8a193320418990c8894b39aca9140b780ea14b42ba84a5016d2a16af88a84a333130c96251699cb23b4c0de8f8a82631524098515f806644fe02f860324c944ce788824d1d25447e4028360a20b22a447950e38b42168c36d50e187620ecc255808ea1af0a841ae50d3a45205f2859c63b0b9941ee2bf907a9003161c400877d10693026a5891ee8b27164c60450a58f0e487283ec573259e4312827c4ed2bb90bfe338871b05fd40ee3d8830aa02314c42978306853b16cc14e46598bd619627adc89515e53cae06c81fb04cd0656852947f0536185c0ca4e63a26e0b9a724c57d29c1389630c93489937131c64d929e9b7b038c7ef4dbb96562c8c3468b2e9b732cac2638b22832b06540cb87b91c9136de3cf93d49b6b15cc42884b28ebf0a8c3af4db38d6a162ca814daf8bb2413a6d6c57d2762131c8de4dab90164ef26d4c4c72209369e1bd92369b4b0e8448f8927190b32547359642860740d41818c0f81fa2ba25ffcf511e560e5c7ad4be797e22f9c6074ae395c62ffc6424c0f863a0c446074d918a5e555a6c5d3b902a535e62aa87ad10c643826b2c58f1fad353e3c890c509f134ce1c791e29a5701a42518c449a071bfc9a74d018bb600ec1dd4c5d8dfe457a622c0b501cd2fc66228beb17ce2fc2622cd01188a0c6c62e4d0186262f9c6244cdd90ba1cac42b48778be208a49d3847119b902160428877266133ce9bc889099bb08a44d08a6903be10ba34ec5d7037a3ee2061c0c3113a323c34e4cd780be068c0444cbd8cd6094c1014cbb8b664daa65bc0a503463ec23bbc7770ebd329e2c690e4994b16148474ca18aa614e2648c5eb03be196a645c5eb03be1962644c1a326d9321e0e69300919308fc53988c904f131f62b9856d259931de3018c3486933dcc1a48f4098eb201c4048e2b24f10d261a48f128ee3131c3b8925498db1bfc4114bfb97f638d2635c18f061531a625e8bf698c7020c44349a5934a207262ac015012d31069ed8822987f4dcc36c4bfb97f63bba60dd1af1ded305e76f825f1e6d2ff60d88f3297f706f475a41178ffa0ddc1cf8117190e249a3e7c7cf21a6383a5fcc5dd2b561a4a5f9c2cb10564eda5f6c4f109da4cea0c2c24703090f262f483c8972b105c89f4b6f849a09e2593d07104f12b2e5658e1695db361c70e84fb1c152b8e1908bff17e52b2e70e87c11bcd199e123866694fb1c0c33284570d2526560508c829317206470c49418ade13b42b491a31342105424448b98356152a44fc1c92c5122360d594750a95219e12193289037006c37c47dd8ba21a4a3e7c45121651e6e2fe85d303821f0457646d383964d22333c1a705a2061630281848bc319ac14a87070bfa239c48e86d88b77185ca6190728b5f206469d454d913e0a56120931e84eb090433590110405062602381e10125037e49b88a30191033e417898712f64b84317401fa9de18ba00bc01702820a5200bc2951b56007c6d280171b1615c42768d79019e037c1cd83651b520abc15e83611b7620646db822d0e5e322427d8dae81bf005c6c590d7019e204c00b8d8b052a01346d5801f1b4a) (ReplayFast.packedGroup 6 0x3e147c58e5907f6131468a479583ce076c0f481cf1cb23b4c7c58ef70bae180c5ac44138716415ca74832b21124e94088811505521e543cb437f824a0dfcaf08b97181a48141988f5508262dcc6578ce5236a338a209c31316190dfe2098b971f4230341bf8f5529b233146928d290f5633821bfc35102de3b4c79c81e703d2073c72c8f8b1dee1a7430185d7118a2d6482c897106f23dcc0a78ea304a23c4c10f837e882730542098f84982b45b49308bee981b0a241ec8f388c131824033818695c322e477b4a4da9b230a41898ce092c74bec751481b844604e229bc555232510c62518ff287b32f4c9548b9686ff3e4490d8ca286a3380433a8c96829b4ac477b4125829a04941a88f3906fe0f64218837f86fe049c751815306e22e5c9f48b5b047e09341228a2b170a289c5ec8b0d1e263e5477b87fd0cfa185c9338bd51cc24da21a8c14d06a210c41ecc3d9074110c65ad8d0d19da0e0c1d0c14f1ee50d460a6826b16b60dfc0938ea302a60dc45cb83a1123e243c5c28bd90ffa40f412c825f1e260d4477b8431278e04f48108e891f22320c769414d8a6e04945cb814d029e3dcca038c6b195d05364b18b97029a3ce49f48ea30dfa194c7c58b5b2562306c1268ef71e263e5440d9110829b05344b1cbb516b62e9c4b184d924a62f024b1cea30dd63e5412c825f1e263bdca1e84b307c6514a0a6cb970dfa0f9c5b88b0d06263d544b1819d0ca605324b1cb5b1c0251d44b187ad0aaa39a24b1cb711652064c4b14859848e3bda42bd5811f151ede7be93e51d110e1633f9558824b33f45e987b71f0a131442b83db172e04947d083d91e723dcc14487ef0742053c48f8ea31fb612b464a8443287a0e143798f130c2e51aa262c4c51769215e092837e898b13148504853898a2ed23dbc4e1024a38041bf81270f6e1ec4abc90d48f6f0dfc5cb8fa107b23ce41d08289123e32541c287b710a60c841958f5490a7468467d47b7982a47cc6164385999232d49e18cc486ff0e4c7b983d906fe0e1465c4125824a2f4a16cc19d03d205360f381db039e3e2c72c8ed31dee175c8af412585b204947c28a4d0a6e2ed47c284c5172e2dc48508fa106260f6c79c8f550512079cae4412585b21eb470084e12af24354093814d0296049216cc2d91f0a104c29bc3911ee62e5c5c2837516b5104e5268b9716e22d6c5ea8fa10a6d0b6620982d91a0a347468d8cdb1986308429bcf390f3e49fc1434413824e4afc1c88ae085b313842098f73024a0394930926510b21edc404819b2ab2521465c9407195d04967b98153181a3a8c7e68537024a1bbc42b819b100e3bdc156825b05b23d02209c3db029e05347518db516b62e5c7d084131f2a36f4abb825904323c4a209c371074224944cb83db096a38043618853093a1c5486a88730aea1a3429d84130b1e349c6718c2b1a42430490984fb1ef933f65e984dd1f0a1f2c5da437f99fa33941bf8cc8a9172d4c0418b18a8eb2f9c1998f54a8db026c72c8b0d174e020c594546b84a23bdaa34d32f1ded306e11d823f0482306aa2cd43d0ae9325e35e8c971f212d062eb8b40a447488c582544f83a63bda4d3d43d134d33be7aa8ed3179206e49978e5899472f5c5da868d17a5325e64b8b488a9b4aec2f88f1325aa02942a68f94992f328c3468c968c431e743fa862099d733ac677876919e1510e02191929d6f06a475b42d985b232ba911cb1f01062e3a668cfe924450e161c1838519a150ee64a91f316a1433e8238b5085531ed415490ce8a671354299940c98d7501c1ba8cd08f771eec63548bf995e33249cf88bea83b1e7c08d941c9a37346c1388cc2a83f067c76948bf82360c8445f839ea4ff153c190811b2ba20de448f89231ff6430448083030ec203f4171927f066550761bc82e2a82b1d145b94c1b9f2a306c75154138f3e0c543e4540f85364dd29b0c1cd0e8d4aae9b092aaa81719ac02f860504a650260c394d50db1501e1b9837919693d6e7ad88cca7d32d6c1368b28892f1b2424b53e7881a195a9f2c4571f2149661bd9258a5070de4909c79f062a3ff288fd21311fa447a6d5c37d06ee2d3a3d9c80b22f245b45f785c7071e36acae087b30dc646bc9418d2b06c54f6e1369574a447488c1af4ffb873e3fecaa95173a2e62e6a511c6051445294601f8a5096b3068c5ac5281a42a20ea8b2d0e12501429643290a49a0717446814ed78baa3b5a538c0a114e134063829164833314c40cc4bed8362558234ec0330d39203622b8d008ebf20343af45e78bce2fb256dc03515b54f66039953aa7a7175caa75107809e441a566c4d5159947e637386e30dd6023c2e651ada35a1b8c3739469011e24d2884c54f22113ef60658fbc8c1b16cc30641ef83de54b2536c33123f11f7e2a787de8dbf028453643d987b21b7a9a6c0a92c31459612c934c98bb17f462e45338a661ed48b253bd8922097c89653a18882412a9b0c37306f22d3a968c80b21de4ee4a3f525f8542444a8f5c29b219d1a0e372820b0d0546f63dd94dea167128429c4e2b8f72049c1c894c91c550d8e1b191bd0c8e42ca8e9c3b1076647aa887d08f221d468669293a11a51447e1be949e988f09cc18e90668c87311c32150c986f64322037c4ed00dd39b6ab98fcc928721949b0467b86ea2d8a2cec6eb0c9501d603a84a91889))) (q (ReplayFast.packedGroup 6 0x3c4c2c780a5017e227444c90132066259414a85a31f2a0eec1de860b0af614f48fd895d12c218d44cb8713029203f42808761106a28c48624a6b87ce037c7c885f102ba00ec1da8f8508561144064889d1132404c81983bb0b46177c7cb89651e2619dc95d82230d7e18e4535879092cb029496e82031dee08fc30881cd115b41cc75140df8076037a1e4ce891e7200ec76981b502aa4db44668005266504a674480a31c0204a445682290be20f2439c942b0d7622fe2c7903e879308a44b183b507ce3e1421583c90e66077c2ef942b27a21e1c7cb48ad9d1200ec05183e71f22037e22b80df101904a672c8e890076028c1f38ed30bc604a47c88963079222b47c246758cea2602456c963115a3e2c34e88c5119a40cc4508d0f1d46348c97d8f951e26053c3358f7304ae080a456c9631c0202fc44e8c8f25fe06740d181b91dee3d5443d861103321f4c20643c988a24062094ced31cb200ec22b880d14f224dc8b481a311463bdc68783d11d45028e74480a31e7204a41e48f7d0a22012495e8ed31f1600e49e988cd1142343c42cd17b1d450f2609480a31e723a241e488ad14fa011c37e88bf1f0a1cc438f8f8b1f2a259444c88a1206623cc6068ea300d2025c0ce81cb10b209e2606c5f105d209347898279044606740be49658bfa011c01d8d0f1d4601a404b819d03963bdc12380bf203609e245fc03b117e259444e8899202640cc6068f8b0baa30561f883ba981b1c6cad08f95180b3c4c052829494fb22b437e83c91d1200ec09480a31e72380476985e30cbe233446788c7114225544778d0f12ca3a8c7c287310e3e13647c58f95093e06dc98d80c904f24bd41db824b1e260b9c7ff8f730b120d5a32fced30bc600ec32f48ad87923a2409480a31e7222b495d8f131852029401d89650d1e22647c5903306a20a547ca48ad9d1200ec79c8ed3115a23344508c2912cb22fc06448ad82aa4f4c0ce819f1f163bdc2f2904887933a2409480a307923e1445689650dfa3e442ed8f390076136455b8ea31a1e228c4c48a7d1f2a1c943748f8b0da6053255bc04700d24a540f2809692cb3a2405182391f22115c59e48ad879230a2442c1cb26590d46305835087933a247c88457014600ec094812501922274809880d07e23e2cb1a823903ca026a1a8c1e512c904a60518f391d12396409483c91f0a1384398871f0dfa3e2c7ca835103864bd4789867707ee175498d897712f6231c44a93d32aca3b4c751822311090f26744909b06a33df4a3e85ef0b1241740a4413f98423012094ce891cb200bc0518f39024a38047c88c0d02523e1426c813f1efa14447698239036a291446688a11a1e02fc751809f014a4a5478993ef079104fe0928e59181a00bc1da84570bb62e84064958111463e2c4c4872514fa3e52094ce891f22114cb1a8ba104720fcc1a840a39d12028c09f81290e661ce44b18f8b1f0a57ec3478f7c825304fc37e80a31d123e444568f850e5a13647ca8665182a3b4c55b8f7d0092448c04d917b22fe09fc0f3812916723d548ea8ae2982b077404d4ab79d1255b40ce809a8d1f0fc434748ad917e026c13f8b3c8ec70324814959a827f028c744812509c23e1445f8c0481473a2460a80a3027e3e42347c451089b175480c413f9cb21ce47c287331f160fec3908f950dfa2e842288f7d0a223b4c8b492f281471bf472c8c2b1f0a1cfc3968f950146123c26c40ef8ba2115c89e40a38cca3e2c2fe85d11cb204946ff8e030d1e3df42888ed322d2291497c8c9325e6231446688cf0af61134963854507de254c4aa895b12be1b5c36d862d0f3a1fd428a8523115a03bc051813e8d1f19942fe85d1005e115c1fb953f156e24b441791e512a6261c4bd86d70d1e18bc315879d0afa07143b1922e9857114c5d084530dfa00bc1fd83f31f163df439385111f2a3b4c33285dd2009258e05280a112c63c4a60acc15185313847c24c15824a3054610c4c727c530566028124981b13847c28453180b2edc2648ba0949b3e147c8874d089e2932600c5ef231d29be1fd83f31f162936b098f7c917f114c2288f912bf63df242bc45308ae3e143d9c4171ef91eae75183d11ded1e5672c8ed322d2068c2f295ff1ded190e0d28f8a898b0f9c0f581d1082e3e2c77b8f850e16126a21ecf951a563a8a084c12f0211104e16990f286ff02bc75143518a223df20c6cef70cca44b20a8c1dd03be215a094c2cd033a0164094818d07c63bdc03d81eb03ba3e2ca578ed2824b0d44092837f172e104ca3683e707164fa479c8281059a0cd414d8e451e820d7410f821b043a3e447698e8928ae177401c865f118a2334445882f052620343a98f7d02a23e5a209c38b21de2e5c8b0827f1e720cac994439d87ce13621bfcb9706a204941bf8a4b08264fa479c8281087a4fa4700946d0c861554a208ef718e24e7c7b9839d123e32540a78ea3098a32bc671825f0fea40f2262d539198e06049e58c6e8827292c1988f5523aa1d849028b710626104c6008c2c88270c4c6168c2118561e9c537437f86a20494a3a837f149a3d521bfc30f168610f413f837f071e45b4a5d86eb011e1eca1bfc33506fe301445f8cc486ff2f645ea927917ad0d46092837f172e33f460690ef01ca038c1c594bb024e0b341a88fa11e721e5420987b10fde0c2c270953303a2) (q (ReplayFast.packedGroup 6 0x3a8c25a91071efa50d429e91fb12be255c3ec8f950e06187c01981b5148a233444a83e726823a8c46290591c020da46498ef70c2256cc240864d0caa194c09393e722e61e64a7341099cb23e4476981250146017479c81b5148a233c4aa88cd112a20bc2ee80330212075c7c5870d05b256049a0931b09363a8c7ca8e2f1ded0b667c88ed31e7206d452288c711de2314819804f05b23c4c1188a7323163a8a16cc04f079616240588f391f223e2c3868e0109c213643a29295093a1be475183571ee6092413c41d781463b4c79c81b51f222914466882f02123ce40da8a45118e23bc46290590bba00cc27086fd0e4a3e541b48ef716de3a8cad981d7223a053c99441099e723e447c28adb1efa584c7c5874d2add01767c88ed30bba396470081091f0a064c522805d118a233c883804f2066254c4c489551f1650a478982d907ce101c0308f950e5a348c26e8ea3093a56e49928ef71ee6185c0a28fe50aea10666da86f285b319a47c2912309c213647cb86fd0e5a123c7e88f950afa20542fe80611f9e18b436b854504ae1efc4e141939da63964700819d22d2068c0dc873f1dee3d5426e84e10c22107c0cc83db032614e2030c6ff263101767be8f851cb217740aa88cf12aa04a427083e7286a47ec4ad853d1bfe380c16c8f8b26da017402d80611d46253c69185ff1f2a1bfc31742d9a6da016c02f87aa82531bf439f872d1f163e541fb931882133b4c72c8e01096a04247be804f025206748b481a30372584c20c84091dee3d549e68611033221cc0c9c2f5288104a625a8e590066291446688cf112a255409485b30bd217cc7c58f9707f61c2c5f6961101123bdc7aa805905b2065a094c04f1cb2463c82a83e70aa2022402c805b00be3a8c77b83d1186649d2084ced30bba396401991d915b5028e74480a307ce04a47be81930bde042426d8417257a3e147c5881b0eca3c4c0528c0d1e721c4431592ed1f2a2b8c13c88f111da25e481982030b4616a4317462b838218aa571c23f04763a8c77b81cb2601206e76981291efa042495e8f8b0bae3a2401c80a3082e3e140c984db0b1201242f783af07ce206c79c81b70e224f4c97988cd119e3e5445089550ce2343c05f849b0c5e3a8c04f80a51dee17ec5618f1302be412c37c481b8bae3a2401c8963017e22746478fb9037606947aa8ef700da55723b2c6770446452435f462b950e3d52084ce591d1204a47be862b234600bc0c98109017e027c052881b1e2518ae7448e59005e04a47be819301460f9c76987651e7206d43158ed306323a222f0c02f0bc129ae01788579a1e517c9a047659cb217bc1d783e70ec91dceab292630c5d1d9674489631da600bc05f889d1132323c44990330d3a3e2c3b28ea307a2335c77b47658e6645147898ed31d125594174819d034606e47ca8ef71eaa41dc305961502be58a48fb8772832704a47be80a307ce3a247c88193082e012495e88571f0a3e2c38585d10eca468c535874d176d29ae2fb96491e260454459c0a50cd23abc349803720551d967c58f911f0a1c2c7448ed311663bdc3b282390e9a32623b2c7651d460744a1748b3834a126c9388a248ecb00e42e88a710ec60694a348f9483273e440948f7d1d12028c0c985f700aa29ec8c391a28213227445984f5150e04547aa81091d5d064e72c802f07ce3b4c0c98f39036a2914315c8cd0bc3228444a9317017d064e7698e59005e0f9c0c98f85082a3e2c8b4869d119a22846878ea31a463e5437f92f283273b4c2ee8e59005e3804229876301923e5444e8c8f1f7206748b481a319de17a439390770c163bdc0cc87d31fe904a6051812907ce064c5358e891e7230a47c88c2d08463e2c2ea84b500760ea40928ae31e26056405290190af631ac75186191f2a1c1c120866b0bfa0a542f088e112f2404c4b6931b0c560ef43d081c10eca48ba635c0a50076343c44e889911aa40cc45c82951dee22147ca4ae38846103c2f8804702ba19dc95d82230d7e135438f817d1286023c0f08d4f1eaa46045718b38985b3ce47448f851857114401d854d0192168c2ea88991f1640ccad089651e2530a61f380de94d7064c0948a6b1f2230862f88c0d84524e9a535c1930252028c1f38e8910ae29ac7c284231f16203441789870bb6406468180a11f2a348c7514a6b901a20bc4c385db2032566c05280a11f2a3c4c75183c98436455a0c9c1291d1200ec05183e71da6178c1e48f9103263ce42a68f8508463e2c9e981b7119a233c45089551a1e225e98d8ea31f2a186638f92608a9b00ec22891dd0191064e74480a302520f247c889631da6178c1f38e01203211447c28739084610847c5854d1e2619d47ca88971c0201a4535819d037606947aa8ef720e6064c179861894d719ac7008155118a4164819958f04063bdc12b81d120e64d447b983010c31225e7ca85e31d1200ec1c3cea3070e0ba233acd23265e3a8c77b81a52b7223140aa454d843e19d4a2543c99da6178c01d83e723b22032094ce8901460f9c0948f391cb2037c7c883c9007629ac2a68f8b0386175453e889d1a1e02fc7518005014a022478988970446455c4aa931b1f2929f60e1897911264c6c04493411f2a017c7518ff91ded153674480a302523ce41f38e59079229ac25a80df1f2217c40ae803b024a187c39892bb0a9a) (ReplayFast.packedGroup 6 0x175c72c8f39036a138438f8f9518023df4ac0931b12ee231c0aa400f9da63ce48838f7d0bc61cc427083e7096a06d40198685017a4bfca1a8a79118a23342bc91fb206622544ae9341127a3a8c22f861908723e5414a92251e25001e0518125000e010c007806b03ba089cacf80d680d73e44769806b02523b4c0fe8f85033a177495e8f7d0082113c12883e71749094695e8f7d089e010ca148f130cd204fc9ce86fd0e4e3a8c349900b1f2907f608181299f1606949038ef682130bd429c406b9f2217740848f8500d63e2c385812907ce09446dc8743265e3bdc0fe849a84a304247c283e701d63df42ee84c503fb25dc463816882533e2c7c28f91008650a478986692c6a04fc13f8743273a4cbc0948ea280d707ac95e8db91efa1bf407583e700d5042602194291e26177433481031f1604241f384171efa19d40aa8f9503af233c4aa80608213040c7c5804328523c4c270872d1f2a17f4084939d012e3a8c0368c351ded042602194291e26074413f8ef701ae30d41bf41038e7e58ca007c0a3000e3e440928f39001e040c0ce81091f0a075c7c581ab03823bdc7aa806d0311075e3878043257a4ddc7be82210bb6113c78986690d2625fc8198a73031b50bc7514109833a010c70094831e2604247c581ab03823bdc7aa806d025b580c04b840f08425142084c6690846022c27084d9273a01b437e8725091e3a8c77b8f9514e6593c51141039f223ce40818f850e1e010ca418f130cd204241f3812d1f161d342e882d91b72072c77b412d9f0a3ce47c892bd03ca3df46dc844f0e922b8c61c410982063e1409f874d149a079459141039e72010c7c892ef1efa176ca418f1302060f9c21184071f163a8c3868a731156238477b89790c5e17ec36941038086520c7898f391f22138426c848f156e3a8c0818a731f161d1447086e911aa1b4c57041038dfa07949bb808b0e4a08840368f95290a0632007cf39000e028c7008ed3001e06740d981b7033e3d547c58ef700da4d6494482f303fa3d1a045c04326c5003e7c88f391da6001c0518125001e0f9c0458f850e1e03ac7be92bd0e9a2d147c88ed31e72003c1f38f8501d63df495e874d1b7202447c5840b08361c3c11881031d464ac420f8ef71fb6185c0cd867d0fe2171c9d1410382c23ce47c280eb1efa4af47c583af0e1e010c700841f25ce3e54561930b253214e430987f1028a467a075c44f14f1022e1f385dd1bfe380c25a841708463df47c5804102aa50d438688cb119e14f48fd88b5131225544ad895f0c5e18cc4ab85a90bfe1804348894f222e485c09680eb0205003e7c88f391da6003c7c2870f00d61d3409f406b8bba187c95e8f7d02aa113c4678a79150a262425e85450af2566c34b8b23027e2ec47ca86510dd62ee43108bbc801f454c27084d91f22010c79c8ed3091e003c3a286e5093a1ba40eb8e0104624e8c0458f7d0796162404a835700d6054a045cea31f163ce47698155118a416445c8ef7269207547008141028a50042ba400f8dfa4af43928f7d1f2a055433288c512a6288c77b806d2b95001e0518e59000e01340458227157e3e2c084819d036207149c28a6902fa3bdc7aa8f971efa16cc81082af05760ea401a90731e263d047578ea302b202a4076964b00b6003a084ce591f2204241f38abf1f161744113804d2852035c78980af1d46016c14c8ef70c064c0c12890090dfa236445484810e163e12240c04d01ae027c82d84dc8533089c02680d70036071c0be85b3032d04a663b8ef6821314447be8abf1f161744113804d2852035c78980af0cd23a8c02d812902123e12094c4e109b21bf43968129091e3e544ba85fd04b25832045c0a3000e39640928f390116070c0df8f8b1eaa17ac15d82bd150e3abc7cb95fd2bea3df2084c51114de3df401a92df15b5022e79c8e591f22022c7c5870d05323e143a681090856468c2a88c33083f293c5db42999f223e2c2e88f390e1a0a641f384071d46232478980b1044240347ca931b081332ac5b744079f223e2c2e88f390e1a013405780d704423c4c33482d91dee38bc7ca8745263617f412084dd12ea123cb0642d98476180c31789552b210a6679c8f91080e075e94b84e081173ce40268e591f22022c7c2870f0212075c16c8ea283af02bc7c2804d01ae088478981d702de36e20ebcf390e92194c6438ef704762c62084c51114de3df42278ba081173ce40268e59220e3df401a81d707ce022c7519341111e40cc5398298811739640eb83e7220e3df401a85db0752013405787d901ae3e541108f13021209040ac86650e06017c1b486052816234c46c88db20b218544ac836b112a23b43d0869112d6022c13b8377143d075e0eb84079d46013427086fd05b3232414cd4831e25075e27084d90fb21bf42478f950cca0174084cef70c220734839405d86d2535451140079cb23e4405181251da600cc2ee805d1e7206d452288c5119a233c463888b112a2554477810907ce4d0475181d71f161c3498d862f09363e542d58ef7260246bc71781f9059a1d3417582f117323d047b9808904f20dd4003829883af00cc0da8a45119a22541f393411d4602bc41785dd03ae3e143878adb011244747be805f075e013c2f484091dee120482a815f137e053c43982f52651075e01981b5148a233444a83e72682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x396479c8007089211cc7be85db024a064c7c5870d03865604067953c83273ce47c881931f2a0b569c381cd1dee22dc789823b166502b679c9329167102ae33485db118a23344679059206620bc4c4818326ae25ac1df869505ae0b5405580ad0b021fdca23419388e63df42ed84492b3a25fc4c190592066404c1b4953d1dee3e2c30881cd270e08847898a731159040e72c8f39000e11247698033036a040c0c98e8903fb032499e889c83273ce476981b5089211e423f8f851efa0fcc53c41039cb23ce476981b50066001c2248f9114ea2334450810301923a22081c00708923ce47c88ed30bba396401981b514ea233c4c4959d1f2a040c7c2870f0d2619a478980d5116d040e00384491e723e4476985dd1cb200cc0da8a75119e2624ace8f95119a20bc462903308e63df41dd953d07ce3e2c0818125099a3a8c53988b71e25049606a800682071bf439286930cca3e5206bc81303be3244645817d14d20f9c3de878700a23df47cb87751d5d02ce01993370d39028e2ed90f480971c941a8400f80e63112003c1250146001c007804b01663b4c0ee8abc81673804025822b001e010c06b81931f1602cc05794291e26040c7c281fd0e42508c09f8cbb0b1e452c7f641fd8bae3e147518f950e0a124433582591f9e263c4bc81fd033a567a0fec5fd225a18bc77b83e703a2568a0c9c7330bca3ef2081c04b0456003c02180d7015e3a8c05994291e26380439c810303fa064ca1184dd1f164adc9fa8f7d265e010477b86031682402217ac8c72231012e007804b045a4ddc7c58abd03963bdc301819d0086520c06b8f13015e4d347514225891e0e72025c00f00963e14021822501ae02bc0599635167a12e42638b3f23122d12112c00f00963e147698f39008608940658f1305ea3e2c38881b707ba19c41ef83e706fe3df41d7872f0bde103c77b815f00da185c20594bf0b9a1df435b440f836e08ec203440b82be01b430b802b280a0434a5f87592225101e2eb8603093625d44bb9059118e061c0008fb886ff3ce41bf823f047a0e861d08ea287bf06dc3888043027e57ec91c8f7d07e248eca1a8a7906fe233c27a84b9047a2554a598ba30c6641fc3758bae87bb3e2c2eb8f39036e3e147ca874b027e0f9c98d897512ee40cc463829500063ee217ac2251e26010c70092bd1efa0bd47ca871b027e104421283df033a06cc9568f550fa60f721efc13f07ce4af47be8a791b72131c0ec837f04763bda17ac0431c021c2412082f5082210941bf819d0366067c7aa8ef725120f76b01853886ff4c9c91d42f580860a640ce819f012e01b477b4299a476231482c90332b1e0ba477b8ea303b24e72025ced31e72010c34280bd096a012c7c581b706fe506c06b8f13013e02bc14c8ea31f2a08fc38f919509c21af495b83e705e90dfe0258f8b036e12d434280bd044a3c4c14c8f950e3e49842708ea307ce105c11f80a905eb3df491d943514f223142bc91fb20662574101893d0cde117a14cc04b1f16175c0db829907ce105c98d8f7d12ee231c91d42998482012c7c58707036e1364afd848f1efa3f3ca4a923a80971cc4b19400f9c02003c115804b009a2af455f85f1033a071c7c596151f2a064c7c287051f2a3bdc026948301ae3c4ca4280af0cd63a8c248912c832708ac39c8fbd01ad038602d93890111012e76980e11f16175c8b4804b1f0a3964019800f04563804abe957b032610ac02785ef14ee29ec8b383dd0ce6431435f419387f609ac09f8c0121421c847be8f950bfa18bc4bb892f2a7a3b5c2bd853d244a2d4c5c78f1304ae471a070c00f0456380475888bf01c1021e449808680973b4c007822b0e72064c26e94231976163c02586712c2a17b441a87ff0de501ae95c929c80973964a11858f00d63e2c11582990bda4adc7cb88351efa15cc9fa80af01ae012c757959723ae592a14cd4230b1e08ac700903f0d7501ae1158e01207e0382007c00f157a06742f8804d045a3ce472c8e012906035c78980af1f7a3a8c11f806b1f0a0a647c5874b07f619c435f93fb16a50a6679c804d29063c4c11680d7015e3a8c11f8abd0ca629bc5a9406b847e396437e85f11c021c7c3988f951f1601ac1f382511efa468c53d91491265094601a85d52682498c98d406b9cb2144426c8f7d2b02123c01a85d514fa263c7e7400f9cb23ce476981b5006638040078f8500d63e2c38883fb0bae44fc77b815f04a210ac1d7804f0e5e17bc53b858907ba0f6c1ef903f0b9a200435f80cb20c252fc3ab925084a33e2c79c8e591f0a3b4c0198711036a175c1fd913f1dee2c840fc922516a63c4c60d823d02530bc47b9406b9e723b4c03583e70bca3e140da81291b721904128919525aa034414c8f7d075e41544008fc9142a131c51642998b1e380453c936d098e016c5168a311d4643149dc42519f0a06d40948db90caa0f9c2f2861f1c023e548708709145a107c5db8b4517b646fc2bd82250ad615cc2218f13208247b497691f5106a20040028bdf0ec20b9c9b6908082530f9c0da80330dfa1c6c3298f95162e0894789824125da09e4002930480d73ce47c28ed3027e584c537871b1efa3e542f181b525fe4db459d88c5000a089481982951e25003e72c8f391da6003c7c5806b07ce1a742eb81b500662334467889512aa4d0444b406b9da6) (ReplayFast.packedGroup 6 0x19dcad082231f1605f4383819d0396078477b80ad048e0d5c10b809f25d1049605282748207019400384791d1211c47be8103113a323c32f410382063e54032800708f23a242388f7d007602342248d0f018e3a8c0528d2b1e25040e032800708f23b4c74484711efa00ec79c844902060b6c7c5410380ca001c23c8ed31d1211c47be803b011a3ce4224865f118a233482c88a11a1e031c7518005029e3dcc12580ab1dee067c98740ab83b256ca032c08d1e72001c2248f91015604947c5870d0ba201947c281031d120dfc7ca88851dee06ac30192b105aa3a8c7898069194e31121bfc5d11a061d8c4c3800306a7228406241039f220194092874d1e723e2c386810280cb3e440928f8b0ba23ce438680ab011a001c22480651f2a221477b81ab0c060b547898d2b25623a8a032cf91000e0234055812500ca3a241a98f391f161c342248d03130e262445088f506fe3bdc0d5824704f10dfe02380070892072c1778ea3014203121a9c08d18521eca032cf911f16112423980650ba23ce43868449110a3bdc0d5860305aa3c4c1a8c221116d01967be8f911f163ce46ff8e031f2a09f477b82470356055c2fe8665075217443868c5d1a060fd41f4897f1306262482c89530b6225e447a8185030e1b643d187f90c5a09dc1bd8065239a453a13ec04700da072c04941258156057404680070bd64ddc0f28125046a09f4305804b0cfa121c1d792cb2b5217343bc8fc10aa640bc15d87ea84fb0494055808d03ca17ac02380071c023e5413e8749090e4b2c20e865b0cc218349698fc084fb3e4479c8703024a3a2404680ab03ca011c0038449084609f477b860505de3a8c05092e5018a069c4518f5513120af4ace85d91f2d0bbe034809684fb108c9fb4125811a02ac09293768097108c02540ab9e72001c2248ed304fa3e2c0558e8905bb00e416dd01727a50b56334823b243e5642055c27d01561d347c88f391f0a1c3c081427d9f223ce40558f850e1e3b4c2ee808d000e112413e8e890472121c01c92cb01921d8c2c288a31f2a12244c484410d2619a48068f1284fb3e4479c80ab1f0a1c3c0038ed30bba11240828ef7033e05b47ca827d1d460b54789866904761a4c4bf89832066323c9ab800314e90b56092915684fb1c3c12292e504f240dc970416d833e1774acd824712fe260c82c8c8f261e000453a4103800e03545a240ab9f223ce47698007089202ac74482390072040c77b81051f161c340db93d325f22334332866911423e5478980c7013e4032081c0391e72177404680070892067c53a88c5119a233c81988a11312591c0814105ac620232081cd0f2b3a10f478940ab9f223ce476985dd011a001c224804308e63df402080ab1f161c340db8a7514f2231446783e720b2262468186931f2a19a47898d2b1d4622e477b806d012902ae76980411f223ce42ee8dff1c06187c06d8ef7033e29d453c8a85118a233c29f905920662624ace8f9502063c4c118823b162e4d5c30481ed000a02ac7aa4103896a01f46ff8e03016234ac751824500c6552c30481830c0e100c49c894f05ba0b6c7b983531e81036e03681d90115033e01780a119e65592046c0cf0206396479c80070892036c7c281051d1200bc064889d113222844bc8893206623cc0b682d51f16070c1fd87110c6609f4ab18a6b011a0c8402f8ea31eaa3bdc0e4930085ab001c08180cf1e72396406d81051d1200bc22480c9113a235444c903302da0b5478989650b520bbc77b805f035208ec0c342ef8e36182c3388c87039a21f416bcfdd0de90b56067800702063ce472c80db020a3a2401784491f0a032444c903302da1c6c452822322ae3a8c16b805b01423bdc0d48245168629ac25e80dc82db3a2479c8f95180a3e547c282232a6e3a8c2578491167d041672c80db1f0a001c224847f045a2af47be83f3020a10ac59d4105806a06740e68ef700be0224447889120b224bc1b483bb1f2a168445b818704763c4a06dc007089211c423c8f7d1d1200d4064889d1132235480990332a7a3e2c0828ef700be06a41b48f9501b63c4c4b2823b0b52061a082c73108f23a242388f7d02ba112430881cd07f205b41f384d10776023c2d185df12ca3e5c78986771cc1033e0818e591e72001c2248f91019e3a2401780c9113a226445188a111f625e446a9013112640cc4c488f306a23c4c16a8f85090e1c3c2fb92e106fe04147c585d103864c82082ce89005e001c22480c91146262444c889d112640cc1a88f131c02041477b805f035202241f394ed134104160ae85f7075e19f430585cd00aa07349c19551137e0bbc10c9373020a1f6c3af437f9f0a3e4479c8f950e92566c1b48d030b4a176477b8f8b1f2e18440e682bd05820adc32d8f551d5e3d041f381bf1366583a1a8c66912ca3e2c38687dc85ab112416a8f951c02036c7c5870d0ba2070ca9e92e104f209f47be862d08ca11bc1a88ef72a96090c7518fb71ee50d461a88ea315e609241908f73113e3d521a8c6170cfa128c98591af0b8e1bea06dc8a50e4a182c2188ea300b6028416b8ef7048a036a16bc60b0bd63fbc0e68fdd0cb50b56ace83691a06176c2ec8ef71f163df47cb8611039a015420a865d0f1a46da0c9c3572791033e7c88f39019e3e143878125168a1d243a6810305aa3ce2067cf910206)) (q (ReplayFast.packedGroup 6 0x3df40208c14829b3e2c00384491cb245a406783fb2b0211c47c2412980b60372061c87b0c22074c0af85e50e6619dc46f8e6f263a4e0c49a8a80811b3b4c0568007089202347c585d701863c4c0948ef7034a053474481e9249a4bc20a6c44908f211fc13a8f84825302b40c68e591f2a19ac0a68065000e11240e88b1703763d540c98e8912c607a444c903305d2080c751825702524d420c9c06d0649063600384490d3a2334450882f03d254f40c640c39da602340a680c3015906367be847f1d11030e7698f8b000e112491281391d12027c01c80c2811b3b4c0a680ad00ca001c399808d05663c4c7ca8b1703d6074c72c8ef7290a32dc9988e8911a611fc46381551ef9023603280ad0e663b4c0a6808d03d60a2a0abcc8f24f5023600380ad1da6053403287330cee39bc2c592fb1d4605842f28f951cb200cc0468e891a1e227446a815703461e5477b94e511be184404793a10271055e58b9313289d023603280ad25f63a8c02d800708f211fc0468f851efa3bdc1f98c88829b02b47ca8065000e1124115821f0d5a3a2478989630cd607a444e8899191e40cc10182e9290a3a8c1e88f8b0bae4bc40ce8288820706bc7aa82bb055e040c75740c78b1a423a056cf951f2219940328007089202b47c585fd0dfe340c4bf89832066254c809814d018e39640ab8ef7031a3c4ca4282e9197a1b6c75180a5091e01a493a8e88831b0774b24821b0bea17dc58b8f971efa06bc2348f5505763aba0abc04703ba408478982e90319031e0a68f95000e112468189871142260c809897912fe41640328e012a7a3df40638ef703622fb44b893131f0a521412e8ea308ca11bc10d81931ee5031e03280070892071c8108a691e26089c74480a5005e031a0a6cf95000e112468189871142260c647897f206641640328ed30d3a39640a68f1305d23a8c0f48e8902ae3bdc0d2958e83d300e464e415783a201a493a94e52739053600384491a06260c6478ed30d3a39644bc897f20b21bfc0a68ef7034a126c989815507ce3a8c7be806922fd0536769869d1cb201940e88355020a1b047444105843a482a056cf911f2a01940038449015a2afc2f581df1d12041472c96491e2602949a28ef705aa32f2082c065157e3a247ca8007089200bc08281df0bd61994810821b1dee05f458b8a6902ae181402881ad1efa3abc7aa83a90bb60af41578f9702073d04066c4690ea6483a056cf911f2a019400384491da602b472c80cd1d1200e408181059e260294063889920660ba49ab8ea307a25212081c00700ca3e547c880ad1cb2033474481eb11f23bdc0818ea30e020412081c1eb00d23114a72809a819b07ac76985dd0892033478981031d460ba447389892b36041608c8f8482071774034939d01160f9c20e8f851efa566c020893107750336700821d016216344d840ad9da617747ca80ad1d12040c0668ef68207068c97f88c520b24cc4989825d07410336769806507a2265475140ad8bba3e5403280ad1e26033477b948500be068c3029639030d033601985dd07a20e1a056c5dd00ca001c2248e01043a023477b81a325fe2c5c46288cf03d241644c48f552626566c2828ea31f0a3dcc8f893c908ee0d5a046c0b100ca087400381d3162e08449c181b91eaa0bc417580cc80cb3ce40818f8504f63e2c3888105015a0194046800708920a64744814d1e262b8c05280c51132228481988f310e209e40ce81ab03823bdc7aa806d26ca227c1758348829b17c4023822322ae05f475181cb02990a6679c8711089211fc55e8f7d033a072c2ea83f11dee0d443018f130c5e2b8c4ba897720b224bc0c38001077509ee08280ad02063e14032808d1e724ddc0f2822d10fa3a241f3841d18563df2082ced31e7204147c581b702063e14032800708920a62082ced31e72001c0468065015a09ec77b819f0892041478982db1d1200e4064889d1132323c8198fb90b464b7216dcf3904f63bdc0cf844908fe010c7be815514f223141f395b910b104160568065011a3ce40038449244a3a2401c80c9113a323c46a81051d4609ec77b819f143909ee3058a82820b380498580ab05fe3bdc405819f02aa09ec7be40ad82063e1479c8f950e12019404680070892041416d8f8b015a3c4c33582dd1d12029416a829485bb11fc55e8f7d033a072c1f885d505b23bda056c1031f2a041416d874b00ca17c4046804702ba3e1479c870921c2001c700822311ee05f42c58a6d03c232a47aa80ad177e20a4160901528f611b41ab42db80ca023479c8007089256849bb8f13045a19ac7448965014a0b561a988e4820b040c7c280651e72001c2248ed3020a3e2c0db829985ba3a2423f82759ec63df2082ced302063e1479c8f950e1209d475181052b4a3bda13ac1031f0a3ce47ca870900ca0234003844904ea3bdc0cf824705aa3a2423f92251efa3c4c53c83e705310b5601c8b27019109d6055808c842f4dec989410380ca040c0468047000e11e474484711efa00ec79c8449042e3e540258f8b0baa09d478980a5018e406444e83e711aa221477b88b910b109d60468103042e3e540258f8b00ca17c4023800708f23a242388f7d00763ce41118d2b02fa3a8c0e58d0f111a3bda10bc065020617c40468047000e11e474484711efa00ec23a84671e72112470081251e26) (q (ReplayFast.packedGroup 6 0x7c02580ad0452308439085f10ce21ae406b8f8b019a030a06bc60b01ad03366108e59089211fc55f8abd1efa3e2c0e381db02a2175401a953d1dee3d54496882f126e017c3019606815b007c032804b0e42001c2248e011da602b40ce8cef01de39649978ef7034a3e2c2f2860f10fa4ab41f38425084610743e98f851efa14e406680410bc60eec78989371146040c0f48e888207010cb0140ef9da619c4390807d034645a43ca8ef70c160f4416b40ad9da6012c00f8065000e11240568e5901de3e140668f1302063a2401c81e9113a323c7dc81550bae3df47c581eb083a21f2081ced308fe3df42f1804104561c8414281eb1f1650cc0c940cd8096007c03280071c02087c9128139019a3a2404f858b08f62b447be868f1f1503be025801f00ca001c2248e0108e211e423a8f7d1d12033478981e9249a0552066c6710e42087c4c09001100a202c86586b8815b3b4c00f806500961c84003844900fa033477b805f01de3e140818f13020a3a240f4818d113a22647c588d5112656e42f2860b2ac63a8c1f380ad2a123d52082c05f0066112423f8f7d0bc60fcca7841038096007c03280071c02058410f92fb244a04e48f88ea31d12009c0a685e50c1645d456840ef80fa3b4c0258007089211c423c8f7d1d12178c0778f1303d2493497f40ef8096001c23c8e8908ea007c03287211c02087c97d898120023a8c402964d02990336769807d003e012c33880650e42001c30b86f70de610fc06692fd032e066c0e985c71f16237c0c68f12819b0194025801f0c2e1bdc390800708f23fe42688e891d464d4c0a6404b803e019400384491f22012c7c585d1019a3a2408180ef042239649978ef7035e3d540828f85090e1c2c2fb9649057622cc7894105803e0194077819d02090846077819d0206001c032801f1f22012c7c580cd1d12112401781b1038a3bdc7aa93012042227c7518f131ee632743a8932481df040c0038065003e3e440258f8b019a174422480ef1cb24cbc0ee80471dee180c1088f85090e1c2c2fb96491e2619a461a86931d46260c0348979012e0f9c317421183ba04120c1d34b1e250416396828881df001c032801f1f22012c7c580cd1d12174401781051dee03bc7c2870b253d03be0258f8b020a3bdc301800700ca007c7c880cd1d1200bc08184491c02060c75180a101de03047be889d08ca11bc46a89712012096c7898f7304360d5c953418380ca007c39680071f22012c7c580cd1d1200bc08184491c0257141e48f13193a227446a901312e254f41278f7d1ee6119423788510ae904160038065003e3e440258f8b019a3a2401781030ba211240e3930126aa40847518f130152343c33480ef019e228c7be83e71312268434988d10c462cb2081c04b1f16007c0328ed3020645a40d294688207001c032801f1f22012c7c580cd020a3a22066c5d10892023478981590cd203347698227030606749c28a691f2e3df41d482111cb24cbc77b8603020508460ce8a691efa06c40e2953d1dee3d54496889f05760abc4458eaf1e820d249c04183819a3b4c11381831cb207741404183819a3b4c113844902ae3bdc0c18f8517da08444bb8f55125e076ca9e8a691ef9084602f860317da0fec4ba897b20b22254991960f05a23abc15a8f4083071cb4143415780fa185c0e3819714d201647be95812a7a00d496f40cd811a3c4c3348449019a39649978ef7034a4cbc77b8603011a3c4c33485d1186a3a8c034927509463e1438586931306323c0b440cd8ba2112434e88cd119e20bc4c4953d0d263df438584731f09012e0258065003e0674043c7270511012e0038065003e021c77b80cd1d12182c39381571da617ac0ef8c9104223c4c0c18e59009610742434183800e112402f802f0306227464e4211843619f4869418387ce224cab14157800e019400f80871dee03347448f91020b112401c90171449033630587271f222afc769808d1e2619a4066819d03463964af18ea3102e23840ab81051ef9055e0208156819b2afc769808d1e2617743058727019a3a8cadc88c5148a055472c8f7d03d6041620e935c819b02347898abf1da61c9c0168f55019a39640f595e2819b4bfc4629059015b017c0a78f73049e0b4c0c1408d8cfa0412043c01f0c16019439380071c02074c9aa8197003601e403b847d0bd6432c2e386f9050a035411b401f80ca001c2248f95015a02346108e59010e3e2c0668ef70362007c7448963005e080c75192fb290a4dec9984203805e085a00fc5fd1cb2112423c847f1f0a3df4ac087050baa007ca9e40cd810e3e2c03280ad011a308411480070892071c55e8a6901873a247be958112c61132043c065015a02346108e590be208a47ca800708922afc0ef8e8902fa29a44b1802f00a23df475783a901863c4c0ac866b010e3bdca42860500be080c4699331035a3d5415e82af1f2e3d042ef80cc840705641d4892f10ea11a407693fd1f2d021e04680ad00ca08a42f881df02fa014475780111842396455f8e89005e258c399800708920f4443d95ff26be3a8c19683e700b63d54060812f010e2272061c08d015a019411485f103be05f400c8013157e3a243998c211cb2001c22492fb018623dc2318ea31dee162c4028889106a561415e83e71eaa06b406741938bae112423c847f1f0a) (ReplayFast.packedGroup 6 0x4f445084c3076e02fc22d47af8fde0bec3b094a110ca2d223d5c31d18c51d5e29e85790ead1ea64af895712ba30bc4ad8c9523bd1df629e89510b490f1e43286a9275d0e062a4926f02360c4c630954907020e8c09b836d12260da2140d4fb10d106460938b390b1213b408a94e902921ea43b08a5d204a408ca169421075e03e402785290cee1eac3ff877d072220245a48153203a45ec8c5802b078e01cc0c8830d06560abc58b8281133224ac59b836506ea0f7472047ab96862cdc57e8b3906422cec5998b4b21ee1e74aaa916b2c7a2d1425a9635167e2d2463e907c8f53045459c87ab14ba408c29d86770f522d0c59b8afd16720c845998b4b06ea30223d4c1150b12052433b84ed01f21ffc3d48b488f572ce43c98b490cee1ea63d48b428227044c83088728f5315f4a51895d185e38fc59b47a381aa54323cace791d9a114c764478d91361b7a3c1c7f50bc91e062be87f5051e20723bec8070f0104fe09f8ba710a62f4a3bcc1bf1bd91dd686292848ecb0ebc04784a309051d8e64d91f28a1b162406881410a191d7e07e81151cc5197e83d865f23651d6e3b091e68eaf1a344d2929c8ea3269c10c46f78572487437b835a85573fa4015835d055633423a5c2cb01ee0b123a4c7490a6a054a3a4cfdf05651aee2aa86ba8e8751fc98090ee8e6715e417346738af659122dac5b502e619ca398c57b17751c7e4d782e68e371c7c38d8ee31d6d1c7e38d8e31033e38e238dce471dc63b0238bd06b22ed14062a185008e1f0f6c91446ff8e524c1c97e932a8def120c91284848deb131c6d492b924b91b9631190fb12bd007600e8c548d831db48aa46bf8f160b2a35ec16321591aee3d790e88d4f13b4652469787b646242aa90b48d2b1324311922c8d1f0b24a3382c68d070cc40b78787104a4ad43ad82f88cef0e2c8b14675853e48da339c6a7274519869aa93830e8906364c8818c8cbf1d84a39412d83aa04b2203c1a5080d1976024960081eb04ec07a448186361202244c31d09110dfe431837e8cb700bc68740d78386035a030c5d100c11936407868288ff11fc60046418b06310231bc3311e2d18ce0d8913e8b0f15ec2c3462b90ee468a313c1a31fc518868238c0a8c33130c5c74613a50e4e4c275460fa2720e02306d209178118262618da6851f26ec64289c081eb0a3c07a46078a1e0b9a2ffc3751665047e4b687a9023d17ce3b085a48be3058490881528bcb15f461845a58afa1692202c863065a1ee431b909d279d06561c681948107020c2648627080916ae26086cd0e2d16a62c6910e8b4b1e0c93b45a390c632322d0c5d31065162e2728581110504ae09587bf0a450f1e2c283c68a7f0c5c5b3406580620192299c37724e5136e19591ea89a34f3c9888202899b045417344c5908621143fa87fd0f4e334a24dc595120d12264be831719a912063cf90da88fb47cc5af43c3878614ca04ec5950f4e02749e5447b92fa2fc223bc58128a9075e2eb81d70d3911d61fd936f0d3911b62638b9088d32c8484b8b2488cf088c53444638af62fda1cec39d08c50bce065814124f904261798108883f107c5e940b3814202ca231cf7f1ca20fdc7ba445f893e2ae2226c58f15750b6e7bd83f51f25055e16d81571dbd110e35891f480ef01dc9c1418da6a24d540c68fe68327064c7998f27038a39020bec17d1d7a39040de8f32887b0734211804727ed10e61268e2680ef18449a1807900ed065e30b81970fe110c612f8665018910ae522805f26dd03ae79783f301d510963ff9268882b29149388bec882300cc9b88a4485b7055c16d8ebc881f017cab1440ba02611a2201c5530aaa26821fcc1a31cb10fd627d8eac80ef01dc23e41978c2e4d540cb83e98036171c37c43dfa2ba37721c3c3872b6a3b921c3c38703462ecc76143879c5a068472542ff85fe0e1c7a881a11d950f76a458afe877f01cc93a439d873a3ddc1fd8e4e873b0fc41f98e5284b7096c748824f1d25096e12d82551db50e1e17f81af034a3b0a1a9c35317f50dfe52d838523550d4e1a981a5036238b21abc5d7037a4e3c34e407180e249d21a9cecb1ca6068c777435189da3282145c28b284a216c2949440864b4e7426a958885ff3bbc75a81bb1dc90b766fa80ac85b7068c72042d781da21e216acb2b27b62e62143c5f7050d09ee13d82e6856744ac0a94299a88607e2101c9bf061103260508202818b1814a044003818a000c064428b8a5e15c442a428780aa143c1e74285804a355a13dcef51dd613ec7534275893e0d5caac42518cca4ef2115c8d50299085e0d58e34842337f46f884fb1b0107a6819958e8327064c72981bf1ea1064e0e181c11c9506368998241047e3a82096c06d008604b20bec17d1c5a070c765417d836e06d47294157a8ba06d40cf8e3482a3053c7b6414d848e4c3a077d62f01dd04e62fe86051ddd041624786d68207177497b8a4481df1774ace40d787ee0942066c3e707e6584c7bc40c3957202b60a2857480cb04bcac1404b948a1f345b7401f82aa3de2003c065003e012c3908671015a308411485f11cb21ae406b8f8b000e06740d8817d1dee0044995400780ca007c0258721015a08a42f886710d72035c7c58c211cb2001c22480cd1d12258c01781571dee017c06184711f0a0fec060945f0111030e003844900ca)))) (q (q (ReplayFast.packedGroup 6 0xb7c40880270b0a023c1d783b30b8a16e42518a610ec90e5e4088027276615442c283ed14ae2b14573951115e10d061f68341294628aa1a0c3ed12b632542778a4285bf009c2c2808f240620449d9852b076617141d885c1096610640a941258fca009a014c6ad0101009e28d8083011e0ecc5158125004e2acc5588aab15521da43678aa70052264cb1189f310d21b0c1a040298a36009c559808315622aac3b48125155217242dc87970b8a1adc4379031155d009e4f9851b147a0b7c1f681251456009c17387690a8e023ca4b819112b625745468c95185e13bca558ad529122a72013c2df14560fb42a387ab011e0ecc1cb90e12c4612d42cc895b192a13bc013851f14561eac2a390e1096a16644af895712ba30bca3b902d00521b3c54f947f151d00a654d947f1515009e515851b003200a4013802115be0e9c3678ac689df0df4894439785be0fb428d8083011e1b0c14086eb0a3e0d060928a2b0106146c2e485b90f2e023c1d78fa906823ebc78e84d527350d061d780830a3617242dc87971f5228ac3d58451089e3a347da92250e423c9411e93ab14850b7e1cb85c50b820b7c37986c30106146c43785b9024a1adc51583ed0a8e1eac2e48797011e0ebc2778ad906822b3c7d48fb5089e16647d7895d094630bc5f794ab154501ae035928c89df09c42a3949712ce25844948997271649ac9468a9d0b8e2a321cbc5c50b820b7c3798a2b07da151c092851b15e22b4c94e827112ce24a452b8a5f06422a541d1908b06ea2a9216fca2b07da151c3d580830a36438425a859912b6259c64a892905be2bc49648af9257e49ac54a42df8106146c51587ab07da21bc2dc81250b8a1adc2e4879705ce151c87084b50b322574617895b192a1da4a558fb505be2b3c54e869922da2b5216fc68d14610496408812484eb526c04041258b8a16e428d87350d721a1422480190766163406a87b3236212d409283ed0b92020c2dc851b0f2e170432b886f1f6628ac3d585470b32257431a827515e22b6456095072c5909d63118a12824b12d42dc85c10106195c28d886f14561eac04783af0b8a13bc1a083ed0a8e1a2416f8f8b1f4e3a2c01d8599278225844cb95050d8604948e98f2304ea3e7c1cb89d515651eae28d85790afa2b7239ac7af01011c86041851b0b9216e43cb87350e423cea39ac08310d21cd455a46898a36188c16f43418a36020c1a08aea8a3748543448083146e290c1738a030a3645444e68e6b1f8628aa28dc37714150fb651b80839456020c3e989df011e15243ec87db0fea282c509949712b632544f993cb06fa27ec421851b2ca21b0c2a990e105ce134c3d58a1907da278c36780fd065a518404047db94861f6404189df011e17242e585b910c616748fc880b1416280cac6963713f51f66041808f075e1f647ea8a3c8fb3143c00c802101061f4c04a89df075e284c51e8a1905ce0edc4328e6714c6250c4f147d3811e0ebc9bc47cd984a0202041c08313bd1efe1f88e5e8f5f035439c4083810628ac3038a0b1f86259c4948a312ca21ebc4fd47b3811e0ebc1d9858d01aa48f2041c081075e154c2aa8a3114560b9c5098a910992257c49d90350f6628641f695790d9e0edc07e876101063e944f187e328891ece2aa8a131462282c5158a9112ce24a44af90351276257431a84c90aa60b9c2bc853b01020ebc2c680d51b6628f40a480fd222a31e404189fb13c60cbca078a03271627ca3d7c3132a8e27ca39cc58d2a551c8639c872121c11bc61448f34846b08d404046778f0e2e0a2abc22106b50fb650c82e7145646cc5094237846e02060408afc8323151c48b94a281f316240c84081810219dc07c408181022ce20c8c7ff10be4f5a040cb370aae2d0c2a4819101022d24a4b83650bfe259c2d2832112521d841f68b470b462ccc9c58b44810302043788b4b0642576c5a346f18322155c07c83ed06561ffc2c781270722559c8be81531bbe1eec2d493b8832302045a58b430a92155c59b8b17063a17fc5a495db032117fe69f9496832303e42ab8b47162e2d0c5999515124e39ac0c8883e8aaf17fc59b40f9966a0fb42ab87af16921a2407c87b3166503e61f687ff0b1e2ce459a8b430a92248c49390351cd648cc7e180fd05ce51ec27680f90de11ece59c87af169247fc4f3883b16891ebe59c8b432b1a2cda2abcb39166a0fb45a1854910160e3cae091f1215e0b9c7e1895f12ce40d4494923301fa155c5a491fd16662ce48ff8b4714962d122abc58f2a2e51ea1f6cb4b01032bf404082e71672143c5a18549168e0c840c88b3506f6550c9378af50b36167c5a4855729e6452459b8b3b07da126a3bec12f08011afe2c7947b28ca3f5a040cafd01022d0c59c8381166905de0bb86be870314f42bc859b12ce24a44af903512b63254480837b0f4e0e044224563863a14f42bc859b12ce24a44ad890106f6046caa483a30352221a040c67701022cdc59c8b430a7a15e42cd895b192a4f0c5a340818cee2d0c29e85790b36259c4948b3901022c5c2b1837713320e8c18e8afc8ac72c5c59c8bf5063a42f2040c67716722f3433b8b430a7a15e42cd895f206a2574617893d12b6325459c8afd13ca27a45998b3723e648343fe8b450a421e943d088430f5e250c3688b3b16920204a5a94a11046252c3be8daf0ac6) (q (ReplayFast.packedGroup 6 0xfb47ed813e92cb36e459449639bce06bc6d0407b8a6214b4279807a838b3e1c72a81c51ea5256627987d8821b163c08680d10291254606c82b28043046c1d19213123e248c493890112ae40d473582e30f92525c2e98020929f0dec1d1891f124e32547359243190125163b088329273193ca0149378a925874a914935889a2ae41af47b590c61ffc2c791ad10691ade3d392588acb1f047b543c3959a13b42a8940d237a1ed41e186b70ac920c62bd88309267163c41948f582be23d22a2c545215514361d3850c8b6b09fc2da46c18b021b02498c7f52a3d084e109823091a31c2497a4413835e104a25fc4bf20f11dd60af88d08c9b05843ba41778d36193208ec33102ed03d608e80f488830b7c940420f8f0e219410790a50d7a1102497c14522150b660d582d892570c847fd42f381a20bca374d47d234646e411c42918dd20a42244c2a705cd11ee23d8be709122fc248bc25d04ae38ca244c4891831244e01483a704fe241e0b7823880f701ec01548f7874e00a424348f5aae62342479cda11b4620646cc48bf8ae215bc45f898b1bed237e72c8e75103239ca00ecfdb003a45920b8c0d102e208e246ec111021600aa445d4e9066518ee14d833285230f8414845ad8eca147c3238746852318ec8c0400ba066222c1488293001616b410248d1815e01cc01548cb80be22041b448c99a5e15d245fce170ae91dd6305877490a7151c3e093bf2539127614d8852888f127422348b79136196a45acc8f14e922ce1f8803b0baa11444a248ad85ce2e3c1db8b9091530fdc1f88e4c914b0fc42ea854c91471c748be8868912f218c3c4438396f62e7c1c18b50911f4cdc7dc488d8f720c3225ecbb1097a2e8230cc619172d220e4448883096522265cb84c71731220e441888529ca11b4683488590fa2e62441cbd31a0a539443ecb9709822e4a2e0c5530b82408a251c4a3238921ee4318ee08b3b264c2b9859c90ef218c375963690eb160446e44a5894a249a3c1c5470f050d7e402835e832f54d4427819690930e3c42494588f23174430181b10c5d0e4e1ba949c801b176c0064123a4be048c1c943518f220d42438caef09f9216e08a87930ff2470c84847e5939224143f244a189e655cc25087d290b3163c3c38fd690ab0a9c287886c81ab550c7e1408181aa0202429d5190101155e2ab80808cef19dc040450d8a1a0202428d52f01010aae15580808b6b16d4040483fa496020241dd41901011a3e34780808d071a0c04042f385e60202212c4250101193632680809067516c04046378c6e0202414d37f01011a8635080808887110c0404825a4d2020240dd5870101205e6d980809023511404047658eca0202407d0b7010120268c180808d731ae40404801aad602023fcd65b01011fc678080808fdf4b0404047eba492020235ad003010114ee29d80808d3f1a7c040422d845a0202114c229010105c60b8808082f305e4040422184420202113c2270101034606880808447088c040421b8436020210fc21f0101087610e80808417082c040420d841a0202065c0cb010105be0b780808d371a6c040427f84fe020211cc239010108ce11980808d631ac4040417382e602020bdc17b010108be1178080841308240404559a6ea0202284d4f9010113e635a8080803300640404441ab6e1e1c2e484f881ab1ffc85784ed0b1e1ee48be8391024e362c96080d50d6a53e422085590a12540a3f2c37b24d91e8e3d1808087af0de41eb47dd8c2219623edcf530f823e1a0f4d05903d1051e0a385748eeb19f428f401980321dd2155c01905551d2600c87488fb3006494d471780321c5a202c019080917c600c85f089a3006426843c380320f0a179c01905e5080e00c82028fa70064af442b380320aca3d9c01925651ebe00c8e2a86c700641b146a180321a82221c01908851eae00c907c8f2300648174789803231d23b2c01928091ce600c90be8e6b00643c84721803244aa376c019136d1ae600c95d28d6f0064a8946ad8032451a0f7c01903dd1aae00c94e28ab300642ac4689803220ea32bc019152d18fe00c8f448c47006431f4613803245d22e6c01921d5172e00c86ec8b93006486245c580323982086c0190219170600c87888b730064835458580323fc229dc0191f91147e00c85cc80570064015451ba6561d1a259d501172d128e7ec87ad10dd10ae6e289851af5107e1138a68883300cc0d1842a87db107c3e583ed09822ed21f6c7cb17610ece00c86bb12690ec63558080875f496c0404397a48e02020b1c7b902be058c1c8812706190d064059396846308c404042df900a4e5a092cb830101023e2a48a5523524322041c01902c24842013c7fb00b9008608d831b0c2500660928a3d145627cc013858924064ecc29d83af07da282ca51895b192a13bc00c8a5910162974523876106ca169200cca0b07da00644f980272946256c64a84ef12ce24a49d985290b92172c2dc83212baa290c50191f91fc100660478027010621bc9d9802701060ebc00c85c10b7200842a88095027e195c2708fab1f4a39c41fb8a12811f0fb44088ed9074e1ce434283b1011e2acc5568e49155d023e4088083004e4ecc29482df029e023c93289f306820e5a1d8c8110106009c9d9852905be053c047926513e61544553834115890e9e06a8080811f) (ReplayFast.packedGroup 6 0x332c70b863d05a24e549aa88f282cb00940b7800d056a0aec1118df91b92379c6eb839b040605946d042038a5a14949c1934708590196296852500ca10b201fc15d0906003415d82c1056a05bc012803f0a5a14949c1807a835f34dc6b481bf25d506b66f88d571a7637ec6b6803b014a06fc14a937d268101ee03d842c807f14bc292803f0fda11ec051c52f0a4a1fb42b881fb06c213b46ee8dc11bd637946e78d97067e06ac6278c530ed2314201fc1fb046a0a0c0438423007e35546e08de11bd6373c6cb8de9014a0ea42ef87530cd658fc4738294807f028c01f81ad035e353201fc57103f60d846df8d93067e00fa0d7c57103f60d841cd81ad1b2a366c6ce833f08a233a20d6c39b0476069c61b40a39b8637746ab8d991bf637d40d388d0810f06b40438dc31aae366469d80a31bf506b66aa8dc11b2e34e46f480a3814a06a47d84087810e15c40fd8361067e028c1cd8d93007d028e6258ccb1b260b440df8d30810f36fc69b8d951bb20e6c1b3403f9886332c18e8c06804b05ec0b7800d056a0b0415d848307ce05742b8852f0a6215a4113821b0452005c1b08839004a021c184803f1bf2379c6eb8d5f1b420cfc1688ccf18861f3c0d684231a89021e3088087272900fe01f8df10146355a01fc52f0a620c2401f81af103208440518d5304063532108cdd11b36080e19f82d119a506be70680a31ac100fe6aa80a31bc1009600682c10ae215a41148839056a086c1b08017044e05bc15d848307ce06bc01f8024835f14b4292842d001a01ee0b7806580da44ea01fc52f0a4a1fb401f8065014635846a98d551aba22ac19f87c119fd01962978531061214943f68e0d1bc237446cd8e0910320b443e08ce6807f14bc29287ed1be237f46ee8df71aae366422b87c1035e3192012c00d0576379c15a8dd71b420b44297853106120b042968525085a1fb45658e1703ba258c624400d804a15a40068dc3044e0522006c16f001a0af401f8025056e15c4167898b270a005c1b08dc11af636fc69a914d067e30445f483110422019201fc569007e08b40a4403f8ad200fc03d8016807f0f9c00685f5004a05bc1018047056e05742798159059e4e148e48d7b1b8a36fc6e48d6701da00fc1d4833f01524344470887900b22602108c00b115d080e6f88dc31bf2089cb2485db1aae005c22b880d0cd220bc4c391cf0d25009600682bd056e0f9c0ae8571004a080c00b8361059e4724116816f0422108c1ef8d811be235b46fc8df5007e176c539844f193e23821efc017057a0adc24183df067e37446eb8dd31b9e113c1cd8b9087bf15c415b8361057a120c5bd839b1bc2378c6f3844f16fd0846116821107be36146bf8d7d067e0a121efc15d23920f7c2148dd11baa375c6ca85d50cd21c3416c44298a5a14bc2988525067e10a46b982851ad510a619f922711c223ec46a86e108520a1445c8d96885337941688d9e87bf057402384f313090a161cd81c1189508466fb8df90e1a174433482d904fa3662101c56900f7262c0a44025804a003415e85710ade15a403d898b1aaa0a146a588c9037e0e6c097816f17d501ee00685250a5a10a4216807b057a00946ab826b0bea05740b7822d0c720f7c8298e0080f715c400682b706c2005c15e80250ade15a40b7807b1aa635546a588c9067e06fc0978be880f7005c0bc816f0ae2003415b8361057a14942968429085a17d4241815d09e614bc116863900f602bc3ba802b040601641088485037e0e6c2158beb025e361a242cd971b9e06a419f8b1c885706fc1cd847b18b62e443c3868d0d21084669b8d451a7234c419f823b034e0b44246407b801a1494296842d08520af400b815d0bea08b431c817902de120c27880cb00f6184428f86590cc61e1c3ea8d49042235d46f381bf07364baa108c7791b750036108800d059e262c6e58dfd045a38742b88569107205ec0b78e0d0752362401f804d090605742968525085610b42148d470c7212141578deb037e04bc1cd8bea890b005c2798ddb01da12146bb87751b4606a46dd448582b202a4539805b10fd10ae108800d1c1a0b3c4c580171b9608b470e85db1b1200fc1f3815d239235dc53988e120260eec2278e130846386413e84848423089c167400d89da003421582e6801b0b3c4c58017009a120c0ae85710a5a15a4292800d1be208b40b7817b1072382c2ec88190d223f444bf903314e635bc8e4821108511a4637e8990842313cc296852523921dd42168d3d1b3618e44ca400d801a08444be400d8bbe0b3c4c58017090605742b88569045a05bc0bd897d10722bb427d88190cd226648e48d6314e6239c4c4800d0d22113c3868d83084636124ccc52d0a4a10b42148639132126560d48c7318bd26466dd8b9d04e62f724c5c4832a3926160368981819600aa4bec4ed05cd25ee45584571c1a20646f848ab9aae20646b046398e4a18e49ca40a3814a028a242ce0d1c3a176c70e870d1aee19a42b48a7311ce262434888f3117e06ac45543df9bf2370c1ef8dfb0e062c3a241c48309ae05742b784f10a5a14bc29885690a4a0e9c24584f90d421fbc0b782bb05820ad44bd842d0fda09f4242497b8a5e14c4308863d090b0c24437847b1bd9120e2b78569090608b42424979a3e6272c17348a987f622a47af45659ee215947a5496b896a))) (q (ReplayFast.packedGroup 6 0x202c05d8a3b2a4642e44ad82e70fbe13b42c486a725a227e205dc441145e037c3cf80ba81bf28a44f88271014602ee84589f881470c842a383790041021e4f8807b146a282404389dd0f3a28a450f938d296228ec51795530b1e1d8413a8833142e19cc500407b941201ec05195db1475028e51489dd0a9227c4a4b89671252028c4fc8877145e4e2c5e88a00814728a42a4949712ce24a4ac691ff1402292c517407b948201ec51d89dd1452163c4e889f1014627e40b58a010a1e1bb41738a2f2b163f0a051ca290a92139c1d5849b011e280413895bf145d01ee520807b010f0df44f8407b94522774a9189671252257431a895b192a152452087f5143e49bc3cc89f9024e210c4f88ebf0d962784517832f00f615a42c685892b9e285c1738a1102de197a03dca4104ea1fd451483a90756285c03d89dd0a92548c50f926f12b625744af89670f3227e464a8635127624a4093884313e21b0c75f89e1065e09fc18380870aaa154c50882e72892130c918877d1ead021e514827f0522194419789d107521fb43ac87610eca13f449c918d05cd01ee3fa8a290afa27441d4807b14020d9404391a7224e210c4fc87990a2e27c42ff949d061e09ac126850f29d20a3c4dc881b0dd21f6474c408794522734735952313b901ee514838b13f21e9c50f89dc807f0eac1d686c92262124a006c1c70511002e005807b0019002e0058813001a015427691a302ba14bc298852502de00fc06f872f08ce005c043841d01760b0415a87ed01e2028c184847a81e313cc036802b285e543a043c16f001a037c233801709da468c0ae84f10d4211c4397803f0a5a149421782830c221fbc2978531056a0c2404340df801a13b48d183a7001a002c40984ed234617dc2b7852f0ad214944a0885101760b043f6886f01e2037c00340bb8176003201fc00d09da468c2b78569083e00fa078c4f109da1e5ca4040df9032387a012c2c10fdd002e005800d09da0b0401240bb89da0092005c00d001601ee27691a300cb0aec3f7400b801a002c27682b5004b1fbc8d1400b89da00348d18025005215c4284800b27be2e72012c02509da00348d185710a120e9c276800d234615bc29785690a4a250442887ed00c90096276800d234615c4284800b0ade14bc2b48525004a250442887ed10de001c1cd8b9c804b13b400683a72345002e006802509da468c2b8850900f637046e18dbf1b92088c00b8361067e33c41b6816f1222314c188800a80f713b48d185710a1214b429785250c56089c10d8df91bae250400b83610fda2b2c19f8cfe80cb21bc6f6402582de15a4342800d09da468c2b78025044e00fe4288288804b15c42b4883909da00348d1856f0a5e14946e683a7128221443f6886e801b0f9c2b88483001a0aec16082b502de0094032803f00f602ec6e28dc31b7e579406f84571aa2088400b8361067e33c4629836d0622002c48840df9a12319c18e8c2281770f9c00682bb05820ad40b7802500ca00fc03d86850ad202ec06f81c1037e069c45f88f30c221b4c2d78d4681bf02ec032803f02de003415a82c10576120c2b884ed0a5e037c62b868d12f6316c11090ed002e0d8462c8c4b1bfa0cfc6ed40df81760f9c00682bb05820ad40b7802500ca00fc03d839b1be2050406f88aa81770f9c241800d05760b0415a816f004a019401f807b02820f9c05d839b1be2037c6ab40bb8d0a342462f81c1037e02ec6ac8e091a7a108c3e740bb889e115c6ad8d5d084634ba03dcddd1b8237846f58dcf103201ec00b822101be355203dc57103f60cfc1b08cf118a60db4136907512210196012800d056a0b0415d83e702ba15c427884e30ad2204c41c853b044608b42fd801702b201946ee8dc11bc237ac6968dcf1aaa0ea42ef8753067e029401d836d122a244447d9013134625b4819800b052e0ef43b7866f0cda07fc07880f309ee1e7c2b3823d047642a2032c571001a0ad4160856910720574278853b02de0aec032852f0a620c2403d863d08f501ee29785250fda11ea032c571001a0b042b4883902ba13c429d852d0a4a184403d403f804a05bc00682b505820aec276852f0a6200fc1848065002e088c6fc8e1d1b92379c1cd80bb21da31640e081bf1c2e4d146a240bb804a019400b82231b92003415d8de71bf20e6c1608e1d0a5e14c415a803f061240440b784ed032e386c05d8c5903821f7470b40bb804a019400b82231b92003415d8de71bf20e6c15a803f0a5e14c4184816f058214943f6863d2b661b4c6ba8d45049a06fc61b40658a5e14c400682bb056a00fc18482cd004a05ec0b782c109060f9c0ae8165017637746f58de71b9e1d4c19f806505260a0c5338de911c608020b2cdcb1b8a370c6df8dc90ea6177c19f822d00160a4c6a8892d14ce029401d83bb11c611441028dcd1b8e198c26740bb801a0ad42978531057600fc184816f058201441f3815d0a5a14940b28df9045a01ec0fd852f0a620c242b784f30506184483980bb09a206b20b2c52f059a01440ae84ed0a4a0e6c0b28ddb1bae08b40d787ed1baa070462c41af83f614bc29883090ade13cc14186111bb241cc33580bb09a206ba0b2c39b067e002c458403f804a05ec0b7800d056a0b0415d815d0ae213b40b2801706c200fc1168df91c3a37246f38dd707360cfc1428ceb19e2) (q (ReplayFast.packedGroup 6 0xe0c8a842238102037c5cd8b970af22e64436825116f605ac80f875b16cd037e06f8b7b04462e64aed8251972e15e40408543173e166ca1d895a84472e5c2bc80df16f602042a18a070f6a2e7c30786ed16cd037e0408543172e15e48218b9f0b36256c64a80df173205ac8678b6680af03ec5cc8057044608f63f78b9084530e9c0a440fb973a1d7c5cb4057972e2e743de8b9910de08a43b0805705ce15f42a382831f85015e2c482290ec21ef44378b99172e2e742be8547140e020408a823d16ce171c5cf8a21171e166c09390ef1182015c4ad80fb01b21f642369197172508f62be879f0636165ca498b8f118211b2114c229047a0b9a114c7bd10de08a47108b99172e2e742be854704a203f414182670b310a0e4af87a912ae2e7c2e38b671f8e0202133cb99172e1fbc2364251972e445c182887d08da2e7c21f858d22b108f611480810a9e04542c48b99173a2e5c812851309662e3c1da86e5251508a63de886f173a1da417394ed022a1624812942109663eb455084e084472e742c1868d08921ef45bd87f70dfa2e5c444886f10622574617881d0ec21da41738115204a470c2708fac84231f843f1948f0e8d080e59084c31651080602393b683ff0cb481d41af8b1e20e20d6c5550fce18742e241979d921d04769417b9cf63a1c1288e8482cb3e1c0838f78824b020418e83131635043e29f808081f3084c33e8671046103ce1d3848a8103020458980f1162a2c1403d8b0c81e32c1458680f316062bfc078850f05ce14f407c810f0a1e0b9c29e808116260d941368afb0be6168a087caff01e203cc58180811626143c173853d072503e60408b1316062bfc1ba94a5293903ce0408b1301e2143c17387ad15fe276c525880b071e3f8484595c1161a2c3ca5286c3160207ec29e949706f201ac4ad8b0911d21634133883b10362542078cb0516222bfc078880b21162c045868081162615f40c894a30ec21da44ae896705ce24f449494ed29d6297485795d1017a2c241da843308c103c657f8b0306ea03c4586808116260d943fb85470bfe26a418787610ed238f417340f181022c4c58687ef0ff203f473140df90ca4812040c0df01e61f34582808101e22c52079cb0501022c5407980f181e22c3a079c081162a2c443ce8b0515fe0df44ed8b0d0a8e532ca58951515f60ec413f81710b1e0cac0b794e9072e1fac058880100561d848cd8a9281bf2c140408b1515fe2c3406f8b0f07620df42c78b010f9a2c442a394cb29625454079902d15f609ac3b08fd71072200c0b7821281e70df4a6583d681bf03c4580943f01bd020658283af161e1ffca5280f301f2142458283af161e529407980f9074e51ec07e8b0d10be2c442a38aff13b61d844d582e701024a0c58040f3875e2c3c3ff858f13b620dc079869f0d6216e207cc85f0ffe163c07c8839021e4244173410f960a2c245868b110a8e1d8494e895d0c6a48fc07e947b01a2032c4af8957205a2c04a388afb0f72276ca74802b0722518a07ccb0d10be2c442a38b0516124a744b0899712ce24a44ae86350af61bf495287ff294a276c342882b0d3e1ac4a7087150e3216e458386c30c4a217457d837122920b9c1d1830f10a648fc07e881081e72c343ff858f0dfa20dc41290e70d0a2c2495286c30e2a266c735929d23f6151c17380f9162103c658686fd00f62c4c57f94a506fa1b2c06f88e9192a47cc581838b21de3cac1af40df92b601ec58986fd107a3f0c05dc85505cd0276034802a80f701ec580837b24de450c29e8607162101ee04e8b1100f6450a04ecbd10f6215f43fa803f160627641b28377022e143c19689bd051e369417387670eda542c29e8fc31292256c4af851d0f4a325449d88430cca1c0c461896d161e25dc4c189b90f362c1c2a2869280f70df457f403f9452139c1d5807b1436282401f8a3b0176290406f8a0113ba1524a91809d12b627e449f8c9521de036494889f081bf2774504803f147602ec52083770fea28a403d8a1b2a46256c64a92db13e102ee4ee803f1476282403d8a1b14520eac1d6952312b624fc05d8a2f0982124c24a86c301b225bc06f40bb941200fc51d8a292a462574617863512b624fc2be807b14360ea41d583ad0176036488d849525b2285c25a8a110b1a03c43b084fd1c7e0b9c50088c107820e3c37b40f194520ea46bc850b146a42e417340bb941200fc51d8a292a46256c05d80df940256344e989f8817728a42c884e70756292c8778a350fbe27e201fc07b143628a41d583ad007e28bc26089dd0a92167c4ad893f09261b344f8403f807e2744344403f941201ec50d8a2913a2139c1d58a4113ba152405d8a3501be28041bb87fd093627e401f86ed145d00fe260803e81bf02ec51a8a41141201ec50d8a2901be0b9c3c2812513e2043c50b40df900a28a405d8a35141229042c7807b14360ea47e1895b12ba325431a84fd0ec220d45e8886513f21adc51740bb941228a44ee8a410176280406f82e71f86550c0b589f881bf02eca798a00817728245148a412b8615ec2bc8a17010f1fe4173407b80f628d40438a411412277451489f10a8e274419080bb14020dd42ff8a3b0b1e037c4fc879f014609c432b8a2e81bf1ffc51489f12ace0e44093917d145e054c13884a70746413c4eb40bb945216441d484e70756) (ReplayFast.packedGroup 6 0x97c880431186223de2215d3131de110a67a987e1051d107e79a8f87035609e2200c2c11f1d02160d4805f048e02121efc1a911950f5e305886d10de1abc42381ae878709ac28d43c19caa3e1c79a81c31f020c4418d8ecc862314448d1831110e508ae12392e904f2001411588f0877b1cf47c843bb83aa3bc21d6c73b1f210eae0ce81e303923e1c77883a9081d08ee0ce81e303923e1c778860300be08ec97143a987ce0fdc1e68f78873706a40e18ef12b663e1a1c9c11b04e229541bc90a28407080c591438387f61c1425a821d043e1e547668d030996251c4c3436d96a62df41ba8b8e86cf178c1af40af8972294c917409d808602bc04e436184b20ba4248964f0db90d7e01c888e864716fc2db85c90a110c6e0198474862314a48e0430da656439a133c2670a710c261848e5d1f320fdc7ce43098612396c1fd8f9a86130fcc3df43058e76137a167cf351f0e1c1c7c642118e161c4479a4121806218ca011c2190df2493a00ac7e30fa2008c00a84f3024239b47e684a121aa084215fc84b291d0a5e00781f2850b0e4414242938caa5312147c1cd0fb90a16093888c84cf0f940a942518e7a1f848b840f38b1a03ca11ec80b10d508ce05a80af0465088e0ae8161046103eea3785748053037c4098b9716ce00a45c88223173603eca51895d12be24f44ab9035047a0b9c2c4808102923f1c3aa84eb218e02f440c93e10aa22e3a11ecb6723fa0202111cb910afa2d9c05d8a070a1e0b9c040811b044609445c78d79047a1dec3c5945723f2192a128c0bb01022d9c36784630ec2168c58f423d8176281c04088630f5a2e446bc85550c9e167466f877b0f16509c5c9830f23f212e43d98fbf00fa55fa014c813017600a45bd8a4b173603ec3f7402984ea2e4c0148335172e15f44098b670fde1fe404080fd01f60b9c5cd823d163e18dc13f816f0b7a084a11ec0bb219a31a43b08d79171d088e05d88630f5a03f48d98b8f1af20afc66f40df972e037c5cd850f05ce14f4a4b8961132e257c81a895d0c6a02ec3d6857d16ce020408d822301fa347c09a84ff02661d84187810f076a01f458f90690b462e3c45684b317320fdc11e87130d863f84a7b8b7a847b163434283a72a05088e5cb80df1736143c173853d292e257461780bb04a22dec111881f047a292c5cc422397361d841118b9b0a1e0b9c3b3876116ce020408d853d292e257c81a895d01762c7c08790c3026a2e3c5288d791732099c40a87ef185e24f45c8846d2921099e29e949712ba30bca85823d8d1a08f2128cb670102046c28782e70a7a525c4af903512ba30bc05d85a50ec2088c58f810f21862e3c6bc8b9924aa08f2111c3311021037e5cb857d102616445b380fb0a8e037c5bd94a30b4a256c4ae895f0ec21da449e8957206a0b9c2c48513204a052404083b5171e02f43aa84eb22120fec2af8df308b611cc5c840df8176202c5cb8b672946257c4ab80811f8e47f41c7876105ce5764276858929d614a42958d8b1fc102ee06f82e70a1e02ea086c839106a1ce443640df972e14f45cf810d16ce02ec06f82931739043605d8b9f021a0a145ce8b970fea3f0c4ad8c95065a2f44a748b7b04a22d441c1920d10864b6c28e86c304462e4a128c10d050a2e745cb8fc312ba18d45e8832d12b632545cf87f5024e1ec41288b5107064b6c5c940d38b1a034a128c4f50d6a206c13a87610ad213f4ae788ac84472e5c7e1895d0c6a257c49d853d09ea281c3ec9097241245945c788ad172212d4200865f02de488a086cb9904a22f445bd40bb84ce02ec11182e68177099c05d8b9717362e7c1478b91021a15ec5b394f3133a2dea147cb9b04ce02ec5038305173e1e745cb82cf09ae2e3c147829717250c16133857310b50b3e503828f17261aa45cf9487171e0a5e8b58b50851f13b4269843f0d4a4b3c3094267973a2e6c040854f173e2e5c02b80fb10d2450ca4b895b12ba257c64a8c2f12ae456c361828f05ce099c5b38293aca62d42133c589029202041b88b970afa049ca74815305261d8452e8fbb009e14a43ba826706190a4e5cf87f50a9e1e7440e87c30f8e1a1430f83230e8a09fc58f428f973a2e7c5cd854f292e257c4ab914306e21e7427a91fd242e2d9c18781270cea4804133c29b070502ee11180ba821b2e6c5c88b9f140e02040938b97044615ec95082e712be099c5c983c3171e18645a890830a2a2c7c5bd829121de0e2c40280e301ca1a8c08682aa84cf2e5c5c8857b2542256c64a822305ce13b42478267071624d2133c267173d0a165038ae501be0b9a141cb9900ae0a0c5cf828516ce1e7c040831b02361ffc2c78b9710b60b9c2bc8695171e0a3c0a480bd1f86221c4ae895f00fa24f44ab90350eaa3f1c574861f0ec213ec41c868527f612d423c845d17210a3e5cb87ff10b60b9c040831b0236153c07e9218850b015c1418b9f0ffe2e5c142885b05ce0a3c07e89ab0ec21422147c58f04510a165cb87bd17320a0c5cf846d00ae1ffc2c7908b16f60e4495f81271b16054c98592611c090a0e3de8057107a21b4244822381be2e6c04085430b1e2e7c2ca84e5172e15e47e1895b12be255c81a822305062d9c30791e70eaa442457484eb16f61d8430f8b8f01fa01f47eb951b27f651ea141c0df17362e5c7e1895b192a2e7c0b5826796f6))))) (q (q (q (ReplayFast.packedGroup 6 0x20a007c00f1de2010401e82390462088c00f8df902960e9c022845f1caa01a4055400f808200f411c82310446007c6fc8073001e052c24f80ab815a0e141ac82f2808b00f411c8f35003e3b341b4846b01b500f6020803d0c0a17f4022403d81563a1400f80411d9a00f47c3873f07a200b477880cd11a6231c18c40cd9ea6010420d8ecc807b01040558237016a00f472a801f1d9a37e42eb869d119e255406683570c621bf41f383f71f223de486c846f08ca15d43a893b50479033601e8e551d9a1a7446290590c3e02ac11b803d1caa007c02080cd1de225c412e8150819b3e443de96090e8221b43ff8ff71bf2003c0e787db1f1e20b4a1b40ab807a395400f80411d9a37e406d821d118a233c787895503d23bc41e883bf1f0e175c2fe80c1039e09fc7c880ab0c621ef43ed8f8f2c1220b4413943681570f9c1fb8f7908e6138201ec01f05ea007c06e8f871d9a175c020803d1ea605a446290590512074420d8ef0807b079c8e78ecd00822c2c755803d003e0fac1f384231f0e175c2fe8a7e803f010476686c31f02033472a8069003e02ac0c28b0b03ce03a47558f87179600f42eb85fd2232233c4aa862f07ce0fc404b80491ef1061602080cd1caa007c11c95e3077601047c080cd1caa007c79a82390e1206147668f870086091c8bd83e7080d06160f695e281573b340c28f35036e067c7c380ab1de106160ce8ecd01d23e1c0d28ef126a20d5417882eb2bc608dc04d800f0e1e5562074c3bd0511007e0208ecd1ea6007c0d981bb0342020e79a80459f0e0f44778401f9ea63b3400f8eab007a01140b380cd1caa01040558ef108563b32022cecd003e3aac01e8041019a39540348f810d863e1c5e585d70bfa446446789550c5e0f9c1f8917f1ef1007e7a98041019a39540348ecd008a07647c38387118a020c11881eb012e107400f4083819a3954022804100d202ac0418ef101d203dc79f82d1085a3cd40c288d3075a409c9ad442d80d201140f58092870f07647c380cd1caa010482c80ab1de201147a98041070e0ae479f8667285e07ac79a438780d21af43a5838683b33e04766861f0bae17f438283ad119e2554316862f0fb607647c743ad82d23b321c3c083013a08da0ecc3e707e20d347bc416782ce3b32066c0411d9a01f401980cd1e6a0eb41e881d91de23d4c1c381671d9a0104215c8c520b2106e2828150875b3e043618f871796175c87841d9819a3cd41de802c819b09ac11c8ecd036a01047c0870904d61b0c03b80898496054203bcf8116ba2c643a38653074e03345a940419d9a3a7c0448f35049a010472a81b500ee3e04248870916de23c44768c8f12a6438c97f40779d3e02240208e551d9a076403b425f82823aaa0eccf35036a00cc06d88cd118e2254477934116de0f9c37e83a709c1036e34e81551f0e441c7bc404181123cd403b8ecd03b2010402c806d1de2067c0a688d3118e05547bc9107184e3e1a020c1d901b601dc02180891e6a3b341d68f8700820252096c12d1ea5076674f80891e6a1b0c766807701b61d1c37e81d900da569477841d98086025432990dc81b7022479a8e9f0d86036c7c084910e122f0c7ed84af027d036e03b80891e6a3b3406d819d04be07640368f870bae0e9c32e8f7902aa233c4aa931b07ce138212fc0db033a01dc0448f351d3e3b347788063029a234c46381551ef211cc20b84e081b7022479a8e9f1d9a036c7788063033e053446988c702aa3de420b809a81b701dc02180891e6a3b3406d93f71f0e01061f384170bae06dc98d8f7912ee0104aad408980ee3a7c7668df901123954021821d1e1e0ba44708c8f11aa097c7c0842b08363bc406d93f9025a3e1c20b8f530bae3de40dd80411f7110ae0ce81d10855106e98981a502323e1a17ac7411f21097e74f8077043a3c3c17488e7123a096433580891caa12446808f8704be1bf436d88f90c0a3bc212fc0891caa01dc10e8f0f1d3e0ba4473891d1a023e8c7c340899d3e016c03b8f91043a0e9c7878d11091e12447c0874109b901de74f8ecd1d0a08e411b80770112097c72a873f051254cc0ce8ef1262622dc469425f8472022406ec73f1f45022611c808901670674060408981123de47c38ecd0166395402d83f726d902ce11c80b303a203067fb8f9081673b347c38e8500723bc45a0931281133e1c11c80890166395420b83ea81673a140598ecc81133b347c385d71d0a00e411c8f530376030472a805b04be3aac17a808907ce03741a68f8e85eb3b347a981bb1d0a00e417a889084bf06ec01c812f1eb6446206ecf530072028456b88cd11423e4482690d881833b34024841727f24ce4778407782c23a7c74280a10d863e0424880771caa03047c38bcb11663de402480dd1ea606ec2168ef103a2094600e8b2481bb01246fc81e72c06007459281a51de2389420d93f6818301dc72a8e9f1d0a3e042488039014223e47788063085a097c0d080dd1ea6229c44d82511ef211440604251883a094203bce9f1f02124474280a10d86115c7c3845b0bd201dc1f383bd2bfe3bc40d1842c88b73a147c08f79090e426c2288fdb176101de7c08df90bd2116c0ce81a31de20ef403b445b9d3e12443618df9085a3bc40e9846900ed115e2eb85fd0e0a06f41fd877284a309447c8443f80c6097c87e442d80c6) (q (ReplayFast.packedGroup 6 0xdc1d3858d1d0a000c44e8c8f11aa224c00f80451d9a05240208e55019e103c74f8ef102de4c02020c27d1de2180c03b805900d202440c38e9f0082091479a4077a27606240ee8f531e6a552c4338054803f0e9c01b8f91033a010479a8239038606ac00f8e548083003c3a78f8c806f00dc0078f8d1f223e1c391860b003a37e41d3858d00820a4c42385a880831c8c5958b2920a6142c1738fc312c2265c38984b5098243945924037801e3e347c88f870c1600746fc819d20a60e9c2c680370fc219247a986bd0cf2020428f8317063a02ec8ce8b66806f414c391886f20ee17a4404401d9f22003c7c68037033a0e9c2c680412a060074144823880830e9c39587290472007447b40379f22003c7c680371e6a1cac0208449074e3a14001889d1132323c46a80451d9a003410d8ef11e1e56e474f814f05123db40ee824f12e23952022c039223101060078f8d1f2200dc79a872b08923e1c3058c91074e3b34742803903f900de7c8800f1f1a09ac01b8f870e460e9c2c683d704720a1ca81403784d600dc74f800f1f1a0f9411184491f2237e41d38e85047208d4001867d261622743f7901300a2052c8bd8e552a7a3de44d085f7069a141c1a88d65057e21a201bc26b0892003c7c683a71d0a08e4001889d11aa404c45c8ef10c2e1b4c72a953d1ef200763fc89a0801f003c01b8e55003a007e13e8ef0803b003c01b8e55003a007c10d81dd1e1e00ee1298b18803f00ec742801f1f02007479a8709048e09e447888ef11aa226c0a6800106dd00de01d8e85003e3e0400e800f00fa00bc0208ef1006e3cd438488cb04560f9c1f984490a223de201bc00f043600dc7874041808200ec742801d001e011479a821b038e0f448398f0f16324d4430d82571eda049c03b83910daa2cc203bc01f1f023f147c3801d001e1b0c59288b322420c42022c041003e3e0400e800f0d8609ac384808916324d845ae404180763a1400f8f81003a003c3618e9f0142124421f8ef10082395402d8d111e1e086c79a8709049a09e488281288083057402381cb04a100ee00f8f81003a003c11382211e6a3c3c384803b261a3a7a01dc00f009a00ec72a816f285d00ee00782271e6a08847878241003e3e04384801d0d8601da00fc03b1e6a020c7a9801d003e2c7c1cc8f6d029e010201ac2711631007e041803b1e6a003c361801f006a0734778824716a100d605d82cf17321d144318861172e2e6c5ce85470fb61694014947f16f5007e0418f53003e395401d8f35001e1b0c1cc8f6d010a0b3c0e68ef106d2234c44d8045006a3a12022c65b0089021601d8f351f22003c045873b039a3bc41238b5c806b020c7a9801f1caa00ec79a910702823de47558035025e0212045c03b1e6a020c7a983991eda007c72a801d001e3e1c0a78e9f01ae3de4126808b08e654749868f0e81173cd4742802f04f241c46874083803e395401d8f35001e1b0c04181e303920b3c778824706d24164476841e8107007458f830f00763cd425a8b29010215242cf896712520e7c1258b18803f003c041804722f600ec361800f011607941678f8701263bc479a801f1e1e19ac1f384170151022e0498ef1010601a401d8f35003e3c3c3358235001e011c36182ef01160f9c20b8f87059e02a67bc85d505b1020e01d801f1e1e003c0238f35003a3a7c05480831de2072c9fb843d07ce105c7c38f790baa4c6c4ba90330529020e74f8f0f0cd600743028c34803f00ec79a801d001e088474280931de2181404180b31d3e552c05088d31136007a059c0690311024e13e800e8107003c1108e850076020c469889b01263a7c050801e812700ec007808320b223b479a82471ea6011c00e86c300d2053c7b6839904ee0b3c0f2936281073cd43028f53003a219c98980559eda01160a78e9e80833a7c01ec24d163100ee007821b003a003c78780c103b607740ef81c71ea639547c38ef10272017c129933111b2236c44a8955007600f47bc85d507ee18c4b0787db08023aaa01ec01d001e01542fb90550752583c08a8eaa8077003c78780c103ba39540e38ef104a6007499888d306d6077c0ed866b089205942398e85014a081c01d814f01923a7a01dcf0f04a6007499888d7121a3d4c0078f6d1dfe0b4c15b82b51f1e3aac3ed812f0651007e00f800e806f007400782271f620294742401f817e000c01d844925de3de200ec01f1d3e007400782271d0a086c787803705d2239445080a1092202fc0008d10806f02cc7c0401d803e3a7c007803700823d4c00e8e5500b600fc11082bb1e1e0abc755815901520ba479f8031007900760078037009a3cd400f8e9f033a0574361827d01363bc40d58f8708463e0400e8c7e80833cd40ce81c1037e069c7c380451ca900de79a819d0082395401b8f530382069c7c38045a68a3bc201bc00f00823954023801f1d3e3a140ce82bb055e3aac79f80ed02b600dc01f80a11a1e227443c80590125010679a81bf038606a47a98f871de21844564819d0332054c00fc19d003e3954020839b1e6901060ce80e9003e39540078f87038a06c4778902127b20abc7878f6d06b63bfc12b8b4e807b0b5c470401f833a003c023942e801f3b34020801f001e067401e8e5500d201140608238808b06746fc808b1f0e06940dd812d1de100f60de81b50346) (ReplayFast.packedGroup 6 0xde7ca8ea31dee00d60318430806700d401b827f044608c4058803301f201140b8804b871e0aca022c6e300ee0e3c39186470e2d00ce01a803704fe08c402880770e8e01140588223033a20f437e800302e20e9c55c84d907ce00cc02a841700e2012c7658e8f08120182025c0791d3a012c72940798bba19942fe806112ea25dc4a988c70db24bfc21c40719d7a3ccc0eb8e4080ab0f9c11180030bf2015475e8f2f1e660554938806080ab199441e8071049a015476585fd187e0182038c0711d1d01deac4829680e34b9c74e4055a9b60934332883d118a233c4a989550db201842fd8df70b0a02b2019c3e7033a3e2479b8ecf0066562404884171d4200ac7bd874b02aa07544628ef320b2152a019cecf033a07cc72b88f5148a00cc75088cd112a4d02028c045006a09fc1188223006e067400186530c7e01441d38ab92c2601546fd8f831d9e3e4c7bd8147089e0fd45424055806a194c13f83a72c2600dc1188ab9044618fc0ce86fd000601540388df1015901c622782dc80ab199402a8ed11b1a3b2476385d9028e566c752840b130501562ee86931306323c53a81551d5237c40a34051860a441c26c8f391da63e547be844901dd01060208218808b09fc02288632c81011601b827f046200d41d38ab9075e05c40588223008a086440590af053a509c028852509e613c470085e7005616b4a1884d880a3202c01b827f046200d41d380c2808b19fc2e184ed015900de13f8035006e08c405886eb008a0864a1e867f2aee14b405640458dd625ba01bc03504fe088c01b8045013a0a846994045a912014413f804503e50146405838f258501160bb86eb0c8e01062dc8fe0806f09fc11895590b7a50f41c285b50dd603948be819b0dd60394566866304fe08c41bf8223091e00d40ce86fd000605c413a83af0fb20f3485784f30b86051c04a81f3006e010439d8f391f2a396402e8ef6808339447c18eed00ba3cc201bc037008a010416d82e6808b03ac75e404180ba09ea01bce571c6a38b47208e4f089e05b201ac27f0471007612380c4802b11ec1998e7d1dca392c7a88f4f0362114c591400f80d2567c07340058fea4ffa001cf91000a067400e86f1000a06747c8801d0006003c7c680151f0e414c01a8e55035206d40df8ef108523b3201acf8f0232026c95e8f8107ce3de44f585df05ce153427d825f1d0900760078f8d0e561c8c79a8f87002b070c0d581b71caa3bc413e8ecc800b000c7c8800f1f1a37e4040800501a205140a080cb1d56005474f8035003a3e0439484e1088e21ac43683e7015a390c41382e71f1e040427d8f79172a468c82a8e551d9a173c0704035801e3e34427884713a63db4159928f02c2096c4f7401d896a3a7c0078f8d1bf219e406580d11f2200741118f350e420acc01a86fd0e463e1c9588ef10c2e1bec01b82810e6a359441c85730f564bf42da83c2806f003c7c6861704461c847558df90cf2170417385c502463e3c01584fb00b201b403c83c11ef100d625a886b10da04fc1f683b307b64644256401d896a1cac435886d027e25941f68e430caa15541ed84272196415200ac00f1f1a37e40a2867900063e440a593b9108e00bc7c080151e6a1cac436813f0d761bca00ac00f1f1a3e44001802f1f0205146fc93b9108e02ec0a78f6d02960e647a98035002a1c8c7c340159bf23e44001814b001e3e340a293b9108e00bc7c0814f1eda02ec1cc8f53006a0504755826b003a39540188ac304220fec00a803710d21f443f1807104cd00de135800f1f1a37e4226882726163e3c78782310ba608ec31993011de1005613582230296053c0688df90fb2039405580151e1e08c411d888a806b21b409f83ed0fa2573a017c72924c1007611195e300d20784179823106b24c2a002c0031f22003c7c68e85003a00141118f35047208d413e867d1de200bc39487231f023e1c45280351ef23a7c8d185f700d22b0c98585890d563112017c01d1f22001411c827d1de2011c11a8f3504463a14001800f1f1a37e4017817303ca3e1c01a8e9f029e01a456180b526163114155844d0dde21aa01ac0a100c60914b0b88b8805f2c7c00fc035165500160078f8d0e5600140ee874e800b003c7c6932f1de23a1476680390512079c0f58f5302ce3e1c46285d720b20d7c00280a10826015200ece8500063e440078f8d1caa007476682390e56007c7c0813f07ce17844668318803f003c7c68f910e5600bc69184e11d3e0f9c42b401d9caa0204001801d1d56052409785891ea60b9c8d18f7909f60af47c7401d9d0a395401780031f22003c7c68df90286007444e865b017e3a7c052814f02964ee47878f6d108e0f2403a930b01763cd4402839910d621a47a987290e461f443f1842f04cd00760078f8d1bf2050c33c8e551d0a000c7c88893003a1cac0068ef1081e0f9c86c8036803b224c02880fd1caa3a140408f91001e3e3479a8235003a3e1c39185eb057619347a9801f039a3bc420783e709c200de09f8f80803f1c8c58f8b2916462cac09286f520c64f7200ec89311aa39547c8800f1f1a007458f8b29164615ec2a4859b12be40d49198b1b2c0a3bc430b930113a643bc379943d0dfd007630f815d1caa003c7c6817307520eacab281f71d3e185c8d7930b0552147a001cf91001e3e34224801d07ce))) (q (ReplayFast.packedGroup 6 0x254c4778b6f00e23ccc1f385fd020a136201ec03d1c8100ee430883d006e00e437e873b00763904728824d18fe2c64258815707c64d0a01dc6650162016c01d8c9302062c642088b1f165a2ca42c1824d04c2153c8e3403b836a06e40ab8f2727062b243dc947f004500e675e8e8f1d9e093458c817d02ae274c9c140378dfa52e43959609006e065c7478ecf06c2124403c8eb8806f00dc01c8e571c4e394433285fd06c2124471d86d7043a26343c68e22807306f434e88cf12aa00e47508e9b07f6018201cc1bd00b600e418d8f8280731a744678955131223144a981bd04d619942fe8c931a06018436c858307fa098458f91c7165100de2ee8e9d1f123dfc33283611e1a087474186df08a6529a01ac863000d0076019801d006e00d44318ef700724d1c1aa9525042500de430933b1dee1ee4036830c806b00cc01a806d00764cac01b4035806a007400a883d00063bdc75a8e9100863b7c0db8eef0e461cec0208ef318fe3bb2021cef70dfa52e439596091dde3bcc77685fd0cca0d842488edb0dae08744c6878d1cf500d600e8015006620f437e8003006a00e4395886110c6582401d8e911de63bb402c8361043a3b6a01dd34726921ee42d985bf0c3600ec66e856d0ae2010c712810905fa0b140378796808701b489d95ef053a423201dc06d06020bc417b82c3058a0264439879680733bdc997934700da0a2c1788d0a806b08e4021801d002a00cc02280371d2200d476f4037a68e0d54a3f8212806b2c6412682491de63dbc9a38355071a084a00ec015107a1bf40018039006e088c11c8231008602c401d804500a2000401a8dfb028a1c84424815280033a8474a86650c0a00741238000808b08e411880b10446005402580f8807700dc00a80331e723a8c1228b18806f05fc00a883d0dfa000c022803b1da63a8c01b8f8b0e5a180c7c28a711d1202340c1403b808a05fc00a8033107a1bf4001872b10c2218cb0480490c06014401d8ea11f0629c40bd821d26963c4201dc665006a3a6cb108e77043a00ec74940519d1e00d476740398072011403b872b008a01dc4318861002a20f437e80032c1201240d281971d1e3b3c1b087011d72087473c40499d3a3e247bf870106c23a0c10e8f0c808b005441e86fd00061cf439f87271f2a3a8c7c2870106c2024a01cc03900921c8c01c80490e7605fc00a883d0dfa000c02080511d7a305c79b8f310bba0114224844f257a3cba028c19f1d1e3b3c63f8ec88093507c79c4041802a00cc84b809a80734abc799819f1d9500560198015007205fc0248051047208c4119804102ad014600a8039009205fc019883d0dfa000c0418063091e017c4318ff70e7a014417f823700aa45f4199405f82fe3b4c7ca8bc900be2c2c4c78eaf191e25a2041c17f06a61cf41fc8ed2809305fc37580490e561c9c03bc6431da500e600a803300721bac9808ef70e56012611c958902ad00e600a8033007208e411882330082055cad9817c8073005401986fd000601247fb8051046e01540418eb51de63bb473d86650072114c5fc40518e7a578c0448352802b00cc37e800300a201dc00a80491fee1cf404295e301123ad47798eed1dde38d41fd81d681134d4483983bf259e15cc8be4085800608dc02a8059010745f49a840599d6a3bcc77680891cf5012677b963726a1005603b8051107a1bf40018049002a12d43a0873f032e3e5472c8f8b0cca291408188c5119e11244a9895500be08943c84015809201dc0288033107a1bf4001809510c61cf404880850cca01640628253002a065c7168ecb1d720fec10e8082802b19940628253002a38ec10e808a802b177433280c504a605fc522862702062314166844912a6017c04b8f0b043a005204bc4b7083102567698f951f0a3964332940b2c42024e789821d1d110216024807700a220f437e8003010a49d410e848f0122017c4c7898d11aa0dacac78f0b1d723c3420a8e3a81233b3c7c18f89082a395a042c04900ee014441e86fd000608dc622848f00f2021446289530116017c7c184151f11017e332805e8117395c7288e2301131994b1040858bba289497f8e2280f3065c7168ecf07063b2a024c07700a200cc00180690092065c7698ecf096a01e439e83e72bc63b2c041c79518b90126034807700a200cc37e800301061d041928f95046e3a243328c4525f213543db804905dd020e0348077006620f437e800301063e0c33286052bc608dc7408c45144a123c46289530dad020e03480332bc608dc6228079132615ac89d814880f3025c8b7820280ef014401980030dd61cac393872d26023b4c7c58f851dee105472c8063ab1201a4622823680bf181436b405590160e12020c223064a56249ce8747159a19140204051847208c401980032bc6014402a930100ed015602a93510e860e148be405580aa3bcc76f824b029e3ba2028c2390066578c11881fb107a000c0bf80630bba01dc1bf80511e6e390431382cd066611ec3f8405180a2395c1238b1880a31bf402f801d029e3dbc121805080ef08e401986eb01f2202c6998a4b0c764b1423d83a71bba24ba031c83d0dfa3b4c75e8e2d00be0074767884f1d8a090c58c401d8cca0072028c6fd00a101560ab86fd1dbe3ad471a8051a64e2912022c6650c0a1a4ca6786d880031b6400088b5131d) (q (ReplayFast.packedGroup 6 0x7e433a87ae81071a1441c40778b96110a038c3212839014638e805080df0de47324059831e0e440158237045e1a8496681d127e213842f78308802717c40098022809f0e4419685cc809315b440d402b80562df403787f7171e0d945d3807718061524ac685e50ec2012402c808519821014656404980de02145d38b8f00ee300ca91895d185e1fdc1b285490bca1d84ac68071009211dc65f8cad0b12045452e89d329d2052402787d880ef2c1c5c7837500de1fdc1b2808500b22e9c2be85492b1a471c2f285ff04da1d841908077080a2eaa03bc08500b22c6c2d18cd880e301bc0428ba7171e058c524958d151101be0428059075e2eb202cc059175100ae02c8077171e00ac1c7806e8057016403b8b8f0056202c037402b971e016403b802b00df345c03780711a3100ae02c8ba9171e00ac43d8baa80b32d4c5c78b07174e152402c811b0626297c8ff8923206a020c09a408b8f3e0e4a010c79f004101665b48059010b01dc5d74059974e2c1c2a480591f86548c94e912505ce2eb45d084c10ffe1a9c5d14059971e2d4c1388b0712ce24a402c837527160e8c5d68321179e2eaa03bc081171e022c5d3854900ee01c42878085141e2df41738a0d007e1ff41bb8fc30af2256c4ae860f121e32546178b692bce210437687a50f422eb41b294a12a1617643328b530c2a252c12088ff027656641a5408b971e02145d4827116a5021603b808517a22e3c04580910116300a048cba70a92011c656408b810a01dc5c7808b012201c45874091811602145d380770a1e30747e1895b192a2f44310408f874646a4837408da08e23f452a408b810a01dc5c78bd1174e023c5b44085810a2df45a98ba700ee143c3e68979175102260a08062810b2e3c5d3808516fa0ddc6d28bac810b2e3c5d38089182633e43fa857d2a4643244ad895d12ce333464a86351252021467b8699196502165d38c130a9232cc03b832d0a1e33d46098a99171e0df496d8ebf174631340b7865104fe0a448538299053e0212044cb8f06ca2eb2042c765047101de03b8b8e81072e8407e87ee80ef01dc5d5407986fa447c35982710a2e156c8e3407780f201dc040938d16a501e69e189cd174e570c2bd8e6b1f860b9c3fc8ba080ef2df40378ba880e32f440388a4b175d01c65d3807116d20dec3d38bad143e0202038c06f0b1e56fc5d5406f80de2e9c0158baf0102163c5a9837d00e101be0158ba70a8e2eb45d78b530f3a0df44a4402b88822eb43de8441174e00ac03786eb1fc214a43cc8b692946257c4ab83150322485c3b095d905cd01c63ce94b1128a554a037c5c7291221ba036d3cb0626046c3f2406587221fdc1b283752b8e3cb448f892105124b344748c2f1ed631b413440638b1a0cb428783c709f21e8c40b8787035e50f4ad883cf070a1a1c7e990cb0a4e4692030c0d11301016e3b4806080572e9c024802b22862eba015c04900c6016c40987bd10d22ebc1b8837706f60df402f87610b120454aec8a5d029214a4295804f08fe054c8bd88df203a32cca5d925f005632b4a3183dc80c71da45d78061a286017e2a3857d0f060e5448c405b9a2630743ce8a1f06fa32fa024c04916d2016402d8ba6800f21bc003405b8102151c19a832106da17fa02cd08b16f9015622a917d10de228c028c72b002901265d394a30322259c3b087691252437c5be82e710160e3c276858929d64fb2023c313129d011629d8236808709c48e840419a6618ec0ca403d9af21b9c37185c48077227405f40399a660a84ae08209071e202c276858901f6467c40d82810fb21d2201bc685047100d615c850880671e7c051401d8e8208c200ac01502de000200ac001002a218c79c803310c63ce4373815d006e3e2c2f5864f112e026c79c80391cb2227c0df8f54802b1bac00a80352602007401cc0390076070c10b403b807606a477b87231ddd00ee72c87231ca500e679c8edf1c821c8c5fe4035802a000401a88610e461ca4423884f00723ccc01d8edf03623904023960302a500ee37380391e5a3ccc74a86d32656064c00d803b055e095477d835d0df100e601c803b04da2e744e980de807705745af862916a608040a982b30a5614d4acf842e80733a747b5824916be2d4418f8bff13a60cca01ac0150dd61b9c0008f391d4600d401b8f8b0e4a3e145af8b5116b62d5c18f84b91eaa01945aa4037838606ac72c86d31ded005600a8f39006700cc7518b19006b091411f8ef71e2619841f4932a80673ce4375800101b24c0400e8ef71cb2053c37586c302ba1e247b985eb0bee090c7c58f7d187630f42c38106802b1b8c00088610e46211c4278015260200cc10a95c116322c7c5968b29165e2c742a3837501020c842ff4033846a556458f8b2d16320d7415b863b0aca4b141bc8b1a803b01a4ac48c450469005658f8b1913a611ec1998b1b06f23d2a000c83d000600cc00a801d006a001c43080370472000406880448003000c41e8033002a007401a800710c200dc37e803900763a5471381b500023a4458c896f13a6063201dc033002a007401a800710c2000c41e8037007200ec72b8f3700b606d458c8411163e2cb45948b2f04920c846a195228077000c0198015003a00d40038861107a00dc01c85dd047208c437e866500761d1c0be803d25fe040c46288c70892) (ReplayFast.packedGroup 6 0x2d840098be500f62e2c02e8bdd23e62734735850f05ce3f0c5eb407b97a22ddc02e8bdd00262f9428782e726ce2f5a02ec08117ae004c5f28b9d0a1e0b9c7e189671252017459780759d7e2d8202ec05d16ee143c1738bd700ea53a47e1895d0c6a15e42a48a390ca209fc0b781f11526429c03082f7107e424a03ac05d17a22dda02ecbd700262f945ce805d165e02042a4804704da2d8202ec19d00262f943d38b9d06f62f5c37e85950a1e0b9c272853d1f86256c4af8901192a40d4640884501021fec189811b008e48cc09b95490a46040446583d500b9004e040801316ee2e745b0837917ae16442a48313023601d44ad895f12ce24044ab9035125248cc09b91ff267e2954018807d17ba2cbc135807b05ce13940b780b1003212048168db722121dac09040b1866254a203dc4f500f60246287801880f715248168db70b4201c203acbd70a92166c2bb857b177608a45eb8fc309990106833912480271ee451c8b9d024e0e4404080750032010419094e921160caca31801317161eec33a8b6106ea3d74048886e80eb28e40278bdd07222f5c4e980d90102049c3dc8b9d16c24f7c03d832f201e4b143dd817f00ea2e2c1ba80b1178e038c05980bf15220f6c01540b3973a2e2c1ba8a3912b623a413486c323d2237408e858481631304366912511d609a2011c023041a556203ac0d90f7251fca1c86c303f601d413288eb017d01ee5ce8a39009e4f7c5b08081165e0a2418e807b06ea422c5c5407b87220cb47944041965e01045b08bd70f722e74040807b2a2901063de8b9d16c20dd40208b8a80f7153c51c8923124e420c735802b1f86166c89282e70af612d43568bba80e70df45b0406fa9e60b9a00cc07317b62f545198b9b0102152403d8be300de2f842c780b317120ddc3fe80b11036166c307895b12ce2dd464a892929d2418c4218b5f0d861b5475f8bc5165a1f6413f85b502de0cac1489165212e1fac14c873b003102ce0378be100f62f8c5ea8b9b010253cc0b582e707022dd2037c07b17c62f545cd80810a9201bc1b295230fea2e244ad8967192a24a45af8c811d7e0df45ba8b2d12921e6426d407b97aa2e6c040854900de01cc5ed83af17c20d94a918b8912be259c1c795c11a66202c84590351252082c1518b5f251e2dd452a8313023609ac98f813700fa0d8a037c08100e62f6c0378be1075e2f8c03d8b890ffa2e6c1bb8bd50a9202c42cd895b192a210c8e3826b0b1e206c6308b7529d20ec45198b5f263e05bc96d8213072e2f1412688030d021f646b6857481632f542bc857b05ce1fe45dc407b97aa01cc5ed806f17c20ebc5f18b9b18c202da037c07317b62e6c409806f16ea020403d8b8901620e2c4348be327523dca03dc7f710262f545cd85492a4653dc4ad8685192a01ec4348be306ee210c6d293ad074101ee5ea952312ce24a40398bdb00022e6c5af93b1016501be5cd8bd500f62f8c5af80f1094a01ba03dcc6100f502c62e3805128fd01ce5ea80810dfa02d40398b8922e62d7c05880b782d62dd2058c5491736295452f8923177240d4b0f87ee80e71bf403980b50ffe2f540408b9b066a02dc5ba885b016102de37e8073016a1ffc2c78b9b17aa049c3dc92bf0722274c36180d922e62d7c98a80b7017e256c4b388e9125209a4a9083a2817f2a447e1802b10e60b9a05acbd501021bf40398b9b10de2f8405a95230b8e259c5c4892927162d7a059c16f165901ce040886d016a01cc05980c106e202fa060c07301662f542a480c117c502ce5ed8bd517c603640598bc510da02d42a48a3317360c3c18e8b2d29d22d7c07180e50fb223740ba82c301a60a6c5dc8763171102fe5cd8bd50a9202fc2e38be316be0df406040b38982125c05940c197b603045cd40bf97362f542a48bdb171202fc5f18377018345cc5af808f8d96023a05fcb891736509422a930b0ffe2f841b28dad1eaa0d245dc82b10fdd02d60408b9b17aa2dd405a80bf171256345f0858f054e0b9c1c08be321fe44343ff84251b2102fe5ba80b501022e6c1898bd50a922f6c05f8be322f2478c3cc828d07262d7a05ac08117362dd41898bd50a922f6c05a8b89071e2f8c05fd173129d02d61b88b9b062615242ff8be1054e02c61738fc312ce24a405a407397b62f5404080b112ce24a45cd807316ea02d68ff8b5e80e702045ed8bd50162259c494807321262e6c1b89173074502c62a48a91224a4a7401584c117723f745e2407381022f5403980b10167256c89240b1973602041898b7517b632544e990ef17c611f45c4407397aa2f6c26084c700e613245e28fdd005501ce02c8321177101664448b9080370674aba826f05a900460af8011003601cc15940098f62049c18387bd038e0ae43f48fd30a4a07440e98127060e03dc146818f059a00ac0ce815f10d620f40a9814325f640fc08887d9053e137c350851f00b2401c92285cf00120e740588395064e2424485891b118e0e240b483391d7502c64548f60807b193c4318d790f5a1554b15803d0f1606b42de87b2815b22147ee84b2815714f489740a9a46200aa052c16f06560b2a051c5c5017102861c58e368137204c94686c3094502667288e5d066e002204bc4810eaa44d4275409582de07e2049d2c5055e0a12048c27f02de1d9411840858722049c13f832b02de)))) (q (q (ReplayFast.packedGroup 6 0x49c196804f03fe46145cc801100ba2e4c25d84bf172200ac3f78555057202e47a49342801336ac02f4007801e000c0098081024e001c3d8832d17a2143c02382e7009203f40a0814313561d84026839113a6008c0279185258a0ad4117823705124b347a48008809b143c173801301fa26ac3b38761065a1ec4a91896712522574617863512b632542a4803f009a4ec402889fd171a2c743fa800506fa1acc4a4884305f61e94368802b246236ba028c0130afa143c17384ff076a0dd4a7b91c70d0a09ac11a8239287a05bc2458b311b762c8c4dc80a8809b15242be8b4f16c653dc08b83770d0a0c748e38b1904d6241a024cbd1065a548c4b3892912ba30bc4ad8c95121e15242be804d00a21fd4a7f8761058e0a3402a8b4f0092045c1bb834f06961bf418e91c7108604f497640558a924ec41be91c710860904052834b163901465c68b6324ee4ec43b080a51661013609387b1008e2f44a9189671252257461785490afa013c02493b1009a49dcae38761014a2caa026c391065a4b1400881270cea1ec4023804f13a62f445c38b1d04e21eec08e85850a3e45f43618fcb00d647845bf4049969e2d743b887ef16a9001ea74800f0006004c040952312ce24a42a4801906420e7c03a837121260124028805f00aa1fcca2b93ff0d0a001c0008093009a1dd202fc67b17190146845849d16c64ec4598404980320c84009952312ba30bc41e837729fe0df449888690ec22d3c1738f5505361fbc024400f8006004c0408365001e2d3c1c58bd121160a6c00c8b6322860c8402d805f00ea0b9c3b087ef2112012654382c8801f004c00180510102548c4b0899712b624fc4748e6b29d2019400c832100ea003c24e90ef0716422c050829b1c8a2cc4434856d28ae578c40d8557043a1dd438d400f8026020400195231cd6256c474893f12c2265c028806500320c8403a94e906ca259c494895f12ae15244ff8b8d13a601cc00786eb0fb201248be400f8fde2dfc4e980d9072227fca748b81001e0044030945722fa1b0c2c3407581fa045438f400f9702274c06c83910f72008c04092c52612024c19587ef163a003c5bf95152236161c28e825704ba245c9ea81bd1d6501ce4e9801306ca27fca748b8710de4afc13884550d8615b4035881b16fe1f643f78af726110196a74801306ca049c01f87b1065a2f44287804713fa2e34173839113a6008c0279185258a03645c3828d02fe0044138805d1702039c26085ab0d9a4b5c021809f093209942b0843b0d162064102851d0c0213a44b9405d80c2038c3ec88dd02f21ad43f793f3046d01461b280812a46259c494895d0c6a256c64a81270fea0df4277869910824b6c75f80190f320cb4a748bd10a1e011c5c38b81163a0b9c13a865104fe05bc5bf8a930cbe0184015883f0d2d000e0408b9716b6000c5c2838b21162f440508bd9003221a43f9837d0642453c7ae89cf065624a459493e92161000e5ad8b9700261fdc1b2800300a2274c5ec86b317a6017429986c30daa183202ecb5b172e1acc0398bd280a301440018b9700260d945ad8375144e03640a783a100ba2f64435806500e7244c9f44065972e14cc36a8275178101763d8836506ea1fdc093804f17a63e84ae38f2d123e0a24487832f06160c1c0bf828d00ca15741a7405180062e5c0098b5b0102006419095d5124230bca55808680072e5c009836516b60dd43fb8335144e02045da85830c822f4c0018bd90722274c02787b900463dcc00c80551e0e0144190856d1ede57541298241124253a440d8ee91e5a30bc3ec88f52c12208c73f84531ed1000e3fb8b9716b60dd41b28bb50c82020409392670032000c039802b00ba1ddc296856f1c02417c2568bc080e71ec43fb8b9716b60dd41b2864117a6160c34b8bc10daa4b6c29989c727d230bc19789b880bb2e5c1b287f716b60dd4040926700321ec45da864117a6289c01587771782017429c91bd07c601d417383b700e60cb4a748f4d00c20c74594865104fe05bc051869b047101d65cb808124ce0242039c4f52396411405c405d80560d943fb837524ce006419a85270aa60b9c1db832d00ba01cc03a84032396589c16540759efa3c24a1e944c80e7096411f853280bb154c7518e990fae1ad41e540038f622f4c5da8b9706ca2d6c1ba87f7066a289c040812701b2053c1d08def00ba00ac3bb8bc101c6039400187e30fae3d2c18e8b2911ba0292001c14f1bde03641d0826721663dbc7b4807300061cdc7ff8f2d04823c1a039c44f08a63d9c73f850d237101762aa90d50a722f041e986d5086a4192023c32d279d004e03a82e717ae02040098be500e62ddc5ce8047003201742b18331165d01d6023809080e7011c00c832d00b9011e5eb80810a9e1ef402e830f00262f945ce886900e62ddc1bd804715ea302413580d52a86187c3b082e7224a162408a84b50e220524a10874d17b901ce0098be5173a020402e832b165e01cc1738fc312ce24a403a407380ba0cac597801317ca02042a7830f022a01cc57a8c090c521d84812802a80e7004c5f28073173901760098be500ba00643ce8b9d16c20df403d8bdd17ae21a4a5894cb01020c849ea83a31eba053c74b823f049a4ac478294991eca3b9c4e693071cd609d439892a080f7017400c801317ca2e749c6808080bb) (q (ReplayFast.packedGroup 6 0x1fbc02c8001172e000c16680130052015c5cd850f05ce47ec4b0899712ba30bc49e895f0102046c0088005020203fc2728549173215f42c88a05007e2e44346800f16f61fdc36087570ece13ec22e8459014e10dc08f803a801f02ec3d68a0700522e645cb838f1a66202cae091c501360a8c33e826b251e006c35c8b1e800b2e5c04085490a1e0b9c0148b990afa00140698b91253a25744af8635206a14043b092570d69001605d87ad140e00a4007888300b2221425980ad000a4784254855509e61f4a007c50f05ce02ec5cb80810f5a15f48fd80ab12ba18d428087610fde003c456830f021e0be458f40118176281c5cb82cd0102152408d850f05ce1eb40148b990afa037c07e8111021600148fd895d12be258431a9035132e140440c876100222dec1c78d33101657048e28feb27320ac433e86c3026a04cc38a810f00fa09ac0f78b1e80230b3428782e701fa02ec5038b97010215f40148111021600148fd895d0c6a14043b0876712be40d4617895b127e02ac272854902362e642c88a05007e0cd43fb80f50d82003c187810f163e577c0b7802b115a4ad41dc858d09e2201c2ba80c7086604cc5c9858b00fe41b49dd813d0d8d003e5cb82e723f6257c81a80810a9204d2002c059110a1f6405640018026000c0028001001e00445c284cd06ca0dcc07e934f010100465c2808106ca0dcc16683130236004400c879f210a24ac48f876112020b8c146868e80230d94513801110c63d54198803d28d900461b28bd3212a49543f78bb4801f001400895c1071e0d0400784a30d8600045e9800301020c4c0fd8d33051a004c1518b5b1f420de4aa38393123e24943cf88e9132e1fbc00c8263176a06043468b290e2a04742e587ca802300040078bd30006020418980fd022a0b9c2a1909f16b5003e0028a4b0032000c3cf8081062634cc14680010026003c1739217135a24040388b5a801f0e3c1a08010800300140018013010200041c78341001e292c00c91fd05ce004600894ec801f00140008341071e004c0018081126e03f400782e70b1205242878010801f001400095c1071e128c33e8341101634cc00980812a46259c4948003059a47f400c800f05464a3c5ae8a5504d61ae416a400f926e03f48fe80190fde548c189811b0a92257c81a813700fa25844cb8967125247fc5aa86c31b5201ac30f826b04e62c6419880948003020400180132a46259c494958d000a00045c38007a3fe2d3a000c0810626046c2a4952312be40d409b807d12ce24a44ab895d127a24dc07e958d000e00648fe8fc71b6e0b9c2c48149017a1fbc3b0902500562dfca0b91c3000220649f04007859a4aac5a783a3267e09ac58e816f01610016040800300260c4c08d800516c60de45ec85492a46256c4af89671202255c81a8929026e0e8caa3933f00fa09ac5ef8b3102de025c0588018800b004c00187f5279601b486489c9051a255c00282e7059a143c08a801922061a3a002c31302360dec9e589c9120a55240bf903504d61e9c50f85430a8204dc00c807d03522ca40b791da80070014040850f05ce150c0098581000627dc5b38b711f8625744b386351252001c00a8b4d003a292c5bc93911d7e2c6c198865102de09fc007855915261d841508061006e1e0200ecb67169a2dc47e18961132e256c64a89f716e64a8c34c8b79071e34cc405809b054220ec5b587ef01fa04444d5804b0fb220645b684c1008500560038003002600140408b6716e2143c1738fc312ce24a400a8b73291a2c6c1988961132e257431a85430b0227dc0b78559169a4a8c1518079238e2de41b8880b2b82026c41d928f04162dac3f78623022223740fa8069009500565b3850f05ce3f0c4b389290102292c5bc801516363afc5a640158a1e0b9c7e1895d185e292c5bc88750ec2003e32883310d6a05bc414827f0a6d001e0018b6700262dc4002850f05ce3f0c4af893b12b6325404085430b021ef44fa803f16ca0d94a7b85a50bb21d843b3800716e6003c5bc9335098a045c8e389490cca0c3c18e87990a3a1e94876914112da00ac4c185452b39003e28782e70102001c5b98b670a860d942d287611f86259c49485a3169a4ec458d400796ce0d947e189671252571c5a64005800627dc5b380130032001c5b894a312ba257c4b38c2f12ae24a4040832100ea0e7c1d28371001e0b9c2c48149000a00449554005802600645b894a312ce24a45b38321074a09ac4af895712b632542a38b7910d248d4002915b27aa1a1438686c30c3e5052008c4ed101657048578681002214a43c785b88023202c8e2917928f20a04497400f84d62d9c3b4805b2956485c40f87c516f22d943cc86850e1a471400a8b72800f000c5b3801306ca2d945a6801913ee2dc42be94a312b6257c64a895709de2de41c78081064201d43f78b6b00720b9c3b492170f3247148bc86c3050202bc5b640038102049c00980030afa152400380bb140e0e444e987b9292e256c4ae94e92116008c5bd800f00320a0c0088589022a052480e809d022600ac45e8085163d004600987f7185e15f42c882e709ca42e423b91370ed203f440e87ef0d0a2e44227844b27d60d0c19d83451e323c6c77e8f15056e0072007c0070176422c1c889d30f72008ca74808100061524009949712b624fc06c8b51140e) (ReplayFast.packedGroup 6 0xc26e83ed0026003c00c82830642001c3ff801d002a213c1c8802100822f4c5da8b7117821b3442d8f1f05ce0cfc1a283470b26240c0384021801e00640008009001a218414183210a9e2d340108b5a802b39b400a401d800200240068861000613741f68013001e0064141854f000e0dd419d833d06722d545ad8b571b6246ea00ac2891daa3d6478a802d03ce073c19f8f9d01323be47a185d70c061d7415682cd16b1004e009943d002a002400087ff0b1e50f42ba84f10a62413c001800d10c2003c415869f0b4e3ffc10c947b13a6054c04f9245109e4ad44b592210666381c6c78d5b033a0d9a00ac00900021ffc2c785750a5e000c0068861001e03e4932814f12d648847078e111b8e35c4381824d16b9004e00480010ffe50f482782e70006003c00c800d10c20a0c190821d043e51ec0d780fd0ec226ac5da857f117631ea001c00f00320004004800d10c20a0c190854f000e1ffc3f784f90a1203f43b080130f46000c135943d209e03cc17383b51356140c5ad894d06ea4262009c00100121ffc0128508801b00040048425075e163c3ff88350efe0034a0885ed08aa004403b80010b1e002421287ff08aa0ebca08869f000e0fb426e92511c2a0ab4a2c8f208023289c4fb8a2d13de297c50a400d800200240078019140e1a2414140078002002400395db0031001e4ff800900022e143448b87000e3f0c548801d05cd001e0038b65001200044ff8689170e2dec04083210ffe00445a7827113a645f498587a30126185c2dd800d1b8216a2008c961132e002400089ff170a1a245c38b7f098e001c5b2808116f60c843ff858f0722049c4e9917d08aa00bc3618d8b297a378c1958b1c800f002400089ff0d122e1c5bd8081170a0c843cf9051005645241738fc312ce24a4003400f8002576c004c00f0022004c00c850f05ce00043c38331001200544a18bd300460bec015816f10221ad407e814116b6018c8f98a651769008e05d800f00121ff400a8b711902272481a801100260064000850f05ce0cc43c388110d06020407e8c1f2465005600780bb00120ddc3fe8001002600643c3801106621af428782e70a7a15e47e1860f12b6257464a863510821e6417c802b002a05bc95a865f06462daa00ac001002600643c380110662003c00487fd01760ddc28782e71f86256c64a88410f320be4015895d0c6a250c00a816f10221ad432f8089176d00563fe83770032143c1738fc312b6325442087a10f4a579c4ae86350af214f419880010f0e204c01f91f30d8a204407e89ab09fe177c3b7899f13da16c2004c00f0026006428782e7170a02ec0088fc312c2265c4ad8c950002250c5c387870b1e02041c08b6505f600245a7802b04e21b2c26488430e2a1fcc04140138022003c05d80010026151c011802905ce45243fc885b002a00ac5bf87f316ca15ec30440298046004c05d800f0022020419089ff0a8e1e743de80010b1e0e047e18b6512b6257c8318c9512ae00245a7884110421f1c9c687f317021d845c382910219008e00780bb06ee45444e68e6b002600047e1802305ce0ec442a4023802205bc00780bb06ee45444e68e6b002600047e195552b860b9c25a857b022a21548a490870ff24244a3d827f072e149c25e857301961be42554013801e02ec5c280812bd6004c05d800107623e82009c011001e2e1405d8377010205bc3ce95eb04d645444e489572aa61d84000858f035e08e4118857101961d42008c01305ce02040088019001e02ec0008023170a2c7408a914928f600ac45e857b074e2dfa011c3210a9e00043fe837722a242ec4e480232aaa45243fc802b2106080a011c001165218a400ed1490055004e0088019001e02ec040801306ee4544af589cd1cd63f0c9f44013817602040078b85163a3f0c4b389291d7e2d3a008c0010102004400780bb00262dc45c287fd21921f341ec4013802202ec00081250102143c1739335001e3f0c4b3892907461f341c08cb116350046000832d041e143c173800f017602040088bd316ba2cac7e18d411d7d004605d80090a86003c008801316b62c646238fc2802702ec8f989cd139e39ac4948fc31d7e2ca2008c0bb0012003c5c28b1d169e09cc18e808e801f003c05d8bd901021524000850f0f0e0b9c2bc8fc312ba257c31a903500222cc41988943102203f491984ff16f20ed417d802b24622ef41d3881680232f64007850f05ce3f0c4b38929010202ec18e8b630012531a007c0810002006400782e700262cc48a4802b2106248c00840138026003c1738015800204543c980a48027003c1738081017600641908bd900024cd45bc9235023645240158793022a1fe43478bbd051a38a48cc400f810202ec00c832117b215e47e1895b12be24044ab800f266a2de491a811b20720c0c7e382e301fa0ccc3b0828d02de0b22007c08101762f647e1896712520c8451f800129d2003c0158013065600241d1816f04d64dac5ef86530fd62a4c030401397b23f0c4b389291662004605d8b6300125452007c0bb1f86257c4ab832121062cc4008922b0f8a03f4007401181763f0c4af9083166240d44ab8579064215240028131026e03f428c800f8ec20292002c4e50a9216441fb83ef07f621c409593c480070e9c27c82388003004c00182cd000200a402b8b9b0022))) (q (ReplayFast.packedGroup 5 0x422083e7100a0b7c2c7800d05ce002c7e18b7316d6256c86b893f169a206c41d804b01b21f6425d8b6c801b000ca7980008017046c3cf85910642153c173873309ca3f0c443903912b6257c01889010fbe255c03882e500ce504c4b881b11101002619080031a660a34000844117a605ac016400789861b3c1db87610d7d000e0408007000200243ff858f001a2184001801102ba004c00a800b001e15d40bc8721088a0fb426e8016802b004400180010012003443087ff257654740d782c128f5003e0098011001e005400f801b02de004200dc00f00320004004800d10c20a0c009800325560044190828912ca006c0108025030200cc76e828f0039007e00480010ffe163c003800d10c2000c0088013001615d4007801905060c8400b84e109ba127c0a992ab109a103400a816f003a010400d801e803b0004004800d10c20a24009800f00322f4c5ad8b7105c22ca200bc0010012003443080110026003c00c82830642005c00a8f4e802f004c008800f00320004004800d10c20a0c19080070ffe005c00a8f3d056a51ec11682b7035d005e19f8f03002b05bc199400b8016005c949813f09c2374c19f8df48027004400180010012003443080070ffe163c1c8812713a645f46c5930b005e002c09f8e048023000c00080090ffe163c0098015002200741c8812722fa008c6c586ef01a213c4022401d801e00640008009001a2184141801d04d6000c190854f25560084012879f00662f4c7fe83a307261d84491828d206a303c347402596e62dac5b884c70081008e1c889d322fa1f642798d8a803b0004009822f04621a7c0088015000600243ff858f019603443588025096a00740118959056500960008013045e08c434f8009001e006400688610506001c35880110b72034406587211056005400183210ffe163c0128371109e0e4400e84e110b6053c0a0922117e60b242b7843306660a3420690d5084207cc0bf802917a600b65ad808b16e100a6892873312b62574480893d0902203c5b540258b72008c159885d005e3812008c003001e00640008009001a218414181630021008e39085b91b16217200ec013045e003c00c800100120034430828301a208c441580150006213c1c88011003a0504347401d8002053c8b284b1054a0f8429d40158026000c0008009001a218400387ff0b1e0fb426e8015045e08c434f83c5002e37d4702833f07224a4c6e94015800200240068861000613741f68013001e006414183210ffe163c144819d002a3c2c7648f4f005a079c0e78f7f1ca23bb434e8603269a231474d81e91f0637d49dc401580020024006886104d6) (q (ReplayFast.packedGroup 4 0x1e00680050032000400180091f8625844cb800b000e2dac26395db10b22de43428b4d25464902006c0050032000400180091f86259c494800b001a02048ff904316c5003600483810101002e00280190002163c00195bf0012410c5ef808117a2014c5b9838105cd002600280190002163c00195bf17a6001400c80010b1e000cadf904317b202045ad8fa1011a05ac5b840078002001400c86770005001604080030002002c015800d08820a0c00483210a9e000c000816b29e6001c17385210a3a1e7c7e1888716e6257c00284c912ae24ec91583ff09f643e2006c02b0006000405d816b246a001c5ec8b71001a1bf47d089c4801b0004001816b0056001c5b8837b023653cc17384e50642153c5e9800d0ec247bc1769213135a240464a906d2a9232040139498801b00044998002800f000400194f305ce1394190854f0b2241442bc8fc312b625744af893d12ae40d4aa987c922121d840028b730262533407e800716d5002e040800b001e1d8405d832107ce153c001800122920032007c00b0f7a0004001901f1aca0ec4436400d82d60b9c91a87c7135a26d44808c951cd6062c7e18bd916e20deca4c923305da484c240810107bd002e0008003100a34cc00580350fdd002e040800100061104141908b0012000c699828d071e) (ReplayFast.packedGroup 0 0x50032000c00095db0175000e000800300de001c000816b0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42034 : (runProg 6 (evenMask 217) (s42034,get4 s42034 0) p42034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 39] [40] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h78 h79 h80 h87 h90 h94
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u76 := (R u80 (R u79 (R u78 Z804 78) 79) 80)
  have u72 := (R u80 (R u79 (R u78 Z805 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s42034 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3137 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1064 u22 22),(R (R Z4007 u8 8) u72 72),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1859,(R (R Z4967 u76 76) u87 87),Z1859,Z1859⟩,⟨(R u49 Z2578 49),(R (R Z6598 u64 64) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z156,Z3326,Z156,Z156⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),(R Z4412 u87 87),(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨Z1989,(R (R Z5444 u22 22) u96 96),Z1989,Z1989⟩,⟨(R u113 Z2726 113),(R Z7003 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z474,Z3572,Z474,Z474⟩,⟨Z1403,(R (R (R Z4739 u8 8) u72 72) u76 76),Z1403,Z1403⟩,⟨Z2178,(R Z5757 u96 96),Z2178,Z2178⟩,⟨Z2843,(R Z7588 u94 94),Z2843,Z2843⟩⟩,⟨⟨Z941,Z3811,Z941,Z941⟩,⟨Z1585,(R (R Z4852 u8 8) u72 72),Z1585,Z1585⟩,⟨(R u45 Z2335 45),(R Z6198 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u90 Z2982 90),(R Z7783 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3181 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1127,(R (R Z4026 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1881,(R (R Z5031 u76 76) u112 112),Z1881,Z1881⟩,⟨Z2634,(R Z6710 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z195 1),Z3378,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1286 90),(R Z4536 u112 112),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2029,(R Z5495 u22 22),Z2029,Z2029⟩,⟨Z2770,(R Z7142 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z3615,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1432,(R (R Z4790 u8 8) u72 72),Z1432,Z1432⟩,⟨(R u43 Z2224 43),(R Z5855 u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2870,(R Z7622 u64 64),Z2870,Z2870⟩⟩,⟨⟨Z991,Z3843,Z991,Z991⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z4868 u8 8) u72 72),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z6386,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u43 Z3011 43),Z7819,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3234 u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1152,(R (R Z4047 u8 8) u72 72),Z1152,Z1152⟩,⟨(R u109 Z1925 109),(R Z5339 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2664,(R Z6820 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3439,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u90 Z1353 90),Z4608,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2057,(R Z5556 u87 87),Z2057,Z2057⟩,⟨Z2786,(R Z7433 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3683,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1472,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1472,Z1472⟩,⟨(R u43 Z2245 43),Z6006,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2886,(R (R Z7704 u64 64) u94 94),Z2886,Z2886⟩⟩,⟨⟨Z1007,Z3878,Z1007,Z1007⟩,⟨Z1768,(R (R (R Z4884 u8 8) u72 72) u112 112),Z1768,Z1768⟩,⟨(R u113 Z2513 113),Z6454,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3067⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3292,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1168,Z4308,Z1168,Z1168⟩,⟨Z1968,(R Z5381 u96 96),Z1968,Z1968⟩,⟨Z2680,Z6863,Z2680,Z2680⟩⟩,⟨⟨(R Z326 u15 15),Z3521,(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1382,Z4692,Z1382,Z1382⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z5699 u112 112),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2813,Z7504,Z2813,Z2813⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3761,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1517 u77 77) u94 94),(R (R (R Z4824 u8 8) u72 72) u87 87),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u45 Z2309 45),Z6094,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2946,Z7754,Z2946,Z2946⟩⟩,⟨⟨Z1029,(R (R Z3987 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u107 Z1827 107),(R (R Z4901 u8 8) u72 72),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),Z6542,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 Z3145 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1076,(R (R (R Z4011 u8 8) u72 72) u96 96),Z1076,Z1076⟩,⟨Z1866,(R (R Z4992 u76 76) u96 96),Z1866,Z1866⟩,⟨(R u49 Z2591 49),Z6634,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3333,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),Z4478,(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨Z1993,(R Z5458 u22 22),Z1993,Z1993⟩,⟨Z2737,(R (R Z7008 u64 64) u94 94),Z2737,Z2737⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3581,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1410,(R (R (R Z4743 u8 8) u72 72) u76 76),Z1410,Z1410⟩,⟨Z2201,(R Z5766 u96 96),Z2201,Z2201⟩,⟨Z2850,(R Z7598 u94 94),Z2850,Z2850⟩⟩,⟨⟨Z960,Z3817,Z960,Z960⟩,⟨(R Z1595 u15 15),(R (R Z4856 u8 8) u72 72),(R Z1595 u15 15),(R Z1595 u15 15)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6226,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z2986,(R Z7788 u94 94),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3189,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,(R (R (R Z4031 u8 8) u72 72) u112 112),Z1134,Z1134⟩,⟨Z1885,(R (R Z5048 u76 76) u112 112),Z1885,Z1885⟩,⟨Z2648,Z6742,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z206 1),Z3388,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1293,(R Z4560 u96 96),Z1293,Z1293⟩,⟨Z2041,(R Z5503 u22 22),Z2041,Z2041⟩,⟨Z2774,(R Z7258 u94 94),Z2774,Z2774⟩⟩,⟨⟨(R u107 Z558 107),Z3619,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1437 u26 26),(R (R (R Z4794 u8 8) u72 72) u112 112),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2229 107),(R Z5867 u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2874,Z7644,Z2874,Z2874⟩⟩,⟨⟨Z995,Z3849,Z995,Z995⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z4872 u8 8) u72 72),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),Z6410,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u43 Z3019 43),(R Z7832 u64 64),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3241,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1156,(R Z4086 u76 76),Z1156,Z1156⟩,⟨Z1943,Z5360,Z1943,Z1943⟩,⟨Z2668,Z6833,Z2668,Z2668⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3491,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R (R u90 Z1358 90) u94 94),Z4624,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2066,(R (R Z5580 u87 87) u112 112),Z2066,Z2066⟩,⟨Z2795,(R Z7455 u94 94),Z2795,Z2795⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),Z3708,(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨Z1477,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1477,Z1477⟩,⟨(R u43 Z2249 43),(R Z6026 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2890,(R Z7726 u64 64),Z2890,Z2890⟩⟩,⟨⟨Z1017,Z3883,Z1017,Z1017⟩,⟨Z1778,(R (R (R Z4889 u8 8) u72 72) u112 112),Z1778,Z1778⟩,⟨(R u113 Z2518 113),Z6478,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3313 u96 96) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1173,(R Z4338 u22 22),Z1173,Z1173⟩,⟨Z1975,Z5399,Z1975,Z1975⟩,⟨(R u49 Z2688 49),Z6869,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z406,Z3536,Z406,Z406⟩,⟨Z1387,(R Z4708 u112 112),Z1387,Z1387⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5709 u96 96),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2819,(R Z7531 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z3765,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z4840 u8 8) u72 72),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2314 109),Z6126,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2958,(R Z7770 u94 94),Z2958,Z2958⟩⟩,⟨⟨Z1033,(R (R (R Z3991 u8 8) u22 22) u72 72),Z1033,Z1033⟩,⟨Z1840,(R Z4941 u76 76),Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z6558,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3153,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1089 u87 87),(R (R Z4015 u8 8) u72 72),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1873,(R (R Z5002 u76 76) u96 96),Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z6662,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z177,Z3352,Z177,Z177⟩,⟨(R Z1275 u26 26),(R Z4496 u112 112),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2006,(R (R Z5472 u22 22) u96 96),Z2006,Z2006⟩,⟨(R Z2756 u22 22),(R Z7086 u94 94),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3598,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1418,(R (R (R Z4748 u8 8) u72 72) u76 76),Z1418,Z1418⟩,⟨Z2205,(R Z5802 u112 112),Z2205,Z2205⟩,⟨Z2859,(R Z7602 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z982,Z3823,Z982,Z982⟩,⟨(R u79 Z1617 79),(R (R (R Z4860 u8 8) u72 72) u96 96),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6350,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u90 Z2990 90),(R (R Z7793 u64 64) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3205,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1143 u94 94),(R (R Z4036 u8 8) u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1889,(R Z5319 u22 22),Z1889,Z1889⟩,⟨Z2652,(R Z6792 u64 64),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z226 65),Z3413,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1336 90),(R Z4580 u96 96),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2047 u111 111),(R Z5528 u87 87),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2778,(R Z7286 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z586 u16 16),Z3635,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1454 90),(R (R Z4798 u8 8) u72 72),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2234 107),Z5974,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2878,(R Z7654 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z999,Z3860,Z999,Z999⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z4876 u8 8) u72 72),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),Z6425,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u107 Z3035 107),(R Z7847 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3252,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1160,(R (R Z4104 u76 76) u112 112),Z1160,Z1160⟩,⟨Z1956,Z5370,Z1956,Z1956⟩,⟨Z2672,(R Z6850 u94 94),Z2672,Z2672⟩⟩,⟨⟨(R u78 Z290 78),Z3498,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1362,Z4640,Z1362,Z1362⟩,⟨Z2076,(R Z5658 u112 112),Z2076,Z2076⟩,⟨Z2802,(R Z7459 u94 94),Z2802,Z2802⟩⟩,⟨⟨(R u79 Z767 79),Z3719,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1490,(R (R (R (R Z4816 u8 8) u72 72) u87 87) u96 96),Z1490,Z1490⟩,⟨(R u107 Z2270 107),Z6054,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u49 Z2898 49),(R Z7736 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z1021,(R (R Z3895 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1782,(R (R Z4893 u8 8) u72 72),Z1782,Z1782⟩,⟨(R u49 Z2523 49),Z6506,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3085⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3317,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1210,(R Z4360 u22 22),Z1210,Z1210⟩,⟨Z1981,(R Z5411 u112 112),Z1981,Z1981⟩,⟨(R u113 Z2708 113),(R Z6873 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3547,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1391,Z4716,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5715 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2834,(R Z7535 u94 94),Z2834,Z2834⟩⟩,⟨⟨Z921,Z3773,Z921,Z921⟩,⟨Z1572,(R (R (R Z4844 u8 8) u72 72) u112 112),Z1572,Z1572⟩,⟨(R u109 Z2323 109),Z6146,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z2970 u26 26),(R Z7774 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z1037,(R (R (R Z3995 u8 8) u72 72) u87 87),Z1037,Z1037⟩,⟨Z1849,(R Z4949 u76 76),Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R Z6574 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3176,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1094 u87 87),(R (R Z4020 u8 8) u72 72),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1877,(R (R Z5018 u76 76) u96 96),Z1877,Z1877⟩,⟨(R u113 Z2616 113),Z6682,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3372,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1280,Z4518,Z1280,Z1280⟩,⟨Z2021,(R Z5484 u22 22),Z2021,Z2021⟩,⟨Z2762,(R Z7138 u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u43 Z521 43),Z3604,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1422,(R (R (R Z4785 u8 8) u72 72) u87 87),Z1422,Z1422⟩,⟨(R u43 Z2214 43),Z5815,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2866 u64 64),Z7610,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z986,Z3830,Z986,Z986⟩,⟨Z1630,(R (R (R Z4864 u8 8) u72 72) u96 96),Z1630,Z1630⟩,⟨(R Z2457 u16 16),(R Z6366 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z2999,Z7797,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3209 u94 94),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1147 u94 94),(R (R Z4042 u8 8) u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 Z1899 45),(R Z5332 u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2660,(R Z6805 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z239 65),Z3432,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1343 90),Z4592,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2051,(R (R (R Z5546 u87 87) u96 96) u112 112),Z2051,Z2051⟩,⟨Z2782,(R Z7414 u94 94),Z2782,Z2782⟩⟩,⟨⟨(R Z591 u16 16),Z3652,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1468,(R (R (R (R Z4803 u8 8) u22 22) u72 72) u96 96),Z1468,Z1468⟩,⟨(R (R u107 Z2241 107) u111 111),Z5990,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2882,(R (R Z7659 u64 64) u94 94),Z2882,Z2882⟩⟩,⟨⟨Z1003,Z3868,Z1003,Z1003⟩,⟨Z1746,(R (R Z4880 u8 8) u72 72),Z1746,Z1746⟩,⟨(R u113 Z2509 113),Z6438,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨Z88,(R Z3261 u111 111),Z88,Z88⟩,⟨Z1164,(R Z4120 u76 76),Z1164,Z1164⟩,⟨Z1964,(R Z5376 u96 96),Z1964,Z1964⟩,⟨Z2676,(R (R Z6855 u64 64) u94 94),Z2676,Z2676⟩⟩,⟨⟨Z300,Z3505,Z300,Z300⟩,⟨Z1371,Z4680,Z1371,Z1371⟩,⟨(R (R Z2097 u72 72) u112 112),Z5677,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2809,(R Z7487 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3756,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1510,(R (R (R Z4820 u8 8) u72 72) u87 87),Z1510,Z1510⟩,⟨(R u45 Z2299 45),Z6074,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2928 113),Z7742,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1025,(R (R (R Z3973 u8 8) u72 72) u76 76),Z1025,Z1025⟩,⟨(R u43 Z1804 43),(R (R (R Z4897 u8 8) u72 72) u112 112),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2527 49),Z6522,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3091⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3321,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z4392 u87 87),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z1985,(R (R Z5420 u22 22) u87 87),Z1985,Z1985⟩,⟨(R u113 Z2718 113),(R Z6937 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3555,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,Z4732,Z1398,Z1398⟩,⟨Z2174,Z5723,Z2174,Z2174⟩,⟨(R Z2838 u87 87),Z7540,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u90 Z926 90),Z3795,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1577,(R (R Z4848 u8 8) u72 72),Z1577,Z1577⟩,⟨(R u45 Z2330 45),Z6182,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2975,(R Z7778 u94 94),Z2975,Z2975⟩⟩,⟨⟨Z1041,(R (R Z4003 u8 8) u72 72),Z1041,Z1041⟩,⟨Z1854,(R (R Z4960 u22 22) u76 76),Z1854,Z1854⟩,⟨Z2574,(R Z6586 u94 94),Z2574,Z2574⟩,(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3139 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1065 u22 22),(R (R Z4008 u8 8) u72 72),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1862,(R (R Z4970 u76 76) u87 87),Z1862,Z1862⟩,⟨(R u49 Z2579 49),(R (R Z6599 u64 64) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z161,Z3327,Z161,Z161⟩,⟨(R (R Z1249 u87 87) u96 96),(R Z4414 u87 87),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨Z1990,(R Z5446 u22 22),Z1990,Z1990⟩,⟨Z2731,(R Z7004 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3574,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1407,(R (R (R Z4740 u8 8) u72 72) u76 76),Z1407,Z1407⟩,⟨Z2179,(R Z5758 u96 96),Z2179,Z2179⟩,⟨Z2844,Z7591,Z2844,Z2844⟩⟩,⟨⟨Z957,Z3813,Z957,Z957⟩,⟨Z1587,(R (R Z4853 u8 8) u72 72),Z1587,Z1587⟩,⟨(R u45 Z2337 45),Z6210,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2983,(R Z7784 u94 94),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3182 u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,(R (R Z4027 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1882,(R Z5034 u76 76),Z1882,Z1882⟩,⟨Z2645,(R Z6722 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z199 1),Z3380,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1287 90),Z4540,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2032,(R (R Z5499 u22 22) u112 112),Z2032,Z2032⟩,⟨Z2771,(R (R Z7144 u64 64) u94 94),Z2771,Z2771⟩⟩,⟨⟨(R u107 Z554 107),Z3616,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1433,(R (R Z4791 u8 8) u72 72),Z1433,Z1433⟩,⟨(R u43 Z2225 43),Z5860,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2871,(R Z7626 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z992,Z3845,Z992,Z992⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z4869 u8 8) u72 72),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),Z6394,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u43 Z3015 43),Z7821,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3235 u64 64),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1153,(R (R Z4048 u8 8) u72 72),Z1153,Z1153⟩,⟨(R u109 Z1930 109),Z5352,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2665,Z6821,Z2665,Z2665⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3447,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R (R u90 Z1354 90) u94 94),Z4612,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2060,(R (R Z5561 u87 87) u112 112),Z2060,Z2060⟩,⟨Z2787,(R Z7444 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3684,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1473,(R (R (R (R Z4808 u8 8) u22 22) u72 72) u112 112),Z1473,Z1473⟩,⟨(R u43 Z2246 43),Z6007,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2887,Z7706,Z2887,Z2887⟩⟩,⟨⟨Z1008,Z3880,Z1008,Z1008⟩,⟨Z1771,(R (R Z4885 u8 8) u72 72),Z1771,Z1771⟩,⟨(R u113 Z2515 113),(R Z6458 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3295,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1170,(R Z4324 u22 22),Z1170,Z1170⟩,⟨Z1969,Z5387,Z1969,Z1969⟩,⟨Z2681,Z6866,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z341 79),Z3522,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1383,(R Z4696 u112 112),Z1383,Z1383⟩,⟨Z2102,(R Z5700 u112 112),Z2102,Z2102⟩,⟨Z2815,(R Z7511 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3762,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1518 u77 77),(R (R (R Z4825 u8 8) u72 72) u87 87),(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u45 Z2310 45),Z6102,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2947,(R Z7762 u64 64),Z2947,Z2947⟩⟩,⟨⟨Z1030,(R (R Z3988 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u107 Z1828 107),(R (R Z4902 u8 8) u72 72),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),Z6546,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3147 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1077,(R (R (R Z4012 u8 8) u72 72) u96 96),Z1077,Z1077⟩,⟨Z1867,(R Z4993 u76 76),Z1867,Z1867⟩,⟨(R u113 Z2602 113),Z6638,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z165,Z3339,Z165,Z165⟩,⟨(R (R Z1253 u72 72) u96 96),Z4480,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z1994,(R (R Z5459 u22 22) u112 112),Z1994,Z1994⟩,⟨Z2745,(R Z7030 u64 64),Z2745,Z2745⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3582,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1411,(R (R (R Z4745 u8 8) u72 72) u76 76),Z1411,Z1411⟩,⟨Z2202,(R Z5770 u96 96),Z2202,Z2202⟩,⟨Z2852,(R Z7599 u94 94),Z2852,Z2852⟩⟩,⟨⟨Z962,Z3818,Z962,Z962⟩,⟨(R u79 Z1610 79),(R (R Z4857 u8 8) u72 72),(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u109 Z2363 109),Z6298,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u90 Z2987 90),(R (R Z7790 u64 64) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3195,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1137,(R (R (R Z4032 u8 8) u72 72) u112 112),Z1137,Z1137⟩,⟨Z1886,(R (R Z5049 u76 76) u112 112),Z1886,Z1886⟩,⟨Z2649,Z6758,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z211 1),Z3390,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1299,(R Z4568 u96 96),Z1299,Z1299⟩,⟨(R Z2043 u111 111),(R Z5504 u22 22),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2775,(R Z7261 u94 94),Z2775,Z2775⟩⟩,⟨⟨Z567,Z3620,Z567,Z567⟩,⟨(R u90 Z1441 90),(R (R Z4795 u8 8) u72 72),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2230 107),Z5903,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2875,Z7647,Z2875,Z2875⟩⟩,⟨⟨Z996,Z3854,Z996,Z996⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z4873 u8 8) u72 72),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2496 49),(R Z6414 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u107 Z3028 107),(R Z7836 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3242,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1157,(R Z4088 u76 76),Z1157,Z1157⟩,⟨Z1949,(R Z5363 u96 96),Z1949,Z1949⟩,⟨Z2669,(R Z6839 u94 94),Z2669,Z2669⟩⟩,⟨⟨(R u78 Z281 78),Z3493,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4628,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R Z2072 u8 8),(R Z5653 u96 96),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2796,(R Z7456 u94 94),Z2796,Z2796⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z3713,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1487,(R (R (R Z4812 u8 8) u22 22) u72 72),Z1487,Z1487⟩,⟨(R u43 Z2250 43),Z6034,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2891,(R Z7733 u94 94),Z2891,Z2891⟩⟩,⟨⟨Z1018,Z3884,Z1018,Z1018⟩,⟨Z1779,(R (R Z4890 u8 8) u72 72),Z1779,Z1779⟩,⟨(R u113 Z2520 113),Z6486,(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3314 u96 96) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1201,(R Z4340 u22 22),Z1201,Z1201⟩,⟨Z1976,Z5402,Z1976,Z1976⟩,⟨(R u49 Z2694 49),Z6870,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3543,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,Z4712,Z1388,Z1388⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5711 u96 96),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2821,(R Z7532 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R Z906 u22 22),Z3767,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z4841 u8 8) u72 72),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2315 109),Z6130,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2960,(R Z7771 u94 94),Z2960,Z2960⟩⟩,⟨⟨Z1034,(R (R (R Z3992 u8 8) u22 22) u72 72),Z1034,Z1034⟩,⟨Z1841,(R (R Z4942 u76 76) u96 96),Z1841,Z1841⟩,⟨(R u113 Z2552 113),Z6562,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3158,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1090 u87 87),(R (R Z4016 u8 8) u72 72),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1874,(R Z5003 u76 76),Z1874,Z1874⟩,⟨(R u113 Z2612 113),Z6666,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3353,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1276 u26 26),Z4504,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2017,(R Z5481 u22 22),Z2017,Z2017⟩,⟨(R Z2757 u22 22),(R Z7098 u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u78 Z503 78),Z3599,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1419,(R (R (R Z4749 u8 8) u72 72) u76 76),Z1419,Z1419⟩,⟨Z2206,Z5806,Z2206,Z2206⟩,⟨(R Z2861 u64 64),(R (R Z7604 u64 64) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z983 u87 87),Z3825,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1620 u87 87) u96 96),(R (R (R Z4861 u8 8) u72 72) u96 96),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6354,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u90 Z2991 90),(R Z7794 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3206 u94 94),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1144,(R (R Z4038 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1890,(R Z5321 u22 22),Z1890,Z1890⟩,⟨Z2653,Z6793,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z227 65),Z3415,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1337 90),(R Z4584 u96 96),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2048 u111 111),(R Z5533 u87 87),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2779,Z7398,Z2779,Z2779⟩⟩,⟨⟨(R Z587 u16 16),Z3637,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R (R (R Z4799 u8 8) u22 22) u72 72) u87 87),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u107 Z2238 107),Z5978,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2879,(R Z7655 u94 94),Z2879,Z2879⟩⟩,⟨⟨Z1000,Z3861,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z4877 u8 8) u72 72),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),Z6426,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u107 Z3037 107),(R Z7848 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3255,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1161,(R Z4108 u76 76),Z1161,Z1161⟩,⟨Z1959,Z5371,Z1959,Z1959⟩,⟨Z2673,(R Z6851 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u78 Z291 78),Z3500,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1365,Z4644,Z1365,Z1365⟩,⟨Z2078,Z5661,Z2078,Z2078⟩,⟨Z2806,(R (R Z7460 u64 64) u94 94),Z2806,Z2806⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z3733,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1503,(R (R (R Z4817 u8 8) u72 72) u87 87),Z1503,Z1503⟩,⟨(R u107 Z2271 107),Z6058,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u49 Z2902 49),(R Z7737 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1022,(R Z3918 u87 87),Z1022,Z1022⟩,⟨Z1784,(R (R (R Z4894 u8 8) u72 72) u112 112),Z1784,Z1784⟩,⟨(R u49 Z2524 49),Z6510,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3087⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3318,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1219,(R Z4376 u87 87),Z1219,Z1219⟩,⟨Z1982,Z5413,Z1982,Z1982⟩,⟨(R u113 Z2712 113),(R Z6880 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3550,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1394,Z4720,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5716 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2835 u87 87),(R Z7536 u94 94),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z922,Z3774,Z922,Z922⟩,⟨Z1573,(R (R Z4845 u8 8) u72 72),Z1573,Z1573⟩,⟨(R u109 Z2325 109),Z6150,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z2971 u26 26),(R (R Z7775 u64 64) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z1038,(R (R (R Z3996 u8 8) u72 72) u87 87),Z1038,Z1038⟩,⟨Z1850,(R (R Z4954 u22 22) u76 76),Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R Z6577 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3177,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1122,(R (R Z4023 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1878,(R (R Z5019 u76 76) u96 96),Z1878,Z1878⟩,⟨(R u113 Z2617 113),Z6690,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3373,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u90 Z1281 90),Z4520,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2022,(R Z5485 u22 22),Z2022,Z2022⟩,⟨Z2764,(R Z7139 u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u43 Z522 43),Z3606,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1423,(R (R Z4787 u8 8) u72 72),Z1423,Z1423⟩,⟨(R u43 Z2221 43),(R Z5828 u112 112),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2867,(R Z7611 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z988 u87 87),Z3831,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1636,(R (R (R Z4865 u8 8) u72 72) u96 96),Z1636,Z1636⟩,⟨(R (R Z2458 u16 16) u64 64),Z6374,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u43 Z3002 43),Z7798,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3210 u94 94),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1149,(R (R Z4043 u8 8) u72 72),Z1149,Z1149⟩,⟨(R u45 Z1904 45),(R Z5333 u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2661,(R Z6809 u94 94),Z2661,Z2661⟩⟩,⟨⟨(R Z244 u77 77),Z3433,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u90 Z1347 90),Z4596,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2052,(R (R Z5547 u87 87) u96 96),Z2052,Z2052⟩,⟨Z2783,Z7417,Z2783,Z2783⟩⟩,⟨⟨(R u45 Z637 45),Z3654,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1469,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1469,Z1469⟩,⟨Z2242,(R Z5994 u94 94),Z2242,Z2242⟩,⟨Z2883,(R Z7687 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z1004,Z3873,Z1004,Z1004⟩,⟨Z1754,(R (R Z4881 u8 8) u72 72),Z1754,Z1754⟩,⟨(R u113 Z2510 113),Z6442,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3262 u111 111),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1165,Z4268,Z1165,Z1165⟩,⟨Z1965,(R Z5378 u96 96),Z1965,Z1965⟩,⟨Z2677,Z6856,Z2677,Z2677⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3506,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1374,Z4684,Z1374,Z1374⟩,⟨(R Z2098 u72 72),(R Z5682 u112 112),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2810,(R Z7492 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3758,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1513 u77 77) u94 94),(R (R (R (R Z4821 u8 8) u72 72) u87 87) u112 112),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u45 Z2300 45),Z6078,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u113 Z2934 113),Z7743,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1026,(R (R (R Z3974 u8 8) u72 72) u76 76),Z1026,Z1026⟩,⟨(R u107 Z1815 107),(R (R Z4898 u8 8) u72 72),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),Z6526,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3092⟩⟩,⟨⟨⟨Z139,Z3322,Z139,Z139⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z4400 u87 87),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z1986,(R (R (R Z5421 u22 22) u87 87) u96 96),Z1986,Z1986⟩,⟨(R u113 Z2719 113),(R Z6950 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3557,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1399,(R (R (R Z4735 u8 8) u72 72) u76 76),Z1399,Z1399⟩,⟨Z2175,(R Z5744 u112 112),Z2175,Z2175⟩,⟨(R Z2839 u87 87),(R Z7569 u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u90 Z927 90),Z3799,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1579,(R (R (R Z4849 u8 8) u72 72) u96 96),Z1579,Z1579⟩,⟨(R u45 Z2331 45),Z6186,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u90 Z2976 90),(R Z7779 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z1042,(R (R Z4004 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1856,(R (R (R Z4961 u22 22) u76 76) u112 112),Z1856,Z1856⟩,⟨Z2575,(R Z6590 u94 94),Z2575,Z2575⟩,(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3141 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1067 u22 22),(R (R (R Z4009 u8 8) u72 72) u96 96),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1863,(R (R (R Z4974 u76 76) u87 87) u112 112),Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z6606,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z162 u8 8),Z3328,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z4416 u87 87),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z1991,(R Z5451 u22 22),Z1991,Z1991⟩,⟨Z2734,(R Z7005 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R Z483 u26 26),Z3575,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1408,(R (R (R (R Z4741 u8 8) u72 72) u76 76) u96 96),Z1408,Z1408⟩,⟨Z2195,(R (R Z5763 u96 96) u112 112),Z2195,Z2195⟩,⟨Z2846,(R Z7596 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z958,Z3814,Z958,Z958⟩,⟨Z1590,(R (R (R Z4854 u8 8) u72 72) u112 112),Z1590,Z1590⟩,⟨(R u109 Z2360 109),Z6214,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2984,(R (R Z7786 u64 64) u94 94),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3184 u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1131,(R (R Z4028 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1883,(R (R Z5042 u76 76) u112 112),Z1883,Z1883⟩,⟨Z2646,Z6725,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z200 1),Z3382,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1290 90),Z4548,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2035,(R (R Z5500 u22 22) u112 112),Z2035,Z2035⟩,⟨Z2772,(R Z7193 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z3617,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R Z1434 u26 26),(R (R Z4792 u8 8) u72 72),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2226 107),(R Z5863 u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2872,(R Z7632 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z993,Z3847,Z993,Z993⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z4870 u8 8) u72 72),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),Z6402,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u43 Z3016 43),(R Z7822 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3236 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1154,(R Z4076 u76 76),Z1154,Z1154⟩,⟨(R u109 Z1931 109),(R Z5353 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2666,Z6823,Z2666,Z2666⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3488,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R (R u90 Z1355 90) u94 94),Z4616,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2061,(R (R Z5578 u87 87) u112 112),Z2061,Z2061⟩,⟨Z2789,(R Z7453 u94 94),Z2789,Z2789⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3690,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1474,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1474,Z1474⟩,⟨(R u43 Z2247 43),Z6014,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2888,Z7708,Z2888,Z2888⟩⟩,⟨⟨Z1009,Z3881,Z1009,Z1009⟩,⟨Z1772,(R (R Z4886 u8 8) u72 72),Z1772,Z1772⟩,⟨(R u113 Z2516 113),Z6466,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3301,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1171,(R (R Z4332 u22 22) u96 96),Z1171,Z1171⟩,⟨Z1970,Z5394,Z1970,Z1970⟩,⟨(R u49 Z2682 49),Z6867,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3524,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1384,(R Z4700 u112 112),Z1384,Z1384⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5701 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2816,(R Z7522 u94 94),Z2816,Z2816⟩⟩,⟨⟨Z883,Z3763,Z883,Z883⟩,⟨Z1523,(R (R Z4838 u8 8) u72 72),Z1523,Z1523⟩,⟨(R u45 Z2311 45),Z6118,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2949,(R Z7767 u64 64),Z2949,Z2949⟩⟩,⟨⟨Z1031,(R (R (R Z3989 u8 8) u22 22) u72 72),Z1031,Z1031⟩,⟨Z1833,(R (R Z4903 u8 8) u72 72),Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z6550,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u109 Z3150 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1078,(R (R Z4013 u8 8) u72 72),Z1078,Z1078⟩,⟨Z1869,(R (R Z4997 u76 76) u112 112),Z1869,Z1869⟩,⟨(R u113 Z2603 113),Z6646,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3341,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1254,Z4484,Z1254,Z1254⟩,⟨Z1995,(R Z5461 u22 22),Z1995,Z1995⟩,⟨Z2748,(R Z7036 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z492 78),Z3585,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1412,(R (R (R (R Z4746 u8 8) u72 72) u76 76) u112 112),Z1412,Z1412⟩,⟨Z2203,(R (R Z5782 u96 96) u112 112),Z2203,Z2203⟩,⟨Z2853,(R Z7600 u94 94),Z2853,Z2853⟩⟩,⟨⟨Z970,Z3820,Z970,Z970⟩,⟨Z1611,(R (R Z4858 u8 8) u72 72),Z1611,Z1611⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6314 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u90 Z2988 90),(R Z7791 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨Z35,Z3196,Z35,Z35⟩,⟨Z1140,(R (R Z4034 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1887,(R (R Z5050 u76 76) u112 112),Z1887,Z1887⟩,⟨Z2650,(R Z6784 u94 94),Z2650,Z2650⟩⟩,⟨⟨(R u1 Z213 1),Z3405,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1306,(R (R Z4572 u96 96) u112 112),Z1306,Z1306⟩,⟨(R Z2044 u111 111),(R Z5523 u87 87),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2776,(R Z7262 u94 94),Z2776,Z2776⟩⟩,⟨⟨Z568,Z3632,Z568,Z568⟩,⟨(R u90 Z1443 90),(R (R Z4796 u8 8) u72 72),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2232 107),Z5915,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2876,(R Z7652 u94 94),Z2876,Z2876⟩⟩,⟨⟨Z997,Z3858,Z997,Z997⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z4874 u8 8) u72 72),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2499 49),Z6418,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u107 Z3031 107),(R Z7839 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3244,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1158,(R Z4092 u76 76),Z1158,Z1158⟩,⟨Z1953,Z5364,Z1953,Z1953⟩,⟨Z2670,Z6842,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z282 78),Z3495,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1360,(R Z4632 u112 112),Z1360,Z1360⟩,⟨(R Z2074 u8 8),Z5654,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2797,(R Z7457 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z3715,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1488,(R (R (R Z4814 u8 8) u72 72) u87 87),Z1488,Z1488⟩,⟨(R u43 Z2251 43),Z6046,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2892,(R Z7734 u94 94),Z2892,Z2892⟩⟩,⟨⟨Z1019,Z3885,Z1019,Z1019⟩,⟨Z1780,(R (R Z4891 u8 8) u72 72),Z1780,Z1780⟩,⟨(R u113 Z2521 113),(R Z6490 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3080⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3315 u96 96) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1206,(R (R Z4352 u22 22) u112 112),Z1206,Z1206⟩,⟨Z1979,Z5405,Z1979,Z1979⟩,⟨(R u49 Z2699 49),Z6871,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3545,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,Z4713,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5712 u96 96) u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2827,(R Z7533 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z3769,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z4842 u8 8) u72 72),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2316 109),(R Z6134 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2963,(R Z7772 u94 94),Z2963,Z2963⟩⟩,⟨⟨Z1035,(R (R (R Z3993 u8 8) u72 72) u87 87),Z1035,Z1035⟩,⟨Z1843,(R Z4946 u76 76),Z1843,Z1843⟩,⟨(R u113 Z2553 113),(R Z6566 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3163,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1091 u87 87),(R (R Z4018 u8 8) u72 72),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1875,(R (R Z5007 u76 76) u112 112),Z1875,Z1875⟩,⟨(R u113 Z2613 113),(R Z6670 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3357,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1278 u26 26),Z4508,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2018,(R Z5482 u22 22),Z2018,Z2018⟩,⟨(R Z2759 u22 22),(R Z7109 u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3601,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1420,(R (R (R Z4750 u8 8) u72 72) u76 76),Z1420,Z1420⟩,⟨(R u43 Z2212 43),(R Z5807 u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2864 u64 64),Z7606,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z984 u87 87),Z3826,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1626,(R (R (R Z4862 u8 8) u72 72) u96 96),Z1626,Z1626⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6358,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u90 Z2992 90),(R (R Z7795 u64 64) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3207 u94 94),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1145 u94 94),(R (R Z4039 u8 8) u72 72),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u45 Z1892 45),(R Z5324 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2654,(R Z6797 u94 94),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z232 65),Z3417,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1341 90),(R Z4588 u96 96),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2049,(R (R Z5537 u87 87) u112 112),Z2049,Z2049⟩,⟨Z2780,(R Z7402 u94 94),Z2780,Z2780⟩⟩,⟨⟨(R Z588 u16 16),Z3639,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1466,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1466,Z1466⟩,⟨(R u107 Z2239 107),Z5982,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2880,(R Z7656 u94 94),Z2880,Z2880⟩⟩,⟨⟨Z1001,Z3863,Z1001,Z1001⟩,⟨Z1731,(R (R (R Z4878 u8 8) u72 72) u112 112),Z1731,Z1731⟩,⟨(R u113 Z2507 113),Z6430,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u107 Z3041 107),(R Z7851 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3258 u111 111),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1162,(R Z4112 u76 76),Z1162,Z1162⟩,⟨Z1960,(R Z5373 u96 96),Z1960,Z1960⟩,⟨Z2674,(R Z6852 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z293 78),Z3501,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1368,Z4648,Z1368,Z1368⟩,⟨Z2081,(R Z5669 u96 96),Z2081,Z2081⟩,⟨Z2807,Z7462,Z2807,Z2807⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3735,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1505,(R (R (R Z4818 u8 8) u72 72) u87 87),Z1505,Z1505⟩,⟨(R u107 Z2276 107),Z6062,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2916,(R (R Z7740 u64 64) u94 94),Z2916,Z2916⟩⟩,⟨⟨Z1023,Z3926,Z1023,Z1023⟩,⟨(R u43 Z1789 43),(R (R (R Z4895 u8 8) u72 72) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),Z6514,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3089⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3319,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z4384 u87 87) u96 96),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z1983,Z5414,Z1983,Z1983⟩,⟨(R u113 Z2713 113),(R Z6883 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z429,Z3551,Z429,Z429⟩,⟨Z1395,Z4724,Z1395,Z1395⟩,⟨Z2155,Z5719,Z2155,Z2155⟩,⟨(R Z2836 u87 87),(R Z7537 u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u90 Z923 90),Z3793,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1574,(R (R Z4846 u8 8) u72 72),Z1574,Z1574⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6154,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R Z2972 u26 26),(R Z7776 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z1039,(R (R Z4001 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1851,(R (R Z4955 u22 22) u76 76),Z1851,Z1851⟩,⟨(R u113 Z2557 113),(R Z6578 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3179 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1124,(R (R Z4024 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1879,(R Z5023 u76 76),Z1879,Z1879⟩,⟨Z2626,Z6694,Z2626,Z2626⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3375,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u90 Z1283 90),Z4524,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2025,(R Z5487 u22 22),Z2025,Z2025⟩,⟨Z2768,(R Z7140 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u43 Z528 43),Z3613,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1430,(R (R Z4788 u8 8) u72 72),Z1430,Z1430⟩,⟨(R u43 Z2222 43),(R Z5829 u112 112),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2868,Z7615,Z2868,Z2868⟩⟩,⟨⟨Z989,Z3840,Z989,Z989⟩,⟨(R Z1647 u64 64),(R (R (R Z4866 u8 8) u72 72) u96 96),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6378,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u43 Z3005 43),Z7803,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3211,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1150,(R (R Z4044 u8 8) u72 72),Z1150,Z1150⟩,⟨(R u45 Z1905 45),(R (R Z5335 u87 87) u112 112),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2662,Z6811,Z2662,Z2662⟩⟩,⟨⟨Z247,Z3434,Z247,Z247⟩,⟨(R u90 Z1348 90),Z4600,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2054,(R (R Z5550 u87 87) u96 96),Z2054,Z2054⟩,⟨Z2784,(R Z7425 u94 94),Z2784,Z2784⟩⟩,⟨⟨(R u45 Z638 45),Z3672,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1470,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1470,Z1470⟩,⟨(R u43 Z2243 43),Z6002,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2884,Z7691,Z2884,Z2884⟩⟩,⟨⟨Z1005,Z3874,Z1005,Z1005⟩,⟨Z1755,(R (R Z4882 u8 8) u72 72),Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R Z6446 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3052⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3263 u111 111),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1166,(R Z4296 u112 112),Z1166,Z1166⟩,⟨Z1966,(R Z5379 u96 96),Z1966,Z1966⟩,⟨Z2678,Z6857,Z2678,Z2678⟩⟩,⟨⟨(R Z323 u8 8),Z3517,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1377,Z4688,Z1377,Z1377⟩,⟨(R (R Z2099 u72 72) u112 112),Z5685,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2811,Z7502,Z2811,Z2811⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3759,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1515 u77 77) u94 94),(R (R (R Z4822 u8 8) u72 72) u87 87),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u45 Z2301 45),Z6082,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u113 Z2937 113),(R Z7747 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1027,(R (R (R Z3975 u8 8) u72 72) u76 76),Z1027,Z1027⟩,⟨(R u107 Z1818 107),(R (R Z4899 u8 8) u72 72),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),(R Z6534 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3093⟩⟩,⟨⟨⟨Z141,Z3324,Z141,Z141⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z4404 u87 87) u112 112),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z1987,(R (R Z5423 u22 22) u87 87),Z1987,Z1987⟩,⟨(R u113 Z2720 113),(R Z6992 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,Z3559,Z459,Z459⟩,⟨Z1400,(R (R (R (R Z4736 u8 8) u22 22) u72 72) u76 76),Z1400,Z1400⟩,⟨Z2176,(R Z5746 u112 112),Z2176,Z2176⟩,⟨Z2840,Z7580,Z2840,Z2840⟩⟩,⟨⟨Z932,Z3800,Z932,Z932⟩,⟨Z1581,(R (R Z4850 u8 8) u72 72),Z1581,Z1581⟩,⟨(R u45 Z2332 45),Z6190,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2978,(R (R Z7781 u64 64) u94 94),Z2978,Z2978⟩⟩,⟨⟨Z1057,(R (R Z4005 u8 8) u72 72),Z1057,Z1057⟩,⟨Z1857,(R (R Z4962 u22 22) u76 76),Z1857,Z1857⟩,⟨(R u49 Z2576 49),(R Z6594 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3143 109),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1068,(R (R (R Z4010 u8 8) u72 72) u96 96),Z1068,Z1068⟩,⟨Z1864,(R Z4991 u76 76),Z1864,Z1864⟩,⟨(R u49 Z2590 49),Z6630,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3331,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R Z4420 u87 87),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨Z1992,(R (R Z5454 u22 22) u96 96),Z1992,Z1992⟩,⟨Z2736,(R Z7006 u94 94),Z2736,Z2736⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3579,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1409,(R (R (R Z4742 u8 8) u72 72) u76 76),Z1409,Z1409⟩,⟨Z2196,(R Z5764 u96 96),Z2196,Z2196⟩,⟨Z2847,(R Z7597 u94 94),Z2847,Z2847⟩⟩,⟨⟨Z959,Z3816,Z959,Z959⟩,⟨Z1594,(R (R Z4855 u8 8) u72 72),Z1594,Z1594⟩,⟨(R u109 Z2361 109),Z6218,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u90 Z2985 90),(R Z7787 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3185,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1133,(R (R (R Z4030 u8 8) u72 72) u112 112),Z1133,Z1133⟩,⟨Z1884,(R Z5044 u76 76),Z1884,Z1884⟩,⟨Z2647,(R Z6739 u94 94),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z201 1),Z3384,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1292,(R Z4556 u96 96),Z1292,Z1292⟩,⟨Z2038,(R (R Z5502 u22 22) u112 112),Z2038,Z2038⟩,⟨Z2773,(R Z7206 u94 94),Z2773,Z2773⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z3618,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R Z1435 u26 26),(R (R Z4793 u8 8) u72 72),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2228 107),(R Z5866 u112 112),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2873,(R Z7643 u94 94),Z2873,Z2873⟩⟩,⟨⟨Z994,Z3848,Z994,Z994⟩,⟨Z1678,(R (R (R Z4871 u8 8) u72 72) u112 112),Z1678,Z1678⟩,⟨(R u49 Z2494 49),Z6406,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u43 Z3018 43),(R Z7826 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3239,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1155,(R Z4080 u76 76),Z1155,Z1155⟩,⟨Z1939,(R Z5358 u112 112),Z1939,Z1939⟩,⟨Z2667,(R Z6828 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3489,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R u90 Z1356 90) u94 94),Z4620,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2063,(R (R Z5579 u87 87) u112 112),Z2063,Z2063⟩,⟨Z2790,(R Z7454 u94 94),Z2790,Z2790⟩⟩,⟨⟨(R u78 Z715 78),Z3694,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1475,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1475,Z1475⟩,⟨(R u43 Z2248 43),Z6022,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2889,(R Z7722 u64 64),Z2889,Z2889⟩⟩,⟨⟨Z1016,Z3882,Z1016,Z1016⟩,⟨Z1774,(R (R Z4887 u8 8) u72 72),Z1774,Z1774⟩,⟨(R u113 Z2517 113),Z6470,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3312 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1172,(R Z4337 u22 22),Z1172,Z1172⟩,⟨Z1972,Z5395,Z1972,Z1972⟩,⟨(R u49 Z2686 49),(R Z6868 u64 64),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3525,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1385,(R Z4704 u112 112),Z1385,Z1385⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5705,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2818,(R Z7530 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z3764,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z4839 u8 8) u72 72) u96 96),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2312 45),Z6122,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2952,(R Z7769 u94 94),Z2952,Z2952⟩⟩,⟨⟨Z1032,(R (R (R Z3990 u8 8) u22 22) u72 72),Z1032,Z1032⟩,⟨Z1837,(R Z4940 u76 76),Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z6554,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3151 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,(R (R Z4014 u8 8) u72 72),Z1088,Z1088⟩,⟨Z1870,(R Z4999 u76 76),Z1870,Z1870⟩,⟨(R u113 Z2604 113),Z6658,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3351,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1266,Z4492,Z1266,Z1266⟩,⟨Z1996,(R (R Z5465 u22 22) u96 96),Z1996,Z1996⟩,⟨Z2755,(R Z7073 u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u90 Z495 90),Z3589,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1413,(R (R (R Z4747 u8 8) u72 72) u76 76),Z1413,Z1413⟩,⟨Z2204,(R Z5785 u96 96),Z2204,Z2204⟩,⟨Z2856,(R Z7601 u94 94),Z2856,Z2856⟩⟩,⟨⟨Z971,Z3821,Z971,Z971⟩,⟨(R u79 Z1614 79),(R (R (R Z4859 u8 8) u72 72) u96 96),(R u79 Z1614 79),(R u79 Z1614 79)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6326,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z2989,(R Z7792 u94 94),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3198,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1142 u94 94),(R (R Z4035 u8 8) u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1888,(R (R Z5317 u22 22) u96 96),Z1888,Z1888⟩,⟨Z2651,Z6787,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z221 65),Z3412,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1335 90),(R Z4576 u96 96),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2046 u111 111),(R (R Z5527 u87 87) u112 112),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2777,(R (R Z7264 u64 64) u94 94),Z2777,Z2777⟩⟩,⟨⟨Z579,Z3633,Z579,Z579⟩,⟨Z1448,(R (R Z4797 u8 8) u72 72),Z1448,Z1448⟩,⟨(R u107 Z2233 107),Z5954,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2877,(R Z7653 u94 94),Z2877,Z2877⟩⟩,⟨⟨Z998,Z3859,Z998,Z998⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z4875 u8 8) u72 72),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2502 49),Z6422,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u107 Z3033 107),(R Z7842 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3246,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1159,(R Z4100 u76 76),Z1159,Z1159⟩,⟨Z1955,Z5367,Z1955,Z1955⟩,⟨Z2671,(R Z6849 u94 94),Z2671,Z2671⟩⟩,⟨⟨Z283,Z3496,Z283,Z283⟩,⟨Z1361,Z4636,Z1361,Z1361⟩,⟨(R Z2075 u8 8),Z5655,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2801,(R Z7458 u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z3716,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1489,(R (R (R Z4815 u8 8) u72 72) u87 87),Z1489,Z1489⟩,⟨(R u43 Z2252 43),Z6050,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2893,(R Z7735 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z1020,Z3886,Z1020,Z1020⟩,⟨Z1781,(R (R Z4892 u8 8) u72 72),Z1781,Z1781⟩,⟨Z2522,Z6494,Z2522,Z2522⟩,Z3083⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3316 u96 96) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1208,(R Z4355 u22 22),Z1208,Z1208⟩,⟨Z1980,(R Z5410 u112 112),Z1980,Z1980⟩,⟨(R u49 Z2700 49),Z6872,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u1 Z417 1),Z3546,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1390,Z4715,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5714 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2830,(R Z7534 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u90 Z920 90),Z3771,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z4843 u8 8) u72 72),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2322 109),Z6142,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z2968 u26 26),(R Z7773 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z1036,(R (R (R Z3994 u8 8) u72 72) u87 87),Z1036,Z1036⟩,⟨Z1847,(R (R Z4947 u76 76) u112 112),Z1847,Z1847⟩,⟨(R u113 Z2554 113),(R Z6570 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3165,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,(R (R Z4019 u8 8) u72 72),Z1093,Z1093⟩,⟨Z1876,(R (R Z5015 u76 76) u96 96),Z1876,Z1876⟩,⟨(R u113 Z2614 113),Z6674,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3359,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1279 u26 26),Z4512,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2020,(R (R Z5483 u22 22) u112 112),Z2020,Z2020⟩,⟨(R Z2760 u22 22),(R Z7136 u64 64),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u90 Z505 90),Z3602,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1421,(R (R (R Z4784 u8 8) u22 22) u72 72),Z1421,Z1421⟩,⟨(R u43 Z2213 43),Z5813,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2865 u64 64),Z7608,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z985 u87 87),Z3829,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1627,(R (R (R (R Z4863 u8 8) u72 72) u96 96) u112 112),Z1627,Z1627⟩,⟨(R Z2456 u64 64),Z6362,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z2993,(R (R Z7796 u64 64) u94 94),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3208 u94 94),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1146 u94 94),(R (R Z4040 u8 8) u72 72),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 Z1898 45),(R (R Z5330 u87 87) u96 96),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2659,Z6800,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z233 65),Z3418,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1342 90),Z4589,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2050,(R (R Z5544 u87 87) u96 96),Z2050,Z2050⟩,⟨Z2781,(R Z7410 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R Z590 u16 16),Z3641,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1467,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1467,Z1467⟩,⟨(R u107 Z2240 107),Z5986,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2881,(R Z7657 u94 94),Z2881,Z2881⟩⟩,⟨⟨Z1002,Z3866,Z1002,Z1002⟩,⟨Z1742,(R (R Z4879 u8 8) u72 72),Z1742,Z1742⟩,⟨(R u113 Z2508 113),Z6434,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u107 Z3042 107),(R Z7852 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z87,(R Z3260 u111 111),Z87,Z87⟩,⟨Z1163,(R Z4116 u76 76),Z1163,Z1163⟩,⟨Z1962,(R Z5374 u96 96),Z1962,Z1962⟩,⟨Z2675,(R Z6853 u94 94),Z2675,Z2675⟩⟩,⟨⟨(R Z296 u72 72),Z3503,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1369,(R Z4676 u112 112),Z1369,Z1369⟩,⟨Z2087,(R Z5670 u96 96),Z2087,Z2087⟩,⟨Z2808,(R Z7482 u64 64),Z2808,Z2808⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3737,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1507,(R (R (R Z4819 u8 8) u72 72) u87 87),Z1507,Z1507⟩,⟨(R u45 Z2298 45),(R Z6066 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u113 Z2924 113),Z7741,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1024,Z3962,Z1024,Z1024⟩,⟨(R u43 Z1802 43),(R (R (R Z4896 u8 8) u72 72) u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2526 49),Z6518,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3090⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3320,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1223 u22 22),(R Z4388 u87 87),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z1984,Z5415,Z1984,Z1984⟩,⟨(R u113 Z2714 113),(R Z6892 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3553,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,Z4728,Z1397,Z1397⟩,⟨Z2172,Z5721,Z2172,Z2172⟩,⟨(R Z2837 u87 87),(R (R Z7538 u64 64) u94 94),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u90 Z924 90),Z3794,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1576,(R (R Z4847 u8 8) u72 72),Z1576,Z1576⟩,⟨Z2329,Z6162,Z2329,Z2329⟩,⟨Z2973,(R Z7777 u94 94),Z2973,Z2973⟩⟩,⟨⟨Z1040,(R (R Z4002 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1853,(R (R (R Z4956 u22 22) u76 76) u96 96),Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R Z6582 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3180 u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1125,(R (R Z4025 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1880,(R (R Z5024 u76 76) u112 112),Z1880,Z1880⟩,⟨Z2628,(R Z6698 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z194,Z3376,Z194,Z194⟩,⟨(R u90 Z1284 90),Z4532,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2026,(R (R Z5494 u22 22) u112 112),Z2026,Z2026⟩,⟨Z2769,(R Z7141 u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u43 Z532 43),Z3614,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1431,(R (R (R Z4789 u8 8) u72 72) u96 96),Z1431,Z1431⟩,⟨(R u43 Z2223 43),(R Z5854 u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2869,Z7620,Z2869,Z2869⟩⟩,⟨⟨Z990,Z3842,Z990,Z990⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z4867 u8 8) u72 72) u96 96),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6382,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u43 Z3009 43),(R Z7811 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3232 u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1151,(R (R Z4046 u8 8) u72 72),Z1151,Z1151⟩,⟨(R u109 Z1918 109),(R Z5336 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2663,Z6812,Z2663,Z2663⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3437,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1349 90),(R Z4604 u112 112),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2055,(R Z5553 u87 87),Z2055,Z2055⟩,⟨Z2785,Z7426,Z2785,Z2785⟩⟩,⟨⟨(R (R Z639 u14 14) u15 15),Z3680,(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,⟨Z1471,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1471,Z1471⟩,⟨(R u43 Z2244 43),Z6005,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2885,(R Z7701 u94 94),Z2885,Z2885⟩⟩,⟨⟨Z1006,Z3875,Z1006,Z1006⟩,⟨Z1756,(R (R Z4883 u8 8) u72 72),Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6450,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3054⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3291,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,Z4304,Z1167,Z1167⟩,⟨Z1967,(R Z5380 u96 96),Z1967,Z1967⟩,⟨Z2679,Z6858,Z2679,Z2679⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z3519,(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨Z1381,Z4690,Z1381,Z1381⟩,⟨(R (R Z2100 u72 72) u112 112),Z5690,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2812,(R Z7503 u94 94),Z2812,Z2812⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3760,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1516 u77 77) u94 94),(R (R (R Z4823 u8 8) u72 72) u87 87),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u45 Z2306 45),Z6086,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2942,Z7748,Z2942,Z2942⟩⟩,⟨⟨Z1028,(R (R (R Z3976 u8 8) u72 72) u76 76),Z1028,Z1028⟩,⟨(R u107 Z1819 107),(R (R Z4900 u8 8) u72 72),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),Z6538,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3095⟩⟩,⟨⟨⟨Z150,Z3325,Z150,Z150⟩,⟨Z1240,(R Z4408 u87 87),Z1240,Z1240⟩,⟨Z1988,(R (R Z5427 u22 22) u87 87),Z1988,Z1988⟩,⟨(R u113 Z2725 113),(R Z7001 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z463,Z3561,Z463,Z463⟩,⟨Z1401,(R (R (R (R Z4737 u8 8) u72 72) u76 76) u87 87),Z1401,Z1401⟩,⟨Z2177,Z5750,Z2177,Z2177⟩,⟨Z2841,Z7584,Z2841,Z2841⟩⟩,⟨⟨Z936,Z3810,Z936,Z936⟩,⟨Z1583,(R (R Z4851 u8 8) u72 72),Z1583,Z1583⟩,⟨(R u45 Z2334 45),Z6194,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u90 Z2979 90),(R Z7782 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z1063 u22 22),(R (R Z4006 u8 8) u72 72),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1858,(R (R Z4963 u22 22) u76 76),Z1858,Z1858⟩,⟨(R u49 Z2577 49),(R (R Z6597 u64 64) u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R u109 Z3134 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42034 ok42034)
