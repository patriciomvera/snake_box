import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s38294 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17557085609182) (lf 8317006091683900) (lf 3589)) (node (lf 31317117577) (lf 98368) (lf 31317117577) (lf 31317117577)) (node (lf 34410428600) (lf 8459665847402542) (lf 34410428600) (lf 34410428600)) (node (lf 120549) (lf 8174475721856014) (lf 120549) (lf 120549))) (node (node (lf 13766483841670) (lf 207143) (lf 13766483841670) (lf 13766483841670)) (node (lf 8468585999) (lf 6767377047903256) (lf 8468585999) (lf 8468585999)) (node (lf 104011) (lf 8459669337063496) (lf 104011) (lf 104011)) (node (lf 120427) (lf 8314941286140964) (lf 120427) (lf 120427))) (node (node (lf 6565383) (lf 210263) (lf 6565383) (lf 6565383)) (node (lf 32664022707) (lf 26885001246) (lf 32664022707) (lf 32664022707)) (node (lf 11829658509416520) (lf 14523746509872) (lf 11829658509416520) (lf 11829658509416520)) (node (lf 123505) (lf 8174891259944998) (lf 123505) (lf 123505))) (node (node (lf 20079520534565) (lf 219519) (lf 20079520534565) (lf 20079520534565)) (node (lf 12944407090330) (lf 8950047231737896) (lf 12944407090330) (lf 12944407090330)) (node (lf 59093717) (lf 5992768952880136) (lf 59093717) (lf 59093717)) (node (lf 32946899156) (lf 9023439901874218) (lf 32946899156) (lf 32946899156)))) (node (node (node (lf 18092549) (lf 33874529) (lf 8601367288536124) (lf 18092549)) (node (lf 10492234943714826) (lf 27429214266) (lf 10492234943714826) (lf 10492234943714826)) (node (lf 14595962014340) (lf 28504533056) (lf 14595962014340) (lf 14595962014340)) (node (lf 62247653) (lf 8597925140658190) (lf 62247653) (lf 62247653))) (node (node (lf 88715) (lf 202035) (lf 88715) (lf 88715)) (node (lf 23802498703) (lf 7471889128649752) (lf 23802498703) (lf 23802498703)) (node (lf 5984586550283113540) (lf 15352396292104) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 28628525) (lf 7330466055086116) (lf 28628525) (lf 28628525))) (node (node (lf 6564361) (lf 197987) (lf 6564361) (lf 6564361)) (node (lf 15988452903) (lf 8457052359783454) (lf 15988452903) (lf 15988452903)) (node (lf 108115) (lf 16795920558136) (lf 108115) (lf 108115)) (node (lf 15195218481) (lf 8388196517322790) (lf 15195218481) (lf 15195218481))) (node (node (lf 10351222040579590) (lf 22590017566) (lf 10351222040579590) (lf 10351222040579590)) (node (lf 8740697647) (lf 23398997036) (lf 8740697647) (lf 8740697647)) (node (lf 114379) (lf 7330462296989704) (lf 114379) (lf 114379)) (node (lf 33876585) (lf 16241447173168) (lf 33876585) (lf 33876585)))) (node (node (node (lf 6033927) (lf 206083) (lf 8319482677219408) (lf 6033927)) (node (lf 14645746219) (lf 27702369356) (lf 14645746219) (lf 14645746219)) (node (lf 14112034373) (lf 34150087776) (lf 14112034373) (lf 14112034373)) (node (lf 29150759) (lf 8314801699702804) (lf 29150759) (lf 29150759))) (node (node (lf 23529856647) (lf 205119) (lf 23529856647) (lf 23529856647)) (node (lf 8737020457) (lf 7895888303269912) (lf 8737020457) (lf 8737020457)) (node (lf 8318658068976836) (lf 12941298268196) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 122479) (lf 7331290688813092) (lf 122479) (lf 122479))) (node (node (lf 14868143220872) (lf 203119) (lf 14868143220872) (lf 14868143220872)) (node (lf 17068599) (lf 8951420279105566) (lf 17068599) (lf 17068599)) (node (lf 8600134121530564) (lf 17622165946428) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34557254377) (lf 6627329169190954) (lf 34557254377) (lf 34557254377))) (node (node (lf 14103629349) (lf 24471694376) (lf 14103629349) (lf 14103629349)) (node (lf 17062194719) (lf 7260510700989484) (lf 17062194719) (lf 17062194719)) (node (lf 47693) (lf 9020136803563528) (lf 47693) (lf 47693)) (node (lf 33355379) (lf 8177091893829682) (lf 33355379) (lf 33355379)))) (node (node (node (lf 70153) (lf 206101) (lf 70153) (lf 70153)) (node (lf 31856089765) (lf 7258858749180952) (lf 31856089765) (lf 31856089765)) (node (lf 28104298121) (lf 7895343110854714) (lf 28104298121) (lf 28104298121)) (node (lf 29676073) (lf 6909076073117716) (lf 29676073) (lf 29676073))) (node (node (lf 7400970914441363) (lf 211277) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25950509737) (lf 7259821627168798) (lf 25950509737) (lf 25950509737)) (node (lf 8389164252632206) (lf 14523476500522) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32409243343) (lf 9021514951204900) (lf 32409243343) (lf 32409243343))) (node (node (lf 29577262228) (lf 217465) (lf 29577262228) (lf 29577262228)) (node (lf 25818386584) (lf 27692932136) (lf 25818386584) (lf 25818386584)) (node (lf 108183) (lf 8383657005292552) (lf 108183) (lf 108183)) (node (lf 124531) (lf 14316489178154) (lf 124531) (lf 124531))) (node (node (lf 14107824649) (lf 27425544236) (lf 14107824649) (lf 14107824649)) (node (lf 33849919) (lf 6556823522405422) (lf 33849919) (lf 33849919)) (node (lf 33866321) (lf 8601222870259720) (lf 33866321) (lf 33866321)) (node (lf 13378873891797052) (lf 8177092699136056) (lf 13378873891797052) (lf 13378873891797052))))) (node (node (node (node (lf 9735) (lf 33881697) (lf 8177093236006972) (lf 9735)) (node (lf 31321313929) (lf 108628) (lf 31321313929) (lf 31321313929)) (node (lf 100933) (lf 27428165686) (lf 100933) (lf 100933)) (node (lf 124651) (lf 6627325411094542) (lf 124651) (lf 124651))) (node (node (lf 19668491) (lf 203051) (lf 19668491) (lf 19668491)) (node (lf 6319525391) (lf 24467500056) (lf 6319525391) (lf 6319525391)) (node (lf 28089931) (lf 8458845508642894) (lf 28089931) (lf 28089931)) (node (lf 28087851) (lf 6485628801799204) (lf 28087851) (lf 28087851))) (node (node (lf 41759383) (lf 218455) (lf 41759383) (lf 41759383)) (node (lf 32529542323) (lf 30106239006) (lf 32529542323) (lf 32529542323)) (node (lf 30253883081) (lf 28366109744) (lf 30253883081) (lf 30253883081)) (node (lf 15195757105) (lf 12941558052902) (lf 15195757105) (lf 15195757105))) (node (node (lf 30781297317) (lf 23125317656) (lf 30781297317) (lf 30781297317)) (node (lf 17205014647962) (lf 7262021992618024) (lf 17205014647962) (lf 17205014647962)) (node (lf 59093657) (lf 8174200038640648) (lf 59093657) (lf 59093657)) (node (lf 60983) (lf 8316179847344176) (lf 60983) (lf 60983)))) (node (node (node (lf 70277) (lf 34560926401) (lf 16793889441854) (lf 70277)) (node (lf 31590276779) (lf 26893914176) (lf 31590276779) (lf 31590276779)) (node (lf 101959) (lf 30117249096) (lf 101959) (lf 101959)) (node (lf 64346853) (lf 8319473818849294) (lf 64346853) (lf 64346853))) (node (node (lf 105133) (lf 220471) (lf 105133) (lf 105133)) (node (lf 32123999911) (lf 7190826466705432) (lf 32123999911) (lf 32123999911)) (node (lf 54893259) (lf 15346493835284) (lf 54893259) (lf 54893259)) (node (lf 28613165) (lf 8597103459721252) (lf 28613165) (lf 28613165))) (node (node (lf 5047131659050690568) (lf 199017) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 24878343831) (lf 7261196016713758) (lf 24878343831) (lf 24878343831)) (node (lf 124627) (lf 15352409923644) (lf 124627) (lf 124627)) (node (lf 6633810031209926736) (lf 8601226896791590) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 31052354215) (lf 24469072926) (lf 31052354215) (lf 31052354215)) (node (lf 8740695583) (lf 8456229605104684) (lf 8740695583) (lf 8740695583)) (node (lf 128723) (lf 6627324605788168) (lf 128723) (lf 128723)) (node (lf 33870393) (lf 8598479459878960) (lf 33870393) (lf 33870393)))) (node (node (node (lf 10235399) (lf 222127) (lf 8601232533936208) (lf 10235399)) (node (lf 14645746213) (lf 30118821966) (lf 14645746213) (lf 14645746213)) (node (lf 14114132549) (lf 7894105623393334) (lf 14114132549) (lf 14114132549)) (node (lf 64869095) (lf 7330051590738964) (lf 64869095) (lf 64869095))) (node (node (lf 11978432910470) (lf 198981) (lf 11978432910470) (lf 11978432910470)) (node (lf 10700453750265896) (lf 6555859302240286) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 6020685853485732934) (lf 14527769911332) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17074804303) (lf 8597928093448228) (lf 17074804303) (lf 17074804303))) (node (node (lf 79499) (lf 213361) (lf 79499) (lf 79499)) (node (lf 17068585) (lf 6767241756432424) (lf 17068585) (lf 17068585)) (node (lf 48729) (lf 16799258171487) (lf 48729) (lf 48729)) (node (lf 34557254321) (lf 8175441552633898) (lf 34557254321) (lf 34557254321))) (node (node (lf 7661178377) (lf 27424495656) (lf 7661178377) (lf 7661178377)) (node (lf 5733016363415919646) (lf 7190416834196524) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 58043085) (lf 16373517941768) (lf 58043085) (lf 58043085)) (node (lf 66975419) (lf 8175718309591096) (lf 66975419) (lf 66975419)))) (node (node (node (lf 4758337233296296964) (lf 215327) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 49633957) (lf 8947708622027800) (lf 49633957) (lf 49633957)) (node (lf 31329718981) (lf 8952248670928954) (lf 31329718981) (lf 31329718981)) (node (lf 32407670473) (lf 8386819711858708) (lf 32407670473) (lf 32407670473))) (node (node (lf 18969802318852) (lf 210255) (lf 18969802318852) (lf 18969802318852)) (node (lf 13217941772456) (lf 6415534129699870) (lf 13217941772456) (lf 13217941772456)) (node (lf 10892384841) (lf 14525087119402) (lf 10892384841) (lf 10892384841)) (node (lf 32409231023) (lf 9023164218658852) (lf 32409231023) (lf 32409231023))) (node (node (lf 29838095510) (lf 201607) (lf 29838095510) (lf 29838095510)) (node (lf 8202774059) (lf 6556822717099048) (lf 8202774059) (lf 8202774059)) (node (lf 126615) (lf 8313700577454088) (lf 126615) (lf 126615)) (node (lf 65923827) (lf 17615036644394) (lf 65923827) (lf 65923827))) (node (node (lf 31317118629) (lf 34136456236) (lf 31317118629) (lf 31317118629)) (node (lf 17070641) (lf 7894104549651502) (lf 17070641) (lf 17070641)) (node (lf 15491736383696) (lf 5992632319232014) (lf 15491736383696) (lf 15491736383696)) (node (lf 130687) (lf 8601229312710712) (lf 130687) (lf 130687))))) (node (node (node (node (lf 75397) (lf 33881665) (lf 9021518172430396) (lf 75397)) (node (lf 8175441434724488) (lf 25012237366) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 11406619798702596) (lf 32260022326) (lf 11406619798702596) (lf 11406619798702596)) (node (lf 30724709) (lf 8597650262749198) (lf 30724709) (lf 30724709))) (node (node (lf 79499) (lf 212269) (lf 79499) (lf 79499)) (node (lf 14910510607) (lf 27420301336) (lf 14910510607) (lf 14910510607)) (node (lf 61710027) (lf 8953353282838624) (lf 61710027) (lf 61710027)) (node (lf 62248619) (lf 8174478674646052) (lf 62248619) (lf 62248619))) (node (node (lf 48049811) (lf 218459) (lf 48049811) (lf 48049811)) (node (lf 93751) (lf 6767927609027614) (lf 93751) (lf 93751)) (node (lf 32401365705) (lf 15972895346736) (lf 32401365705) (lf 32401365705)) (node (lf 17343766097) (lf 8316453383075878) (lf 17343766097) (lf 17343766097))) (node (node (lf 30645766788) (lf 25809682456) (lf 30645766788) (lf 30645766788)) (node (lf 17070637) (lf 8458428091505704) (lf 17070637) (lf 17070637)) (node (lf 42571) (lf 6626362533106696) (lf 42571) (lf 42571)) (node (lf 64874167) (lf 6909079831214128) (lf 64874167) (lf 64874167)))) (node (node (node (lf 76421) (lf 34560663744) (lf 16798721298494) (lf 76421)) (node (lf 16105367230090) (lf 32262643776) (lf 16105367230090) (lf 16105367230090)) (node (lf 54366919) (lf 34144844876) (lf 54366919) (lf 54366919)) (node (lf 64342693) (lf 9023436143777806) (lf 64342693) (lf 64342693))) (node (node (lf 9502945590383622) (lf 210235) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 16378903745702) (lf 7261744967225368) (lf 16378903745702) (lf 16378903745702)) (node (lf 31864494789) (lf 16247765915668) (lf 31864494789) (lf 31864494789)) (node (lf 32408718029) (lf 12666411708452) (lf 32408718029) (lf 32408718029))) (node (node (lf 24870464137) (lf 209257) (lf 24870464137) (lf 24870464137)) (node (lf 24608853655) (lf 7261745772531742) (lf 24608853655) (lf 24608853655)) (node (lf 15725791765) (lf 16246165788732) (lf 15725791765) (lf 15725791765)) (node (lf 32409246441) (lf 7330466860392490) (lf 32409246441) (lf 32409246441))) (node (node (lf 15829952975015) (lf 27421874206) (lf 15829952975015) (lf 15829952975015)) (node (lf 8471211567) (lf 25814925356) (lf 8471211567) (lf 8471211567)) (node (lf 128667) (lf 8597649457442824) (lf 128667) (lf 128667)) (node (lf 13238135866568760) (lf 9023165829271600) (lf 13238135866568760) (lf 13238135866568760)))) (node (node (node (lf 43848327) (lf 206089) (lf 8601235755161704) (lf 43848327)) (node (lf 46488235) (lf 32267886676) (lf 46488235) (lf 46488235)) (node (lf 14112033289) (lf 7895342573983798) (lf 14112033289) (lf 14112033289)) (node (lf 62770855) (lf 6626776460582932) (lf 62770855) (lf 62770855))) (node (node (lf 14179607584390) (lf 206149) (lf 14179607584390) (lf 14179607584390)) (node (lf 10703754299202600) (lf 7259546749259806) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 32132931275) (lf 16247770109988) (lf 32132931275) (lf 32132931275)) (node (lf 6597710796861000750) (lf 16239836560420) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 49102491) (lf 219505) (lf 49102491) (lf 49102491)) (node (lf 25952612009) (lf 7189591663598632) (lf 25952612009) (lf 25952612009)) (node (lf 6165082517612825622) (lf 17624990548084) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32407659185) (lf 6909079025907754) (lf 32407659185) (lf 32407659185))) (node (node (lf 6587435529) (lf 32256352296) (lf 6587435529) (lf 6587435529)) (node (lf 8740698673) (lf 8458291189422124) (lf 8740698673) (lf 8740698673)) (node (lf 48719) (lf 8317823746088968) (lf 48719) (lf 48719)) (node (lf 33879661) (lf 9020143246014520) (lf 33879661) (lf 33879661)))) (node (node (node (lf 27017941639) (lf 202021) (lf 27017941639) (lf 27017941639)) (node (lf 89647) (lf 7048439709847576) (lf 89647) (lf 89647)) (node (lf 31327621769) (lf 8458293873776704) (lf 31327621769) (lf 31327621769)) (node (lf 31332864681) (lf 9023436949084180) (lf 31332864681) (lf 31332864681))) (node (node (lf 40184467) (lf 206161) (lf 40184467) (lf 40184467)) (node (lf 16518490708136) (lf 7259959066123294) (lf 16518490708136) (lf 16518490708136)) (node (lf 15187877449) (lf 14527771484202) (lf 15187877449) (lf 15187877449)) (node (lf 34288291503) (lf 9023576535522340) (lf 34288291503) (lf 34288291503))) (node (node (lf 17055257) (lf 215421) (lf 17055257) (lf 17055257)) (node (lf 5660817894048289818) (lf 6768203829113896) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 23374409) (lf 6485212726839304) (lf 23374409) (lf 23374409)) (node (lf 125557) (lf 8317828309491754) (lf 125557) (lf 125557))) (node (node (lf 24874667657) (lf 26889195566) (lf 24874667657) (lf 24874667657)) (node (lf 33849905) (lf 7261198164197422) (lf 33849905) (lf 33849905)) (node (lf 52837) (lf 8174063404992526) (lf 52837) (lf 52837)) (node (lf 6886012574028577854) (lf 14318905097276) (lf 6886012574028577854) (lf 6886012574028577854))))) (node (node (node (node (lf 19632032900) (lf 66113) (lf 9023167439884348) (lf 19632032900)) (node (lf 10488934797694474) (lf 32260022326) (lf 10488934797694474) (lf 10488934797694474)) (node (lf 28641168005) (lf 30113579066) (lf 28641168005) (lf 28641168005)) (node (lf 28625445) (lf 7331287736023054) (lf 28625445) (lf 28625445))) (node (node (lf 44899979) (lf 207153) (lf 44899979) (lf 44899979)) (node (lf 14914706959) (lf 32252157976) (lf 14914706959) (lf 14914706959)) (node (lf 10891859525) (lf 15348101308424) (lf 10891859525) (lf 10891859525)) (node (lf 65918635) (lf 9018903611069476) (lf 65918635) (lf 65918635))) (node (node (lf 6414433838244998) (lf 215393) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 7664848407) (lf 7190414955148318) (lf 7664848407) (lf 7664848407)) (node (lf 16520780028104) (lf 24717851704) (lf 16520780028104) (lf 16520780028104)) (node (lf 15195230801) (lf 16377544473638) (lf 15195230801) (lf 15195230801))) (node (node (lf 10347922430381574) (lf 28494047256) (lf 10347922430381574) (lf 10347922430381574)) (node (lf 49641133) (lf 8951421621282856) (lf 49641133) (lf 49641133)) (node (lf 113363) (lf 8315212405953544) (lf 113363) (lf 113363)) (node (lf 17487962426550) (lf 8386823469955120) (lf 17487962426550) (lf 17487962426550)))) (node (node (node (lf 51718789) (lf 199555) (lf 8319481066606660) (lf 51718789)) (node (lf 8200149547) (lf 28506630216) (lf 8200149547) (lf 8200149547)) (node (lf 54365831) (lf 30120394836) (lf 54365831) (lf 54365831)) (node (lf 29151847) (lf 6485214337452052) (lf 29151847) (lf 29151847))) (node (node (lf 4866635143709463558) (lf 203069) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 16378768215182) (lf 8458288505067544) (lf 16378768215182) (lf 16378768215182)) (node (lf 31867640517) (lf 15348108648484) (lf 31867640517) (lf 31867640517)) (node (lf 8460567284127916) (lf 8386546981433380) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 14863981684872) (lf 207213) (lf 14863981684872) (lf 14863981684872)) (node (lf 16929735402646) (lf 8950595645378590) (lf 16929735402646) (lf 16929735402646)) (node (lf 6128982939130169364) (lf 16795921606716) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 32409244369) (lf 8597104265027626) (lf 32409244369) (lf 32409244369))) (node (node (lf 86569) (lf 34132786206) (lf 86569) (lf 86569)) (node (lf 17062196783) (lf 34136456236) (lf 17062196783) (lf 17062196783)) (node (lf 25475661) (lf 8175711867140104) (lf 25475661) (lf 25475661)) (node (lf 128635) (lf 8316454993688626) (lf 128635) (lf 128635)))) (node (node (node (lf 52240007) (lf 203023) (lf 9023998516062316) (lf 52240007)) (node (lf 49633963) (lf 21246262296) (lf 49633963) (lf 49633963)) (node (lf 5912387943877872648) (lf 8953347645694006) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 119401) (lf 8315626333429780) (lf 119401) (lf 119401))) (node (node (lf 39660179) (lf 214345) (lf 39660179) (lf 39660179)) (node (lf 32392961709) (lf 8948396622106654) (lf 32392961709) (lf 32392961709)) (node (lf 32132404879) (lf 17622159654948) (lf 32132404879) (lf 32132404879)) (node (lf 34288819947) (lf 8177090014781476) (lf 34288819947) (lf 34288819947))) (node (node (lf 96923) (lf 211321) (lf 96923) (lf 96923)) (node (lf 25818393768) (lf 24471694376) (lf 25818393768) (lf 25818393768)) (node (lf 126681) (lf 6624438387743752) (lf 126681) (lf 126681)) (node (lf 8495820645179568) (lf 8386822664648746) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 14103628297) (lf 24472742956) (lf 14103628297) (lf 14103628297)) (node (lf 17071673) (lf 24473267246) (lf 17071673) (lf 17071673)) (node (lf 114383) (lf 8319473013542920) (lf 114383) (lf 114383)) (node (lf 33872445) (lf 16792278826040) (lf 33872445) (lf 33872445)))) (node (node (node (lf 27022144137) (lf 197927) (lf 27022144137) (lf 27022144137)) (node (lf 14911036971) (lf 23125317656) (lf 14911036971) (lf 14911036971)) (node (lf 8177095005538440) (lf 8952249476235328) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 8460291869348008) (lf 6485353923890212) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 55913093) (lf 214357) (lf 55913093) (lf 55913093)) (node (lf 21043475934259) (lf 8948808938970142) (lf 21043475934259) (lf 21043475934259)) (node (lf 15192072781) (lf 16383600024618) (lf 15192072781) (lf 15192072781)) (node (lf 8460704723606702) (lf 8174478943081510) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 19804110994456) (lf 211867) (lf 19804110994456) (lf 19804110994456)) (node (lf 25416259227) (lf 8949634914874408) (lf 25416259227) (lf 25416259227)) (node (lf 49753) (lf 8174062599686152) (lf 49753) (lf 49753)) (node (lf 32946899156) (lf 8600952555753514) (lf 32946899156) (lf 32946899156))) (node (node (lf 23800924809) (lf 32257925166) (lf 23800924809) (lf 23800924809)) (node (lf 34544646833) (lf 7895341500241966) (lf 34544646833) (lf 34544646833)) (node (lf 58983) (lf 8314938333350926) (lf 58983) (lf 58983)) (node (lf 9024756340350174) (lf 16792815696956) (lf 9024756340350174) (lf 9024756340350174)))))) (node (node (node (node (node (lf 5637) (lf 131713) (lf 8387374836385852) (lf 5637)) (node (lf 24876765833) (lf 102472) (lf 24876765833) (lf 24876765833)) (node (lf 34410428592) (lf 8952247060316206) (lf 34410428592) (lf 34410428592)) (node (lf 124645) (lf 8315213211259918) (lf 124645) (lf 124645))) (node (node (lf 13766483841668) (lf 208167) (lf 13766483841668) (lf 13766483841668)) (node (lf 14914708015) (lf 7048852026711064) (lf 14914708015) (lf 14914708015)) (node (lf 20748875) (lf 8952250549977160) (lf 20748875) (lf 20748875)) (node (lf 29153899) (lf 8385310030842916) (lf 29153899) (lf 29153899))) (node (node (lf 14430743) (lf 213335) (lf 14430743) (lf 14430743)) (node (lf 32662972051) (lf 27421874206) (lf 32662972051) (lf 32662972051)) (node (lf 28105874121) (lf 15349185540144) (lf 28105874121) (lf 28105874121)) (node (lf 15195757161) (lf 6627328632320038) (lf 15195757161) (lf 15195757161))) (node (node (lf 10280714513697284) (lf 221567) (lf 10280714513697284) (lf 10280714513697284)) (node (lf 17205151229098) (lf 7191378370007080) (lf 17205151229098) (lf 17205151229098)) (node (lf 56994505) (lf 6203875186985992) (lf 56994505) (lf 56994505)) (node (lf 64342228) (lf 6627329974497328) (lf 64342228) (lf 64342228)))) (node (node (node (lf 9710085) (lf 33874497) (lf 9023579756747836) (lf 9710085)) (node (lf 25144679083) (lf 30113579066) (lf 25144679083) (lf 25144679083)) (node (lf 15695473642116) (lf 32262643776) (lf 15695473642116) (lf 15695473642116)) (node (lf 64344805) (lf 9020137608869902) (lf 64344805) (lf 64344805))) (node (node (lf 105099) (lf 205107) (lf 105099) (lf 105099)) (node (lf 32124526247) (lf 7894101596861464) (lf 32124526247) (lf 32124526247)) (node (lf 11687544482993220) (lf 15972884860936) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 29678157) (lf 8174890991509540) (lf 29678157) (lf 29678157))) (node (node (lf 14955029) (lf 200035) (lf 14955029) (lf 14955029)) (node (lf 5588619561984091158) (lf 8949633572697118) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 43603) (lf 29979868220) (lf 43603) (lf 43603)) (node (lf 17343763025) (lf 8319477040074790) (lf 17343763025) (lf 17343763025))) (node (node (lf 24607806119) (lf 23126890526) (lf 24607806119) (lf 24607806119)) (node (lf 8740697631) (lf 6556273498151980) (lf 8740697631) (lf 8740697631)) (node (lf 128735) (lf 8174887233413128) (lf 128735) (lf 128735)) (node (lf 33876537) (lf 16791205084208) (lf 33876537) (lf 33876537)))) (node (node (node (lf 10228231) (lf 207763) (lf 8600957656027216) (lf 10228231)) (node (lf 8200149541) (lf 30118297676) (lf 8200149541) (lf 8200149541)) (node (lf 9816541705) (lf 34154282096) (lf 9816541705) (lf 9816541705)) (node (lf 31247911) (lf 6626089265810452) (lf 31247911) (lf 31247911))) (node (node (lf 27824823943) (lf 209815) (lf 27824823943) (lf 27824823943)) (node (lf 15179471401) (lf 8458838260885528) (lf 15179471401) (lf 15179471401)) (node (lf 106063) (lf 15349719267364) (lf 106063) (lf 106063)) (node (lf 17075330639) (lf 8175715625236516) (lf 17075330639) (lf 17075330639))) (node (node (lf 15482395) (lf 205711) (lf 15482395) (lf 15482395)) (node (lf 7664849433) (lf 8953344424468510) (lf 7664849433) (lf 7664849433)) (node (lf 7755433910044820) (lf 16248990390376) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32408720081) (lf 12667217014826) (lf 32408720081) (lf 32408720081))) (node (node (lf 7663276583) (lf 25008567336) (lf 7663276583) (lf 7663276583)) (node (lf 17062190623) (lf 7471616935095340) (lf 17062190623) (lf 17062190623)) (node (lf 59095765) (lf 14311925775368) (lf 59095765) (lf 59095765)) (node (lf 33355323) (lf 12943973972024) (lf 33355323) (lf 33355323)))) (node (node (node (lf 9808654857) (lf 211225) (lf 9808654857) (lf 9808654857)) (node (lf 49636013) (lf 7469964983286808) (lf 49636013) (lf 49636013)) (node (lf 31325523593) (lf 7895892866672698) (lf 31325523593) (lf 31325523593)) (node (lf 15194165801) (lf 7331288541329428) (lf 15194165801) (lf 15194165801))) (node (node (lf 76309) (lf 212301) (lf 76309) (lf 76309)) (node (lf 32392960681) (lf 8456090287101982) (lf 32392960681) (lf 32392960681)) (node (lf 8389164252630158) (lf 15348110221354) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32409243311) (lf 8319476771639332) (lf 32409243311) (lf 32409243311))) (node (node (lf 81439) (lf 219513) (lf 81439) (lf 81439)) (node (lf 95803) (lf 28498241576) (lf 95803) (lf 95803)) (node (lf 114327) (lf 5991532002289672) (lf 114327) (lf 114327)) (node (lf 30729779) (lf 15965762911274) (lf 30729779) (lf 30729779))) (node (node (lf 23800925861) (lf 27693980716) (lf 23800925861) (lf 23800925861)) (node (lf 8740172337) (lf 7893829671742510) (lf 8740172337) (lf 8740172337)) (node (lf 6345578553394901072) (lf 9023435338471432) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 13378873889699900) (lf 8317830188539960) (lf 13378873889699900) (lf 13378873889699900))))) (node (node (node (node (lf 17732043541508) (lf 33881665) (lf 8317830725410876) (lf 17732043541508)) (node (lf 6486041818646664) (lf 114784) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 11428729413) (lf 27696602166) (lf 11428729413) (lf 11428729413)) (node (lf 32542149860) (lf 6908800389902350) (lf 32542149860) (lf 32542149860))) (node (node (lf 11286027) (lf 204075) (lf 11286027) (lf 11286027)) (node (lf 14910510631) (lf 25004373016) (lf 14910510631) (lf 14910510631)) (node (lf 11618137542792714) (lf 8951426721556558) (lf 11618137542792714) (lf 11618137542792714)) (node (lf 62773995) (lf 6626366291203108) (lf 62773995) (lf 62773995))) (node (node (lf 40185479) (lf 210267) (lf 40185479) (lf 40185479)) (node (lf 32528492178) (lf 32253730846) (lf 32528492178) (lf 32528492178)) (node (lf 32401366729) (lf 29976722480) (lf 32401366729) (lf 32401366729)) (node (lf 17343766121) (lf 6909078489036838) (lf 17343766121) (lf 17343766121))) (node (node (lf 23129574020) (lf 23393754136) (lf 23129574020) (lf 23129574020)) (node (lf 96829) (lf 7895340694935592) (lf 96829) (lf 96829)) (node (lf 56988313) (lf 8314937528044552) (lf 56988313) (lf 56988313)) (node (lf 31254071) (lf 8597654826151984) (lf 31254071) (lf 31254071)))) (node (node (node (lf 39129733) (lf 34560918209) (lf 16245742149694) (lf 39129733)) (node (lf 12805221734026) (lf 27430787136) (lf 12805221734026) (lf 12805221734026)) (node (lf 20746823) (lf 32264740936) (lf 20746823) (lf 20746823)) (node (lf 62245573) (lf 8600948797657102) (lf 62245573) (lf 62245573))) (node (node (lf 27425576068) (lf 198969) (lf 27425576068) (lf 27425576068)) (node (lf 32123999887) (lf 7894513913724952) (lf 32123999887) (lf 32123999887)) (node (lf 31863445189) (lf 14522665423892) (lf 31863445189) (lf 31863445189)) (node (lf 6561189211801688108) (lf 9019315927932964) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 20574972553) (lf 201065) (lf 20574972553) (lf 20574972553)) (node (lf 33200369331) (lf 7472302250819614) (lf 33200369331) (lf 33200369331)) (node (lf 108179) (lf 15971287879740) (lf 108179) (lf 108179)) (node (lf 6633810031209914416) (lf 9023989120821286) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 24607805063) (lf 25005945886) (lf 24607805063) (lf 24607805063)) (node (lf 17062723127) (lf 8948810818018348) (lf 17062723127) (lf 17062723127)) (node (lf 108187) (lf 7331012052807688) (lf 108187) (lf 108187)) (node (lf 33862201) (lf 8599304093605936) (lf 33862201) (lf 33862201)))) (node (node (node (lf 18632199) (lf 198921) (lf 9023445002147920) (lf 18632199)) (node (lf 10562741395806762) (lf 32266313806) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 10890807817) (lf 8949636793922614) (lf 10890807817) (lf 10890807817)) (node (lf 61198023) (lf 8174476527162388) (lf 61198023) (lf 61198023))) (node (node (lf 14177456166022) (lf 200005) (lf 14177456166022) (lf 14177456166022)) (node (lf 5480322201191733288) (lf 6766965536346142) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 6020121941324106766) (lf 15352403632164) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 14925209135) (lf 9020140561659940) (lf 14925209135) (lf 14925209135))) (node (node (lf 95899) (lf 215409) (lf 95899) (lf 95899)) (node (lf 17068569) (lf 23397948456) (lf 17068569) (lf 17068569)) (node (lf 61017) (lf 17623916806252) (lf 61017) (lf 61017)) (node (lf 32408707761) (lf 8316179042037802) (lf 32408707761) (lf 32408707761))) (node (node (lf 14107824679) (lf 27692932136) (lf 14107824679) (lf 14107824679)) (node (lf 5733016363414871070) (lf 8457054238831660) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 113365) (lf 7331836686534664) (lf 113365) (lf 113365)) (node (lf 65922747) (lf 8316455798995000) (lf 65922747) (lf 65922747)))) (node (node (node (lf 9293627408781830) (lf 198945) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 62216869) (lf 22588444696) (lf 62216869) (lf 62216869)) (node (lf 31325522569) (lf 8953348182564922) (lf 31325522569) (lf 31325522569)) (node (lf 32407670441) (lf 9020138414176276) (lf 32407670441) (lf 32407670441))) (node (node (lf 9716662359303172) (lf 215375) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 16516476655784) (lf 6556271619103774) (lf 16516476655784) (lf 16516476655784)) (node (lf 13040393805) (lf 15349720840234) (lf 13040393805) (lf 13040393805)) (node (lf 34288293583) (lf 8390120394250276) (lf 34288293583) (lf 34288293583))) (node (node (lf 29838095502) (lf 211325) (lf 29838095502) (lf 29838095502)) (node (lf 8202774043) (lf 7049403930012712) (lf 8202774043) (lf 8202774043)) (node (lf 8670640303869078) (lf 5851894024521736) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 64349875) (lf 7331841249937450) (lf 64349875) (lf 64349875))) (node (node (lf 24876765863) (lf 89134) (lf 24876765863) (lf 24876765863)) (node (lf 17068593) (lf 8949635720180782) (lf 17068593) (lf 17068593)) (node (lf 17622443342040) (lf 6485213532145678) (lf 17622443342040) (lf 17622443342040)) (node (lf 17347436095) (lf 9023441780922424) (lf 17347436095) (lf 17347436095))))) (node (node (node (node (lf 71303) (lf 17347437153) (lf 8319479992864828) (lf 71303)) (node (lf 8175442375036040) (lf 27428165686) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 28642218693) (lf 34139077686) (lf 28642218693) (lf 28642218693)) (node (lf 27576901) (lf 9019862730960910) (lf 27576901) (lf 27576901))) (node (node (lf 87691) (lf 198961) (lf 87691) (lf 87691)) (node (lf 8468057615) (lf 27688737816) (lf 8468057615) (lf 8468057615)) (node (lf 54367883) (lf 28364553770) (lf 54367883) (lf 54367883)) (node (lf 65920747) (lf 8315216164049956) (lf 65920747) (lf 65920747))) (node (node (lf 41758343) (lf 207763) (lf 41758343) (lf 41758343)) (node (lf 8470687283) (lf 7893827524258846) (lf 8470687283) (lf 8470687283)) (node (lf 32405562061) (lf 16246162642992) (lf 32405562061) (lf 32405562061)) (node (lf 17343766065) (lf 8386822127777830) (lf 17343766065) (lf 17343766065))) (node (node (lf 30646815364) (lf 26883428376) (lf 30646815364) (lf 30646815364)) (node (lf 21723960603692) (lf 8951009304419368) (lf 21723960603692) (lf 21723960603692)) (node (lf 63059) (lf 11700580930568) (lf 63059) (lf 63059)) (node (lf 66973415) (lf 7331292299425840) (lf 66973415) (lf 66973415)))) (node (node (node (lf 84613) (lf 34560655552) (lf 16799258171454) (lf 84613)) (node (lf 16105367754378) (lf 34141699136) (lf 16105367754378) (lf 16105367754378)) (node (lf 60658375) (lf 28508203086) (lf 60658375) (lf 60658375)) (node (lf 60132005) (lf 9023985899595790) (lf 60132005) (lf 60132005))) (node (node (lf 9505146761122822) (lf 212283) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 8385998717799566) (lf 7472851201331224) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 54893253) (lf 14522669618212) (lf 54893253) (lf 54893253)) (node (lf 32408717997) (lf 7331015810904100) (lf 32408717997) (lf 32408717997))) (node (node (lf 29173822101) (lf 199021) (lf 29173822101) (lf 29173822101)) (node (lf 33199842983) (lf 7472852006637598) (lf 33199842983) (lf 33199842983)) (node (lf 6128983214411523140) (lf 16243057802812) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34557255405) (lf 8174891796815914) (lf 34557255405) (lf 34557255405))) (node (node (lf 15828877659782) (lf 27690310686) (lf 15828877659782) (lf 15828877659782)) (node (lf 8471211551) (lf 27425544236) (lf 8471211551) (lf 8471211551)) (node (lf 8811378329097370) (lf 12937531521032) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 13237448400220216) (lf 8601228238968880) (lf 13237448400220216) (lf 13237448400220216)))) (node (node (node (lf 52236935) (lf 208137) (lf 9023448223373416) (lf 52236935)) (node (lf 31856089771) (lf 34146942036) (lf 31856089771) (lf 31856089771)) (node (lf 14114132489) (lf 8950873744513078) (lf 14114132489) (lf 14114132489)) (node (lf 64868007) (lf 12114508406804) (lf 64868007) (lf 64868007))) (node (node (lf 75283) (lf 209221) (lf 75283) (lf 75283)) (node (lf 10703754299201576) (lf 7470652983365662) (lf 10703754299201576) (lf 10703754299201576)) (node (lf 28105873039) (lf 16383598451748) (lf 28105873039) (lf 28105873039)) (node (lf 6597218146260130862) (lf 17614231338020) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 49100435) (lf 210291) (lf 49100435) (lf 49100435)) (node (lf 25952611993) (lf 7259960408300584) (lf 25952611993) (lf 25952611993)) (node (lf 111315) (lf 17624993693812) (lf 111315) (lf 111315)) (node (lf 34557239985) (lf 7331291494119466) (lf 34557239985) (lf 34557239985))) (node (node (lf 14105727525) (lf 34135407656) (lf 14105727525) (lf 14105727525)) (node (lf 17071677) (lf 8458840945240108) (lf 17071677) (lf 17071677)) (node (lf 65119) (lf 8388192490790920) (lf 65119) (lf 65119)) (node (lf 32303725) (lf 15967641959480) (lf 32303725) (lf 32303725)))) (node (node (node (lf 27022135943) (lf 204069) (lf 27022135943) (lf 27022135943)) (node (lf 6589011495) (lf 7259545943953432) (lf 6589011495) (lf 6589011495)) (node (lf 31329718921) (lf 8950875086690368) (lf 31329718921) (lf 31329718921)) (node (lf 32407655081) (lf 9023986704902164) (lf 32407655081) (lf 32407655081))) (node (node (lf 55913107) (lf 209233) (lf 55913107) (lf 55913107)) (node (lf 91699) (lf 7471065300229150) (lf 91699) (lf 91699)) (node (lf 15192072783) (lf 15352405205034) (lf 15192072783) (lf 15192072783)) (node (lf 34288279215) (lf 9023988852385828) (lf 34288279215) (lf 34288279215))) (node (node (lf 25443865) (lf 217469) (lf 25443865) (lf 25443865)) (node (lf 25416263339) (lf 7049678807921704) (lf 25416263339) (lf 25416263339)) (node (lf 45653) (lf 6625950216243208) (lf 45653) (lf 45653)) (node (lf 60019) (lf 8599303288299562) (lf 60019) (lf 60019))) (node (node (lf 31321313959) (lf 27426068526) (lf 31321313959) (lf 31321313959)) (node (lf 5769115597764849712) (lf 7472304398303278) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 54885) (lf 8314800894396430) (lf 54885) (lf 54885)) (node (lf 6886012573489609790) (lf 15968178830396) (lf 6886012573489609790) (lf 6886012573489609790))))) (node (node (node (node (lf 68101) (lf 33874529) (lf 8390123615475772) (lf 68101)) (node (lf 10492234943715371) (lf 34139077686) (lf 10492234943715371) (lf 10492234943715371)) (node (lf 30791801541) (lf 32261070906) (lf 30791801541) (lf 30791801541)) (node (lf 30722629) (lf 8175712672446478) (lf 30722629) (lf 30722629))) (node (node (lf 53288587) (lf 208177) (lf 53288587) (lf 53288587)) (node (lf 23802500775) (lf 34131213336) (lf 23802500775) (lf 23802500775)) (node (lf 14649955909) (lf 14525078206472) (lf 14649955909) (lf 14649955909)) (node (lf 61707947) (lf 6486041118662692) (lf 61707947) (lf 61707947))) (node (node (lf 78361) (lf 217441) (lf 78361) (lf 78361)) (node (lf 15986880039) (lf 7260783699850270) (lf 15986880039) (lf 15986880039)) (node (lf 16522794081484) (lf 15971286831160) (lf 16522794081484) (lf 16522794081484)) (node (lf 15195230769) (lf 8317003138893862) (lf 15195230769) (lf 15195230769))) (node (node (lf 10351222040580135) (lf 30104666136) (lf 10351222040580135) (lf 10351222040580135)) (node (lf 50690733) (lf 8459665042096168) (lf 50690733) (lf 50690733)) (node (lf 113355) (lf 8385581150655496) (lf 113355) (lf 113355)) (node (lf 31255145) (lf 8597929704060976) (lf 31255145) (lf 31255145)))) (node (node (node (lf 51726981) (lf 199939) (lf 8600956045414468) (lf 51726981)) (node (lf 14642600491) (lf 30117249096) (lf 14642600491) (lf 14642600491)) (node (lf 15833181032070) (lf 32267886676) (lf 15833181032070) (lf 15833181032070)) (node (lf 31248999) (lf 6625951826855956) (lf 31248999) (lf 31248999))) (node (node (lf 23529856651) (lf 197951) (lf 23529856651) (lf 23529856651)) (node (lf 90673) (lf 8950869717981208) (lf 90673) (lf 90673)) (node (lf 58038981) (lf 15349182394404) (lf 58038981) (lf 58038981)) (node (lf 16524545464492) (lf 8597653215539236) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 14868143221908) (lf 209261) (lf 14868143221908) (lf 14868143221908)) (node (lf 16929735396502) (lf 8458289310373918) (lf 16929735396502) (lf 16929735396502)) (node (lf 32940337861) (lf 17617452574268) (lf 32940337861) (lf 32940337861)) (node (lf 32409244337) (lf 9019316733239338) (lf 32409244337) (lf 32409244337))) (node (node (lf 6587436581) (lf 23129511976) (lf 6587436581) (lf 6587436581)) (node (lf 17062196767) (lf 6556823253969964) (lf 17062196767) (lf 17062196767)) (node (lf 49757) (lf 8316449356544008) (lf 49757) (lf 49757)) (node (lf 65147) (lf 9020142440708146) (lf 65147) (lf 65147)))) (node (node (node (lf 43855495) (lf 204047) (lf 43855495) (lf 43855495)) (node (lf 31859235499) (lf 6766277536267288) (lf 31859235499) (lf 31859235499)) (node (lf 5912387943877871624) (lf 7050093540704314) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 27577929) (lf 6627326216400916) (lf 27577929) (lf 27577929))) (node (node (lf 47000211) (lf 216393) (lf 47000211) (lf 47000211)) (node (lf 25950510761) (lf 6133921711937566) (lf 25950510761) (lf 25950510761)) (node (lf 32132402831) (lf 14522670142502) (lf 32132402831) (lf 32132402831)) (node (lf 32409245391) (lf 8317827504185380) (lf 32409245391) (lf 32409245391))) (node (node (lf 96917) (lf 213369) (lf 96917) (lf 96917)) (node (lf 25818393752) (lf 25008567336) (lf 25818393752) (lf 25818393752)) (node (lf 111255) (lf 9776435567624) (lf 111255) (lf 111255)) (node (lf 9023792654426288) (lf 8597928898754602) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 7663276553) (lf 25009615916) (lf 7663276553) (lf 7663276553)) (node (lf 17331158585) (lf 26889195566) (lf 17331158585) (lf 17331158585)) (node (lf 130783) (lf 8389841758244872) (lf 130783) (lf 130783)) (node (lf 30726717) (lf 17616915692600) (lf 30726717) (lf 30726717)))) (node (node (node (lf 11565309168772) (lf 200999) (lf 11565309168772) (lf 11565309168772)) (node (lf 8468586023) (lf 6556133374842904) (lf 8468586023) (lf 8468586023)) (node (lf 8177644761352328) (lf 8953348987871296) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16042568028328) (lf 6626091413294116) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 14588969297028) (lf 217429) (lf 14588969297028) (lf 14588969297028)) (node (lf 21043474884114) (lf 24469072926) (lf 21043474884114) (lf 21043474884114)) (node (lf 15192072777) (lf 16385210637354) (lf 15192072777) (lf 15192072777)) (node (lf 8953355324464302) (lf 8315216432485414) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 84517) (lf 213375) (lf 84517) (lf 84517)) (node (lf 33738290859) (lf 7261197358891048) (lf 33738290859) (lf 33738290859)) (node (lf 25473561) (lf 8314800089090056) (lf 25473561) (lf 25473561)) (node (lf 64349412) (lf 9023165023965226) (lf 64349412) (lf 64349412))) (node (node (lf 31319216805) (lf 34136980526) (lf 31319216805) (lf 31319216805)) (node (lf 34544644785) (lf 7473266470984750) (lf 34544644785) (lf 34544644785)) (node (lf 58987) (lf 6485625849009166) (lf 58987) (lf 58987)) (node (lf 17626477227230) (lf 17617452563516) (lf 17626477227230) (lf 17626477227230)))))) (node (node (node (node (node (lf 9733) (lf 66175) (lf 8598481070491708) (lf 9733)) (node (lf 31321318057) (lf 104524) (lf 31321318057) (lf 31321318057)) (node (lf 34410426544) (lf 25012237366) (lf 34410426544) (lf 34410426544)) (node (lf 120551) (lf 8385581955961870) (lf 120551) (lf 120551))) (node (node (lf 71179) (lf 197931) (lf 71179) (lf 71179)) (node (lf 14911036943) (lf 7259958260816920) (lf 14911036943) (lf 14911036943)) (node (lf 28088907) (lf 8459669873934412) (lf 28088907) (lf 28088907)) (node (lf 28628523) (lf 9018628733160484) (lf 28628523) (lf 28628523))) (node (node (lf 14433815) (lf 214359) (lf 14433815) (lf 14433815)) (node (lf 32664020627) (lf 27690310686) (lf 32664020627) (lf 32664020627)) (node (lf 30253883085) (lf 14525088692272) (lf 30253883085) (lf 30253883085)) (node (lf 17343766125) (lf 8175441015762982) (lf 17343766125) (lf 17343766125))) (node (node (lf 20079519484420) (lf 21246262296) (lf 20079519484420) (lf 20079519484420)) (node (lf 17205151229082) (lf 7472853348814888) (lf 17205151229082) (lf 17205151229082)) (node (lf 56994457) (lf 6626087655197704) (lf 56994457) (lf 56994457)) (node (lf 126583) (lf 12668022321200) (lf 126583) (lf 126583)))) (node (node (node (lf 18098693) (lf 33866305) (lf 9023992073611324) (lf 18098693)) (node (lf 31590275755) (lf 32261070906) (lf 31590275755) (lf 31590275755)) (node (lf 15696547383940) (lf 27701320776) (lf 15696547383940) (lf 15696547383940)) (node (lf 61196997) (lf 8317824551395342) (lf 61196997) (lf 61196997))) (node (node (lf 88709) (lf 210231) (lf 88709) (lf 88709)) (node (lf 32124526223) (lf 8457051554477080) (lf 32124526223) (lf 32124526223)) (node (lf 11688645606021706) (lf 14522663851022) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 29678125) (lf 8315628480913444) (lf 29678125) (lf 29678125))) (node (node (lf 7656974857) (lf 202083) (lf 7656974857) (lf 7656974857)) (node (lf 5588619561984085014) (lf 7050089782607902) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 58963) (lf 14526165583932) (lf 58963) (lf 58963)) (node (lf 17343762993) (lf 8389845784776742) (lf 17343762993) (lf 17343762993))) (node (node (lf 23532490375) (lf 23395327006) (lf 23532490375) (lf 23532490375)) (node (lf 17062723131) (lf 6767379732257836) (lf 17062723131) (lf 17062723131)) (node (lf 114331) (lf 8315624722817032) (lf 114331) (lf 114331)) (node (lf 30724665) (lf 17615841950768) (lf 30724665) (lf 30724665)))) (node (node (node (lf 18616839) (lf 208131) (lf 9023170124238928) (lf 18616839)) (node (lf 14642600485) (lf 32265789516) (lf 14642600485) (lf 14642600485)) (node (lf 14114132551) (lf 6768205708162102) (lf 14114132551) (lf 14114132551)) (node (lf 27037223) (lf 6204151675507732) (lf 27037223) (lf 27037223))) (node (node (lf 27829018247) (lf 220481) (lf 27829018247) (lf 27829018247)) (node (lf 15183667757) (lf 8951419473799192) (lf 15183667757) (lf 15183667757)) (node (lf 14919441991) (lf 29973576740) (lf 14919441991) (lf 14919441991)) (node (lf 17075330607) (lf 8316453114640420) (lf 17075330607) (lf 17075330607))) (node (node (lf 81563) (lf 209263) (lf 81563) (lf 81563)) (node (lf 14970409) (lf 23129511976) (lf 14970409) (lf 14970409)) (node (lf 8600134121530516) (lf 16799258171475) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32408720049) (lf 6908804147998762) (lf 32408720049) (lf 32408720049))) (node (node (lf 6587436553) (lf 25813876776) (lf 6587436553) (lf 6587436553)) (node (lf 5730834862954798110) (lf 8456779360922668) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 59095757) (lf 15961199508488) (lf 59095757) (lf 59095757)) (node (lf 66975475) (lf 6909080904955960) (lf 66975475) (lf 66975475)))) (node (node (node (lf 9291426234108932) (lf 220441) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 31859237549) (lf 7892177451498520) (lf 31859237549) (lf 31859237549)) (node (lf 31327621829) (lf 8458842824288314) (lf 31327621829) (lf 31327621829)) (node (lf 27562537) (lf 8175713477752852) (lf 27562537) (lf 27562537))) (node (node (lf 11415071251) (lf 216397) (lf 11415071251) (lf 11415071251)) (node (lf 32397157037) (lf 8948671500015646) (lf 32397157037) (lf 32397157037)) (node (lf 8389164117101710) (lf 14523744937002) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288819919) (lf 8389845516341284) (lf 34288819919) (lf 34288819919))) (node (node (lf 16530959) (lf 221561) (lf 16530959) (lf 16530959)) (node (lf 8471737907) (lf 32256352296) (lf 8471737907) (lf 8471737907)) (node (lf 126663) (lf 6624850704607240) (lf 126663) (lf 126663)) (node (lf 6669628066400871474) (lf 16240641866794) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 24874667685) (lf 30109909036) (lf 24874667685) (lf 24874667685)) (node (lf 17070649) (lf 8949360842271790) (lf 17070649) (lf 17070649)) (node (lf 34553049809) (lf 9023985094289416) (lf 34553049809) (lf 34553049809)) (node (lf 13378460767533116) (lf 8319479455993912) (lf 13378460767533116) (lf 13378460767533116))))) (node (node (node (node (lf 69253) (lf 33881713) (lf 8388199470112828) (lf 69253)) (node (lf 8175442375036068) (lf 122992) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 11406618723912196) (lf 28501911606) (lf 11406618723912196) (lf 11406618723912196)) (node (lf 117349) (lf 8175437794537486) (lf 117349) (lf 117349))) (node (node (lf 19682827) (lf 207147) (lf 19682827) (lf 19682827)) (node (lf 8468059663) (lf 25809682456) (lf 8468059663) (lf 8468059663)) (node (lf 54368971) (lf 8952252160589908) (lf 54368971) (lf 54368971)) (node (lf 65919723) (lf 11704339026980) (lf 65919723) (lf 65919723))) (node (node (lf 48050839) (lf 212315) (lf 48050839) (lf 48050839)) (node (lf 32529540754) (lf 34132786206) (lf 32529540754) (lf 32529540754)) (node (lf 32405562063) (lf 15350796159024) (lf 32405562063) (lf 32405562063)) (node (lf 15195755089) (lf 7331290957248550) (lf 15195755089) (lf 15195755089))) (node (node (lf 30646816933) (lf 77848) (lf 30646816933) (lf 30646816933)) (node (lf 17070651) (lf 8458290652551208) (lf 17070651) (lf 17070651)) (node (lf 48733) (lf 8385306272746504) (lf 48733) (lf 48733)) (node (lf 33353271) (lf 9019867294363696) (lf 33353271) (lf 33353271)))) (node (node (node (lf 43324037) (lf 34557248193) (lf 16795500060734) (lf 43324037)) (node (lf 16105367754923) (lf 27699223616) (lf 16105367754923) (lf 16105367754923)) (node (lf 27038279) (lf 34143796296) (lf 27038279) (lf 27038279)) (node (lf 62245541) (lf 8390117441460238) (lf 62245541) (lf 62245541))) (node (node (lf 73231) (lf 201017) (lf 73231) (lf 73231)) (node (lf 32123997839) (lf 8457463871340568) (lf 32123997839) (lf 32123997839)) (node (lf 53843653) (lf 15348104454164) (lf 53843653) (lf 53843653)) (node (lf 32408721101) (lf 6626916047021092) (lf 32408721101) (lf 32408721101))) (node (node (lf 24870465173) (lf 202089) (lf 24870465173) (lf 24870465173)) (node (lf 24878337687) (lf 8457464676646942) (lf 24878337687) (lf 24878337687)) (node (lf 109141) (lf 15972898492476) (lf 109141) (lf 109141)) (node (lf 6633810031208865840) (lf 6486041923969066) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 31052357287) (lf 25811255326) (lf 31052357287) (lf 31052357287)) (node (lf 17062723119) (lf 24472742956) (lf 17062723119) (lf 17062723119)) (node (lf 128715) (lf 8175436989231112) (lf 128715) (lf 128715)) (node (lf 13238135866576984) (lf 8319478382252080) (lf 13238135866576984) (lf 13238135866576984)))) (node (node (node (lf 37556871) (lf 200969) (lf 9023994757965904) (lf 37556871)) (node (lf 23801976485) (lf 34145369166) (lf 23801976485) (lf 23801976485)) (node (lf 14116229701) (lf 7894517940256822) (lf 14116229701) (lf 14116229701)) (node (lf 61197991) (lf 8315214016566292) (lf 61197991) (lf 61197991))) (node (node (lf 14179603649670) (lf 202053) (lf 14179603649670) (lf 14179603649670)) (node (lf 10703752285149224) (lf 7048440515153950) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 6020685853350202382) (lf 15972892200996) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17074789935) (lf 14315683871780) (lf 17074789935) (lf 17074789935))) (node (node (lf 41760403) (lf 216433) (lf 41760403) (lf 41760403)) (node (lf 14963225) (lf 6767379195386920) (lf 14963225) (lf 14963225)) (node (lf 60999) (lf 17623919951980) (lf 60999) (lf 60999)) (node (lf 34557252305) (lf 8386547786739754) (lf 34557252305) (lf 34557252305))) (node (node (lf 14103629321) (lf 28498241576) (lf 14103629321) (lf 14103629321)) (node (lf 98881) (lf 8458016311513132) (lf 98881) (lf 98881)) (node (lf 113357) (lf 8316999112361992) (lf 113357) (lf 113357)) (node (lf 65918651) (lf 8386824543696952) (lf 65918651) (lf 65918651)))) (node (node (node (lf 9293627408781828) (lf 198949) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 62225069) (lf 6415121007530008) (lf 62225069) (lf 62225069)) (node (lf 31329723081) (lf 8458018995867712) (lf 31329723081) (lf 31329723081)) (node (lf 32407669449) (lf 8319474624155668) (lf 32407669449) (lf 32407669449))) (node (node (lf 18977855382532) (lf 216399) (lf 18977855382532) (lf 18977855382532)) (node (lf 16518490709164) (lf 7048852832017438) (lf 16518490709164) (lf 16518490709164)) (node (lf 15187877453) (lf 28364536874) (lf 15187877453) (lf 15187877453)) (node (lf 34288293551) (lf 8601226628356132) (lf 34288293551) (lf 34288293551))) (node (node (lf 29838093454) (lf 212349) (lf 29838093454) (lf 29838093454)) (node (lf 8471209515) (lf 7260510164118568) (lf 8471209515) (lf 8471209515)) (node (lf 111193) (lf 5992631513925640) (lf 111193) (lf 111193)) (node (lf 64874163) (lf 8176266186360874) (lf 64874163) (lf 64874163))) (node (node (lf 23800925833) (lf 24473267246) (lf 23800925833) (lf 23800925833)) (node (lf 17331155505) (lf 7050091930091566) (lf 17331155505) (lf 17331155505)) (node (lf 17622443342032) (lf 6625951021549582) (lf 17622443342032) (lf 17622443342032)) (node (lf 17076903487) (lf 9023991536740408) (lf 17076903487) (lf 17076903487))))) (node (node (node (node (lf 75399) (lf 66161) (lf 8389848737566780) (lf 75399)) (node (lf 8175442375035016) (lf 27696602166) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 30789702341) (lf 26892341306) (lf 30789702341) (lf 30789702341)) (node (lf 27576869) (lf 12938336827406) (lf 27576869) (lf 27576869))) (node (node (lf 104075) (lf 201009) (lf 104075) (lf 104075)) (node (lf 14914706983) (lf 28494047256) (lf 14914706983) (lf 14914706983)) (node (lf 16108059989642) (lf 15346490689544) (lf 16108059989642) (lf 16108059989642)) (node (lf 62772939) (lf 8385584908751908) (lf 62772939) (lf 62772939))) (node (node (lf 48053911) (lf 211297) (lf 48053911) (lf 48053911)) (node (lf 7664854567) (lf 8949358694788126) (lf 7664854567) (lf 7664854567)) (node (lf 32405562057) (lf 16247773255728) (lf 32405562057) (lf 32405562057)) (node (lf 15195742769) (lf 8597928361883686) (lf 15195742769) (lf 15195742769))) (node (node (lf 85543) (lf 27420301336) (lf 85543) (lf 85543)) (node (lf 25953662637) (lf 7895890450753576) (lf 25953662637) (lf 25953662637)) (node (lf 63051) (lf 7330049980126216) (lf 63051) (lf 63051)) (node (lf 66973367) (lf 8175717235849264) (lf 66973367) (lf 66973367)))) (node (node (node (lf 100997) (lf 17695059853504) (lf 17623895038014) (lf 100997)) (node (lf 88621) (lf 27432884296) (lf 88621) (lf 88621)) (node (lf 52792967) (lf 30118821966) (lf 52792967) (lf 52792967)) (node (lf 8601235784829092) (lf 5992633124538388) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 9505146765057546) (lf 198973) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 16378903745678) (lf 8458013627158552) (lf 16378903745678) (lf 16378903745678)) (node (lf 58041037) (lf 15347303339044) (lf 58041037) (lf 58041037)) (node (lf 16524545476812) (lf 8175440747327524) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 29173822089) (lf 200045) (lf 29173822089) (lf 29173822089)) (node (lf 12668992310422) (lf 7895064474849310) (lf 12668992310422) (lf 12668992310422)) (node (lf 6128138514200037396) (lf 16247776401468) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32409246417) (lf 8315629286219818) (lf 32409246417) (lf 32409246417))) (node (node (lf 15829951401606) (lf 30106239006) (lf 15829951401606) (lf 15829951401606)) (node (lf 17062196791) (lf 28499290156) (lf 17062196791) (lf 17062196791)) (node (lf 113245) (lf 6909074462504968) (lf 113245) (lf 113245)) (node (lf 13238135863423032) (lf 9023440707180592) (lf 13238135863423032) (lf 13238135863423032)))) (node (node (node (lf 39657095) (lf 197903) (lf 9023997979191400) (lf 39657095)) (node (lf 45438629) (lf 32271032416) (lf 45438629) (lf 45438629)) (node (lf 5912387943877872708) (lf 8951423500331062) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 60657319) (lf 7330463907602452) (lf 60657319) (lf 60657319))) (node (node (lf 6040083) (lf 211273) (lf 6040083) (lf 6040083)) (node (lf 23802501801) (lf 7892865451577374) (lf 23802501801) (lf 23802501801)) (node (lf 28105870991) (lf 16797525927972) (lf 28105870991) (lf 28105870991)) (node (lf 6597710796860988462) (lf 7331840444631076) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 49100427) (lf 212339) (lf 49100427) (lf 49100427)) (node (lf 24878338713) (lf 8456229068233768) (lf 24878338713) (lf 24878338713)) (node (lf 114393) (lf 5780013451320328) (lf 114393) (lf 114393)) (node (lf 9023792654438608) (lf 8175716430542890) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 7661177353) (lf 23398997036) (lf 7661177353) (lf 7661177353)) (node (lf 17331158589) (lf 8459665578967084) (lf 17331158589) (lf 17331158589)) (node (lf 48671) (lf 8599298724896776) (lf 48671) (lf 48671)) (node (lf 33876589) (lf 16242520915000) (lf 33876589) (lf 33876589)))) (node (node (node (lf 22722974341) (lf 207141) (lf 22722974341) (lf 22722974341)) (node (lf 8468586027) (lf 7470652178059288) (lf 8468586027) (lf 8468586027)) (node (lf 8177645701663940) (lf 8458431312731200) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16524007557320) (lf 5992772710976548) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 40184453) (lf 211285) (lf 40184453) (lf 40184453)) (node (lf 15450533427) (lf 7893277768440862) (lf 15450533427) (lf 15450533427)) (node (lf 13040392777) (lf 15971283161130) (lf 13040392777) (lf 13040392777)) (node (lf 8953355324476622) (lf 6485629070234662) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 25461279) (lf 219517) (lf 25461279) (lf 25461279)) (node (lf 25416263323) (lf 7471891276133416) (lf 25416263323) (lf 25416263323)) (node (lf 23374361) (lf 11288264067080) (lf 23374361) (lf 23374361)) (node (lf 30729813) (lf 8319477576945706) (lf 30729813) (lf 30729813))) (node (node (lf 31317118601) (lf 27694505006) (lf 31317118601) (lf 31317118601)) (node (lf 25953661617) (lf 7894516866514990) (lf 25953661617) (lf 25953661617)) (node (lf 58981) (lf 8385169639098382) (lf 58981) (lf 58981)) (node (lf 34560931567) (lf 16243057785916) (lf 34560931567) (lf 34560931567))))) (node (node (node (node (lf 5509637) (lf 33874497) (lf 8601229849581628) (lf 5509637)) (node (lf 10492233332577802) (lf 25818595386) (lf 10492233332577802) (lf 10492233332577802)) (node (lf 28642216581) (lf 34140126266) (lf 28642216581) (lf 28642216581)) (node (lf 30722597) (lf 8316450161850382) (lf 30722597) (lf 30722597))) (node (node (lf 44906123) (lf 197939) (lf 44906123) (lf 44906123)) (node (lf 23802500751) (lf 7471614250740760) (lf 23802500751) (lf 23802500751)) (node (lf 14651005509) (lf 15349711927304) (lf 14651005509) (lf 14651005509)) (node (lf 8812479994762410) (lf 6626778608066596) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 6565397) (lf 218465) (lf 6565397) (lf 6565397)) (node (lf 8470160935) (lf 7471889933956126) (lf 8470160935) (lf 8470160935)) (node (lf 16522794081480) (lf 16246164740152) (lf 16522794081480) (lf 16522794081480)) (node (lf 17343765073) (lf 8177090283216934) (lf 17343765073) (lf 17343765073))) (node (node (lf 10351220965264902) (lf 32252157976) (lf 10351220965264902) (lf 10351220965264902)) (node (lf 25819444396) (lf 8952246255009832) (lf 25819444396) (lf 25819444396)) (node (lf 128733) (lf 8596687384761352) (lf 128733) (lf 128733)) (node (lf 33877609) (lf 9020142172272688) (lf 33877609) (lf 33877609)))) (node (node (node (lf 69127) (lf 201607) (lf 8601230923323460) (lf 69127)) (node (lf 8199099941) (lf 32264740936) (lf 8199099941) (lf 8199099941)) (node (lf 102985) (lf 34146942036) (lf 102985) (lf 102985)) (node (lf 27577927) (lf 7329639273875476) (lf 27577927) (lf 27577927))) (node (node (lf 27824823947) (lf 201023) (lf 27824823947) (lf 27824823947)) (node (lf 15179472429) (lf 7473263518194712) (lf 15179472429) (lf 15179472429)) (node (lf 62233285) (lf 12941295122468) (lf 62233285) (lf 62233285)) (node (lf 16317982808236) (lf 12941289617444) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 7612489329617032) (lf 197999) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 16929599868054) (lf 8950870523287582) (lf 16929599868054) (lf 16929599868054)) (node (lf 32940337813) (lf 17620555333692) (lf 32940337813) (lf 32940337813)) (node (lf 34557255345) (lf 6626916852327466) (lf 34557255345) (lf 34557255345))) (node (node (lf 7661178405) (lf 23397948456) (lf 7661178405) (lf 7661178405)) (node (lf 8470158879) (lf 7049404466883628) (lf 8470158879) (lf 8470158879)) (node (lf 24422989) (lf 8386818101245960) (lf 24422989) (lf 24422989)) (node (lf 63091) (lf 16241715608626) (lf 63091) (lf 63091)))) (node (node (node (lf 52252295) (lf 206095) (lf 52252295) (lf 52252295)) (node (lf 62216875) (lf 7047752515075096) (lf 62216875) (lf 62216875)) (node (lf 31325523653) (lf 8457468434743354) (lf 31325523653) (lf 31325523653)) (node (lf 27576905) (lf 8316176089247764) (lf 27576905) (lf 27576905))) (node (node (lf 47001235) (lf 218441) (lf 47001235) (lf 47001235)) (node (lf 32392961705) (lf 23126890526) (lf 32392961705) (lf 32392961705)) (node (lf 8389164252632262) (lf 14525086070822) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32409245359) (lf 8388196248887332) (lf 32409245359) (lf 32409245359))) (node (node (lf 113301) (lf 214393) (lf 113301) (lf 113301)) (node (lf 24878076056) (lf 25813876776) (lf 24878076056) (lf 24878076056)) (node (lf 108231) (lf 7328125834763272) (lf 108231) (lf 108231)) (node (lf 9023792653377712) (lf 9020141366966314) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 14107828777) (lf 25814925356) (lf 14107828777) (lf 14107828777)) (node (lf 17071665) (lf 27694505006) (lf 17071665) (lf 17071665)) (node (lf 114335) (lf 8600947992350728) (lf 114335) (lf 114335)) (node (lf 13378873891805276) (lf 8317005554812984) (lf 13378873891805276) (lf 13378873891805276)))) (node (node (node (lf 13764332424324) (lf 202023) (lf 13764332424324) (lf 13764332424324)) (node (lf 6589009423) (lf 7893139524179992) (lf 6589009423) (lf 6589009423)) (node (lf 8177645701663880) (lf 7895344989902920) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16524007542952) (lf 7329778860313636) (lf 16524007542952) (lf 16524007542952))) (node (node (lf 77335) (lf 218453) (lf 77335) (lf 77335)) (node (lf 21043475932690) (lf 25005945886) (lf 21043475932690) (lf 21043475932690)) (node (lf 11829656495364168) (lf 16795916888106) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 8953355323415726) (lf 8596691411293222) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 6050564613) (lf 215423) (lf 6050564613) (lf 6050564613)) (node (lf 25145726619) (lf 7894516061208616) (lf 25145726619) (lf 25145726619)) (node (lf 45641) (lf 8385168833792008) (lf 45641) (lf 45641)) (node (lf 64349396) (lf 8390121199556650) (lf 64349396) (lf 64349396))) (node (node (lf 24874666633) (lf 93238) (lf 24874666633) (lf 24874666633)) (node (lf 25953398960) (lf 8458841213675566) (lf 25953398960) (lf 25953398960)) (node (lf 24342023425124) (lf 6626363338413070) (lf 24342023425124) (lf 24342023425124)) (node (lf 17626477223134) (lf 7331843665856572) (lf 17626477223134) (lf 17626477223134)))))) (node (node (node (node (node (lf 5639) (lf 33881713) (lf 9020693538703420) (lf 5639)) (node (lf 31319216777) (lf 105550) (lf 31319216777) (lf 31319216777)) (node (lf 17618139443376) (lf 26891292726) (lf 17618139443376) (lf 17618139443376)) (node (lf 124647) (lf 6626775655276558) (lf 124647) (lf 124647))) (node (node (lf 11279883) (lf 199979) (lf 11279883) (lf 11279883)) (node (lf 8468059687) (lf 7471064494922776) (lf 8468059687) (lf 8468059687)) (node (lf 20223499) (lf 8952251086848076) (lf 20223499) (lf 20223499)) (node (lf 29152811) (lf 6204153822991396) (lf 29152811) (lf 29152811))) (node (node (lf 40185491) (lf 217431) (lf 40185491) (lf 40185491)) (node (lf 25012299410) (lf 28495620126) (lf 25012299410) (lf 25012299410)) (node (lf 32401366733) (lf 15349722413104) (lf 32401366733) (lf 32401366733)) (node (lf 15195757137) (lf 8316178505166886) (lf 15195757137) (lf 15195757137))) (node (node (lf 20079520532996) (lf 22588444696) (lf 20079520532996) (lf 20079520532996)) (node (lf 17205151224986) (lf 8950596987555880) (lf 17205151224986) (lf 17205151224986)) (node (lf 59093705) (lf 7329775102217224) (lf 59093705) (lf 59093705)) (node (lf 65143) (lf 6908804953305136) (lf 65143) (lf 65143)))) (node (node (node (lf 18106885) (lf 34560926433) (lf 16244131530814) (lf 18106885)) (node (lf 25144678027) (lf 34140126266) (lf 25144678027) (lf 25144678027)) (node (lf 15696548432516) (lf 28506630216) (lf 15696548432516) (lf 15696548432516)) (node (lf 61196965) (lf 8388193296097294) (lf 61196965) (lf 61196965))) (node (node (lf 105093) (lf 219447) (lf 105093) (lf 105093)) (node (lf 23533014671) (lf 7050088977301528) (lf 23533014671) (lf 23533014671)) (node (lf 11688645606021700) (lf 14525079779342) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 15195216429) (lf 8385997225615396) (lf 15195216429) (lf 15195216429))) (node (node (lf 14955017) (lf 209251) (lf 14955017) (lf 14955017)) (node (lf 24878343847) (lf 7190827272011806) (lf 24878343847) (lf 24878343847)) (node (lf 109267) (lf 15350799304764) (lf 109267) (lf 109267)) (node (lf 15194169905) (lf 8390120662685734) (lf 15194169905) (lf 15194169905))) (node (node (lf 24606232199) (lf 80926) (lf 24606232199) (lf 24606232199)) (node (lf 8740695599) (lf 7893279647489068) (lf 8740695599) (lf 8740695599)) (node (lf 108235) (lf 7330599735944200) (lf 108235) (lf 108235)) (node (lf 33870425) (lf 8176266991667248) (lf 33870425) (lf 33870425)))) (node (node (node (lf 10231303) (lf 209815) (lf 8390126299830352) (lf 10231303)) (node (lf 14645748269) (lf 34144844876) (lf 14645748269) (lf 14645748269)) (node (lf 14112034313) (lf 7471893155181622) (lf 14112034313) (lf 14112034313)) (node (lf 62771943) (lf 6485626654315540) (lf 62771943) (lf 62771943))) (node (node (lf 27829026447) (lf 222127) (lf 27829026447) (lf 27829026447)) (node (lf 15183667753) (lf 6415121812836382) (lf 15183667753) (lf 15183667753)) (node (lf 14919441935) (lf 15350793013284) (lf 14919441935) (lf 14919441935)) (node (lf 15195741743) (lf 8386821859342372) (lf 15195741743) (lf 15195741743))) (node (node (lf 79507) (lf 211313) (lf 79507) (lf 79507)) (node (lf 14970393) (lf 6556135522326568) (lf 14970393) (lf 14970393)) (node (lf 8600133718083732) (lf 16799283079276) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34557254353) (lf 7331016616210474) (lf 34557254353) (lf 34557254353))) (node (node (lf 14105727527) (lf 26887622696) (lf 14105727527) (lf 14105727527)) (node (lf 5733016363415923758) (lf 6768204365984812) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 115421) (lf 16236078464008) (lf 115421) (lf 115421)) (node (lf 66975467) (lf 7331293373167672) (lf 66975467) (lf 66975467)))) (node (node (node (lf 9293627404848132) (lf 210207) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 62218925) (lf 8455127409114136) (lf 62218925) (lf 62218925)) (node (lf 28104297097) (lf 8459667458015290) (lf 28104297097) (lf 28104297097)) (node (lf 6489131342348980264) (lf 8316450967156756) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 11415071237) (lf 218445) (lf 11415071237) (lf 11415071237)) (node (lf 32397157033) (lf 23395327006) (lf 32397157033) (lf 32397157033)) (node (lf 107089) (lf 14524550246442) (lf 107089) (lf 107089)) (node (lf 34288819887) (lf 8600951750447140) (lf 34288819887) (lf 34288819887))) (node (node (lf 5155429569463331854) (lf 199555) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471737899) (lf 34135407656) (lf 8471737899) (lf 8471737899)) (node (lf 102039) (lf 7328538151626760) (lf 102039) (lf 102039)) (node (lf 64875251) (lf 16790399777834) (lf 64875251) (lf 64875251))) (node (node (lf 22726658697) (lf 32257400876) (lf 22726658697) (lf 22726658697)) (node (lf 17331157561) (lf 7049679613228078) (lf 17331157561) (lf 17331157561)) (node (lf 9022690991124688) (lf 6624851509913614) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 13378873084393532) (lf 8600954434801720) (lf 13378873084393532) (lf 13378873084393532))))) (node (node (node (node (lf 71301) (lf 33881697) (lf 8599305704218684) (lf 71301)) (node (lf 8174891678910600) (lf 130174) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 11406619797654020) (lf 30112530486) (lf 11406619797654020) (lf 11406619797654020)) (node (lf 28627557) (lf 8316175283941390) (lf 28627557) (lf 28627557))) (node (node (lf 73355) (lf 208171) (lf 73355) (lf 73355)) (node (lf 14914706987) (lf 26883428376) (lf 14914706987) (lf 14914706987)) (node (lf 61709003) (lf 8953351672225876) (lf 61709003) (lf 61709003)) (node (lf 62248651) (lf 7330053738222628) (lf 62248651) (lf 62248651))) (node (node (lf 41758355) (lf 215387) (lf 41758355) (lf 41758355)) (node (lf 16655125669522) (lf 6556821374921758) (lf 16655125669522) (lf 16655125669522)) (node (lf 30253882057) (lf 15352406777904) (lf 30253882057) (lf 30253882057)) (node (lf 15195755057) (lf 8175715893671974) (lf 15195755057) (lf 15195755057))) (node (node (lf 15691170269828) (lf 25004373016) (lf 15691170269828) (lf 15691170269828)) (node (lf 16021037) (lf 8950871865464872) (lf 16021037) (lf 16021037)) (node (lf 63069) (lf 6485625043702792) (lf 63069) (lf 63069)) (node (lf 66973427) (lf 12942900230192) (lf 66973427) (lf 66973427)))) (node (node (node (lf 51712645) (lf 34560663776) (lf 16248963387454) (lf 51712645)) (node (lf 16103756617354) (lf 30115151936) (lf 16103756617354) (lf 16103756617354)) (node (lf 19172871) (lf 27702369356) (lf 19172871) (lf 19172871)) (node (lf 64342725) (lf 8601223675566094) (lf 64342725) (lf 64342725))) (node (node (lf 10615537167) (lf 205113) (lf 10615537167) (lf 10615537167)) (node (lf 12118160657550) (lf 7191376222523416) (lf 12118160657550) (lf 12118160657550)) (node (lf 62233291) (lf 16246155302932) (lf 62233291) (lf 62233291)) (node (lf 32408721069) (lf 6627328363884580) (lf 32408721069) (lf 32408721069))) (node (node (lf 24870465161) (lf 207209) (lf 24870465161) (lf 24870465161)) (node (lf 33200369319) (lf 8950045889560606) (lf 33200369319) (lf 33200369319)) (node (lf 15726848581) (lf 16243057796668) (lf 15726848581) (lf 15726848581)) (node (lf 6633810030940430384) (lf 6626779413372970) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 12530342776454) (lf 26885001246) (lf 12530342776454) (lf 12530342776454)) (node (lf 17062723103) (lf 25009615916) (lf 17062723103) (lf 17062723103)) (node (lf 104091) (lf 8316174478635016) (lf 104091) (lf 104091)) (node (lf 13238135866576952) (lf 8600953361059888) (lf 13238135866576952) (lf 13238135866576952)))) (node (node (node (lf 39654023) (lf 201993) (lf 8390129521055848) (lf 39654023)) (node (lf 25413638827) (lf 30120394836) (lf 25413638827) (lf 25413638827)) (node (lf 11964549641) (lf 8950598866604086) (lf 11964549641) (lf 11964549641)) (node (lf 62770887) (lf 6486038971179028) (lf 62770887) (lf 62770887))) (node (node (lf 14179607584394) (lf 204101) (lf 14179607584394) (lf 14179607584394)) (node (lf 10703754299202604) (lf 7189178004557854) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 28105873095) (lf 16246159497252) (lf 28105873095) (lf 28105873095)) (node (lf 6597710796861000782) (lf 15964957604900) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 41760395) (lf 218023) (lf 41760395) (lf 41760395)) (node (lf 10981929802813464) (lf 7048854174194728) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 60951) (lf 17624968783955) (lf 60951) (lf 60951)) (node (lf 34557252273) (lf 12942094923818) (lf 34557252273) (lf 34557252273))) (node (node (lf 7663276581) (lf 30108860456) (lf 7663276581) (lf 7663276581)) (node (lf 8740698681) (lf 7895341231806508) (lf 8740698681) (lf 8740698681)) (node (lf 49759) (lf 8177086256685064) (lf 49759) (lf 49759)) (node (lf 17488499299514) (lf 8597930777802808) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 22722974343) (lf 199973) (lf 22722974343) (lf 22722974343)) (node (lf 8316454742348964) (lf 6766964731039768) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 29180138121) (lf 7895343916161088) (lf 29180138121) (lf 29180138121)) (node (lf 32407669417) (lf 8601224480872468) (lf 32407669417) (lf 32407669417))) (node (node (lf 18977856170500) (lf 203089) (lf 18977856170500) (lf 18977856170500)) (node (lf 16518490709160) (lf 7189590321421342) (lf 16518490709160) (lf 16518490709160)) (node (lf 13040393801) (lf 14526160865322) (lf 13040393801) (lf 13040393801)) (node (lf 34288291535) (lf 9023439096567844) (lf 34288291535) (lf 34288291535))) (node (node (lf 15277104901262) (lf 213919) (lf 15277104901262) (lf 15277104901262)) (node (lf 7932237339) (lf 7471616398224424) (lf 7932237339) (lf 7932237339)) (node (lf 25473621) (lf 6203737748031496) (lf 25473621) (lf 25473621)) (node (lf 65922739) (lf 8177090820087850) (lf 65922739) (lf 65922739))) (node (node (lf 31319216807) (lf 25815449646) (lf 31319216807) (lf 31319216807)) (node (lf 33849913) (lf 7190829419495470) (lf 33849913) (lf 33849913)) (node (lf 17622443339984) (lf 7329638468569102) (lf 17622443339984) (lf 17622443339984)) (node (lf 6886012574028586078) (lf 13494268230716) (lf 6886012574028586078) (lf 6886012574028586078))))) (node (node (node (node (lf 75403) (lf 66145) (lf 8600954971672636) (lf 75403)) (node (lf 7931189803) (lf 30112530486) (lf 7931189803) (lf 7931189803)) (node (lf 30791799493) (lf 28502960186) (lf 30791799493) (lf 30791799493)) (node (lf 28625477) (lf 6909075267811342) (lf 28625477) (lf 28625477))) (node (node (lf 40705675) (lf 203057) (lf 40705675) (lf 40705675)) (node (lf 14910508559) (lf 30104666136) (lf 14910508559) (lf 14910508559)) (node (lf 105037) (lf 14522662278152) (lf 105037) (lf 105037)) (node (lf 62772907) (lf 8596691142857764) (lf 62772907) (lf 62772907))) (node (node (lf 48049799) (lf 213345) (lf 48049799) (lf 48049799)) (node (lf 8470687271) (lf 7049677465744414) (lf 8470687271) (lf 8470687271)) (node (lf 15421268400328) (lf 16797529073712) (lf 15421268400328) (lf 15421268400328)) (node (lf 17343765097) (lf 9020140830095398) (lf 17343765097) (lf 17343765097))) (node (node (lf 7394316839) (lf 27688737816) (lf 7394316839) (lf 7394316839)) (node (lf 50690747) (lf 8458840408369192) (lf 50690747) (lf 50690747)) (node (lf 6237280849675981850) (lf 8174474916549640) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 64868023) (lf 8316454725253168) (lf 64868023) (lf 64868023)))) (node (node (node (lf 43330181) (lf 34556985536) (lf 17624968783934) (lf 43330181)) (node (lf 6588487205) (lf 27701320776) (lf 6588487205) (lf 6588487205)) (node (lf 60661447) (lf 34145369166) (lf 60661447) (lf 60661447)) (node (lf 118375) (lf 6203739358644244) (lf 118375) (lf 118375))) (node (node (lf 9505146765057542) (lf 199997) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 16378903743630) (lf 7895338547451928) (lf 16378903743630) (lf 16378903743630)) (node (lf 62235341) (lf 14523474927652) (lf 62235341) (lf 62235341)) (node (lf 16524545476780) (lf 8316178236731428) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 12664958429320) (lf 203117) (lf 12664958429320) (lf 12664958429320)) (node (lf 16929735402662) (lf 8458014432464926) (lf 16929735402662) (lf 16929735402662)) (node (lf 6128983214411523092) (lf 16383604743228) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32409246385) (lf 8385998030921770) (lf 32409246385) (lf 32409246385))) (node (node (lf 15829952974470) (lf 32253730846) (lf 15829952974470) (lf 15829952974470)) (node (lf 8471207455) (lf 32257400876) (lf 8471207455) (lf 8471207455)) (node (lf 25475669) (lf 7331286930716680) (lf 25475669) (lf 25475669)) (node (lf 13238135594987576) (lf 9023990462998576) (lf 13238135594987576) (lf 13238135594987576)))) (node (node (node (lf 43851399) (lf 200975) (lf 9023586199198828) (lf 43851399)) (node (lf 31855040165) (lf 34154282096) (lf 31855040165) (lf 31855040165)) (node (lf 5911824443228325896) (lf 8952248134058038) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8671741968485542) (lf 8174888844025876) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 13380115) (lf 213321) (lf 13380115) (lf 13380115)) (node (lf 25950510765) (lf 8455815409192990) (lf 25950510765) (lf 25950510765)) (node (lf 32132931215) (lf 17620549042212) (lf 32132931215) (lf 32132931215)) (node (lf 6597710796859939886) (lf 8176265381054500) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 79509) (lf 203659) (lf 79509) (lf 79509)) (node (lf 25952604825) (lf 8948810281147432) (lf 25952604825) (lf 25952604825)) (node (lf 111303) (lf 5991119685426184) (lf 111303) (lf 111303)) (node (lf 9023792654438576) (lf 8316453919946794) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 14107824677) (lf 88108) (lf 14107824677) (lf 14107824677)) (node (lf 8740696625) (lf 8953346303516716) (lf 8740696625) (lf 8740696625)) (node (lf 115423) (lf 9021511193108488) (lf 115423) (lf 115423)) (node (lf 33876541) (lf 16379960392760) (lf 33876541) (lf 33876541)))) (node (node (node (lf 27017941637) (lf 208165) (lf 27017941637) (lf 27017941637)) (node (lf 6589011471) (lf 6133920906631192) (lf 6589011471) (lf 6589011471)) (node (lf 7614145052117128) (lf 8459668263321664) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16524007557288) (lf 6203878945082404) (lf 16524007557288) (lf 16524007557288))) (node (node (lf 55915157) (lf 212309) (lf 55915157) (lf 55915157)) (node (lf 21035958691346) (lf 8456227726056478) (lf 21035958691346) (lf 21035958691346)) (node (lf 15187876425) (lf 16246161070122) (lf 15187876425) (lf 15187876425)) (node (lf 8953355324476590) (lf 6626366559638566) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 25461273) (lf 210303) (lf 25461273) (lf 25461273)) (node (lf 33738290867) (lf 7894103744345128) (lf 33738290867) (lf 33738290867)) (node (lf 25473609) (lf 7329637663262728) (lf 25473609) (lf 25473609)) (node (lf 59989) (lf 8389846321647658) (lf 59989) (lf 59989))) (node (node (lf 24876765861) (lf 30110433326) (lf 24876765861) (lf 24876765861)) (node (lf 34544646841) (lf 8457466824130606) (lf 34544646841) (lf 34544646841)) (node (lf 54887) (lf 6626088460504078) (lf 54887) (lf 54887)) (node (lf 34560929519) (lf 16380497263676) (lf 34560929519) (lf 34560929519))))) (node (node (node (node (lf 9703941) (lf 33866305) (lf 9023442317793340) (lf 9703941)) (node (lf 10492234943190538) (lf 26892341306) (lf 10492234943190538) (lf 10492234943190538)) (node (lf 15696548434117) (lf 27430787136) (lf 15696548434117) (lf 15696548434117)) (node (lf 26511909) (lf 8386818906552334) (lf 26511909) (lf 26511909))) (node (node (lf 53302923) (lf 199987) (lf 53302923) (lf 53302923)) (node (lf 32124526251) (lf 7893826718952472) (lf 32124526251) (lf 32124526251)) (node (lf 14654151237) (lf 14527762571272) (lf 14654151237) (lf 14654151237)) (node (lf 121453) (lf 12116655890468) (lf 121453) (lf 121453))) (node (node (lf 7656975893) (lf 220075) (lf 7656975893) (lf 7656975893)) (node (lf 8470154775) (lf 7894102402167838) (lf 8470154775) (lf 8470154775)) (node (lf 16522794080456) (lf 16383603694648) (lf 16522794080456) (lf 16522794080456)) (node (lf 17343765041) (lf 8317827772620838) (lf 17343765041) (lf 17343765041))) (node (node (lf 10351222039006726) (lf 34131213336) (lf 10351222039006726) (lf 10351222039006726)) (node (lf 8740697655) (lf 8953345766645800) (lf 8740697655) (lf 8740697655)) (node (lf 113307) (lf 6626774849970184) (lf 113307) (lf 113307)) (node (lf 31248953) (lf 13492657617968) (lf 31248953) (lf 31248953)))) (node (node (node (lf 3936775) (lf 203659) (lf 9023993147353156) (lf 3936775)) (node (lf 14641550885) (lf 34143796296) (lf 14641550885) (lf 14641550885)) (node (lf 10890808901) (lf 32271032416) (lf 10890808901) (lf 10890808901)) (node (lf 27577895) (lf 8174064210298900) (lf 27577895) (lf 27577895))) (node (node (lf 27829018251) (lf 203071) (lf 27829018251) (lf 27829018251)) (node (lf 15179472425) (lf 8458425944022040) (lf 15179472425) (lf 15179472425)) (node (lf 62241485) (lf 14525085546532) (lf 62241485) (lf 62241485)) (node (lf 16524543891628) (lf 6909078220601380) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 14868143221896) (lf 201071) (lf 14868143221896) (lf 14868143221896)) (node (lf 94777) (lf 8458839066191902) (lf 94777) (lf 94777)) (node (lf 32939281045) (lf 17617452580412) (lf 32939281045) (lf 32939281045)) (node (lf 32409232049) (lf 8315766725174314) (lf 32409232049) (lf 32409232049))) (node (node (lf 5513169417) (lf 86056) (lf 5513169417) (lf 5513169417)) (node (lf 17062194735) (lf 7190141956287532) (lf 17062194735) (lf 17062194735)) (node (lf 47701) (lf 8597924335351816) (lf 47701) (lf 47701)) (node (lf 63035) (lf 16379155086386) (lf 63035) (lf 63035)))) (node (node (node (lf 6977933276680327) (lf 205077) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 46488229) (lf 7188490004479000) (lf 46488229) (lf 46488229)) (node (lf 31327621831) (lf 7261749530628154) (lf 31327621831) (lf 31327621831)) (node (lf 29676105) (lf 12939142133780) (lf 29676105) (lf 29676105))) (node (node (lf 47003283) (lf 209227) (lf 47003283) (lf 47003283)) (node (lf 32397157039) (lf 6767240414255134) (lf 32397157039) (lf 32397157039)) (node (lf 7825252091006094) (lf 15349719791654) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288819943) (lf 8599302482993188) (lf 34288819943) (lf 34288819943))) (node (node (lf 113341) (lf 215971) (lf 113341) (lf 113341)) (node (lf 13219017609368) (lf 26887622696) (lf 13219017609368) (lf 13219017609368)) (node (lf 126675) (lf 8313288260590600) (lf 126675) (lf 126675)) (node (lf 9023792384942256) (lf 13491852311594) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 14105727497) (lf 26888671276) (lf 14105727497) (lf 14105727497)) (node (lf 17331158577) (lf 32257925166) (lf 17331158577) (lf 17331158577)) (node (lf 115297) (lf 8390116636153864) (lf 115297) (lf 115297)) (node (lf 13378873891805244) (lf 8598480533620792) (lf 13378873891805244) (lf 13378873891805244)))) (node (node (node (lf 13766479907972) (lf 204071) (lf 13766479907972) (lf 13766479907972)) (node (lf 14911036967) (lf 8456089481795608) (lf 14911036967) (lf 14911036967)) (node (lf 8177645701662856) (lf 8458294947518536) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16524007018664) (lf 8174203796737060) (lf 16524007018664) (lf 16524007018664))) (node (node (lf 8139287) (lf 221525) (lf 8139287) (lf 8139287)) (node (lf 25146779283) (lf 25811255326) (lf 25146779283) (lf 25146779283)) (node (lf 11829658509417544) (lf 17620550615082) (lf 11829658509417544) (lf 11829658509417544)) (node (lf 8953285932850350) (lf 6626778876502054) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 20072003291652) (lf 217471) (lf 20072003291652) (lf 20072003291652)) (node (lf 33737762475) (lf 8457466018824232) (lf 33737762475) (lf 33737762475)) (node (lf 45593) (lf 9018487536109576) (lf 45593) (lf 45593)) (node (lf 32946899156) (lf 8601227433662506) (lf 32946899156) (lf 32946899156))) (node (node (lf 31321313957) (lf 95290) (lf 31321313957) (lf 31321313957)) (node (lf 17618139443376) (lf 8951422426589230) (lf 17618139443376) (lf 17618139443376)) (node (lf 118501) (lf 7330050785432590) (lf 118501) (lf 118501)) (node (lf 17626476174558) (lf 8176268602279996) (lf 17626476174558) (lf 17626476174558)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d892024bc92b18c5d11241fa1755e2cd0e6e957535d483465e2631315380ae1178c0a0db630f14185955efc4aa5efa30b313a201863cd2235b57bf86384aa5ef9b56878a2da4309b9e10983466e1975a1899b4e8908f4a6ea618f12aa1e28b690c28639b0e0f481261178d2234ba0ca8c2630718a85f15efc4aa5ef62a743c92ce44985915efe30634ba2a65ef507741d80158c1e2da0ff9b9e4309b426e98e1e5ef86c687884aa5db8eb23168d220c9801e118624f3b59ba95efe2da0f29b0e8c1a24e86384ae5ef624f8b6a3060ff9b9e4309b426e98e1e89384ae1118eb260d624f8b683fe6e790c26d0a3066e98e1e878976e8938eb18c1e3066d3a2da0ff9b9e0f29b0e31fa1e20dc90c26d08d2e26d9aba02384fa0ce90f241c91266e184aa5d786e66db87a21658e0238d9ba23168d6d26dcd2e04c855626d57bf4309b428b683fe6e79ba238d83ca6c39ba63ac84fe5ef618f87890c26d0a18e5d063078b683ca6c3a30618e9b858c2ceb25db63078c185f28838ec66b39baa01b8c6212a83258c1e2da0ff9b9e0f29b0e31f83724309b4244f907a43d9b8613d863a0cd627b074872608da1eb1e686b5878e2da0dc90c26d0846a8bc8c023138c5a3189b9e6e89baa11d9b2a049845e11884e21b1a27a6d39b863b1a1ea6d583ca6c38c7e18ea1e187ae2f23189baa313a1e98c0c4e218b83360cc8c820239ba61559ab98bfcfae35b9bae3a0a1e98becd322d962f74ab926d8bcc46a88062ef89685a18baca5a2989b968b9c97a213497330d8a62208495725c89562d962db019a2d98b8d2ce44e50cb1b38725424d09243262df31383218b6e2c26dba28a6ea8322316a2d73ed9ba18b4d10a41c916a1c962cf3268ced8b2c0ba2b562c78ae92698b0c06613483158afc0ae0d962bb4b491298addba66aea2b304c8df58abcc9a6e762ab31883198a9c6c68a8c126118629f6ea927706da1bd423d08e49d629b4b390f18a5c4aa884629311aa2118a3c07631983218a2cc6201983218a1c33a0239ab98a0cec23bf627f0ad9acd41fd07e43e4c9f2fe908e49349b712a845d02cc0b226d8c9e21d627b11d848e868e1a26ca6277342843589ccd6a89bcd1a3478b6589ad0626eb623f11aa23d899cd1637b625f8979b41898c4d26db625f13a9b85896d0f24b39125895c22e19d61bb1b9a1b9894dba2893c066879624b4429072891d12616662433188ed60c98022185623f10da23b342a2371359ba188cdbaa88bced63bd622b43da2274b4910d885c3c688561d30f18536888831e2ff8c028746223006801e0d9a21f302845d886c536116621712fa2130198315883c1ae17b618b143a18a6ca620b0a58709862c4e214a85268626207318a201430d0c26ea8c6212fa203019832587fc3f687d61fb01d8c6621161ef01d8c6621261bb3488461430c4be86e9b5687b84be86e9b5687ea1e9421d08643061fb12fa1f7313831987cd2ce44261ef0fda1eb3d29b9d879cc5a0c961e30cd85f2877d0f64b4913d876c2b6875cfb66db61d30d9802611761cf2ad8675872cb06871cb962a261c34ab919986fced618661bb01983ee0c561b701d8c660c761b349ba1af4ab90e186acc32011830d869cd3604f8461868c6e66db619f06d8619866c7ea1ce61973488d79864d07e4928bf9863c4fa13fa18b6ae9ba604ca18734b845d860cd5685fd10a4b3926585ec60e1848022301832535fcb862c08bd135dcd763008d7d85dc08e1448339433d2f243341a33128ce9067c19e00981a1859e17685989ee274949585de16651e89da51b54db1a486821a594d985cd02a85bd00a40c98f585ac28e0a58619859d48252289e251a61630218c7e0ce615f26b819d853caaa2a982926e4c13e2d95ac33118ef159bd66e6e49ac21469b356e4c5321479aad59bdb266ad85226e4559b853959a330966d856d2c246dd29e46d61576c39b421399b29854d60232f9615853ccca32f95ad33fce9a33eccfe2ff8cf9852cea617761472eb8a4e2c08ad5850c38e0dd9af184fcbae282891a26f60fb2eca0f984ec8d222e8ad584dcd2e37c46df34c845d1b5c6de1b59e8184ccd2637a612f3e68f96305612b83982de849c29e00c48ff31f833d23cc8fe2ab88f1848ca7e317884d847cc660c94d2734a8d262d9611b2488b6634989c9845c28e0a48031844cb1609f610f48ba10b4b791ed251c906251610724989c9840cbb2218891a28189bd83fcbae284a0fb21889c583dc8622eb8a1226f60f33e48ff983bcbae2878b8a2f34dfb246898137dcd2e119470737e8c0a37d4283115845e0a58d3234d8b6509bc2822ad826d1bcc6f204e84611c0c7062d8870183acc723438da5839c21e0a682dd375cdd63768199838c55a0db60df3118ce9836c2a20b460d72bf868e3d84b1b3868e0e8094a932918a922c68a6d834c28a0b460cf6b382466d560cb6e99ba23849b41831c12204a8b65830c04e0109af582fc06e0c960bb14786ce10d60b706d8615) (ReplayFast.packedGroup 6 0x8d3a3560d7836e0f98ca26e79ba630a8e1e8d69b2a1b99b6e6e18486141a2fd8d6d0726bb846e13c8d0e10d91124ab90e20c1804682d9acd8d5c64e00a86158d4c10e8c8634f1b1864e6508c0e3b5836e6ea80b602b9aba8cc9b2a1be9b860b785028d2c2ca573633341c9aee30e84ee11b810e10c9112897d2ae438830106ec1d619381ba8cc8c0e897836d8ccc64e184632f3028c120db802a18741bb075864e8cba25e06e632f075864e303861106edb42075864e8cb90726bb99420da83e66e78c2a8cc9b2a11b86121838ec206f81ba06d9ace01182fe43690de4b392d2442924244aa3466e9855a6e182de6ae810e8c885921d1873e57d63473438c722fe60bb343a0b98ccdb9e6d081d68cc864e8cb90726bb85526e99b86387a3466db84868bf63471848c128d0c4b211862ff8bf87a28cfd0de8ae85958ccc64e00b860d8cbc4e28cb802600b836e303861d8cbc4e28cb836e00a80ae1879aba30484ee8cc632f1388c0a32884666e984f26ca41d76d09b0e07584f66e141d76d090726bb81d64b390da8bf9b6e86ea1228cb830586ed0726bb846a11b848a6ca9ba2049a1b98cbc04689f62ff41c9aee121a2eb8759baa8ba9ba230c830129fcc5e29f8efd8bad0726bb82fe8b6cc5241c9aee00d804e0119b966b38a7e8b961d730e8301075db0e6d081d645d910a43c90726bb86228b6833231b8be22fb8c826e18002003808e6e99aba875830610e90de6ca92d234b855604c912a11986c61b99b6e1e885961e38e023f48ded875d0726bb846a121846e6db9b2a04986e61558455075db0e6d090726bb81d618386163018c123b59baa8d090726bb8c3a1b1910a8ba9b2a1b99b866db87a20c090de4b4912a165a1d63809ba212e8d6d8bad10a43c843610c8bee0038339875c6c689d84db6ca86e687541d74429b0e6d090726bb802e00881a606f81ba06d9ace011a2fe8cf86123018c0e3048ede3b68ed66ea8c3a0c290e243992ae4a1926e42fa34607584621369b6e12d9ba207690726bb8c3a64f99422968a626e5884a213a13a24b9b9e38d8d55136e2d641c9aee011993e65081da2968a626e5895621341d741c9aee0118c3a0c290e64a190be44290f26d09b2a8cb843610e8c7e0039b9e0cca34a07584de8ba81d9075d0726bb804630e830a439928642f90de4b4912a1369ba207585961cf9b85075d0726bb804664f99423808e3e6eb87ee33a86b684e82366e58a62075634b6509b861d982d256e634741c9aee11a846e1189b298cfd0726bba33e8d0c48611ba1a18cfc6c641c9aee6b3804610d9b2a1b99b866db87a28ce82fd8bfd0726bb81b66b3804644290f26c39b422f98bee0cd833a003808e6aea2fe1b1a3226ca86e66e19b6e12187a20c2a33b43892ae8cdd1721c9632311b84318bfc1ba06f802e6d086123b78eda8bfa3226e862ff3408d0a8bfa3331199b298c8d0726bb8d02650a31e6ca846e10c9b861b3873e1d9876a6dba3221fb8ff60b496198c8e0d257f631f12e84618bfcd0a3419b2a1559ba58b6d0726bb86221939b0e0dd8335897c02a183625331286b21b08652195826688fe13a2b58c9633d6237311a22d88ccb062b561e33988cf1848d0726bb8c1a30ea2315efcc9a41c9aee0c382fe3068c3230e83726e89baa3b58c163578ced5d6c0ba0da50c301ca12141eced682d50734309b428b6837287897be6ca907a0f283d26d59b9e5d6a2528979b6e1f19b861b3a23e4429072449859638da235897c4d25d662535ef9b2a430a25d88ec11e064575b5ef9b2a894a2da41e83ca6d590c26d09b861eb97be6ca84ea88e9b6e87897425d883465d686266d3872e85e626344b925b4ab92590aacd1635b42a70aa82a600c623b1c597be6caa1e288e9b4e1b487025d7623b4309b428b6907a0f29b561f183d26e797be6caa1e20dc9b8613a86ce5d084360d1910a89090726ea91261658e1e38d9ba66e88c5a345a2fd838cca202ba0e141ed0c26d0a2626db87d28b6837287897be6ca9b0e430a15641e83fe6e78c7e88ea32e41c91266d0859638d9ba2135a2da41e83fe6e790c26d0837287897be6ca9b0e8558c7e88ea32e41c91261658e1e6e98e366e88d163168e0235b62638b6837287897be6ca9b0e430a15641e83fe6e78c7e88ea32e41c91266d084d28c7976216587ee898631f4309b421ee9b8588ed7be6ca8d0a6e88c5a88097be88e9b29898ce4a6eb6253342a25141ee3226d597be430a1566c39b2a8b683726e1862e0cd90f641e910e8c7a23e1b3a2618cbd0f2442a32b0cea32700384398c8d0c26d597be8559b0e6d0a31e8c8862218a9b4e8ca910a41c91268c987c6898632b5ef9b2a88f86c61848ed613484d66eaa2d66db63278b697be430a15687883721649b418c8e2da6c390c26d597be85583728c9800e0cca32243c63272fb9b565ef90c28559b2a878843a442a32341c91265ef90c2855a1e28b683726d087d6164631f01990c28b6842631383258c6caa2)) (q (ReplayFast.packedGroup 6 0x14e9ba61ea9aba3208d720238c420d09b9e43c8382848d2ce43683091bbe1da6ca9b6e84890da4b390f21bb9baa894a18a5d0853e8d76253129a2d51bbd0726bb993e65086ee6e7838231f8336128a18945ad0726bb993e6508c3a30a9169848d0726bb9ace011993e650a121876d0726bb9ace0119b6e64f994211ea38a4b390da848c30e8dd8c3a45adb9e1bb9ba9255c1ba45a84ce45a860a6db860641c9aee64f99428769b962559b2a11e994264f81ba181860a45aa1da6e589566ca84da1939b0e6e1a18a6db86221b1a38a4b390da848a3766e7840a89461230018432443897a4b4917a848495731586fa1bf8d222558d79876c60a6db84da1939b0e6e1862241c9aee30f804e8769b2a11ea36a43692ce8e2d0f2442a34d8dad0720c39aed88dd0726bb847a82e84326e9810e1529ab9876d16a181993e65086fa1bfa27a018a19945ad16a6e861a32fb834145ac60a6db90726bb8492136864e6c39b8618186c606e916a4ab911286884a26ca850e89d516b18284da1939b0e18181ba43e9b6e41c9aee1249b8618886c686884a26caa34e44292ce45a87a61c961bf35f8ef9868d0726bb84926e187a64ee619b0498155848c062055811e6ae87a61bac2ca1e2460b136864e6c39b8618186c606ea1221b99b2a143860a1ba46ef311a1991bac2b641c9aee6b3804688d460b13686061b99b2a1ba86ee18090726bb993e650846a11f9ba289e82b688f860a0559ace6ea806a6e58a6264f82be2a39411182c2be83144db18190726bba36a6e884da124847e86844db8da9ba2182a38e6ea90726bb84da011a1da6b344db8da9ba241c9aee182a38e6ea8c3a181830e13690da4b3910a8da9ba218186c606ea27686f9b858dac6068e282968da638f3b5861586fc51a143a1be6ae80ae6c3638b182a3873b786158dad93e650a27a8da51a348991a18e0c53a117636b06e84ce8da637f3108d698dee29a43647ab6e99b8641c9aee6508e8a3a485be16e9b9e6eba0f20e087aa3f597018ddd0726bb8c2a0c3636b18286163018c1235e460b18190726bb993e650802e00881be182846a8dd9b6e1b986ee6ca847e8da9ba18ddc46a18190726bb993e650847a1249b2a6e886fe8dac15689ec95e25f8b65182c1b66b3860618281a61b1a36a6dba3766e8a27a88f9ba989ed0726bb804630e830e43890e64ab928645c90be89e637706d9ace06981ba8dd82361ad86ba0f585b61709b866c3a18a5d0637741c9aee86a90e64a190be01181d18dad0726bb81b66b38046181802a1b181ba84886e66ca9b8686fa2358d6c3826c3623f3148ef588dd0726bb830e43692ce442a27610d84326e88d0e04384ca6e99aba152974186fc4e21439b0e0f5835d866c40a86f460706e86061fa87f66db9bae8669b9e88da23d8a1cc463bd623f3eb9ba9866c1ba18187f66eba19a1848ed63d09ba9866d0726bb8c2a06e86061fa9b6e6e1a19a188864e6c38c7e0e0a35a43692ce43c910a88f833e8d3808e6ca81326ae623f43c910a0cda34e138852a6ca8df66e961bf3bf86c22e58b0a88f8a85181e36a1939b0e6e18656194862286681ba41c9aee64f9942181861a86f8c063b79baa30ea2860c3830200d804e01183826e59ace6e7a13a0ae82ae211a3732568b658a1cc1241c9aee43692ce43ca2866e78c7e0e088fe0cd808e138850e6ae9b2a8dbc132119628743692ce49e8c0e301840a33b8e0239d8e8a3a79ba66e89bae3208d0614a8fd636846078da864e6c39b861958652188a19a06e90726bb802206981b61819ace011a36e6eaa2863c08a5a07690be4a190e6848830d8a1d0726bb8c023068c460c39b9e4368c7e0e092ce43ca2858dbd0726bb804630e830e43690e64b3928643c90be0768a5a2989b968db8c023129b9e31f83828a1e2860cd850e6ca636f41c9aee64f9942213884a84e9b9e31f83820cd8152862636b86690726bb86121838ed606981b66ea9ace30e80460c390e64a190be07482361ad619b06e90726bb846a8d89b2a11ea1998d8c46a8d8a19b8669b6d8d8d0726bb84928d8636711e84926caa3636e88126348a3458d7c53a6e99aba320a35702383418d3c50e1b3843610c8bee00383418a1e286119802e04c861e6ae8622023833d8a1c4e214ea2858d1c4a2118633321a8031075ca6220741bb6d090726bb81ba0dd9b0e0dc864e0e99b9e326836a02d80ba00a993e65081d618562ff11b810e10ca2cf44492ae438830d075cc063b68ad61ae8b1633d41bb6d090726bb81d619381ba1b1a34e138a2ce6ca846e8bfa3320da83e68489b9e8d58ec28d690da4b3910a490a3228d1810e6e9855a6ae635b41c83026bb635741c9aee11b84e282da35a6b39ba6011855a0c19aba436810e4b3910a10c633341c9aee3038ca23269ba66e78c2a8d662ff1b180ae8d59aba3b5a3326ea62cf6d081d606ea34e13890726bb85521b99ba66e19b6e121a2fe380a0ca3879b9e31083e68b3634f1b1864e41c9aee) (ReplayFast.packedGroup 6 0x6db8156124803601a9ba26e58d2230f845e14d84da6c390f20dea1211ead0ca198895641c9aee64f994253b9b2a1b986fa1bf81266db84926e88d221ea54ef432866241c9aee11e872e6db46eb1e686e945ec4e214da2366ca466343294ee45e879a1b19b8625581ba6d590726bb99421cb82966db872645c92ae438a24e0de83ae6c39b9e198a2526ae82de0b295b953bd17a43294ee0dc879a1b1a24e438872e4aba3366db54ef45e89565a281ba6d590726bb837a0eb9b0e6e78c9a0d8836a16f802a1858c0633b517b6e1895606e9b561ec9761432db8625581ba6d59072650917a0dc969210894ee6db879e8d9a24e43692ce43c90ca5e386ce6ca84da88684565d2a32e009801e04c876e198a12a56f50cb0dca36689390e24ab917206e9b561e790725a48422255974e6e897764329b295d3c3728d9a24e43892ae45c97526ca86ce5d3575317385b606e90725a484226e78956886845634ba32e04c9ba61889aba38185325d454ef255a2ea53b5777348a21953bdb8606e9b566eb917a53b96930dc895606e9b5641c9aee0f79b0e18ba18a45596926db97766eb87b65ef5777255a2e95a4c95686281ba6d5862e8d9a24e43692ce43ca38a0cd9b2a320a3026e9968f34b845945ed6926e1895606e9b5641c9aee5a3837a0eb97766c39b9e6caa2526ae851a043a0ba6db879e8d986ce53d84321a1910e4b4917a1ba60bb06e9b5641c9aee0eb9b9e255993e650a2d26e88e8a3108d6e35d8c123478d1a2e6a16a2d957473048d6d5a3d6926e1895606e97466ca968e6db94d60ada0cd5a3e3661b3968d5d1c95606e9b565d184da8ab5747255a1a65a481ba41c9aee43d92d249194d683381b649d861a6ea8c123b08ede3b68c3a116994214d853a14f9b0e6e989c232096c24008bfa36496cd5a4db868da9b6e8d996925d19b2a8dd977725581ba6d590726bb837a0eb9b0e6e78c9a8b557478d981ba6d5879e25590726bb86ce5a3837a0eb9b0e6e7a2526ae851a043843244392d245e974618886e95d1d68e1a297755a4d6928da9b6e8d981ba6d59b861e78236255837216da24e43690de4b392d243c910a456869e8a7862218b9b2a6c386ce82e97466e9851a3289aba8e0c0ae0db56938da9b6e8d981ba6d59b861e789565e386ce6ca96920dca37789390da43792ce4b490f2456a29d5a4c1ba6d5879e255a3665e386ce6ca90726bb96928dd837a1169b0e302a2d58d9d0728d99aed8ddc79e41c9aee5a4978e0de86ce6c385366ca636b06e9b56255a2ea6eb826e49d8f466ea635f3a28c428d3cc9a0f78ced8bac7f21ce5157455915e4b3928643c90e60cd83322f880020c262d341c9aee25581ba6d583720de9b0e326a2526aea2d28b59b2a342810e146843a44492ae438a1ab86aa27d8b5c53611580260d962d341c9aee11f9b2a14da2af04984558a7c2366e1895606e9b5665084da115845a009801e00b81323048d2e1879aba6e9862208685321a7a12a5d1874656d626b1e6873953bcf526e74dd734385220438439255d4ee6c3895602b854237584a26ca846a06e9b561319b6e89390e24ab91726e1879e43262531508c9a0f7a2bd375c1ba6d590726bb83720eba2ae0d949571289b2a6ae89561469b85255c4a26ca810e1319b6e2558dd5893d0728ba9aed375c46a41c9aee6e186ce10c91124ab90e20c08c321339ba1255c1ba6d590726bb84c66db94ee6c38dd61289b2a11a83ae6e78c9a6e186ce10c91124ab90e2255804e1339b966e88c4a3eda24e30554ef1289b2a06e9b5641c9aee0de846a53b61db06480aa2b5613b06d860d5efc1ba6d5869e3d1a29e8335757043851210e4dd711a84a26ca8dd66c381ba6d590726bb837a53bc4ce6e88c321319b6e0c090da4b390f244294ee6e1574f06e9b561f2872553bc62e8d34dd706e9b5641c9aee1319b6e1339ba230c8d021289b2a11a8dd60c380066e1879e1b3a2d210f4dd71319b6e11a90da4b3910a53b90da4b3910a1319b6e1339ba2302846a042810e6ae80ae150836617085c66e1a0ba6e98fb2375a26953bcd0210f86ce6e1495711a81ba6d590726bb830e0bf8c2a0de9b9e5ef9b0d1bbcb862a2460b84e8ce9181c37a14a8335136d0726bb85366c39b860dea30106ec1ba1bb84da1fd9bae1829b6e1338fb26e844db2559942136860619481ba1bba0da1fd9bae1a9879a1829b6e1939b0e6e186221b1a18a5d59b2a53ba23644392d245e878a1e382ca3f59aba1529ba553bd4ee56d82e65d38b8e2f65757136864e6c39b868628956650860619481ba1bba0da1fd9bae19586fe3fda2520b29aba14e916a5d58d2e876625356d95ca14fa1db3f59ba545ac1328e0495706e86ee1829b6e18190726bb993e650846a124847a6e89b2a0498d221be86fe1eac45e89e85be35d46ef1829b6e136864e6c39b861818602195865218881ba41c9aee64f99422559ace011a1da6ca86fa1bf916a1bb846a124a18a6e8812689e8d22117853e))) (q (q (ReplayFast.packedGroup 6 0x1b9db4241c9aee56f9ba2122a0ca12c839e6d5976e1ce87ee3ad44a706e9b4241c9aee6e180366d386da6ca86c656f9ba212286ca86a9b6d127db8600d9b4e1b69b2a1b181ba6d084e241c9aee6c3863a0dd849e6ae85566e98c820cd90f24b390da56f9ba2122a24d127c1ba00d9b4e6e186ca6db86da6ca86c6056856e34b81268d041bb6e184e200d9b4e41c9aee06e9baa30e8ec612786c61b69b2a14e853614f9aba6c39ba6023863a320834243c90f64b392d2436913e17d800a0c3830a0dea3626d5449f00d9b4e06e9baa3b190726bb8c3a138849e6ca84a66c3854615090ca6e99aba043844244492ae438914249285fa002830e2fe847e31c9ba28d79b9d129c49e6ca80366d381ba6ea8ec66e184e218e85f2451928643f91161299aba1529ba63438c821b944a7043808e8688441127c0366d381ba6ea8ec66e184e214e853614f9aba6c39ba618e808e32085f2877834106ed0726bb81ba1278c1a30c8c2a6e89b9e3a286ea129a18d1bac1ba1279b8600d9b4e6ca86da1ba9aba1509b0e1ea863a44492ae13247ab6e180366d386da41c9aee06e849e30a9b9e30c9ba2138a2361ea9b6d132cbea13246eb1ba90726bb81ba1278c2a6e78c326e8815a8d785711bac1ba1278be26e184e200d9b4e14f85461529b2a6c39aba1b6863a023810e0d0a22a11041bb6e184e200d9b4e3408bee4329b0e18e81ba6e9853e15286ea6ca9aba6e886da023810e3148e6e0d090f64b4910e10c90fb11a8d6d06ec0366d39b863408d0e3419b2a6e884a631490fa1b186ca6db8d6e16f81b943ec4e24329b0e2fb80366d39b8618e8d0e6ca853a6ae808e0d090f64b4913e2fd85f1432c536151978a6ca449f6e180366d3849e31b90ca188863a1899b0e6d585460f59ba631c9b9e3118cee16f86b1432cc6e6e184e200d9b4e4329ba614f85461529b2a6c39aba1b68c7e023810e6e784423118e7644492ae43e83320dc8ced432cbf26e184e200d9b4e3209b0e14d85426ca9aba1b6810e11091124ab84cb45085f1127db8613880366d390726bb84ca6e886ea6e9849e4939186441911e4429b2a14e85366ae9b0e023863a0d046eb6e184e200d9b4e41c9aee14f85461529b2a6c39aba442863a023911241f8341127c4ca6e89b8613880366d390726bb86ea4b490de443913e4429b2a14e85366ae9b0e023863a0d090fa4ab92824329bae5a486c61b29b6e1fc849e1ce569300d9b4e6e185366c3863a41c9aee5a484926dba20e89f569300d9b4e6e185366c3863a41c9aee45ec5ee002830d442c6da11fa2751bac4ca6e89b86138927e1ba9bae432cfd63828da11bad0f66e190726bb86ea6e78c463a790ca6d586068d39b0d432ce9e311840a33b8a7f3038ef51bad27e1329ba213890726bb99423818da23f486ea6db910a01380462fe9b966b38ec229f46eb1fc90661ba8c0686f46eb35f8f05132db8613880366d3a2da31486ea6e7910a6db84ca5a49b2a1b6917a6c385461509ba66ae810e110910e4b4927e5a590c95d2cfd63858da15a5db861388e023a48da23f59bad45edb8600d9b4e1ba9b9e8b684e241c9aee18e838245e83355a4db8613880366d390726bb853a14d853e3489aba6c39ba635b808e18e83823808e9223f9bae5a2d0fa3f592ae4a08da1442db8600d9b4e41c9aee442847a6ca853a14d9aba6c3808e18e838223f917b8de83091bae2da6e184e200d9b4e41c9aee3a2968a6db86ca442847a6ca853a14d9aba6c3808e18e834243c90fa4b392ae436917e11a830a1ba8372178510b00d9b4e41c9aee6e186ca138830e43692ce43c910a10d917a6ca9b0e14e863a8d59ab95a2ce8a31484ca432cd6e255cc123bd47ab1328e8a3148d6e3468d7664f99420aca2791b9c3420038441136c6221ac44b743890fa0c180020cc41bb12d873900ddb8625584e21b99b0e1ea84da43692ce44290f206e9b5641c9aee00d9b420e7862e8c083360cc9b2a2fba325255c1ba6d590726bb80366d0839e1b98416255a1565a549574329b851b9c6e66e147ab00d9b4241c9aee121a1ba6db46e706e9b5600d9b421eb86e641c9aee0e7895613887aa6ca855256f9ba28328c32122859656e830156fcd22049a31d1eac95613881ba6d580366d087ae41c9aee0e7846e1ea495706e9b5600d9b421eb90726bb839e43289566ca50cb06e9b5600d9b421eb90ca04986e606e9b5641c9aee00d9b420e7845637d846611a8d22832a33e13655bb8ae90dd432c6e600d9b4214185028ad46e706e9b5641c9aee00d9b421b19b861eb90ca6ca86e66db84868ce84d9181c62e320860553bcc9a8e050cb06e9b5600d9b426e187ae41c9aee0e7895711b84ea1eac4da43792d244a8591198cc5235e44db06e9b5641c9aee00d9b420e7a24d04ec13a2d940371ea90ca1989b8606e90726bb993e65082961369b6e124847a6e89b2a1bfa27a00d44db6d582b6833826e1ec951900dd0ca198895606e9b5641c9aee1b98126) (ReplayFast.packedGroup 6 0x2eb8bd92f4cbae2f44bcf2eb8bcd2a3ca4e2a34a872938a8526fcbb226f4bdf2eb8bdd270cbb227049bb2ec89b9271cbb227149cb2ec89c9400cbb64004ff32ed8ff13fecbb63fe5aef41c9aed0b6cbba0b642d32ee82d13fdcbb63fd4fff2ed8ffd8bdcb0e8bd61d3126a1d183bcb0e83b60e72eea0e58f3c0325a4820e09c63cb2e38bd72eb8b0e2f563c72e38bae2c38a2a2f442df2ee82dd834cbba83463c32ce82c18efcc566d363bb00a81f50b5cbba0b563b786e8f618e9cbb68e963b301480f58ebcc463bca3ab3038ced8e9c22a83463a3081864944ecf2644e639f2b482758e4cbb22188ad58cec8c62b562f72eba391466e2f646651b38ce91b18e6d2ea473d23e473639747e92e96eacbae6ea63932e28a1e2f4638b1a28f123d863834b68fc1438cbae43863774ad8f598dad2be46c63673da92b24bbd2f22e992ee3f851673e18ba61da8f1a3f8513f44f91658d8cf123da44b72ee84b529aca4629a63572eb8bd58d4ccc233297998d3c85622c6343397a33f4aea33b4af9295420c0164899081132cbb61325b972189b958c7cf6a361a31e4b051fb48f91f98cdcbae2c48bd56c6dbb66be83826c651d34bc91d18cbc58e4f363271dfa3018c8d7624a34a832938a81392ca4e392631f396929b4a792998c0c32e19262d73d892db8b592d98bfe24e3d862eb2468b658b6c9022d951ef2df91ed8b5d2de4ad466f14d866b19a8ad219b51ef3dd8f0e2918ae63bb91ed8b4d05220062bb07ba2b70868b0a09d629f2ce8b3e1c2627f2918eee29b51472ee914589ac9ae06751ef29b91ee47e92de48f92b64bd92ea3d68fde3818fb9893e10a4ad62373c39109872ca4e872622b4b79165886ca462058a65878cf765d461df0148155452d2f245261c72ee8212834575b2e59759376cdda86a61bf047803186ed7624ac52034bc92022a861ab3c78f2630561a32ed9b562b48ff5863ca4e871518f2eb8a2a2c38bcd462d18e462618b1c581c60b061874bf91db4a791d9855cafa32f8f69180e12e18061231cb87f9836c28a64f60cf2bb89f62f1574f2948b65180c70a1c386025d360cb3268cf182ee0c600c5baf05d80316eacb8a2898bcd6e9cbba83646ef29386ed6e5cdca26e5b872ed8ff62d882d16d5cbb68345b4f3e38f8a3055b431489f316cacbb63e490012a2ca4e2a24a832098a816c3cc4235b523b2938a81041d23e48e4103040801a0415acf3238c428784de33768de23055abb3df871a3f0594336c8dbe305593f2ee822a0b457bf2e382c1454d18e454578f44f91ed5e2cd22117577748a97634bc92ed5d6c1ee0b057532e98f1a1e08fe15d3c452305467b0d686795a5cf1a1d591095a4c1ea0788031493c86223e524b4b792d947cd1f23f092be4b851af22d917b47b92de46b516f4af91f1451c22a836510b2e98f76405910a3f891434b6913f4b792f544ecc8e3fc511748e923e4b1510f0868f2a19c510b40590f33dd8fc1438c2128364d7f2eb8d7d0a7c29e0b450cb01383053b1cb062e58a85392cb922098a851bdc1261bcc55286146eb03386e743c92ce425466332a8ca62b545fb34b8ded132cf9212dcf2a3fd449f32a975906fcc1206f861906ecc0a00dc0a20d9400b00d9b4e41c9aee64f994206e9b42127800a11a846e12284866ca9ba26db8d2256f86f21bda27a0ad9ace01181ae12d84ca0c290da4b3913a17e8ec61989ba9132d94264f81ba6d090726bb800a1229ba211b9b2a1219b6e11a8d221bc95be1bda27a3068d7912dc1ba6d090726bb800a1229ba20e99b9e11a994264f846e6ca84866db8d221bc95be1bda27a3108d7912cc7be3928595002c1ba6d09b861ee849e06e9b426e184e200d9b4e41c9aee0029aba12c9b0e156854e6e99b2a343843644392d244a859216783720e98e0243244b318e8376164912e4ab84ca12d400b06e9b426e184e200d9b4e41c9aee0029b0e18e837602385928968331002c6e61ba9b5612c9bae43892ae00250e312781ba6d084e241c9aee444912e8d485921679b2a0dc83a63808552432db9e8328bf73268beb3108ced002c49e06e9b4200d9b4e41c9aee438914289383a66e78c9a002a24e0dc80366d390726bb8c4633b8e826e88c321ac862245e46eb06e9b4213890726bb839e16495ba89344b312781ba6d09b8613880366d390726bb86ea6e985526ca810e8c8911244392ae4b490e2450912a12c800b6ea8c3a3b1830e00285f91bace263f5859e44b91264ab92ce438914249e87aa0c3800a17e8bf62fc8da11b9c49e1b99b6e1ba912a4b4916e1c947ab2f88be636846eb12781ba6d084e241c9aee164859e0dc83760e98e026c39b9e3268cee3068c42312a0ca6e58552013a2fe6ca46e712793ae1ca93fd12cc1ba6d084e241c9aee164859e0dc83760e98e023899b0e6e79ba632884a73118ced127db8600d9b4e1b69b2a12785521b29b6e1b181ba6d084e241c9aee56f84b26e8a0ca12284a643792d244a86e689a8595)) (q (ReplayFast.packedGroup 6 0x7f94064fe8f122235ed31d8842e7b465cf3548fc5955e57a1aba5566d5657b951a579972cafe54a65c73bb9871620d00a40b9881970c46e12284867ab65bf11e847e7cb423306c82318eec01a8ee65bb01ba5b731883255f0e5b2574d5d21e1877258755d357487765f065b393f876a1e095d593fc77a1d8877e59151ff32f94052a4c01e00b81f529ccaf296c488f2918a7247a91fe842920242492b6094888e3d94a732918a9229ca5b609490c642492024b2a4fd96dc88622892024ac8f655ddd7762f165b32b98afe56065af23688be2b565ab3258c922b563eb2de894a8fa8a6d969c2e64c665a311b9269967c47a1219e754bbd2ee2f1659b31684d60c9659796590424079885965d87e4069881953cf0e953657b071867e50794123c3a55995dccbe613644b95ea5761a8867e9124a6b2058a69964e39643c644b071a44a963cb7e504644b5048ae69638f0e912658f2b9a54e912658b17085b61b7658761c960e0b99529960cf768ed8fe195fcf62445d1162f1644b3bba44995ec6ae1cb8ec606da5513b6ceda82d657740186ae1cb829620185c216d806207d802e06da5731c286de1c0656f205894595ac10e13b8431959ca1a2f6578b12e9789958c4461c3655f1fba355454d1524c1655b2b98eee2dfa449955c21e954c06207d654f3c49825952ca262f66547402941d8f0cb628f065438d58ab60b4653f835a53b86e916594de22644a64df03c86aa086a1113b1c296937483320c81f23b165334238d5594bcdce3ff652b3738ff94bbd2ee48a65273bb8f61948c01e03e651f04c80318c4c1328c4651b2fe9191945ce962f365133e187723f8650f049845d942c0a28ec650717387fd940cdce83c64ff2208f6593ecaae26e64f73728ffd93ccde63ff64ef2b482dd93adb4e3fc64e73c38f61938cd1630564df3e48709936c54637c64d71a68cc23db64d36d38ff5933c01a0da64cb0c3a4c746990ed930cb1292e64bf315884521dc8762b564bb2e3a35592dca668fa894d251cb7a251a3ea2995303473930192ccf7e461649f486a36a4818f6a22c81fa19fa49d92bd1be4b164ab48192f929fcc4629fa0dd929ced23bd64a308580fd927c0c209f649b21889b9925c21a09f6493037821609c648f03c826d922c2862419185921cab22b48271920c06a210647f01a92f33178849060c8564bc417705d818200c647b2e6a1160b04dfb2838df98f7cf1a8f7647724689c991ccc66213646f08482d991acad209f6467084827d918cb2a252645f085a3cd916cabe2d964570288419914c8123b89239913caca27251af2058b7a46b8a69912e2fe29b64473608fdd910c06a211643f3b7a0b590ee3963ee6187264a1863f76437047815590ccad20b463ff285a3fd90bcb8e2c38bd190ac05e03e64273ca9001908c09a03e641f40a8f76905cf0e905641b3e48ff5905cd863f76413260806a212640f113870d4afe0c60554db72c092bd248c92236d89b9490cd063078cce355924249563f73c38f7648191be4be92e24b1a3f5902cf763c38fdd5d4d75286ea0d522dc8b6901d17a2996403014815600980f926ccd2626c89298d8c68e8d863ff21889bd265c85626563fb01788414aecc5235b422f08b92b98fdcfde3d68fba3608cb234f8eb18fccf763ee63ef250a3eb47291f58f9c21e00c63e33c3a3df3dd8fe18f6cc5e21163d78938a653c1c91a26e4efb3c18c063be632f2e38bd18c9c30656e85a5895cc2a0c1610f2db902e3bb8bc68438a6d858d20247a615f328836d850cd2637c612b3e18fe1847cf2a3fd611b31288450d3c34e895574b5d28f596e5d02e3bba0d55d2ca9a22a52f324189914b7c34619a483f312883d4b4c0560178a854b3c22e0298ad54afcb862f352bb08880314abcbba84a52ab3c6a32547bd01a47b52a731c97494a7cbb2846528b019a11d4a1ca166e5527b160a32d49acc3e43252630e2a141491c54a857523f0e6a16129cca4629c49972e8899529bca4629b4a672918a652f1cb9e2f14fe32e98fe10b3cbaa0b34fdf2e98fdd266cba226649932e88991484d23e48451bf48f91bd46ed23e46e509f4ab909d485d2d248550774b49075465d2d246550df4b490dd490d2d249a51cb4a791c9481d2be481521b4af92b9483d2de486520b4b79209471d2de47151234b791213b2d2f23b251874bc920d458d2f245849174618915489d1864a252234619261479d18647951a746191a5478d22647850bb48990b9428d22642851834a19181457d28645750bf4a190bd2fed2ce2fe521f4b3927945dd2ce45d50ab4b390a93b2d2a63b2521b4aa8ec92fed2422fe52174918bf92cbd21e2cb52134888b2d483d2162cb520b4868b2d2a8d20e2a852074828aa146fd2122a8508b4818aa1245d1be24540174228015833cb9e8334a832c18b922a063d308482d13f9cba63f960d73c4a0d544ecbb644e429f2ee829d3b1ca4e3b14973012897183ccbb683c61072eca105070ca560704bdb) (ReplayFast.packedGroup 6 0x4458f697b4c0ea037803173bc39a73b560b0fc8315549cc5a0c652cb2e18b028d550c73248f31424d33a27c932905ee57a05e95269224af73fe8ffe3c99b4d05ec6a24fea54a4d380169878b9605e922a48c9762486a0d63b88a8a07981f20a29609094ded24f5417b54994169848af6005817a209940654994162dd801620e95265058bc627389de503891a8348ace087822698289bd05ed5265058af605ea60e502417b081817a005a61e54994162bd867e50294062dc8bc627389d627c940e506886233988fa0308252071a3bd05ed52650580169878b962bd90c642497624b2a0d63b88a8a07c81e6986940a0898b7200c8bc627389d6503817a979661f2ada0d184acf0e84a661395280161a88b969848a8648e81f20798ee24fe934e835828a4ac9762582d60a986db566e9941e45993fd985cb7227c8bc5984e54a2ada0d24d3660f2dc89ea2f14187061a60b05e8031981ca2e980cebe26b8ead97fcc0237c65fb2e5923997dcd4a5d9cd465d9654b549a54a50561bf2e5a555855cde683c55270058b022e1a356416941a0058b022e1a3564159526507585f8c6a0d20a281f2582c22686f82d5549c01635f867e1ab8b862c0a3561a893fa5498a124018f763c6940685592b25d88fde8788d8a4d39bae4f555272c08b868d5900635f89ce97d94068bd960a4bd92fa471921a97e9526617a0d62e08d463b8923a204894d97ed40a914cb8291465f73c6a1564ac9762582641f2ca8991582cf1a3dda41e8788fe2582877e6eb97b9914cf763518b022e1a3564018d7e273890690792f6471924a250a4523ee53032418d8625293023f765f33b5a23d6ebe31a8efa0d20a282d607c82266eb65ef3bd8c5e2a165eb2ce8b3e1c365e72b3822626f89272498031392cb0639265e32c188f9977cc0a33a659b018806a2a1643f1c3a43e1c0651b0738c4210761278c682da0b58226849644b86a8ffd8efcb96834a31a0a28ab608982d62a1811e01a8031073c066966401700581ce5055b973df8fc1434c11e0664ddb6d3898b3fd8dda3fe41cf40b94122db81ce95e86a2262a57a0b98af62f1a0ce27c89e6502940e501a1024d3818605e814e950490b252894e242a51a2074a9f1cb8805073d41295e86a2073898b48c921a6e593f908ecf924148ff5073d41a3bba57a0b98af62db8bc62738efa1a8867e17381ce299a10a4ada0d63d88f6e57d8f0a3c38cb260990523ffa07e8688ebe36fa3bd073ceee3bea44a19f81ce9569ce62a78989073ceee95e8af62db8bc63be8372073823a090898a4349bca30988920f883fa7959de631f830a976ccce8fdd22243b498b173a57a0b98af6912867e1fb90524d38eee2db8bc62918b9e834828a9758ace0b08b3650789ce3c38f768fd8f624ac92b65d8924a3f78fba360898a24e89ba61765d70a28b9a0b0657b1ab9319952c6ae96965438c6803192dc2a20b564af2ad8ace23d64338de83398f9cc123bf631b0a6821e0b4605393188197b3c21e6e95b873d892da3f359170a282c1621ccce0339863428925d5ffc9ae28d5617185870954ccb5a3fe54b3089a3e546fcd7682c514f2b98afa55949474158945434e0aa09084126f250771708d753d9d91636397fd251c88e8d58ab22ad9b85245e4ae3da485f402885d223cb3e2cea4323fd485f40a94ad216cb8a952464b6218cbe61646473df8d463f141cb2c38a2a2f74017912867e95e8f125048ae69768016401905607292b294941cb5d8916650740171aba44a950a57a50486a297683720058efa07287ea2e38bd624ba4825018ae63bb88162f689ce92da07e7d489468148e3e1d996169599609072cb8e2f5892e9208b8e2f689ce2f58ae650188163bba00a81f8fb292d40179768ae63c4867e3be801640190564168b7e3bb8f7e3d892b24ad976249291663ee98866188d4a0549771005e5422e3867e52c8eee0828baa2e38bda2b98a463c4867e0728016548a54a2829532549902a215a319072cbd650140171d982860828baa2e38ae62918f12955867e22381ce072885a4ac91ea3d98cb632e8b7e3df8a66220908a48191be88a920a434914e0b38646192808e04485ea00590767b38c9d216c7660a1820a2ea8a462e3867e433914a48082ce1928856216885e4588a469558b7e3df9186044801641d89167b3d0f63408d120ce86e213887160b082921199ecd52ccbd62f68ae62918f1252c96025818eee081a54a282a152582a5d62e8885692b65db2e3a5564ff65d30a3892a2d965870a382c1950cb8e0a282c21fba54195ec6a24fe65570a5872e0b064b72de881692d644b912a5561a8a57a57d86a21aba57a50b82e6544657b1aba556071a5863c4867e956a48b40b9415484d2124ba644b95e90561ab8b8e955a44a07186a219fa3562b68bd6976a56695294124d38b7e3bb8a6e47a8a462eaa5d254595265488f7e92265db5048b7e3bb8a6e84292b6975a152974951e32f9531975cf6e3d9902a3c49821974cbaa)))) (q (q (q (ReplayFast.packedGroup 6 0x79c41c308381c17cfcaa62b08275729cab28e747a772987ba1e99f227cd8a627285ca79eb87d27d19ca62989f3d9ebdcbe7f78a627fc5f1b7c687ca1f59f397c6df1a1f49fa19eac86a02f66c31d1a6c19e9c8fa23b8c4a21367a32e58b0a9e4679f026a79b01480fd901d4168c7c2ea4d354932c59e0207b88ce09c520b27c89da5244f5f2918b7a48248ab3c3a31d036e40622a40d703580020364a973d78a963db63d72de8ae68f5618b3c486823bba1898f5ccbe205a3d63db675f0a1a4b1792cae6792542b05fa105484cbaa508942a50ca75e3df828624192119e5c21603882719e4de029e18c5e96688459e3c44e11181559e1c1ee86363e7300a3e58edceee2b98f0e1d7a7868f887ca8ed678b3ca8f1e18567873c38b7a3bb9109862cae66e1a18a95667832c38a122f4677f2e088168bf677b2ab8bd1856ca8a3f38ee22048f6e85688a929acb7a29a41b308981b200c67773308cbe53866c31cf874a58a666b4c282ea4cd65e70e9a6c196fc38e99a46472e08645935cafe93541372cd813546bcae246b65b330aa5e58d8c46e96f55d35748fd296c4ecb2bfa361292ca4a3b2676b408a76994ecb6e94e650b0f6a5097d0cc8e7d05823328982108cc09e08c662f34ba62d582c05a582514f2bf914d4a1cbb64a167732e991ed9dbc2126e94fcf2c08fcd9dacf861d28fe1994c6a6086a6513f8cf0e3f8492727189c221c89259d9e0ce27d92364a68e5d9d8cf263c79b4e6508ff988cca4e88c62ff3bba2fe29949b32d9813704d89b18b5cf0e8b590f19d7c71a19151f32b78b7e3bb902e47c8a6d9d6c72e3b1654b4bd924a3ee53032769301780cb96780643b2c08b8648e5b1b40aa0b16c4db126c6839a0ec9d05792ceee90e5cff0fc831d6d1ca7a2b55b136ed9e4a0df9dc96c1cb7295252636c19b464989cfe0e89b119d5e4ae844675316b87fd9d3e63a1376747172880d99bcf2a99b662b7c89c2e13b9ea1780cb0a98a5b476c19b46751837e78067432e58a8599bc21a2b56347049a34546cc9e28d391b2397653b2b78bc590ecb7e90e8a6d3f3cb862a14fbf3ef8b1e3f364ff4f1815e4ea610f2bca10d8b9c13234ba66d675cafe94ea361671c84a260596b671a2e6675848665a62e711ca745671da0e65c847a6715a473118cf568ac01a687c02605559a39d099a2121849268a59a365c848e6685a1701a8c568b9598b6629a461219a15371da1e6654dbb3718dba3055a9b1c7931d5f2d44e1d994355f0cbb62ee97c25f29a9a93f876e625674b32683c6313831e00683656a6cbb62ee97ca93f97c258a59b36a69a8212499b15e2c1265e2666734e8c15694c08e999593302880f564ad92a64c5a1f6878486694674711b99859d0da6a683848a661673f0f98eb19cecc9a0d867373138402016831d9c4c3ea9c46733033a72f42890e99cac40e3a885e1666c98e52559472d28b46958592b64a99460e8999964ac3a664a67273269a219c8cca20da5a233a08be964cd97264c83b2688671f32683699c6c0a202685659c5c14200c564b5958816592671332680a20da670f342843964ac3be64a617f85f8dd59c2cca20d8670702b835d5f5cd0635557cb2ed8bba5f095f25f597c99c0c98e83a66ff6619a0e0dd99bd9bec05603f66f7028835d9bccc9a0d956a73628d865a966ef5aa8d9a5c866eb4848fc99b9e37a9ad561f1d787561d2961d9b8d6a636297259b7c0869aa66db32883659b5d12a16666d3021833d9b3c8a633366cb2ec8bba047a6899b1cd0e10e66c330a8e1e31ca5da0c066bf387a6bb31c8ccd9adc08e14ba6a95f5c7665f5520f48390899acc5ca41766af09380c99aacc820ce66a7043a5355f0cbb62ee97c19a8c11e065669f033a69b427912d9a5c33a9a4ccce9a3d222441668b02681959a1d3424e782e64c35d9f328a2bd6e2dd9e0eb83aa6e25d9f76783c26ba423309582319a0c132153845d99fc03e0c1667b02e80ae26f667786c8d5599cc8ce87e653734384f2166a53610e666b023a66999bc556117666b31fa66713e859a8968339998cbe22fb8d55997c0ce996d1a642966573c38fdf4068fdd994cb1209d664f2b48ff5992cd1635a6647370886e26e63e3402a3e1990c8d6312805e212663f2dd8bc598ec12611966370178c4a235884598cc5ca16b8ded98bc53e117662b07b8a85782de0a75a9cfe0e49af1782de0a0de83aa6c45e0b6d6837e782662721e8ce973bd6ca32f96bd6c1db060e9838e0ef9ad56c1dcee0ec83826c15cef73b9add988e6227aa9d8611b9f29988e62211c84867486623751847a799661b34ba50d984e3524dd660f00b8615982c2ca56665e70e08301952caf227ca5497bddef611e9dd195ec3820e39d397d0ce622fa5d3f74f9f42768848e75e5f43121848a7fa5d3f74f9f421249f1d952d04295f58231548361511d6b233098214c7d4464c782e64d5648b00586b9835c17a1ae55cf1d987625735d2f74b9dda11d9d51445c53e5a34f6b) (ReplayFast.packedGroup 6 0x542c2b64b2905635f81f2293892e45089ce3518b821fe857617085b6055a80e0478f723ee92ea4b991ce4a6894a397890632f977295287865d097ba83f97b5541d5069e095095dcd77261ba0fe616688f35da85b17087f99d1d5361a39825984e0b2a2088058b6c5c22035fd712e870d719cc4233a92473028d69450e2da719a80a450a2da0b1a866a239c66984867e2e381c62a4a7462f6a3562ac9fd62018ffe81b9246a166747450a2da0b1a866719867e07190567f55c670b1a8662e3905a8b6a566a2395620b18a928eea06e065a859709c5ae1fe51430b1a86645087365069837416a745450e2daa2382c6a1981c6709a8b260d91425e5d05620051438b69c26a02a2da01881f60b1a866071a88e8b69c26a2c983601881b65e54f5f2e08f5e3bb97a66329142647583724b8d762e0872e60da80a4ba8f5e47e905689fa0b235497a5709e88e0b1a8662e3905a9598bda0ad880e16f8e963a89c267198f4a80c8fb68295c670b1819e82ca89a719688f8b68ef954ed4ea1a295397f5d4ae3c394a395694a15ebcab22ad86715e5c92e3d7a19a1c04f5f2e08baaa239fd635497ae5e582863d75fd7a239e4a64798ca1dda549709c2c60679fd6709a89b354a4fda22d7ca24ba80f2e38bae4af495730089558b6c2c6a1992ca79fd05a5065ce7739a23d6a7cb8e2eb82ae8b689495f2ced23e78c0292954f7a229a9ea2694f6a2e54235f287761e0942153dd4f6005867e2e39e7e0b08b6295586ba847a80da0fc09a03d680f5588d462e08baaa0f8afe5079ce33c38f763d85cdf73782426f054f779f8d462e3a55653d892ea039056203a882738680f53d956224ba8b695de8821fe654b3dda54979fcd462e3a55653d892e1cd8d7679f801695787ee2c3a0b233e8eee95da0a579fcd4679f9056738dfd6738a0b20918eee54a5e7fa2f8eee61e976a60ba80e79f68bf351a8b72eaa8b6a0f611f415a11d984c0162e3892e1cda55e1fba80a35d8b0e82c8cfa354a61282a4f5f1dd97ae3d797a5a2ed4f650668b773782467f468b32b98afe56158b33c498b15bccf7e3dd96f19b8d2ea4b991ce4a6894a39589069b868af77183aa6ec68ab7f29d6e0ec9b5d6b4c2460939ad1a29c24673368a37ea82ca707422319a86760888619a27e5ea95551bf1cda5c646f689ba228ef9527c2c64c782463df9e4a5276897128a199a24cc5e01a884da22da9e2c086ee3f38d7e27392ca415a1bea22639b2e0894e8e68fb9a23cf7e3dd98d5a22c8123b894f62e0941a351894e47292e63ee8f7e3dd9839a21cf2a3ff654b952a3e1a20c4ce35d687b2aa8b65a0bcbb686981262d98f8e118675f3148c562a35ce73018c1235a5cbb72e82426d75a9f0b1a86553ed4fa1c7954553dc2c6a19a3c641692ca2e38bda273a5569598efa5589ce66a794f600581026f282424c654f7558880e17294f56a7c2c6a19905a4b28efa8f18b8e959a5562f689ce5589ce68d58ab24538b821c5873653d867e005a2d681b81020b29bca7198242067a52e4cf55633bb941153dcefa4538b826a79ce67f68246a1e92d64ba91ce47e9562241a21aa0b94f5886cbaa9d7556355ea21a558687f414a5013d8e7ca3d8687b545a5ce53c687731883219ffcb96872a7fd3bccc523bc5e777ae9e761219d31a1cc872272686f2e58b65a1ad60a7656867a109415450c77645068634148805a17c44615865ef2e5a18f97ba18da16c2ca71968570628031a14c9ea4c9684f2cd8b5e0b0684b10a8052915e45610a684702880f9a10e5a64d351f309191f1a0fd51654a95360a18f7e1dd8f5f3d792f68f8683b3bb9819973cf7e97361cf2aca1cd915e45603e51438f88f76450a5cd9efe7be7ba68371dda129973c71e97363f33bb8d528fc683316f8805a0bcd5225258b33c398b106cc28a83482d604781b1a0ac15a272682707b9e022c2975a01aa7ae9e5a115a08c0521fe8676a07c3daa01c0a203f4f5f492a10a2e08ae63bb8a66a018f5d9fbe7ee4db681b3188ef5a05c7021938561a04c9c2272886228f680f4b587765d8a3e160dc7161cb873660d8b823df8fc6354976da02ceee61d680724d8fb9a00c4aa88067ff87e8a8d9fec9ea51e67f73b8a7872c2a7859fcc42e1b867ef52a82e64ce67eb07ba7ae4b482719f9d2da2a563d73bba3d59f8c69654767df32f8cc24e366c31d48746625561f587a6c259167db006801e06467d72c38a1249367d3163858a4dd64632c7a4619edc1e607c803183fcd4e83da0fe2408d82252a7b647392a19f3cf5a9f2d2da3ee67c73358cde6d3655395482c179add4a8d89e699f0defe80e847a77665633e49c057deceee6105e7f1c78645701c2961cca5616f9dc3a6f9847a70146d379f9eca7de86d27fa5e7f9f09eae1b29e7d9f0c6da1b39f719efde963d29efd9eec4623008325974c02e295a5d19edcd4e39567b315190019ebde022c2a3da9e1645f2ada45d8e7c53619d5d2f74ba39e122846e7bf639f7d9847e)) (q (ReplayFast.packedGroup 6 0x41690562e38b122f48bae24b86a6086a2ba994827e3be81ea631872e0a5a122a20a8961c0870e2d48b5a3e69c5672ea78203888c22b58f2e199a132738a89616ba43615c5ce3930905a70685d572ee79e9be8a32a0880260298f2e055a6322725c571cb86a6848a8960a5870e8ae821a93783f2103a482a088c6a3cba12d631e65207a81e207186a68ae821a2c4827e2e38bd2930905a4158baa24b9c5672e972a02880fe2389c1a35d85d63d785426a7a5f633098c572ee6520ad9c5f1a987f9715cb1299482b6078821a1a9827e1fe83da5ca5c230718f5e706c1425a45a9f5b191ee5b358c781782ca714570b32f8cc25c291ee5c3588f32f864a47b984d61bc01a05557cb04797315eee1ba8e257b71d9a0655dcc4be582573302681915cac67619a8f2218656f31fba8255bbc1ee78086ae09b80f2017a7ad5bac0168b656df01da4715b0ccc25a74b2f4818b2d5a7cf0e3e187768d955833008c0a33b554701b8321550c8e233e553b32fa05d543cc023018f9d542cb962a3a1ca9d7a441541c35e0d880b619854fb80e9f661219dd953dcb021bba3da3f354a77e982ca706549f23392d221152e7317a44145cc13e119514321aa2313d8c4867774d6b81882ca715499f1cd8d751c9dad272e457b15e8726558494f54e869a1a396dd242c7761e0988d1c9c57a3b894f64508d463808b821e6892e2938b9607c94162eb92ca35fa43a41589ce2048fba24286c61cb829625391c64a48f628a3899e3978d1e771a026121872645ca1ae87583760e89e466ec88cea114d1f3478c562d98f9a35a4f633518b823b8a43a2048d7e273894e471929224b8e0205e8f624b98f4a39785761fe52e705e8d4624b87fa1708156047a8a13d8cfba35da88213592e610a490b24b81f235f8ee290e8fba4b290562e59142351890a8a3949e2679dc64df8f627f287f67d6a05e0e882ca6eca83e7144f634b290563d8499f330a7de9e0899d527c92e2eb8b962938e025dc499f5b3a4525b0490b24b81f235f8ee290e8fba4b290564508d46380817a242899e3d28f614b9cfba99c88ce9154f633b8a43a8178f62545877654d4fbb232a1193d8c24e50793fe1dda05e98d9b8d267c92e0b191423808b9607c817a2428d460ad87fa16da8a2067a782501884632f8c4a7f2490b35d8736a23457b53d91423518e022e0892e15e890a4b98efa3ee899e1cb8f62415a6113d8c67e0718baa5278f0e3dd91ee9728f61527d4a62b9a27e84293a64cf92b6935499f3be92e62e39142380899e4158bd633ea7de82a499f2e081c64508d463ee867e2678baa3c38f7647ba54a1dd8f622bf95413eecefa4b9914235181c62e08baa24b82b653ea0b27f490563ee806252791ee95287860b287fa717811ea0f81566f085ae093950d527cb8e0a581c65279e4a9548f7206d87093eecd462e08baa3ee54fb24b914238082b695d549f5cc869a5624fbb3ee91ee9528776550869a5ba52e724b82b601880162a487fa1708155472c5b61fe4fbb351899d29ccae689f499f5138f7e79294a5242c57a53d91423518e020718b82267890a3ee8f7e29c8296472872e82c905e3b181b60aea551472cb8253d81c6450857a2678d463ee8f7e29c82963dc8e0224b8d761cd9fd529cca7263195465bba27e893a4d53eede4a3ee95825ca92e2486a4d546fcf7e792507731092466884fbf0a58a4b3e4870d267c57a53d91423518e020718b8224b890a267905e2928d763efa03a0059fd20b187fa81985b60b29c5e41d82963e4870e04ca62e064900202b8f2a794862e50b507752794f93efca721c58fbe4ba91fa89f9871292c0161cda859267c01646f880e41da0b1242c57a3be45e71b4931d15ed4f64508d462e08b9607c94162c092ca41585e619fa55e1fd890a292857a90e9f66819a28e0b29dda717a83e6f083a24c393a62bf9ce115ec6ba19f8d7e2738bae07981f22e58a4e24b8956a1d91ca0a5857a05084de08ba78e4b98f721c28b66195892a267a1454b9cd462e08fba4ba92e2473921a2528a962418cbe33093a63c3a54a1e18f622bf950515ec67e3518b8224ba80e3dc8fba4b8921a2a58cc24dda19a055870279a811e193857a1579379472e8762558bae24b97caa228142137a63a0ab80320d58b6624a89a6268856d292c17a179490b2e58bae29397b5179c1f24508d4654297ba179a43a7f4a28e776a0660b29c5ea0f9bc209383aa53545e75ee8a4e2e592ca4158d7e273950a0ad91423518b821fe8576472829617985ae128870e3dc8fba4b9929a3958e5e32f8cc29b8a7825a78d8a5c345e715d81f2a1d8d7e2738a4e2968d462e0892ea03a19a0558f729298702009811e3eea39a30685e603da8a24b592ea4b9a0c2473929a3958e5e31c8cbe3cf8a4a24251cb15d89ce4508d462e097ca6a791c647292924b98e5e3ee8cc25bc57bb2938b962eb91425edce0224b9ce690e97733158d1e35a8d1a0ab8b655d0dfb20b29c21347cc563478d69) (ReplayFast.packedGroup 5 0x40042932e58ef9095ca968cf8e5107ae11603bc22e45040eb15e9416930905a4158b8e2c48bd22eb82c624b98c603a867e1ab87f61fb96f203b8296955a43e07181e207a825a09881268f382569e0a78e067a7aa5418a522d49615095cbaa24b8cfa0959a9e28ca78e866887212a926202b98225418b4e27240ef24ba4c203a96f219f98c641690562ea80ee07182565048d469569e4a47b8f123df9895095d8b252840ef24ba4c203a96f23be87ee1ab98c62c4905a41597be03ba796242825641da116052a5f65048eee508a065095cb129e597be0a4828e00c805201a8255242de7e930425792b827103bc92e93080ea5bc8efa1ab867e631905a4158cfa03ba7de0958eee8f5a06260a8776616425761e984e60b8afa5a740ef62c98562bea77e61d40eb24b80ea1cb8b8e95581ea0a598c61fea89690f40eb6318b8e2c48bd2930905a4158bae24b80ea03b81c607881ee07a890a54e825603888e20ad87faa20929e9c58baa24b83166a7a5f633092466a1970b198836954ec0ee07a8b1209f82168f38142930905a2eb8b8e2c4905603b827e07b82164a78ac207a81c6739529f07b9c21242c0ee07b98c607a81c603aa4c2416905624b8cfa4a7890a506953a03f80a2a2084be2ea970a6a78d46491553b03b82b61fe52477719fca0de9e453d7cbfe491490b33e8efa2ea892e35d8f5e5c2a5f6242529f930905641680ea03b81ee07a81c62c4827e0859c1a33e8baa24b8d760c58f5e5c29a9e97da8aea2a40ef03a98c62e38b122f4a4c209d826e7cf821654ea78223388e203b9e024a7905a4158baa24b87361fc899e5ed8f5e6a7a5f63309cd95edc2c69a88efa24b9c5697d941272ea8a233094463d297b65ad553b03a8b1209d82169e6826d03ad8c6930905a41580ea54e9ce20379c1a03c81c624b96ee3be8baa35d8f5e1fe840e97d988e242c90a3bba0a1738c0ea07a81c624b96ee2e38b12930905a4158bae09f8ac20859ce23d79ce7504892e97d92be3dc9e49738c1428f3553b0ad80e9192e5aa33a40eb24b96ee631a4c24168b8e2c48bd209d826e7cfa4922b380ea03c8a32192929f84597bd192d05a4158b8e2eb892e1cd87f22679c5624b88422ea82b24af8156543811e4a78f9e3038cea192a5f66239cd9192cefa24ba5f6a28890a2de9cba1928f4a54ea54972ecd6a298a07154eccbe192877660a490b61e890a54e984d715cb8e2eb892e86692be54383263be976ea029d2d631e4c2))) (q (ReplayFast.packedGroup 4 0x1aacd462de829686293f9095ceee5059a9e0868ae62c48b8e2f489ce7398d46095867e09d81c67928b2a8fa42576a794162c48b8e2f489ce73991f6351821a2b98f6e27682564e386aa09d943e07191bd095c9da7399a9e5058b8e2968efa3ca8b122f48bae24b82963e49b2a36082561aa9a4226c9741095c9ce351a7de09549db6a794162c48b8e2f489ce2b99ce63518f6e937a78274b89d93dbc58e3308f6d276d386276939574bcd463ca9b2a3608256330937d739da9e505a4c2413941947dcb7a2058cbe47d5ce32b98b7a2995cdb07080313dbe3423db5cbb12aa199433c46a4af42cf433820a0a1876688682ce240a829715cb6604aa45d47dcafa47d5c233c49b85706cb826ae5a9f03a9a9d5d2cb0e2848bcd47dca6647da10a46d92b65d25b933308a95631c70e34d8929276c9da35189062e098c66ae5a9f6169319631d2ea47389493b2ccbe3b258b33bb9399625c06a23b588f2e38b0296694f554ed53a90e48eb3158c4223a587710286c1616c2e2500584f3caa52d60ad04e94b5823413a5655edcf2a3fc56f3413918d585cee290e553b2048941528c46e765529f6e4828147bcc4233a50772e0a5cd3c9d0a2033490b3bb8fc115ecf26) (ReplayFast.packedGroup 3 0x3ad4162e39a9e2c4892e03aa79209540eb03a9a9e5058b122e38bd22eb80f20958a4e20c9e0207b86ee524882e924a4a68459c5503ac71a6a780ea24b86b227682562cade029eb81ee017826d276c0ea1c686b26a794162c48b8e2f4825678081ee233826d1c6c92e5058b8e6a78b12086871a9fa82551c6da9e5058b122e38bd20869492095d41203a9402095a3b650746ab2059ce1095c0ea5008eee09586aa1a093f91aad4166a78b122e38bd22739ce647d94067398d4609594166a7a4c24138b7a2b98a462e3a7821aa92123c49b861c693fd))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14317174956040),(5,28504847017),(13,15828877659785),(44,32130567823),(53,18151616032777),(54,548755403131451269745732),(58,17205074463),(59,2272956225643847683716),(64,26887663753),(65,220001),(77,4313266632893740175),(78,4511425704497862283),(93,12047287393924),(94,50688681),(96,11759150178277961),(97,14246310649476),(103,27694546063),(104,16524007542981),(108,41757316),(110,16172475043465),(111,31590016667),(112,12252776573075),(114,34423030473),(115,121509),(117,5840788570236004868),(122,2272956225643852141700),(136,8672010660048550),(139,24601498756),(140,12528190827145),(142,17556547404475),(148,4617819798677253677),(155,24736245896),(160,4006951485453719178),(164,125661),(167,41757835),(169,25139416196),(170,16524814698668),(179,1952536255923265259466271),(180,41759894),(181,41759886),(182,41757838),(183,21381065870),(211,16929735398023),(295,26757124263),(297,16868545252520),(300,2806232655306560133160),(301,17626477194911),(306,34426681015),(310,25818386487),(350,34291178727),(377,1116547918556959656718444),(382,8953355323399339),(384,4151346638425513626),(385,10351841726713381),(386,1163919969537734050679446),(401,13378872673597499),(402,2217814681019461767318),(408,8142874722520726),(410,24744125606),(411,6486524065832619),(414,8671254341574294),(426,23380213668425),(436,8316455009966139),(437,3393192534491555355),(439,17271987721866),(441,151305),(442,10384342939601924),(444,16447085301386),(445,32123213479),(448,25282045098),(449,17487022103726),(457,8316176096614425),(489,4402422316165802561),(490,12886153900116526),(524,55939717),(527,16040145817797),(534,34423030477),(535,66707585),(541,1163827537165161588665478),(547,34426698399),(554,605636317348259484692528),(557,548755403131451269744648),(570,8354461990884038),(572,15970888681608),(575,10351428197436934),(578,13378873885502012),(581,605553144518497751560214),(584,16592989691590),(585,8388202029718660),(593,34284602015),(595,7471616416065593),(597,125675),(604,22280833894933),(610,17626477217967),(612,11759150178276422),(613,11757088458445326),(614,11759150042745870),(615,16524537594557),(620,2310156276534588028047),(621,32122948239),(622,16383207118022),(623,14321487285390),(624,16383207117966),(625,16383207115918),(626,16383071587470),(658,17548748608666),(665,11970670340647492),(666,11968745252885012),(667,11970670340647444),(668,45658188308),(671,32946377416),(672,32805067465),(673,15147331848340),(674,16797136956052),(675,16797136160916),(676,28494080651),(677,25855733583928),(679,34410428080),(680,7642263195390348310),(701,34426707172),(710,4259573757019726396),(714,14664681484441),(715,295536007888346133676176406),(753,12393708111573072),(755,17622442815696),(756,30256771280),(757,34418833609),(758,34418833616),(759,34418831568),(762,16524545215656),(765,16524545183911),(766,26747205110884),(807,27984155692132),(830,32273436840),(831,17692233142440),(839,1135557902012938919966362),(841,8425243860378778),(858,8600948797657119),(861,32274487468),(863,59091664),(877,34418830032),(878,16662522611887),(881,4024542159935938605),(885,20493313791503),(886,17626471975087),(888,17556010027183),(893,16448965138058),(894,8495681052187332),(914,28642218644),(945,34274899634),(946,13238135184191001),(950,33199580821),(956,32946903764),(958,125652),(961,16383207119558),(969,14254623869373444),(983,32274501324),(984,2365440418530687476269),(985,2346562809799903600212),(986,1182720985594387800120),(1006,16039743163012),(1007,34274899626),(1011,30254925972),(1015,13449173917033070),(1016,26268053337150),(1017,13449243307596862),(1020,17626477227246),(1021,34426713334),(1022,34426713326),(1023,34426711278),(1024,34291182830),(1052,14315832778760),(1053,26130601244205),(1054,32931145365),(1055,203559),(1056,27833806621700),(1057,207637),(1058,7498148007314492438),(1059,208749),(1060,8458288501137944),(1063,203529),(1064,207625),(1066,199439),(1070,207631),(1071,204565),(1072,32936921749),(1073,17487962428086),(1074,10280717870190629),(1075,4511425704498366509),(1076,27694538374),(1079,201509),(1080,30248091289),(1084,13378874562885692),(1086,16524545476653),(1090,2291988350435097660),(1091,17548210693273),(1093,16448965925035),(1096,213805),(1102,17626477220583),(1103,196411),(1104,8670639898832007),(1105,49114783),(1106,211767),(1107,28506665049),(1108,196407),(1109,11016425500069413),(1111,204601),(1112,211771),(1113,26268053304887),(1114,16104159270543),(1115,215893),(1116,16107652603051),(1117,199487),(1118,174921),(1120,204607),(1121,7444245549811274778),(1122,222017),(1123,17624591612105),(1125,201541),(1126,187205),(1128,207685),(1129,208709),(1131,1876493624525727752),(1132,605507100067750834626568),(1133,217929),(1134,219977),(1137,213837),(1138,13288140267177),(1139,219981),(1140,211791),(1142,217935),(1144,207697),(1145,208721),(1147,16524545215688),(1148,4299170608345625),(1149,2309932173106387529),(1150,219989),(1151,52486761),(1152,7444104811786046486),(1153,7588219999861902358),(1154,15420841304653),(1155,295536211217073629822477334),(1157,27022083017828),(1158,215929),(1159,199535),(1160,208745),(1161,208751),(1166,16797136956100),(1167,20217631100425),(1168,529930807648307352983592),(1169,2180901626505864466473),(1170,213885),(1171,8177645703238280),(1174,203625),(1176,8174891275718697),(1178,20075359784997),(1181,32932193941),(1182,16515776930345),(1185,17555867407561),(1186,51730597),(1190,217969),(1191,2309849960699147671194),(1193,6597816280586419758),(1194,5588935808879710742),(1195,10946566753412),(1198,16868546303148),(1199,4511425704498387076),(1202,67224277),(1203,4439367835577029255),(1204,15147331818117),(1206,195449),(1207,12668992315049),(1209,32936923333),(1211,605636479971047367548990),(1212,16864778488452),(1216,605636479972149027708493),(1223,15418168782906),(1288,17479759330847),(1290,16383070527115),(1297,16517146137142),(1316,14665352819350),(1319,2106899606564699736713),(1320,2364575727395786742315),(1321,8175437794537503),(1324,21380273284),(1334,12529533223481),(1339,16036111404687),(1341,7931148401453188),(1342,2254760801819425822765),(1345,4006810749039628455),(1346,16799417866388),(1347,34157218490),(1353,31854776485),(1356,34426707147),(1358,1570080235831084737141322),(1360,16524002021513),(1361,30645766805),(1368,108661),(1376,32273978024),(1382,8458015786717726),(1390,156453),(1391,62223531),(1395,11978411898423),(1396,6556823548657215),(1410,23801711241),(1413,30254925941),(1415,4582214042785185310),(1426,1958964517782580133918),(1435,8385581962780168),(1442,2723222556571671756334),(1443,16448965138603),(1444,20574442630),(1445,4476399079684151),(1447,2310318583121211423),(1449,3717099735644167720),(1456,1182883431217409053215),(1463,28507736741),(1466,9021793737202345),(1467,14664679641753),(1468,17555872135369),(1474,2051487103507484191878),(1482,6556962197679250),(1484,11978432910473),(1489,16731107346604),(1490,17622442811081),(1491,8812821709165722),(1492,2310319823828827673),(1493,10492233063878159),(1494,28637738137),(1496,211839),(1497,14041888381484),(1500,46484105),(1501,13484423646326864),(1506,62217387),(1507,196437),(1509,17553716246712),(1515,29173575346),(1517,17626477223095),(1518,13484426195398185),(1519,30248350868),(1520,15349455608895),(1522,23395376777),(1525,6561189349643294764),(1535,8460703375923343),(1544,17555872135375),(1546,17556547420847),(1549,8494921509073069),(1555,17626474835631),(1558,50347545),(1559,55918229),(1560,185097),(1563,27425576071),(1565,16037456470680),(1568,66699393),(1569,529875341137308364835844),(1571,15490524221588),(1573,7614145052086405),(1580,28498258472),(1585,2309561166893889172618),(1605,29577264788),(1610,8178122433302569),(1612,11567326368388),(1615,48053914),(1616,17556010557156),(1617,15349725355693),(1626,7859057904404525),(1634,7859057902779437),(1638,8458420575052303),(1640,8318861535430701),(1644,4620004879959654445),(1649,1116585389422719347036292),(1653,4512340975054361),(1669,62236869),(1671,27425574532),(1672,17692776320168),(1674,53565575),(1681,16867604926632),(1684,2021204812185488911),(1702,7894102416849453),(1710,13378873080185403),(1712,32946901716),(1715,16455825723560),(1716,8313700577473049),(1723,14311925762056),(1729,4159742557854264),(1731,16524545479340),(1732,4295601049061874729),(1734,9023998512915052),(1738,34290130107),(1744,2198555448270330287631),(1745,2273370874297187904661),(1747,34291436772),(1749,66928278),(1761,1182721408562767099960),(1762,8174062588686889),(1764,13238135597330473),(1765,13378873080182843),(1769,49102486),(1770,17624591610061),(1771,55926431),(1785,2180108500249846241806),(1793,33603542701),(1798,13378873076253243),(1800,1182685097190715584567),(1801,13288140267181),(1815,13288140005529),(1817,16524545202376),(1833,33200091796),(1838,27425327748),(1846,3211991861969882244),(1847,4403826936893200409),(1851,16519562056232),(1855,8034223312409220),(1871,8316454739934253),(1895,16447352950415),(1920,55937177),(1922,4185825808144715817),(1946,2180108711771348426797),(1949,2364576152508449184298),(1951,34553037424),(1971,49102483),(1972,11634165224585),(1981,2365368574519478876717),(1990,9020143258632257),(1999,28368253588),(2000,32140284584),(2014,28504549952),(2068,10315903189158404),(2093,32528492181),(2094,4511425704483163268),(2095,30646815381),(2097,17209723298955),(2098,8460291593556135),(2099,12393710260369481),(2100,81558),(2101,25952611480),(2102,93855),(2103,16868545252552),(2104,32125832847),(2105,41756302),(2106,6597218146119605291),(2107,34418825929),(2108,34426707131),(2109,15489718391438),(2110,16383207117454),(2112,27836912270),(2113,16383070510219),(2114,213845),(2115,13041442836),(2116,13837351070856),(2117,40701060),(2119,17557080081079),(2120,25953136816),(2121,41753732),(2122,26268053306427),(2123,33749059771),(2124,1201699009486669683989658),(2125,8460704180427947),(2126,25012299413),(2127,15489719176334),(2128,1135576492943257451977882),(2130,9056771813760168),(2131,17209454057099),(2132,16519559434782),(2133,17626465924783),(2134,142883562597504094269591309814840),(2135,16448428265094),(2136,6147068119103343638),(2137,16520376848465),(2138,63530651),(2139,17487009743472),(2140,34154315905),(2141,10351220562611727),(2142,12806297311397),(2143,25097518732815),(2144,5390253308685359148),(2145,605636479971939107771462),(2147,16659698002580),(2148,27296960924772),(2149,16317171194027),(2150,27425592964),(2151,32529540757),(2152,34426713247),(2153,27295045803),(2154,34290390244),(2155,203557),(2156,187173),(2157,26486067365),(2159,28639065748),(2160,203589),(2161,81561),(2162,32805065364),(2163,29173575334),(2164,23801450149),(2166,1163753641890540521332362),(2167,27425576073),(2168,26268053302815),(2169,31854774916),(2170,24878067777),(2171,28506688165),(2172,199467),(2173,31317905573),(2174,27432946341),(2175,31319218341),(2176,59857061),(2177,64313509),(2178,33603810994),(2179,21035958691349),(2180,45174949),(2181,46485157),(2182,14537478889829919),(2183,15897598187146),(2184,6133923488812677),(2185,201515),(2186,213819),(2187,64342195),(2188,8670639898856598),(2189,4476399079685180),(2190,23395376774),(2191,64349421),(2192,16860746438821),(2193,13659239540611112),(2194,10527830424705064),(2196,31319215759),(2197,10281058111080964),(2198,156455),(2199,27295065591845),(2200,185137),(2201,8953355325263022),(2202,16452052139151),(2203,8354875116201114),(2204,2217886738614036568218),(2205,10492441102145579),(2206,8812409389685402),(2208,32943220851),(2209,64349417),(2210,64311461),(2211,51728549),(2212,44124717),(2213,44912805),(2214,199463),(2215,29711496882),(2216,31455795371),(2217,10383794401466408),(2218,32928518309),(2219,25010198699),(2220,16448965138063),(2221,14661992657556),(2222,28636704409),(2223,15828877659791),(2224,49631397),(2225,187185),(2226,4439367835572841607),(2227,20560556870148),(2228,17555863730360),(2229,2310319408299407416),(2231,31316855428),(2232,199475),(2233,32123213455),(2234,4511425704499190426),(2235,10387094950403112),(2236,59853357),(2237,59087561),(2238,4241209726855632538),(2239,2310001099145513016),(2240,2861373215735853896214),(2241,10774259679127079),(2242,61167781),(2243,2805926621708730783784),(2244,12530075127439),(2245,10527142423055887),(2246,81555),(2247,41468481),(2248,196465),(2249,1034821363151667218948),(2250,1409978796392204548722727),(2251,59093200),(2252,13839362495620),(2253,34418833561),(2254,2273154701721233337481),(2257,31455797931),(2258,11978411891727),(2259,5912387943879447048),(2260,8458016309663785),(2261,34418833624),(2262,1921456566119264700936),(2263,31870771879),(2264,8316454708729381),(2265,1182883749944390351928),(2266,215881),(2267,16105367754383),(2268,4511425704498662042),(2269,14645510750130264),(2270,151333),(2271,16524545479372),(2272,13273320775530556),(2273,33736451730),(2275,32931145362),(2276,8670227180917398),(2277,195413),(2279,4438028557263656598),(2280,5588619561984085017),(2281,66940575),(2282,16731106298024),(2283,16868545243304),(2284,22588494470),(2286,28494080647),(2287,55918228),(2288,65894548),(2289,63292105),(2290,67224265),(2292,41759897),(2294,16863704746628),(2295,26268053306423),(2296,100204094),(2297,64345812),(2299,6146716136868451396),(2300,6849983772974422573),(2301,185125),(2302,14595962014345),(2303,16589230019214),(2304,14045661966473),(2305,58801217),(2306,51304791662),(2307,8809037428503691),(2308,2180830838716248724680),(2309,13449243308646991),(2310,34426711227),(2311,11760047558270534),(2312,13764333998724),(2313,34291178679),(2314,13770376155782),(2315,59089097),(2316,10316036593176070),(2317,27425578628),(2318,32808217284),(2319,6627536967120021),(2320,30655221957),(2321,13456871306097782),(2322,17626474075364),(2323,17005708940430),(2325,2143431678294022500484),(2326,8813096587072666),(2327,10534383063172),(2328,22831403409485),(2329,14868144796296),(2330,17002750096008),(2331,41759374),(2333,16383072373902),(2334,14112764529796),(2335,32939020485),(2336,28507738309),(2337,33191962760),(2338,14594481679512),(2339,13837355266708),(2341,14868151087752),(2342,16383207118025),(2343,267108216933381877749459449844294),(2344,7048439864824452),(2345,65923812),(2346,6903672856501586966),(2348,7443260248609551898),(2349,49102478),(2350,67224280),(2351,16313948932740),(2352,67224217),(2353,166693),(2354,22347263265284),(2355,15829951401605),(2356,17626476170468),(2357,13238135597322777),(2358,4331880818486633127),(2360,16662253653220),(2361,13238137074528312),(2362,9024755801378020),(2363,33193538702),(2364,17626476158639),(2365,17626476176079),(2366,16384415342282),(2367,7259960936250895),(2368,17626474837679),(2369,9023786602033321),(2370,23800393865),(2371,31452649643),(2372,13449243307570735),(2373,4620181768873554097),(2374,8354456611933320),(2375,11770663865476),(2376,13764332950150),(2377,13238135859227192),(2378,17626477224623),(2379,17626476176047),(2380,7335808347709413420),(2381,2021521471535075338),(2382,24206461151824),(2383,4512342585667097),(2384,21376863364),(2385,130177),(2386,4512342598531134),(2387,66677879),(2388,7755155661992082),(2389,29578589844),(2390,8811953025044),(2392,34274631341),(2393,17624591612111),(2394,10488935200347663),(2395,2092772303757417033),(2396,3393298652829136010),(2398,3392910653373043239),(2399,1182721407806852866104),(2400,2310319548959587384),(2401,29577259155),(2402,8844564054758026),(2403,108637),(2404,12006684051421244),(2405,34154332289),(2406,29584632453),(2407,4617890167421950501),(2408,10278584881795109),(2409,39895583),(2410,8213862748890262),(2411,4439755275993715350),(2412,20080191622693),(2413,32928516740),(2414,32928516757),(2415,3947871807229455),(2416,8316453904472613),(2417,30120405600),(2420,4511848055745124499),(2421,27563998868),(2422,5282166642213687336),(2423,16524276779208),(2424,8177439543233672),(2425,3912690523461669),(2426,29711496874),(2427,32537422484),(2428,64346803),(2429,27425563245),(2430,32805857988),(2431,8460704186473646),(2432,4620181701090173071),(2433,620110290868098563024445583),(2434,4330504082799492623),(2435,32528492171),(2437,12393710260367437),(2438,32123738283),(2439,111263),(2440,4185967233640484909),(2441,16524007557193),(2442,1811173830294194124847),(2443,16447756654218),(2445,31326309001),(2446,31455796395),(2447,24206461153360),(2448,31328406153),(2449,16592452820682),(2450,16524814698700),(2451,34426713239),(2452,15487834337940),(2453,26267917804142),(2454,166665),(2455,11439874102266884),(2456,12814822678501420),(2457,2310210883782272193706),(2458,15414409069080),(2459,4601497422166322841),(2461,5282166917628467244),(2462,14321487269511),(2463,10280714513697289),(2464,16103487917711),(2465,15415752863784),(2466,14177456166025),(2467,185127),(2468,5318195439232651304),(2469,529875341137309178285574),(2470,156425),(2471,10736186660490244),(2472,27690344070),(2473,2021521471535075343),(2474,10351839440555526),(2475,9292596612697092),(2476,9059868489376429),(2477,20218434833935),(2478,6489131755068493864),(2479,6489096157701104168),(2480,4582214038490218015),(2481,10492576929961482),(2482,58531465),(2483,3322435247282680254473),(2484,10351222039006729),(2485,13799977028966440),(2486,16447352950406),(2487,10351839440555529),(2489,20149715357199),(2490,577200570935075087611930),(2491,2217326388580790099496),(2492,16035036089990),(2493,12530342776457),(2494,13766483055238),(2495,4023837646518253609),(2496,3377775690813640562191),(2497,12530342776463),(2498,16448428265639),(2499,10492439491008010),(2500,31320526473),(2501,23258008708),(2502,8385998717784711),(2503,16036109831814),(2504,16448426692230),(2505,17692776288423),(2506,8212346883627145),(2507,150281),(2508,10313974195424260),(2509,31317904009),(2510,16036111405223),(2511,2227128405557598311079),(2512,29046966420),(2513,17479214627897),(2514,8210145443139237),(2515,2180937797416389270180),(2516,9020487395008173),(2517,8176613294420616),(2518,34276210354),(2519,16317309627028),(2520,17626476438244),(2521,1182631054821037216304),(2522,51304497723),(2523,49102489),(2524,17075317268),(2525,7048439720628760),(2526,30256767175),(2527,2310000823862858296),(2528,30256766665),(2529,64072345),(2530,34290362002),(2531,14043917932164),(2533,14870424922247),(2534,26887656070),(2535,26887659145),(2536,28641955993),(2537,1996074744839839223940),(2538,7083486392946823),(2539,14664681468548),(2540,8989227815886503),(2541,28627506310),(2542,6556135953077380),(2543,4403832715785852970),(2544,2254760801407108962349),(2545,17557218513577),(2546,13273320775538780),(2547,1182793537077456713816),(2548,11842328232497),(2549,15973171958408),(2550,23395376773),(2551,26887643753),(2552,13764315349561),(2553,26199330967608),(2555,16522780684400),(2556,2898338761752725707290),(2557,55915125),(2558,8458008254521933),(2559,16796194261652),(2560,59856549),(2561,13766487773828),(2562,32267889264),(2564,4331844943832257678),(2565,2198555843906511134378),(2566,64349349),(2567,13767695733380),(2571,4601426637877237402),(2572,17624583207087),(2573,26268053304863),(2574,28501928502),(2575,11565310743172),(2576,41496673),(2578,4186389996668012696),(2579,53311636),(2580,7047332818623000),(2581,7295210564162692),(2583,8386754767575718),(2584,17555863730352),(2585,58801304),(2586,2364576187826636355620),(2587,8811377389573274),(2588,16383071558791),(2589,32927468164),(2590,8811240487490714),(2591,17555863729839),(2592,32274487473),(2593,34426707127),(2596,32939022533),(2597,27426903684),(2599,13288141051028),(2601,4258022895184278041),(2602,2180901626364667392041)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s38294,get4 s38294 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s38294 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x970a362797694374e9d8a11d9d15a4fdfa2765837a78b693ba4e8f523d1a02da4ee04a3d2a031a4dc3aa0e49cf5a4cde1a0de9d8122dc81622d692f0f9a71da48c262a48692b00fa6d2a49e37a0c169230158406a0f691f13f8da519bc7f619b691b2e3a9170b081b301881b14e1cb8a4e169131a9a1219fcd05a07265132aca3557edd05a216513f1dc9f4a44fa5117d2cf7e1c7a7f17c2df0a7ed87ea7d25f0b1fb87f27c2690f12d8b6264f690b02e83658cbc3ea03f42172c4a32d038c216038a111991e03e765847e7ae4dfb2838dfa248a646a41cd623054fdf3dd8fdd999c59644b907e9ad63178c597552a2e75e2a38a8a25e8b0691054731538c9a8af539b2948b4e2d4a6654ccd3324e680c651c69033128849a3fc93a22588198cecb122f749fb383898e27e59233a8a5ae33e50472ad865a02d50434119922410901a63c443f342843d127c8e68ce40b7127836a02d8ad5a3ece8a2fa68f786c830da2dc8d6a2d57eb40b90325fa66e79b98309a3cc98e4fa68ef320837669468eb4128f690bad0320ba68e738497d5730ce0e5f55c7771d80460139cc171ddc760129d7da38c65e9c468dfa0f809a8718195a36c26a2398101a35c8da33e68d330e80460c2672f010a72e03368cf0438dd6a32c16642e9119a31cc2a0c268c30de8309a2fd106447a329a2ecb620b768b73128cf5a2ccb168cc803203888eda2bd05a95968a302690d1928c276928826d527e7867808c5e07b8b962c2826e5278d7d86fc1ee86f6407901940199ae66a4c8689b6e088a2803688f01390de465926a3538819163d3f216393dda22c02a00b8199648d04663d901e63b504740890464129921a1ccf9241756cf5b296ce9dc96c5a16cf5e2fa669b9a680d59cbe72e49a4f6b2bc8f698a3e28e0c88c4e23d665b30988a2035a65a2066857279940da11c05a8b7682b04c845573be7de73b8cca61568273078c7e2298e323336823309923ea03c81a9fad19643d67d330fa4ef437830926cc9b293b429b04780f600c97320a681c19f3cd32118679741592c98aec6a68ae67930a2a4360b7677f26e89c221c81919dec08e13e83399d9c28a0b548771988875116cd321164f032938a523c0610b3c4868a842676383586b5617c28a7b3872e955985e95466e31328f2a1198d323fc6447414a4459b0cf923fc6673228881998cc10e10c44af12ba1e5984cd3611765cf09f87fa02883da0d965cb0a58146054a571922c18a94950372dd903681961bb92286b5587e1ba58741372d78135903cade9034a6b2b88a6995fcb169e5517334d9171927cafa92748b72b888b5913cf2a934644793d8dce16fa52e3e38eb6358a1a92a6e44e3ff48532148a9a91189c995dc3de177655f331a76594acf763f152ab2958a5218546871a192a9949c91aa1c64f7414a529937c69654863cf8f38601918c9f29186493336a49192bc06672e529f3e482962ed870e4a7a61a2af9b29924ccd2305647380e9eb611d9f3591acb7643c645324689c1467d0be467640f2db8a65715c91a71589c9819cf7e352a0658bacbb28ba483b20e8a858fac96e25789b905fc17ea1563d799788198f3c35a15b63b746592558e6ceee3d6638b379a36b2468a06926574f305a12e5d363673caa4f56e7db9e76c837e78e46e31b892f582ecac2085a0b98d3c1ee09b63432aca46922bd1d68da88ad8cfc2a690380318c0e7623fd46e388a86e1546d51a1a696b98b6c03e30c830954fc6821a5953d8add226441627f485a6d5893cf0e8d961d701b83151a4c6921a594d586ec75e9b0555f03a955d862c38a9b7615b9eda1c9851cc4a33b48af21589d222b611b02b8369842c20a1dea30183fcc56314923983dd1ee310a0a1830cf763c3a7cd828cc0a35b578f8f8978e29c60671c78fc57f5c09a00c5fd32b9a5251bbceee1bb5fb32bea77d45ecb1245e5e4b259a48174bcb3683d5abb3bb9ab9739cb8a2898bd149ed27a9f493a1738cc3e0c352c302b81914add82237291b72868b362ce89ba2b28ff1060c9d2060510b0d189173ca86750bac2c6901879a0ba8916507910a2c4940a45ecb8a46d4a732df8a71442c75e3c389160ba879a4ad917a4b08b7e3bb910a0b8872205494f14b0c2e254a52b70b8952146de3362a58bd145ecd7e4b28a972899061245c9160b1a405245c2e20ba8baa502931a8bd8b8a2c4a3365018bd24138afa2738a0a506940e32f885673894122918a9607e821a4fe8f121a089152a5ceee2df88562be91b62a5867e09d827e07180c229c917a22c51b72df8afa4ad92c284291b629ca34e07180c209c5ce32c48bd22738afa07ba15a19f86828ad93f9715caba2d95a9f20988f1690cb7e6ae57435d098fe33297195d0ccc232f970550fcb8a282a77a3c153872828bd1484cb122f451f720da43903bc83203ba7b546fcefa2d68b3a929883631489813dbd22643b49db2bca57d20bc40a33e471b41388590bac2ea03a46ef27b91f5095c6821a59511) (ReplayFast.packedGroup 6 0x78c862a7eb49432e08a462058ae288691c247a89423ea8a6522bc8162ba8a6a060824222b5bab2e689812a1cb0a2a15b8b100a845635cd229a04daf1cb870136acdaa2fb8dad1d1c74663558f340c902e63c5acb2e28bcd6adc5428af586f89b9b0d60dc8a60354c2330888a207558231269cfd5e9c3faa1d57a3259a9b55e6c4c287f579340a86ed5e1cae232fa3995e0cb8ea2b577f047986e434577b1cd9835572d00a95b4c9f3208c9d53fdae60e29cf54ecd3b272d824e6b253b309182426d453ab95c845e30486154c4d2fe47681814b3d2ce4b480f54c0c8562788d86907a6554adc0ea5e851b72d989524af51af41392b5442db8a7e94f571a9a4953d1c54a1764bab03890d1202ca2a35f43538f1a99d0b3cae63bb9c2107fe37a99f41cb2e09301036ea2aa8681ca20280d9072ea36a89900607293bd036ea26251934621eaa360b3aa2625193aa40180da2c4a3364b29baa2ce94124f0835293d8816067a4fe70540db4f18baa2158afaa8daa2640192ca7ed931250493c207f8a462de8eee03686aa3cea161202ea3637298210d4c0728fe826d0b3ea26401a4ba20282ce46daa264ea8ab22ad8b1253f868e1a695ca4dda11e44286763e3835237c480b0b3aa2625191b68b28f463d490064b2880a4ea8de63d595ca3caa11e2cea3562f685d62ad89ae19d83de3be8d693d5ea2646d90061a3a4c253f42cfa89894646da2ca3d58f463d490064b297a629193aa83ca886572868e1a294fe4dda3368ce8b3a2da8b8a2738ff22b48aca729a342a5b81c6030979a28c8a6e46b91ea0b3979146dc80aa89900617393764b281ca7ed8f523d1868a4eca88646d97865de977ea8f97814ecc80a17393761a2aa264018e7e2f69ab64ec5823a89900646dd1b66086a3f2e080d9a8ecb8a8cd6a3740a93cd8b2d02a571480b4ea900620248778b28875036cae220589d221580d9a8cc53aa0a49eb4f089ea4ef6a2f2388a3d1a1c2061a161b386c9269a88ca5a3be6673010a671a5de88636fa44d9e4e9366c2636777f9c0e1449e5d4f2c05607d407301c88414ead02e4ea93c90b5c2da0b58ad22d88ff58d4cc0e33d53ab40193aaa88a4c21ae54ff40a94fd5e9d02a5e9579b40a9799572d02a50c53d30a2a7924edc0620b053ab40c93ba4ed93aa40a93ce402a9764f453b740c93ba1a993124edaa2640c93baa88900683695caa8a8f2a8478ffe2ce93c637293764b28bda8d58bd63be89aea35a3525588d69572d006570902a40295c68d995c96adcb3a84753b7a8990324eea0da4ed815e4d153b726184e21a9aa22401819ea8baa2a8478b3a40a93464dd93ce4ed918e1db81024ef80c66ad6a2f40184caa8ad00a4f46a2740b93c9a88c17aa866a1f2e38bd9a86d0324ee6a174b28015a84cc423988d6da83c512023a176a82c162a81d0ba4406a039df819da7fd7ee40f98013eec9663ee69fb312a441a32c10e148898ea328441a7dc5469b669f3092803a03469ef2b5865e5c269eb31c8cce494a29a145923d8dcc06a8dc92bda79d21e36969e32c29239a77cea641b66930e6a691a76c052047a79e152a8de8da8155a75e29a429a6d21a380d19a4cc7e228804230ba82248f8d4e9a469d33a985e1075c04a075519f298919da73ce7615c425f027825e03d5cdb1018052028a50a097826a5c2864e73666970e08c7e023a695a72c5460d969c7233a9b603e69c30f7a0c9872d1a642980d1211c06a211a1ca21369bf9308a3d9f4e7d24955cff0169cfda6ec05e92f519f46781dda6de7ae21069b315092c1a6bcc3e207a4c7931926954cc05203e4a6b54c8a69a6ad93e2d8a425a69d4b22b5513b44e8cf5a68c6a6245658355889d995bceee3c3a5810a6c09a014829954cd1ea47481812a6d5322a64d2b2be8eee95b492b34a8929a67e4c297b906186ee796415a1ba202699b06ca3bda46c28a1cba919524e7862eb9491a65e45e09f699326b870588bcc6288b8701a63d3a240393a55b4cad6231827d564d3a61dc87861df959283696d199ccc2699c4a4b0a88a49a62cbf20cf632b3208d0e145a329a61e29a87ca1762fb9755a60deaa787851270d697fa5f9cfa0e69b9da5fc2f60ec9b9d15ec3629c28579a5ee0467ae851678b5c572ec8b9a71562372df8eee88d6977414984da5cd2aa82d8ede2d9696f03ca111a5ac0ae153835d04ee1a6348813a11869673b8a78655869632ed8f92a588b65524d4923be69633e48abe4aa9b2a14f8711580d602205960da56c2721018275a53ca5218666fb028a6f997be1c69309056a56659b0ba936d49ed27a4ee938a1619461619ceee61954932e382162c49e0207ba786966a5ee25992e63b4a94e524695f4d6945703a9455a56d402a55c2ea4d357435d0959999bcbb699b574303a974104bc12e0a28195828cbfe82869538f992b9a53cb8e82e694b3bb960d82ec20e82e69473a985d95a3c4ca116968e3fc6943a508b1a8048e068056943806a02a38ca0358d8e942)) (q (ReplayFast.packedGroup 6 0x1f399fe57b89ba3a9a14a1f283da64b827e0939502362955957bd5b61f399fe56b94f267484f666d95ee67a83ae31c96365bd8d8691f83da1f2969991fc3ae5a9cc2a29396a55bdd5ae53c99d21f297e158dd5ee67a8c720eb8c2a13d99b62938d9a36296360f696a764b803ea3190ee4888cce3d2887a22899fa91f99dd58dc3ae4e555ef56b84f666d8c9a0f78e9e00d992e0ea96a69bb47cf56b94f267484f666d87ce57b95c232683de00d992e0ea969a36696f557bcd8213d99b62d38aba57b55b756d99d957bc9ca89495c33d499e956dcd8256b94f26748b562d48ac23f5870e67f82d2570877258d95e236195ee1728e92a9d95b558dc4f666d8b4e2ae89ca575c11ea6c55c33608b4e2ae95d63668d8a58d96423a989b956bd4f213d99b62d58b522d38aba2af8ac2151a7b215089ca65299da0b7870e57082ca58d95ae59155c313d99b615099da65282ca13d99b62948b5653c8b521c38a5667499da1b299ca18783569b485ae2b085420b78aba2d38546272a8c21c795c1a30e6d216d8ac213d99b61508b560b7994a15199f22af8b529ec898e67895ae56c83ae0ea99ea64ba717238a79956bc4f666d854667c8542652898e678a6d216d85be2b08b560b78d8656b83ae0ea99ea550992d9b4d4f267484f666d99da1e78b562d4870e2b085420b7994a2ae8b4e15189ca67c8abe9ec8a52295988a18783460b29596594965e0eb8fd636199ea67f8e9e596588b676879e19f8abe2b099ca19c86ca18998898c1c87a22888a66779e4a678562300f839e0bf90ea42884f666da5e654a99f2767994954ac07e03354f30ad995609182b619f9f3e13d99b6588992e0ad9956293952a53c83da53583ae67aa6426778a623c099f953cc4f666d962264b80a229599c20e794d60fa9ac2a9599ee12280529c594f1588c2b6655867e2938ac22a980c20ea824a09e952a58899faa348a6243a99de4289ac2293806aa40887a0355ac367e962b3d299e9588caa60ad867e2b080c209e995609283aa535804613d99b60bdaa5667ba2da43a90a2588994a01f80c9588c0c22958aba2a980ae047803201a99de588a25267a88f6228951d588ca522939ac210a4f033118f0130eea7e6524bf33d299f91d0c2b665545f73068c3a3c099f913dca4e13d8c3e30c99de17cda1667b44f713d90f6437837a293a8c20c0804e01199de6559a16a9d82b667444f7676862e0de8a4e13da2e243685f223f833e67a8be2a30804e00f99de990992d17cc37a2938002021a8c2a31992e30f99ea99099dd17bc08e149833113dd9da18b837a2d58b522d38b3213d83369b484e2149992e652a41e5f244f717b99d2676862e2af867e2b0832a19d837a2d58b522d38b322fc85f267285f68c180120cc84f61dc87421db99c258887f23fda41e58a56232d58ac20b4962117ccabe19f8ac20ca86764aa45ef676862e2af867e2b0832a19d837a2d58b522948a561c5870e18799ca1b285ee17c8012a626a7f0148a567f5c11e7f56a7ba9d999e1209965a9dc49211e99eda1ecaa6a1e6a730dfaa6d477c93a4776a6f320a6b6a9ae2b63696a670b880c9a98e6b644090ba0596a5f31c803e0ec88a69766a5b3a98a3da95cc523c0686f2ff8c0237b5e57293a86d6f2de5682a839a6f258f340298f1a94d46a27c9475a93c02a00b8191611d03240a9845a92d26a95ca001978c3da97851dfa3f889687091de27e6a47224a66d5ddcb762bc97769026a433bb86a9a8fce8aa2057675d993cd29ac11e26b80ae29a6a3739f97fd411cad241168cf148a8cda3cc50aa3c6823010a821996c042996688f30fa88d8fcd00a8fc62ff2dfa2fd99bc04e99b6417406a415a6bc04ea6b69a3086a9a15a3cf2a5a36a271cb8801a3fcc2ea3f6a1330faa2595bc47695b68db345aa1130dc412a3641d730d81d5902d00a9026a2b3b3a28504dcb4e04d57a701697a5984c4be87f44d7135952504fc13e984654b153a2be302a68122ad01a22a63f32e0a3f18bfcae68bf646b402a549546d01291a467b3cb86791a4c6925466a270138821a86c0ea586435b0d686758c3c7be8c3696f30a8046976e5da0bf685309280d1a11cb9a2e5884d99bcc3e8149269978c0a2a7d5bc78299dde0ec9bc592fc06a685897a978a4bd767c55a767657330c830595bc4ee043a70d93fc51614a9e8520ecb9220e641f2ee8b662b082d14cdc9d652550934249335007c01e04ca1258eae8524cd637730ca67d793c7369d981329f3a1a62ee828a8348ac20af8b656fce376793850a6fc637713f84fa716633b40293a58b2d0de44a859d8acc5568ac5157455869d886d12a1656163165a25a0cd56573bb9655847cc068ea5faf33085863964fe747592fa4c042073c48206480475b366875a3f95fa76ca8ad26e95e6f172815574adeb279b848674a5e637a99e621219d1d78ccb0697e5c233bb8ae9705cb1699b51eb7ae9f3a11da03d470cfce96ea4392bacfc2492a37529ac55a0664a67) (ReplayFast.packedGroup 6 0x54a994a13d99ce3658fb366d80860334e9324b896699b99dd365c3e67674743670899a13d99ce21e874201f808665299b628083e676799f11d0c87a1d04d8f00f83a217d90de44a87ce11aa30e6764743670899a00f83a217d90ea42880ca28099f23238e7247b87ce0bd84de0908741297ce7213d99ce0f98cf9280c03e0e885f6437912a436a29a1f3846a13d99ce27f99b60f98c9a28099ee384859a138850a8af9949280cc423a18cf127fc4fe862499b00f83a217d90ee48890ea47890a22ef99262908a4e2cc8aa66788bce08099ea266887a22599de01aa901266c4f6673803e0e885f6437912a43a90a21f3846a54a80ce652808666d83e63269d9e8af9a2267c84e267b8e0e16642030e8803e30a8e4e229952a33389fe03380d62808c7231e8c762bf89060809206475899922ad92e13d99ce2978d8e22a837210283d667a99b6021803e17d90ea42895b60334d8f2cc8aa61fda355297c03e3808e9267b8c3229799ea0ec85f643b92223638e7a3a999f26788c729b34d8f3a499ee29399fe3ea8d8d297cb322a98e9e3a88bcd22ac57664b84f62d58b522d38a4e2ae8abe2b085de3ec8d9627395ae0ec837e67a99b6326a2529ec854633fa7264e6994a0b789ca67688ca31182ca67799fa50493724db936629788a956bc03e2d58ac217d90da43aa29a42892f265282de01f9342a99938917dc7ce11a85f5365d92e00f87ce11a8d9656b85f717d830556bd9e22d38aba43690ea8a690a24bc994a26f807e4e593a227880cd4bcc4e2152854267ca6de66d4fb31f399fe13184ce3ec50671f38b522af837e66da7b215199f26768fd652b8e0a13399ed365d92e2ae8aa60ec837e67a99b633e8c9a85188ed1f3d5ae0dc90664bc8d961f38b322a995d617855af13d99ce570803e011992e56b9955570d2f236587ce13d99ce57099ea57b85e217684060f584e264b99b648f90f6588d0dea3155ef41992f21f38b322a995d73a98bd1570c40a3a785e156dca4e8c155af29394f329593cb09893c9419c7ce36592f22d48abe41b906639e90014bccd9667f92f263c8b522af8ff54bccb322a9a3553ebc8a2a084d9736587ce13d99ce1fd87ea67f8fae6744e932cc8aa63a4a515365d9fa2938ef91f3ca4e1f38d8f3be99f91f3d9c2363848a67b87ce0dc83a60dd83a267a99b664b8c9a00daa7e54085691f3c7ce2939a1667784f66738d960058a4e5b182b62989955365ca4e68599de1f382b66558a6261087ba6764d8f2938bf33bb97691f3c7ce67a83a6674848629384f6673937600587d24ee47cf674848613d99ce29387ce66d83764dd80164ee87a267647cf674848613d99ce2d58b520f993760e8992e9c4864e676870e67286ca5d744f713d99b653c99d21f399c21f184860e78d8e2fc90e6437915e44a859213892f23659949540ca52310a4e14bccc9a67499c21f194ee8af86220fa869e093992d2fcc7ce670839e53c99d212182fe0c08bf230c99ed363c7ce670839e53c99d212187c667a8c2a0c090de44a8d8e67b8e361694d8f1f399c20e794f2674848667a8c2a0c090de44a87c6363992ea9f994a1648d9714099d92fcca4e0138bf1363d9ea1f399c253c99d2121867e0bd8a4e030842a58888a22fcda1667747cf13d99b629487ce67c8ca256d95021e684f666d87ce67ca5e264b83aa00f95ae53c99d2a9d82fe439915e2fc83de365a7392fcc4f666d87ce67ca5e236399ea57099de2fc8a4e2a9a89201a896649392f1570c4f666d87ce67ca5e264b803e0ea94f2674aa760bf90ea46899ee228a8fe6788a6a652807e9cb550353c99d21f284f666d87ce67c8ca2294950256dcd163058c423149ac1540d5ae2ae94f2674aa7613d99b61f399f2978992e0ea950239ea57667a803e0bf90ee42390ea46899ee2938aa63ed99fa56d96a6998892ea2499de23d88a263655b72938e3235199e299c99de259a891363c4f666d87ce67c8ca256b94f23639502556ce6e3458df1540d9fe3ecd9d23ec99ed363c4f666d87ce67ca5e264b83aa00f8ca256b94f26748b562d48a522958e7a1c18df234599da1c3aa761e782fe439915e363988a1878d971889501363c67e2d58b522d38a4e2b08b322a99056907a5ce8f9a68667e83de58a47cf1f382c613d99b667682ca57599491f3cd8236387ce2d48abe40084f666d95ae2ae8b4e272a25267a83ae36583da64b867e2d58b522d38ac22cc8aa609fa41e09394d1365cb562d48abe9c1993e40095b1363c7ce56b955a56d95c264b83aa57b97265ab8d96363973e5a98e9e67a55ef3608b522af9001570c7ce55695b636095ae13d99b62d48abe028803632699ea0eb90025c996ae363973e3a999e226390d265255b756b84f666d99fe56d803632695c156dcd822d48abe3fc992e0ea93a5556c4f666d83da64b87ce360867e2d58b522d38abe2b08b322a9827e093900290794d1540c24e1a747cf56d8d8256b94f267484f666d867e2d38aba2b08aa6))) (q (q (ReplayFast.packedGroup 6 0x49966077a5ba655803a0dc83c60fb83f666d99ce67a808631f820267788a2a1490968a6833e188862a89099c9080c0124a29965077c01265999fa07782020fb83f658a99cd080c0128759965077c01265981de67383ee080a1f667a4203655801265981de67383ee86d99de29881da2b08aa609c8aba2a981da32c88f664b99de2288a4e0909565077c1da65580126598ac22a9867e09e81de0fd9629077c1da64b824a00499662d48b4e2938aba2afa1b66778a6253a83920f099b667a8c4e9d2a25232685469ec87ea67c89ca56295863619579076c012659960a00484be65940132938a5613d99ce08080124f29955004c2f667a820213d99ce2d58ac201181da65282de00499c20e985f6436a29a1d099b60f893420b299d9004c01213d99ce0808406076994a01182f667a87ce17281de66d838202385f643790f613688fd077c7ce16c84f6673820210184c69bd40132d58ac207682de652801267e82021f384f66738b522d38a562ae8abe17c99b697899f227281de16ba7b267682ca131a38e1c4961e594965a361965d131d9da01182f667a8c2a1f3846a13d99ce188864e672830e436a2e288386ca13199d1077c0a21018a5229381de0d945f3076994a01182f667a838231f808e17d90da8a685f11d0cc7e9de41df2ff8efd076ea7e08040131f3846a01182f667a8c2a0c390ee48890da8a6820213d99ce00499de07699b61d0840607747430bd99ea31f838208090da8a699c29de8c39077c2f667a8c7e0e081de652808e17cc33a14999d9077c20201782f667a8a4e02680fe21e88ce06b99e238c85f1076ca56080805e028803205087cd06bcc2a0e08c7e33340131f3846a01182f667a8c2a0c390ea46890e642f90da8a6820213d99ce2948a5629881d621e81de0dc83e266d81da00481ae23f99ca18886150bdc2021f3846a13d99ce293841299099de0138c3e0bd99563c099fa298830e43a91a242181d621e81df040823607742f70808a4e13d94f267342d343a91a225c42032d38aba2cc8aa664b82f61d099e20808c4231299ee26099de23b893a2259469080c2f664b82d20df99b6326820267084f6673840a33b87eb3a28e764e642d31d099e264b87ea652807e2ae8b4e26f820267084f667382f610282d200f85f64e5939e43a89de3c947eb64b82f608099c289499b60df87ea00f85f6436a29a4bc90ee42390ea468874267884f6673840a1f3846a2d48b4e2948a4e1778e8a39d99ee67c8d3a30ca8fe730a492677892e20f47eb08099c213d99ce0bd840a1f38b522af87f617299fe3fda98d1d0c20267084f667382f6102992e00f8b562d48abe3a8874289499b6676837e17d90da8a692f217787f61fa8ff61c395924de47431d0820267082d213d99ce2d58b522af8ac265288aa1fd82de67699fe3fd82ca266d372409936922ad92e0bd82026708ea213d99ce10285de22a95ad1d0c2f608099c23a887426528b562b082de67682ca4db48ab64b837e66d820267084f667382f610282d22d48abe17790669ec906a67f47430bd82026708ea213d99ce102992e00f8b562d48b4e2cca25266d99da0df85f6436a29a4bc96aa14aa41e89a99f10bdd9ea64b803e0ec85f643a90a208099c213d99ce0bd99f21d080ce01f808665299b60f58ca26ad474356d992d0bdc4f6673992e00f82026708c2a0ec85f643a90a243b9222436a29a56d8c720bd99e20338cce01f8086385994a66d99fe4bc83d61fda1490bdc8a6033807e021994a66d83d66ad9d9e31b99f23868ccd080d92e00f87ce11a83a217d90de44a82f6678820267c8e2a1668506676420364b82f6678803e0e885f6437912a43b922243a91e242887ce11a9926290874267a8e4e2298202212c5a60bb80d51d0cc8e540992e0bd99e200f83a217d90ea46887ce2938aba2a999eea3f99de312806a21281529e942f764b803e0e885f6437912a43a90a2436a29a0bd887a56d99ea1d088aa652807e032899a29799b5266c2361f3846a13d99ce13e8332164862287a48ab64b82f656d99ea1d08e7221e82d226b8a391d0d92e0bd95b667a887a28099f10bdd92e0e8803e17d90ea428952a65290da8a682d213d99ce0bd99ea1d088aa2668d8f39c97fd266d9ea273992e00f83a217d90de44a90da8a682d21f3846a13d99ce2d48a4e67c89fe36399b667f83e632680aea4b83663a6972e138a4265cd973e2db99da1658fdaa3a48ab38097fe67c89fe3898e1266d99fe67b83e69c947431f3846a3a442f70e8803e17d90ea428952a65290ee4888c2a9af99f229a8fb10b4d92e00f82f622a99c20e885f643a90ee428922226682d267a8c2a56d952a1d0994a1078a6a9af99f11d0d92e22a99c20e8938e22a99c264b83a20b499ea2668a4e2ae8aa628a88f668599ee38d96c90b4d9c2266874236599f25708a1200f83a217d90da8a68d9667c89fe66d90ea428952a65280ae2d58ac204782d206555c328099c1365c3a200f85f643a90a2) (ReplayFast.packedGroup 6 0x3c38d862e988562c84ba73c38ba632f8fe6215a49d2baceee3328ae96b1cefa8125ac3037826d6aec3d23ac5a8f343808632085166a1c33a8ad8da167fcf4a7ca530396b8ce91f1e86e1f14e5b2788cbe39651d33cc8981396cd86396928e47497624c057a301a97a167ecc82a4759f30dfa929617e76e6174ff73078ff5477c042477577740b9775673cb7e67359b738699b5572cae657250472b090453ecc39aa094e6700f8fb109ece6609e4fbb010a8fd2d0c06a3ee41372d0813567bc54a89a59eba38a9cd678c14235d56d32c596d137ec91a37e42cf2df82cd677c0469f459db0e6a9e92b1cac682e59d313ea665081cafe081578740a9785673d0326ae59cb043aa0d670cc2a9a559b7148a701659d052a5d5957030a97d34ac9d234a594b97ba1b93f6cc723f653130ba9309280c98e14baa6d192ca021924d9b4a291c130ed41a35194091d6cd9a4c48759262cc3a26259437e69e821489c1164bd2ca5044dff1548dfd4b3ca4e4b358a306f8d255fce63a31b57175fc98a20cb971558cc0260db562f58b881658c47c72e287c5649dd2e5d2591f2b58662a424cf33128cf129be59229b58db7fd87ae7e841778c6817541bcf2a41b8ffd62ddc0e6d09e5d622cffe3fe8ad2a2e462b18a96b1621c95225a8b6561fd73a13757fb2cea51112de41a2ac9ac902cc22a3ca8bb6287993ea6a82da2d58b6202c84b62f28ad55fdc376760510f1a9910d072cf0e3518f7640381c93d9cf665fe991236297f53d9cf6664757fb3668d865fe584332f8e515f5c01694157b3a048a35472cb5a2d787093f2cf7e3f24a5f297a3013cccd5aa414b2700591c926ccf9226c4b232c98b2126cc2a22eea41a26ca0f121dc8761988f312c8cb228614ecf1978ecd084cb12084576b931aa115cec0668b7504b0e09e05408db8276583b280c501f40896fa4079701408d04a40897395bdc46e7ad56e779896f611e96e55bdd6f67604ecf3b38f315d7cc068d447430e384fa8bb87415cdc03e5cbc08631f98855c9deb21429bf92f8cbe22f98da55bdde6211c9d415b9dea611b9f25528de765b994a27ce56e7967847275556db8d896da5b984721239d255b9dd4a1209d0d5b6e362970849279a56cb0ffa1f55abcc3e9b956a7343a8c945fd07e45f561f5879c6d5a6c4fa77b565f016a1e505dc176849565359482420919b1d594dac60939c8d58dc76a1e095f958ac05a0f38315587d5b611d9c8157be5aa33d55eb9f38b65575c3d287d55cf0168315570c47e72c55b77269c8a1229c6956bd4f21fe559353c9375214c85222c558b128a5e955ecf2a08a957a19d55872d4a42555ee9aa76782d9455c62e45555671988035547e3ca28c55034b2a4c207d54f3170937d53ad3a235193914f2c7028e1870d4e6d3a227c93914bcd02e40a9735490cbfe302a449478d0622f64fdf2ce8ff13f2df4a35291624b58fc909cc6ae7b4826d084c21209c4e533f7a32239450872e28bd941acb7e3dd90161a58f0e3bba3827f449b32af89b1419e66a41982ee0b89369419d45e0b99359409c55602689ae3ed4ff738197d53f6ce064904fb704c81991b9c0ca1b9a6dd3eccc2a0ec83053c9cd0e14584393c0d0166434eff2ed8bb21c1460b31286093a4c06aa114df331383f633b4ddb37c8dda37a4de30f49d9d365c47613ba24a95b4d3b2d68b3a93e8bd131bc4de8d880d930ecf8a3e38de29124a535738a5257d4c231d895e92d3cc7e8c54b3340a8b0b40b987d297cf8a3e399429124a531d9876e5ec47eb1fa9b09290e0fe3ab8a033128c4648e48fb00880fd23dc73e7fd47eb1fa9e1d23bcb0286348ab2c2a18d20fc5121489e251fac3b273d47cf295a94d1f1ca0a246a4111e8cc32a3d8d551c4c54ea0a46cb8bd905d076c4fe0764673233a3f917dc50a16645f35b697261e095a113dda866a38f4a68e44db65f83a669544d30e38741131d15e43f427b34592b9077c3ce00d41db320833500ec4f29b14013004996600e9b8a004996600e805a07784d296d99fa67aa2c20fe8f4a673403b004996607781da673803a0ffa2c1092d1a249c925e9988ccd00ed9ea00e99c264b83be004996607781da673806613495b68b081ce0ad832696d928a0f299ee6558c1a67e99de66d8e363088c7e080e3b633341db64b80126598ac22a9867e076995609e824a13199ea08095b654744c7004996631381de01984d20c9433f27f84fe0e2a2a5077cb562d4870e07742f72b08aa609f41df674803a6708a522958abe2b0861a67299da1e886ca07782f6673867218998090bdd92e0049966019803a6708a4e0b799ea08083be56d96e600598b50b7c3fe8b742032938aba2a988f623e89665b741df00e99c2674801265981ce67b848e0199b8aa9f99ea6528e3607799ce1f183ba08083ce66d8c7e13e862a85842030049966a1d9ac1077d9ee674801265997a63ed99f9076ca4e2958ac22a9806e09f81f500ec01265984be0049966077a2aa076992e)) (q (ReplayFast.packedGroup 6 0x1093324208a62069806607d9cd54f7ce02765902230c847e3a8a9fa355a02224ea00d347c37e0e69d96984a0311afdb824dd86be7ae847e765a1f686da032a268d525c146bf4dd84e2380853614e853e78b9c468118d069adaa6e43d898e437a0223a8a0329a4a00e86da2da7654433138a4c22e3918e0409b821b185b21119f3a7ae86be10c83a21359d9510cc46a380a2468a6a1f295a843210d9c460038bee343833a8119d9e78b46bf7ae9f3a11aa4c22e3918e0409b8238086c680fa27687c91264f7859910fcc8a93084522e386ee178918e0409b8210f86be7ce8d1e4dd93465e284d6528534769e9a8254f91e91afe4c22e3918e04085d292ea8ae4b28bda9208ab63a893d280c9d0ea26935d10fcc8a93084522e386ee178918e0409b8210f9f3a1af8d1f0e8838a0ef9d9678ba0323268cdf3138cf51afc6ee3228452178a4c22e3918e0409b824b2a5664cc93924e38d2a4e5443f13385ca9308b8e463810210f84be6e0a4c276583aa52f443f12884be80f9eba172846a9308b8e46381026e086c6765a376436a1f210f810e7118bda95994de06791461af45e33378d7680f8d1e178927a7ce4d1f9309c21337ccde4d1a3ca5159f3a93081026e08d1e0e8838a0ef9d9678ba032316a0c9347d45693081022e3829669e9a8289ba37e347a032a26938d515df3a11194554d1ccde11184e21b184ce7ae846a930a03e89d911286ba3ca11a81026e084be765a37633e9021337e4c233785d67ce8d7649e9c2280f4cdf9308b8e0a58cde7ce93468f281026e09a7a6a0a26e8df8d1e80ca89a0ef938d4d1d3463379f3a515e4c280fa3ca0409b8253a93df0ef987e80c534712e8cde7cea4c280fa3ca4d184aa76553470409b820e894e9337e4c2177a3ca5ea94f1114cc8a2e386ee0a59a7a6a093de4d185ba62694565d993ba11491ea528a26e596445316e9f3a62693ba62ea03e2e38452463a4c29008d7a9e3806a337a032a26945162ec48a76580669e3565b3168d79576e03e7ce9eba47aa24a89d55570479c454d1d4562e39a7a6a0934654fc1260a0534751595da54f934647a81ce52853474d180ea4f054572e3918e54f95564b296ea51555db54f85ce55596594f7cc8a1bb93de57685b6201585b78b8d06a9b53df32293de616989ba85880d616c6ee32295db54fa4c25d9935a61695514f7c6ee322953e2e395da5d993de5d986ee32295da54f94574b2a482515a00d5d9c6ee5558c8958bc3f20fd962d576c5c235d976680f53df5d2819e4f79c45557cf923fea41a2688ab22f3555754f955552ed55e52e55578f295d954fe4ba2ad9ba5322dc9a1bb914662e9c9a1bb953ea898a9e1738c8954fdc9a54fa1c662695561a39c6954fd53e72658bb72686ee45186ee72698ba641953f871953e71a590751798bb62ea0daa898a9e1708c8b9db86b9025cc8a0258339634c4d278b54db53694a9622cdce62258af298933160ae29a89154df6e085ca3a885c612f8ba640894dd59ec46a055564b014a83d0b5c28a0b5888e0b08806018811e79b563b11a85e158be89a80c46ef1bb9416580e61e92e55e734ca36d536d48627baa51516c37210284060fb83d680c9b827659e2e30aa67e8fd81ad1dcca62803476363498ae1d898051bbc6ee1dc95e54f7d35a4f7815e51646bf53686be7e855e7726a3c64b2a48280395da515d45659255db4b2a482803a4c258e960152fc6c27e848af6468816641477357986ee7268b8e9598772a0c9d0d1dce3ca92e8b02920a00e2e38bda959a4c259e962ea0ca00e52f819e71188ae7ce85ce3a881027fda032a26877257655e71bb9c9a57991ae92e8ab260a9d0f0679c4603a93e60579481579d1ae2e3a4c28f2a4ba9e5a4822ac8bda803982a52f819e71188ae7ce8e7e3ff48af504935e4d99362579850a22b55e757688165795c9b5319369723ea0605c563b0b89c8958bd62e58e56035809361554c0ea5545c8b03a932971ac6b67e8567b59e9682205967106fc1be2d95c6715d9c891bbc6ee719a4c25845c671bba4c253146ef1bb9c6a7199369722ce5e33094f171ac6ee71994c562ecd765bfa03d531c0ea52154bf52f94c620594b95a1ceee9f946ef41992ca5a198ba8f2936296694121bb935d62ec2e24c45687419965b4b294568f2a482592a00d590cb8294a474759098ba1d198f5590d65a5a1874a59058bb1d7877662e5c67708a03e35d92ca5baa3ca719974280c5c234b2a3ca5d996ea708810233e9f3a6e0a0320ef94e95d9d7665228d524eb57673529765708d4f24b296ea8f297ab0408cfa12f90215e7c4de9d391728be57477e89d96a4f83aa9789b815bfd90a5ea8d465e7496390e896235f564f3019745587cd323e755c33c38f7670855b758795b611b95c1592d64a59352df5bf94324b797ed472d1ca869590b3528d526424f2f573831601b826d0d6cf2e0d655733528d5255c5b438e5aa41638cd4a35498e13f9e6b22004ba74e280c65144b23) (ReplayFast.packedGroup 6 0x7ce9d961228c32013926a436a29a1349e2e00d83e22124323380848a98d8e72803a04649a8d06436921e67e9e2e028a32d020c082019832212f8b06338c3720c54b076e0a03e984a03212f8066a2581567ae811e3429c462c1a21678b85129a48b4f4a2a00d2c1d3760f186f32d39e2d0c8c0820199b8210c9f3a0c883720efa2de80c4323019832211aa19a47a46eb11aa3090c8df3a6e0a03e2ef832280c8e361bca0223af86ea23c96de2c1924e24dd33652246f380fa0323079f3a38d893621e8b72711a5be3659e2e7ae812612a86f2811a6be89885f52dce03e80c8c1e7ce8e36019811e05584aa7ae8d0a27e9e2e29aa0463aba6be31c84f228d9252261a9e527ec4e631f8cce488a8bd24ddf3a80f89fa22fe60628f43237ce9b8280f8c4e0c8a02239086ea22f9c46365a8027ae48bf047a03e7cea022390806605584aa7ae941a8089f3a3ad8ce6378939278b89d6139939637493791bae1fa322a00e24e94690c8df3a0199b822ef8b4280380420c8887a1ba9c4654a909687ca56e24d46eb2ef9b820c888da22f887a2d0a00e0108066363a0461ba9e2e0f4a28d1bac0861ba89fd0c8c32227edc460198a3e3808d9624ddcba7ae4323313806628f8a2e3638e02261a046341808a78b83d20c8408b27fa2b667e40836e0a03e10c9d9600f8c320209f3a0e8848a8dd90ea43b90a2488808a21e952a711893680c8e369af81ae8119e2e29a8ebe506493700f848a0e8a37643a90a221e8c3224da02239080d60bba32524dc03e12283a28dd90ea428887a54a9c4604790da87c8bbe69d9a7e2738b42803a66ea6b8b7224d8ade94e922a48c921a363a04627e9eba00e84f2045a4b289d49fb32c803e12283a28dd90ea428887a54a9c46436a29a69e9a8227f9e2e32680ae153947206494ee3388ce608a93023c2a399022db8280f9d9610c80827ce848a0e8a376437912a43a90a22ef808a27ea03e7659f3a12283a28dd90de44a9f3a80fa03238d8a3e28ba6027119ff6140859934dc24e03549fb10c9d967ce83a280f848a8dd90ea42890de44a808a2ef89fa7ae8a3e3808e7281184f216649fb7ce848a0e8a376437912a436a29a30c803e10c8bbe28f8e0239ca04627f9e2e17d9c4651c83e6212df1a8c9408b7cea03e8088e423228849020dd966e0a03e69e9a82020846a11f9eba049808a0dc90220df83aa78b9fa232685368ab82820d888d3193a29d022e03e765808211f9eba049846a98ba04630c9b822ef808a21e88d2808a896018806a735a00e27ea03267786bd27ee89601aa00e21e812698ba0463a88a3626189fa8ab85d6176840aa8949fb34184e214e85367119e2ea9ca6b6a2390f5234c87a11f9eba049846a98ba04600f89ce2349c4601f80ce42991e635489f9234c12698b916a14e8d36926977d022e03e30c8bbe022a022a258a3e018806a735a00e67788d1312d0de8b6408b049a62e022a00e22ec06aa25408b322a04680f8e0e273893a3ee970663f91a63aa90a6a25808a0189cd5020dd9630c9b8200f8bbe22ea022312a37602090da43a90ee2d0806a48790a2488a032a259eba3cd887a1afa046a8d952a7114f37342a0222efa3da28f8a2e8128e0239f89868118b763e98c721afa0ea3678aee1478f364bb4c4b7659b8269e9a820dc90220df83aa3a89e2e7e88a3628fa252326a8d641188622b5865e847950643185462a646bf381a6b9022c3de1029e2e7e88086a7c4083803a0222ef9b8230c926a43b92222348a3e21ea9ae94e922a2b79a7669f86be80ca72e020807e0229c46480aa3631da0463818ccd1afe72e01f80861af48d33808ea239fa03281188a29ae48bb7659b8269e9a822739766803806a5168372408837e0eaa9fa31288d222e9e2e7e8a7a6326904688c865e33b95065c285b2687545b2738c326e0803e8dd90ea43b90a248897aa2ff8c4a317a03281288a638c8fb23338f4a0339e2e31c9fa201ea046516a9c95eac06a6e0a442213887a2c180ce01e807e0219c4678ba252150924e43457677658c326e0803e9328fb92f9e536811965a166912e449925a87c843a2f98bee333565b13b84e67119e2e0f39d9d576c46a4a254eb31684c273f54df39a97fd52fea369789c4678b8382a6190da49a545711aa1e54f7c89220653b7016809a980840203f4d7335c89f29fe508311a8d7535cd48a27d946923fe02280f8ebe24e88fd347cc569104c8b229889680c88ffa7ea00d1bbcd7234894a11afdc468949e2d17bdb8276590220df8c42a709e2d178c87a10383da233a03278ba02238c81ad114c62e17b443f18b88fd10ccc8a9308b8e1bb84521788e0246381026e0843e10c86be7ce90824dd8d1e13594a20a58b8e4eda78d420c3a20ed83be7659fa25b2a031347e03e7ce84e21b1937662e95d91afc6be3a5aa1d1afc432138a4c22e3918e0409b821b1a03e1af8d1e78b85421518536711a0467ae807e0438d06110911a447908e4f7a1b688ba00e470a04a)))) (q (q (q (ReplayFast.packedGroup 6 0x4a89ea4f089d627c93c68ff93cd0c8c0e610ea0227659f3a014846a12e81427ae884a80c8e4e0e988be13a887a0c8a00e6858c56a11890e23f9e2d243c3a6139886923fc0a2845a7b60b0486b30a8c7e06b9252495a29a437833a0c1c0020c143237ce832221a44eb30a83a63938d72a6ea00e0138892a6ba66e21a89d613a946e8c9a236372947d22fe03230a9f3a0e9a0228118eba35c887a9af9252495a1f2437803a0018305212c4ba7ae846a98da00e212a04639888be0dc9f4122fcd7221ea636803a66e4e689f20fa886a1399e2d212c05269e9a8238a84f221288c6239886a0dc839e0dd9fa278ba8e20978ad521ae5a2219d0de9b5484b01487720dc837603f80a278b477396890da8a6a1f28ca8dd678b9c460faa79d10edd967ce80522ef843a8669eba212a04639a8d7510ecbbe1dca0320e989ce34f846a12e9eba212a04639a97fe28f9c4621e88ce13b810e803a5a2a6ba66e4368b6e94ea1f248b843a4718d12252484b1dca03230a83a6212887a233a6be8039256437a5a1212c4f21dca03238783a628ba9ba261a00e83a8f6e96847733a1aa2d039c1ce03946f3263aa6d1bbc4ce3a599e205540e776586f280c8c2a40886ee8089b8203984ce69e9a821dc88f201a8c56a1192be3468d791dcc8a62ef8d72a948e6e8118c72333925e42880d64e385ce0bb94511bcea3e03946ef0398e96a2040e707380e503cc042309952a618a6bd039db8269e9a8203980f21bb88f201a9a16315a4be2e58866218886a845a26e3058d7a050a3328568ed297446ef80c9f3a6e0a0222298d7251a8eba275946e374978a4f89eba0c8c4ea7fd40f37ce9d9631080f20c88c421bba64a80886ee3109a7a6a0a04638a89369268b362d7a2711bbc87a0e8803e3808e62339a0464dd84ba7ae84f294d859a003a69d03ccc427cea0227658d72a7e8c8a398a00e81180f20c8c46a86594a103ccc3e0e8a67e9cb93be436800e12ea1f200e9eb9039db827ce9d960e8803e2ef80e680c8c2a03c887a0c28c2a0e8803e43a90ee428922254aa6be71194de81140f37658c2a6e09f3a0e8803e28f8e6a8118d1e803a89a9af9252495925e8a690de428926a54a846a5289c4663589fe78b40e77659f3a3108e86039846a1bb40e72d0a00e30f8bbe3a18a3e21e89ce0e8803e34fa67ea6ba66e43690ea2dba53a8a6a1f2428922e54a91c6711894a537890e811803a27f9eba78b854e5e2408310c80820399772014a8967aea03e2ef9a7a6a09d9611f832203ca0221bca03238c83ae0e09fa278ba5e294280a23aa82628459cda050976d1bccbbe76580f28088372014a8967ae847e30c8d0a69ea636803804e24e86f221e88e620691a249c9cc2355a0462799746520825e8e4aa2a8129e3255846f398da00e24e8052a259eba3428d729e78e0239d9c46355a17e81140f30dc805269e9a8203ca0320eb83827e89e2e097a50a028826a03f970a23085e31978ad50c8e03e014a8967ae847e30c8bbe0c8a0221dca03238c86f221e85e24e68eaa9789e2e21281ad178c3228088052a259eba11f887a08fa00e30c85e2212d25643783011bce032808a03e014a8967ae8d0a27a8d721718eaa9e7a5e21bc9c451dce636803823e21e88490c8c052a259eba11f8c3234280f280c832221e88ce80394be49aa046127d0ee48886bd0c8c0f280c8052a259eba28f8e7e8118c720c8a79e03f9c46028a31678b4323014a8967ae83da1719e2e055a31655540f33a8aa2d039c08201484327ce80e603c83726e2a0320e383ba78b9fa202897a681280f69e182625b79cd61dc9411077c81a0129cd506ac25e03f88c2237a9ed03ce03e7ce8bbe03ca022390805272e9eba47a8d0a06a887a077a0323af8c1e27e939a0f39e2d077e02280fa636100a00e24e939106acbbe03ca02235c8ebe23f84024e440f37ce805280f9cba7ae91ea03c887a2388b7280c9c4638d810e2f940f30149cba7ae9f3a80f8a3e28b89864ed9c4603ca56e80c8eae4448dc2374907e07798d103cce02100a7369c58e7212a80a2811a97a61640e77ce808269e9a8276580e60dc839e0e983767e8a03278b80a29c4a8e2196849e9e640e780f9f3a765848a02084320c8887a06aa022390823e803a6363af93ce80f9d967ce848a0c8887a808823e803a6363af8bbe4e680f242480e680c8e4213788be711a5be24d9e2e83e8ca2154836e34b85fa132a74d22fdf3a122a02208fa00e98da03239088be811a2b22a782ee51848bf122a5e508fc93a99b41ab21e848a30c9a7669f89ce23388e2803a032013926aa6b8e3643990ee2b7a53a42f922248a9232333921a31d8c7a480a10e7f4823e06a81d10c8e03e7ce9d961228322808884a3af8d71212cc3232ca636803926a24e90ee99b976a42389de2bb8b6e7308d72520a04637295c252343232ef8a3e28ba03e0149f3a76589860c88eae3708dd222f8e02212a00ea6d810203ea45602782da05e9065212dc4680ca03e) (ReplayFast.packedGroup 6 0x5e29e2e711a00e138889267045537659f3a077a0320e981168088092020892e15441df765809204681de12bc46aa3641df0208112024811a7ce81de78b83763988c8e24b897a803a66e21e91ed077ce623238c4234583ea6b39d9e8408dd9046c11680880920448082046846a597846a8119f3a24b9a7a6a09d96528897a803804e30f81de80c83a6224881a8eda6bd077c97e25795be348978a049805225e8c42077856e02682a689e974e3e58c966c38dfa335a8dd077cc425e280a29c480e6077411b045a0227cea04638a80920448082046884a80c84ae7ae8d0e25e84d680383720f3889230989fa78b44af0468092044805a12b411b045a0220249f3a020892e765811a80c83a6154c97aa91a00d046dd96045a0227cea04638a811a7118552a3b9e2d154dd9604680923108112326a7120fa803615a81120288092077c05256f82a68f3411b7cea0460248112020892e0779e2e0dd897a046a00e7aea66e21e8771046c4ba4dd841204641df02481120209a7a6a083ea9c48c9a3108052047a79e08b88c62398cee2b58d5a3c8a491045c43a02440e70fa9471024c092808a03e22fa0323079f3a38d80e6044808224b81de1549e2e0e38c7e045846a47aa2e69869c4613884d2441a29a488912633385a222498da80383fa86d411722c811671189b67ae455380f9f3a0f39d9e3289c4600d85527ae91ea20841df22f80923afa0227cea03e80c8e3603981128118d06077846a47a812658a9e2e0e384fe1bc9c4618d83fa201927918ddfa20169f3a026880e00c9ff6636862e50c92de17fa7b9077e03e02488be3af9f3a80c8e3618d409322f80e6044808280fa0327ce8e36016892e69e9a8225a89668038092077846a47a81261bda2e69868d2e78b9c4611884d20a590f646d91963e586fe1d597a60fea1d6812897273547577fd9e2e7dd863a7e8866aa4e94323188db9077c96a3079f3a38d892e0779e2e0e38c7e0459eba12a865e0fe9375197c4aa04641df0169a7a6a080a20f3a7227678ca203f80f608680362888a0623088de7058ad684c9ff64ab865e0a987469d48119024e00e80fa0327ce8e360169a7669fa0463ab81de78b809211a91ea4d187560fe83151d5e0467ce9e2e13fa0320e3805a15b9fa20499f3a69e9a82026880e7fd98da18ba11600c94324b791b617fa7cd024c4fe0e38c723418c1e38d8fda3fd889a2209266423a29a4878bfa44d81da0ce8da23c58f821658756024a4aa3f841df016a03e7ce80a20f380fe03d887a07788f711a8315077cc1e3f68ff60ee926e7e8a1c209881dd22fc0e6212db8a044475302680fd045cd0a139a532a2f40e776580e60458ebe80f9f3a8088e421228635039e03e7ce81168088e420209d961228c3224b875278b8376212a04622c9c460399eba34284e6355926649ba1f286ba70e001a571039c0e68b948b339084fa694859a8b1a661212c3761228c3273084fe499926e8a6a1ae9aa800295c475380f9f3a045a0223909d961228c32044808224b8c9a0fa80361d49d9e1549c467ae8823342a18295b475380f9f3a045a0223909d961228eb618d46ef8daa8dd18dc08205493cd045e03e7ce9d961228112020892e259a00e045a0320e9976a2968eee6b14117765804e80f9f3a1228c3269d9a7e32c824a78b837695ca66e5da90da43b8ae28a6a1f2423a8e681186367ae84de13993769c38096104800e0459fa118dc9ce0309a7669f902671184fa023a77a025833232188b246a920218f9ff5092c0a20faa715044c24a073811113ac33a1399eb910ec96e020424b80f81126e09f3a092846a47a84ea808843a98686f61389e2e8c2a03248fa68e3ec443b811928a10e44eb6e0808224b8966803843a811a61a1bd84e278b8fae8c2a03110ee00e30b9b82020892e8c2a0320ef8437a26843399ca3b61af424b80f9f3a092a02239080e64f38ebe8c28111092e03e0449b827ce808224b89668038c2e039a30a80c8e360efa89a092a671046df3a63687fe4ee411730b90da43aa29a87c91a20cca70e89d882218d8632045811a2df8f7e2cb43230f49739044db8202081127ce9d960e8803e24b896e25ea0228038c3e225a66e206846a52891a6429952a0339c4602198d678b4113020892e7cea03e7658c321229b8200f83a295c90ee423a8e681190de44a81128088e42355859a34284e27ae81529864113020892e7cea03e7658c321229b8200f83a295c90ee423a8e681190de44a90ea46890da42aa1f28a69a7669f89ce259a00e206aa12227888629680e60c89c4601fa56e7ae86f69869e2e138a77a0cc85927fd8c8618f87522a8816205b91da04489910c8dd967ce848a6e083a24dd803e95c90da87ca29a8b98a6a7ae9e2e1058d0a02184e600584360cc88f64ee40e7054808310c80820c884ce0398052055812a047843a13a8e6ea2044eb8089c4681189c2263940d10ec32203980521bb432307380e610ea02201483228668156528811e)) (q (ReplayFast.packedGroup 6 0xa31411710e807b0448092020a03e045a03206e9d9601984be33881ba76584be01e960a6e0407b06e9d9612f892e01e9e2e19784ea808465f0779eba24b89668038fae144822671144eb3ec9256465a6722d342271528e7e26b99eea6490d20899b5501ec0c21518ca20f1836686d807a803a89a99c804299741bb0779eba342892e11f81ba6e0a5e278b83829789e2e31f81de7ae847e3428c1e8c59c46152809a43489ae8088e32355a25e49b41bb307892e39990ea43b91a2423a672355a00e38c896680841170448092020811678b8c8e39da03e9849d960779eba342847e13a83720df9b821989c465d5911206e865e80341bb01381b9198c052152809a9e797caa0fa71643488d68f4891a2cf898113ae61276581de7ae847e30c8c8e39d84ea711a986436a37649a9b82803840e197c8d633c44eb9849d9639d854a1989fa213a9b82103865d13ac03e99f90ea42884e9198c40a197d59217744eb021a6ad077c53e34b8119045c1120248e7602085460f7815217541130248082811811204594ea6e081de80c84ea78b839a31c9b8224b896e25ea022803a89a3868c26080c20299c44eb024811204583c613541df02481125e68117044a0460209d96045a0320779e2e25b897a07fa02280391a2386889249781ad07fcc2a24b896e25ea022803804e4f741df811811680c8c727658c2a0448092020892e07f9eba25b897a808a00e386804e224881a46491a2487925e66d8cce71181de40841ff13a8111045dd9604581128118092020892e3a2a35e78b81fea5e896e25ea022803865e6e0840e0be465f30f804e0df8086225a80e9aa44eb02485365e242fb175a9da15c41ff02481123a281163489b0d06ee1ae738411704484ce02441138118092020a03e044846a07f81167ae847ea1a411711a960a11aa03e341892e69e9a827658c320498b9a0a084e214e85367119e2e0238c82045a032381838206ea6aa80390f64659216a848ee62969ac5045dd960148b9a11a812669e9a820a0853678b8c8214e9c460239ff61388c32341892e69d9a7e10384ea0bea93e0458c36097a02296a8e0e2638da64a0927e41fa1c20d0863e190863a197a8b6803465fa84881a4858ae23ba887e3de920d13acc32341843680381ba2598e0e8084437013a6e507fc11211aa04680f8092020892e6e081fe13a9eba019a61280c8c1e381865e3388435197e61280ca1b625983c68089e2e154c8a667644eb6e0a03e3418092020892e8749e2e13aa0323078e060e6843606eda7a6a081b913ae1fe02441ff6e0811211aa04680f8d06024808224b9a7a6a09d9630c847e7ae81fe78b837e13aa032381843606ec96606ea0222809c4513ae0460dfa03e044847e7ae803e30c846a13aa6e671144eb024808269e9a8214e916a04f8c0a30481ba13a840a1758ea22e691d113ada8269e81ba14e813e13a9ba906ec53a04981b913ac53a3a8880217641ff80f8112765847e7ae812630c9b8211aa046024808224b9a7a6a0853607fa03240881ba10ddb8210da00d07fc11211aa03e11f9eba049809214d845e3028c02811808269e9a8289483de7118cee3a8a022477a00e06ec9760a04113811a03e3418092020892e044a03231c8e063fd926649ba1f2487a1c206e81fe6e083f201684ea78b85527aea97a3758f263699c460428986a3745530fc98221268c62319a04a80389728759cd513ac05a0fc9a7a6a0a1d20289eba3759c466ad8542a0f80fe9bd821a2c5866107fc1ba811808224b8ff649ba1c2499a29a99ca00e07f9e2e48f852a7fd41ff02483c612fa1b506ee046020892e3fd926e86b926687ca29a0249d963999b8206e9eba3759c460779e2e0e0a329077c5420f6809a434a36a9e741bb020892e3fd926e86b9d963999b8249692668a68e0606e9e2e0e081ae95ca6b649a887a0119c468038126735809a5a4a42906edd963999b8202483da14d81ba046c4a29434113044a612024411380fa04602480820449b821039d9630c8d0624b811a7ae81de7118dd6447908e7308d568088e0255041df30c809a9e7a71621e88d6808a00e730804e4668819046dd9630c8d0624b9a7a6a084a20498b9a0a084e214e85367119e2e32081168088e0e730898ea799265045c40e3a89541044dd9630ca04602481127ae811678ba97a021837e32081fe0ce411700f8c328949c468b38dd5044cc3202484a20449e2e0dfa67e4dd90da102a29a7e886067fd4113049809212880820f785364dd84569ce83aa7e8864e9724093020892e7ce81120248116808811a077805a316855280c865e11a831e0dc83ce78b84ea25ea00d13acc7e3938c262248cce49492568a69196134881a71180028b984e9197c116808855280c81de046809204480827ce8e4e24b897a135a00e0dc83ce0fe8c262249e2e1978c7e7ae8cce596863749492568a691960ce8002206455321281df046811680880927ce808276581de80c8e4e154846a52886f68b9897a) (ReplayFast.packedGroup 6 0x13f9829045c07a0208eb631b81167c99d3a7cb9f3277f843a11a84c2703812e4779f2110ec03e7c981268dd90ea3ea91a24289f363ee8c467c8806aa7e884e21e8db610e952a703443b15394ee9b8a595045c07a0208c6e04580da17b84c22208eb631b812e19884e904bc06a866411701e88820208eb611a812e21f843a80d9d8e198811510ec46a01e80822208eb610e86630f993a110ec07a22080823ad894a10e8116a7ea01670ea0fa6664117220803e10e8c328dda9fa43a887a428952a045412f01e8c6e11a8882198812615380ae53ba0da064408301e808204b890e0369f2e7cc8e0a3419a0a6838c6e04989ea8ab828283c8b8e2a798f122fc1a6074412f23680822d0807a22f888204b89ad29ae0361229d8d04bc8822d088be4e88c6e86680620068e0225d89865df812ea0ca3c633689d729798f1236c08201e890e2369f2e7cc8e0a3418c822759c0e9ad852e44192263688fd67c749d72369f2e7cc8d063829a0a03699a231b812627589ea8ab82822a7a0f22e3904127acc82138a6de5a29d3d275e19a018801a7cc8ce604b8986275852a7c749d7320aa6a9b749b784ba7cd236c88223689af0ca89b670e9bf280d89ae9ad49b7036848a76389fe13f89af8a691261f885a1236cc6e866801a0188976261812e33988da92e8a3525dc0da022a03627f84fe441922636a8fd674f408b1229d8e341808904bca2e04b97bd243cb4211a88be74e9f2e7cc803ea928c3234190ee3278ec28a1877122fc46a2438e3e11a88be243e03676289fe00fa37aa9248bf11a81127638d0632089fe13f8823441a29a48991261bccda24058595044c46a197408301e808204480da1bc88227cb9f323828d525c6482301e88821bc807a04480da17b80825c689763549d891bcc07a04480da17b8b4231b83e613084ea74e890e70344eb22086f275f9d8e6f69d5e01084e91bcc0da22f8899130c12602b84c117bc82273d44c31c4854e8c491460644113020807a11a811213085ee01e8c9a1bc9f2e3ea84a67cd46f322093a1130cc6e51c86f277f8e3e788411311a808204484c217bddfe7889e26384887d130cb420f984c274e9d8a7638e1217b44c33268b4201e843a7038772311807e2d09f22989a72d10ec88200f84c230f843a045c1167044113020807a0449d3a7629d8e73d8e12264c3e6252dd5e23fc7da1ff9461044c46a020807a00f811277f9e227898e1230c88d31f8a325044c07a31b81260f9854e53ba6e21ff8111220ce3e389a035044e17201e408301e8c6e04480da2209d3a7629d8e73d8c9a020a54a6f6850a2349d3e3f588fd234cd525a840832d09d7e0109d8e74e8e0231b80820f99bda75784eb01f84e9220c07a04480da6688e0231b8126208894a326a54a22689767cb88d274f888241188060b682ca1f0959523fe19a006836a6138d525c748837cc8fd67c187fe22087b65c08c0283c8461234da0a049a73a8ab88fe7c188d20a0497701e80da31ba54a2268c9a66888be4119d3e1ef88060b682ca565494b01e80da3808c6e0f9808222688be243df2e7c188ff01f803e09380ca312909922fc07e00f80da1229f9680d84eb1f6850a13a85a1226dc0e1229c39208ddfe1229e21020c1260f9854e8c480825df4113380807a11a81121bc882221fddfe73d9e227899bee8dd95ba17d482311a8e022d0807a3268822138887e74e9d8a75f9bda166804244b909e3ea952a764887a691487f138803e21faa4a437912a166889a311877122cd26a800489b3269a0e7cb9a0a4118faa7cd8cf696b898a3b3487f21f84c210e877231188831ff9f067cc9f1e3f587b6262970121fdc2e7039c3e70a884b49a95ba8c3482301e8c6e9ce81269b8a33a01e47737cb87573ea9f351bddc3a3ea9c411bcc46a31b94721bc411311a8e0201e81121bcddfe198dcf6788865f8dd85a7437912a06ec7e2169411311a8e022d0807a0f9811206e85ef74e9d7e7639d5e6f6804217d807e13ad12e427a6ad06ec46a38081ba130c03e8009f8a7c88c3204541bb11a926a43a90a230f803e38081ba01f80ca10e824e7c1443b49a90de44a8c3e00f85f68c987da7e641bb00f846a7049c0e045c7da8c941130f9807a31b812615380ae53b809343480839b88a1a1ff98f101ec092044807a04594ea1308c5a6e0a1fe80c80820dc839a0c79e2e006a9f5020c09201e811602094ea6e0892e25ea612135a00e80c83c60fb962e010a67278b9fa246491a60218c7ea754117044809201e808276581160dc81ba6e0a5e278b83827d0a03107fc05209741bb7658d1639b80c20df902217b9e2e323a252840a4d9045c07a044809202081166e0843a7aea5e278b9d9613381ba711a8da80c8c7e07fa7ea85d41bb1338e6e1528f4617584062004117765807a02081ba78b8116808808600f892e25ea00e30f88968f5443b01e8112024853e5e241bb765803e044807a02480821518ca2556891a045a67a0d983de80c81fe46890ea))) (q (q (ReplayFast.packedGroup 6 0x1f6a219045c07a31b8082052846a2208d06056808a04584e213088122128c821bca57200088229aa411731b88820228c32052846a0458b962e382ba28f887a213888613f96aa5baa9fd221de1e212a6be21fe3f649a484f2d088e271d9b0aa9281bb32084fe1bc411731b8882022814a049811606e884a13f96aa10787565cc484b7859b0a23386f7a6da42106ecd0631b86f611a812649a90da43b90de8a6921e423912a044893e3ea81ba66f9b0a5cc828a10c979d045cd06052846a2d0811649a90da43b90de8a6921e423912a044893e3ea81ba6c288e2207c09a1e4e9be03e408b049854e19780ae1d58b3a2e58b8e02296ea410a6e23fc8ca60db47570a2a9151bdea7e64d443326c8a9e85c415b11a807a220808231b8eae2d0809210c815a13884c31308c821bc926a95c9fde000a30e896a6a91bccd0643690de487912a1bc44c3785884a78444332d08d0611a8b6a2e582ba71daa4a43690de8a6921e44a8faa06e8efa78a415b2d0814a11a8c6e049811649a815a43b908e04441170459b69056cd0611a926a24f90da437a29a487912a3ea815a06ecc8213f81da1659696368415b0528c6e0499b0a045d732238809a0a2a4225a482c1024ceae049854e02b947253b83e6024408301e80820458eb606e892e74e9f2e7cc9f263838d06056846a6829a0e31b812610c84c2198cb9a0a044c37cb8d0631b854e27a9dfd10cdf2e7cc9f26383820906ec08201e81ba0d2ca6a0a9c15203641bb04582a67628d0665f807a31b80823ad888205480da06e99a204993a22e682820d289ea73d434b2208eb626442a7045807a0208eb62208152036848a8059a6231b99a20498b9a0a084e208284c27889d3e27f87be8bb420b226a4526664117020892e259811674e9f2e7cc9f2230c820a7ca88a210c420b045807a020895225a9f3224b9d3a7cb8d06382815a0829c0e30c803e0a9a6e677f42a701e8082254896a0458c9a24b9d3a7cb9f323418e0a056846a6829a0e31b81260539d3e3f582a631187550a9c28226d898a2d993a60d2a115082c46a7cb8e0a3419a0a6838c6e049843a0829dfd056cc3299da375045c08201e896a254896624b82a604580da0568a6a1989d8675f80f26f64663122889a80980f28004117259892e11a811680a9d8e80188a299b42a701e8882020896a254896624b82a60368a6a05686621bd470b441a29a4899126368901616846f725a807a762997e03699a231b81260a09d3e3f587be3ea9d92311898a2019465198c07a036889a01e8966036848a800807a30f850a036803e74f87be168912e190e1ae0c244eb20182ca4d6415b0368a6a66888822738c6e049815a65f9d8a10e8d0673d820b27a8281056c0da29a99a22208c6e049803e1229a626999a5e8008c3e10e9e2227f897643d91962068886227828227f90fe46084fe05680da04989ea74f8d022448d921ef846226586c647587921e3820a190920510ec7129a0865e0a8a2f90a9c07a020892e259811611a888213a411711a88820459d8a75f8d0630b8d5642391368c39d79045c46a220803ea9290ee437908e44aa30e7fa811330ca8e5020c07a020811204541bba5080c229a81ba7629d867608d063078c72229a6be49492568a6921e46589fe3ee85ee75f806a0a99bda142898e36942a795287129a0a31202b842a0a98d32193870906ec03e122a01680988a630aa6be5889255045cc6e0459d3a7cc9f2e30c803e7caa19a018806a7289f2222886be49590de465a8d2207aa227cd41170368eae29a811676287e220198e1045c0da31b848a045a02503cc8a203c411730a848a866806201a9cce80088a2677a6bd044c08201e846a10e888204584ea01e888211a81127629d867608c1e229a6be488913606e411301e888211a8112805a0262298c2a399a3f69af465f15392c1045c07a020846a10e88823ab80c2045832a10793a110edd3a7cb9f327ca8c328dd8faa43b9f3648886be21e88a24b99f21045c46a020807a2208116197a03680a9d8e3078439197c8821979d8a70ea02617d95ba399465f2208d061979d866f68c7214285f6449921e4028da1197c88230ca37643b90de488912a17d9c361bd86be21e88a24b99c2d045c07a220846a04584eb80d865e763443b00f88d1045c07a220846a0208116044a02630a8e6643b92229af8f4221e88a280e92e6800411701e80823ab8c6e0499cf615380ae3ed819226999862208c6e0a287e25188a9e57993a279596e9044c11201e408b836835d020c07a31b81260208eb6045843a03699a20229f267cb9a0a7cc8e0e34189ea0a08b8e2f096fd022c07a020811610e80da021888229a89fe44090a2198848a341808a7608a0226184ea6f646638059d8a00f80ce21e8896a7ea00113ac07a0368d0627a977d10ec08611a843a7c99d3a7cb803e8dd90ea46890a23ee9f22a7e887a033443b021888204ba0368069d8e00fa37643a91a24288fba033a00621ea9f904bc9fe) (ReplayFast.packedGroup 6 0x7cb9f3274e8c32a719f2249a90ee4888772022881e21e88e21af9f29022c0020209b3e01e805231b9d3a7cb8c327cc8d063ab80922388c4677fa422327a7ae8a04003020807a31b88820228eb6000811206e8a6a12c997e7608432914999a6f644b306e8a6a01e8c6e020808a3ad800204488821229a62805820a10cc46a014809a2e6a11674f8fd61ef823e63d973e0a9d89a965423f83ca82d06ec07a0a98001044c3060a9400301e808231b800211a88d1025c80e5fb40030228eb601e888202080027629ae67638d060259cf61348c8222740974e883e2252400301e808a3ad8882025823e000a0368069c3e4e8948a24ea00698da02a96f9e260f88f527e6400301e808a025823e22084320009e2270e8c8269440032218d0612c811298d884a1bca572000859a44b912641f921e9aa8da62639bed044cd0604481ba7858a0270b44b32219e1a32086f249aa5727fe804698d84b110cc23e01480da3ad888231b8126028803210ca01670e850a26393f24e8949611183e22a6a0e67fa87fe1d1443330c85a60c0434b5a480f508fceb62208c6e049809a08fa036806834a78984c2801a63680a863a21e886a1389732066a49a2cd843245c463b01486f5130c93a522434b4e883e223f9f9908fc05231b8eb6220823e0d2a63613484c28099e2221a887a1bd44d313f9e1aa878bc252a44c3341a636212809a04986f295c800201184b24fc84c206589863699282487907e449a6aa8c39e11130c18e06ca1667219cca21e886912ce01273190c23d0a01d0d2c34a8009e2249a84fe219434b04481ba78584fe13041bb49a893a06e9e1908fceb62208c6ea87823e141875631b8126197aa1e039809a203834a12c8c72014a1c606c80fa72f887aa5b44b37e487da2f098ed0d2e0123d49f8d08fc54e5aa8502a7f4097022807a22080826db9b766de80966ac850a263859a44b912686b90aa95c80020018165025c08201e88826dd9b7a0259b0a0368c6e049865e02b814a95041a7224823d025cc3232084fe1bc8301022c07a022834a01e808a220808231b8126069846a66884d265f9d8a6b9866202584b20928eae76187563d49d5d12cdbda1388d0673d8c821c2a6b5025cc6e04999a211a997e19884e2762896675f8c2e0148d06660997a25a895210e9d3e0749cf63f587be12c8c823689d864a0907e8648f4e3ce8f42076809618e863e3e8920d134d9a211a896a259888231b81261229a626dda002014804e30f84d213e824a0288eae8459d3e46d8fd61efa7ce3e498f65cf85030f887fd13ec89a9b985ed134cc6e04999a211a848a69886620148966800896a254892e026843a74f85ee3f587be07484b280981ae21ea4229e784d210641af30f804e206a3b606b44d3098a47912cc09a01488e29c5a422104a4c22038a3a63da116855a82d074c09a2838a22065a1c690841a701e82a60224113044926649ba29a86b926a95c9e16000811713fa6a9022c07a22080820459d8e29a9b7a014808a70f81a63aba02a0749e261348c7e43d90de21341d3028a9c6801926a437912a07485027fb41d312c9fed069cb42092a006789926a13e8865022c07a02081166de8c6e0148a6a0369d8e220808a78981a6207887a23888ce80aa00621f81ad069c0820459b7a026807a31b81260148a6a7638eae2d088e2801a422013926a08d90e642f80325a481a60749cd1022c092022411701e808231b8116234c0da86680520c1dae61229b75045c07a220808211a81167629ae634183066f688d23ab9d863d49d5e1d59cf640c99d1234c50a09288e273daa6e67489861f68a2e757a4c210481010c1c1167628d0611a807a2208c6e0c1808a73d8c8213f889f75e8fd68c3815a368430702081166b9809a7628d0601e814a11a888231b8eae02488e29c59cf6908841232084fe9309d5e28b87da2618596369815b4899135045c46a01e888202081160568eae0c1884a2279c3a6949e21227c88621286f2213488713f850a6fb484f49a884e22188ce92092ca28f488770b9a52785484f6c29b7296f9ab1212cc723209e1d0c1cc6e11a815a0c19b768098f527e587570f893a10c1c14a11a81260c184e21d5926a2128822028a9c5208c8226d9484b7f788231ef8806518475743786f244a8c728c39fe50c1cc3211a830649aa57201193f21429ab270b9bce02888ce9eda4810c1cd0643690ee48792220c1850a70d8c729af887a4028a322618d9d0c1d0de44a96aa1bc859631c87da6dc83e27e4415b2d0815a0c1875670ea0021eae6b68de92691d5c4fe3208b421bc926a6949c2d0c1de166fb926a14290de44a87e2165415b2d0824a6da926a437912a8c39b65045c46a01e888202081166dd815a1d59e2213f9fea3f5a30e44b912686b907e487a6aa1ea83051d5c46a31b8126197824a8098c2a1d58b8e0ae8a3e733887a23380469afa3f6a92415b0209b76026846a01e888231b8eae0248b429c59e22800841213f926a7e590de)) (q (ReplayFast.packedGroup 5 0x13a408b01e80da054807a22080020dc808a0699d8a0569cf695e83867619d5e98d9d7e08f80a606e423f98d9d7e762809a9c581bb3ad84c2760415b01e808a0699d8e7628d0665f998622080020dc8c6e0749d8631c83ba75781aa760815a6f6850a2638da648791261f8859d056c0a2014812605680f5069c07a22080020dc8c6e0e9839e0dd81ba08f9e1e7819e2298d9e1606980a79c588e20298102930826228ba84e272423f01e8c6e000888206e839e0e980520dc80a20748eae80a9c361369a5a7e481aa804898e03fa0fa52541ab028805206a41d3028807a0008372092a7123ada88601480f69309c5e41041bb0dd83a60148372049809a9e780f60569e1e788a6362389e16069ceb61309e19056e1c6197408b000808a76383a26de408b00080820448c9a0dc807a31b9472220808a3ad815a7629d826b99bda477a14675f415b0dc94720e89ab26db850a2639b663f587be36a815a16741130449ae60ef9d85044c3a60e89b71022c002020807a0dc808a0449d8a6b983be7618c9a3ea84a67644113022807a00088820e88821022c07a00080820dc8eae326808a7628faa7648c462978cf628a9881022c07a3ab8b42022800222083a26dd9b6a0139ab230c9b661ef830e142a2c9022c002020807a0dc8c6e049854e197a96a02b836608a8c0a6e98465020d4fe0e883766c2400301e80820009f2e7cc9b3e3418e0a022846a02481123ad9f260699c0e914898e280972217b83e27c187fe74f87b663a41a70448eb611a80920149f2e7cc8e0a6828c6e0268b9a845823e74f8fd65cf82a685c411311a80920149f2e7cc8e0a74e8c326829a0e31b8126259895225a86627c8804e04481a613e80a28459d3e08f8fd652b41a774e804e138846a7cb8e0a30c8d066829a0e31b812610e9dfe74f8c823f58da21909281044c0520498eae09281d213e4093014a19a31b408b000807a0209b3e036808a3ad9f260549f2e7cc8e0a3419d3a0249c0e2809dfe0449f2a98d83ea7c8893a5c641137cb9f3230c81a67c881124958f421af9f3621e92e5044df2e437a5721dc80464309ca1024ce0a30c84c27c8a63618e9f2a21e86be3ea92567cd90de430a5720119ca1022c07a02080026cf80527cb9f323828d0674e80920229c0e0448eae7ca81ba0289dfe14baa6e21a898621e8a3106ecc32a7187927c8887a1279269044cb420929f221ea9dfd024cc3224b8966355a1b27c8408b02080026cf809a01e8052) (ReplayFast.packedGroup 3 0x29c15a0229d3a000837206e9dfe95e837a7ca9f069c5809a02941bb022815a6829a0e74e80020dc81d206a9f2a0eb9f05056c08a6cf807a0228c6e74e80020df9dfe0ec9f2a0ea9f060dc94726838c9a4119c0e0b69f1e20182ca1f09359022c0020dc807a220808a11a99a205681ba0a985ee95e83760e19d86757997e31b8c360c18eb66b28b090c1c126198a716026856d0a9c07a000808a05681ba0dc8c6e028805204980f608fd69291e41bb030846a2348c6d069c48a809415b01e808a31b800202081120c183a20ed9d5e74f83726688c9a411846a95285826f682da))))) (q (q (ReplayFast.packedGroup 2 0x382837205480da082805204986ee9e740a76829a0e0548305024c08a0299f2601e815a024846a7cb9f323828d0674e800206e9dfe95e9f2a98d9f22013893a1e841bb01e815a0148c6e049808a6829a0e74e80020dc80a207480f603f80328459f2a2c59692070820e0eb970a1939f05) (ReplayFast.packedGroup 1 0x13b9c3d029deaa8098d9670d40933ab8882203808b1f89461000c07a31b80020dc808a74e815a02481ba77fa57a7ca80a67c98eb67cb9f32)) (ReplayFast.packedGroup 0 0x15b5c984f2)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,4620076142060193852),(4,55399466),(7,44908171),(14,10492577332614666),(28,14595962014357),(30,34409087036),(32,3392558813812908585),(34,16518478094385),(36,620096123767381594929920049),(37,1211142822096436579041326),(41,571710312943525294853087784),(44,8987504870256287),(45,2273100658525699920039),(54,45154860),(56,27026076295),(57,16034633162377),(59,4439367628210645642),(60,2003297341852884489),(68,4185966404416070185),(69,10351839843208710),(70,31453437099),(75,2021521471534288393),(77,32131618447),(78,2310120247737564354731),(79,27291900075),(86,4294053208595128879),(93,45956740),(95,14248458133124),(96,22967089928777),(105,2180901762968771123749),(106,4006599574488698505),(107,2021312224493325861),(108,81557),(111,2310084218940549592243),(114,17075314253),(117,22280832846357),(118,10351840516657191),(119,62743211),(127,24874397321),(128,529875341137587553456137),(129,14537616327732761),(132,15483263068296),(133,59089049),(137,32132915855),(143,7225736111393924),(146,31327604361),(149,24467505721),(151,12735691428484),(156,6802217978897546),(158,17693851638444),(166,6274798008213129),(179,4511032755122231),(180,20150530116117),(181,4620674622135040159),(183,31321311876),(186,33311),(189,28368253576),(190,2217902955166873767049),(200,61165221),(207,3909869936594441),(210,5921232270986372),(212,30251778201),(214,15898943250070),(269,2003121418784229903),(271,5299931857844981254),(276,10348542382067215),(278,17273598859435),(299,32140284461),(301,9024752974928571),(305,160551),(309,62214309),(310,4186777297999651369),(317,8601235780104300),(320,4618489545168866953),(340,1035020967604187319817),(350,8989219225161895),(355,8457466807606313),(376,2051487104609281724054),(380,2346453878575885483560),(381,5480325431006613519),(386,2273281190502578358934),(394,6415108256059431),(397,1705716888382521411653671),(402,1135521008525205029097622),(407,11773486374538),(408,4006599298135447178),(411,4636503600351501995),(412,14596634151561),(414,15898807721622),(417,10915890115400217),(420,25813921849),(434,17695059843785),(440,6903811391202546714),(441,1024624368480483019780),(442,61164077),(452,12804953034383),(454,34288812749),(464,3947873821806095),(468,13766481482372),(470,1182883606523214594607),(472,2346778279450777272383),(497,615269892965366272217157806),(499,55407795),(506,2143214871364120891942),(514,32405564105),(523,16523999670961),(526,14872049166469),(527,4294052922707957263),(529,16798207543956),(530,8175715895529020),(532,124174238938622361375354619674268168),(537,10316724192172072),(541,615279180540191235942993558),(544,4295743293675042865),(554,16659697185428),(555,2346779195474951838277),(556,1381111266242833708765221),(557,1071787896534285455880),(558,27432149675),(559,18986311887364),(571,16660370139796),(573,22591899693),(574,13766482530950),(581,17548210687126),(586,16451657373322),(589,8458432923353681),(592,1191349036678690141727),(600,16799421016781),(610,34426701999),(614,8952244913627678),(629,9023791309095041),(630,2310002749622755384),(638,271300924698901486188122151),(639,20218437193225),(640,2021525393510518287),(656,2365533101122509712048),(658,17548748608671),(660,12530340101691),(663,34426708708),(665,4293912191934426675),(667,1182883537049303152660),(668,89172500),(673,15146924716692),(674,16799419706004),(677,9059868627802816),(678,17626474061454),(689,17209437269636),(698,605590290137855962675241),(706,32271041136),(712,1995009075274770849353),(713,14594482462377),(716,63029377),(720,61186757),(745,7050091122668041),(746,7261818006876815),(760,12885191690591278),(764,28499307052),(776,2069175407332450659870),(781,31329710729),(782,63019117),(795,4258024827678425660),(823,16042560671909),(842,11429255753),(845,18151620497417),(846,17280591569103),(860,16520107311697),(869,3948146684874767),(870,30254913701),(874,12886153900104750),(875,25953133738),(892,16524007531173),(895,4584082397619377831),(916,1182883608864115183696),(918,4512342188266032),(921,20080191621641),(932,59882181),(959,32275021486),(960,4583552556868868161),(971,12667513293465),(972,16662522088653),(977,8460699072551055),(981,14869359047304),(985,4584116066933333588),(986,2310001924989034552),(1003,3699591022661129),(1004,12673878489058825),(1005,14179610992262),(1006,22279761463817),(1010,548838412563268476099098),(1015,17626476174557),(1017,4583551808896590509),(1031,8952249487262248),(1037,26128593221165),(1040,17487018164353),(1042,1737314440083822105125),(1050,8738799122457),(1051,8988539559706807),(1056,32274487341),(1057,34418827469),(1060,8459669884412440),(1090,4185825666939255849),(1091,17549418652825),(1102,4620675244511826088),(1103,2310319541298420250),(1109,591432726140486961688),(1118,17484999917721),(1119,163623),(1127,11442970374973956),(1131,34288812751),(1133,2309849960703845282948),(1135,33752981709),(1136,15490522110117),(1138,13975333460139),(1144,8953353441747136),(1149,16798347274957),(1156,30256767129),(1168,34426707175),(1182,16518489395249),(1191,8987158449577132),(1194,55405747),(1197,2217290286664230393887),(1203,1163753714160272794529929),(1212,16522783293992),(1220,21246280216),(1228,7472853366646793),(1249,30255718093),(1254,8458290648621608),(1258,889532954104837354103946),(1260,6627326236325913),(1266,6627536967120018),(1268,7754605910900374),(1295,32002907853),(1301,31852922925),(1316,59091609),(1319,15490524213401),(1326,1885176344813626232856),(1329,15420576808991),(1334,8459669897003089),(1338,31856085641),(1340,25950509608),(1344,17622424167556),(1350,26130477269564),(1351,9023722183040204),(1356,26883461766),(1359,7826077120026795),(1364,1885032016865747025432),(1366,8425382369387182),(1367,4620673524774573755),(1369,2051487102957728377993),(1372,8458288504265240),(1374,17548210688159),(1377,34288019127),(1378,15212286403245),(1387,13288140266024),(1389,4257602202086955540),(1392,2310318583665699388),(1394,17067965496),(1395,23129574025),(1397,31317905061),(1398,51726893),(1402,1050398291188904394306698),(1403,2153160793249573589142),(1408,67224223),(1415,17488499274923),(1418,23129311881),(1420,15829952974475),(1421,12803062398519),(1422,16518490705965),(1424,13378874560780860),(1426,22588497545),(1427,32677943980),(1428,6485626675287065),(1429,7472302259470366),(1438,27416660013),(1441,26199327812152),(1443,9024747328854187),(1446,1737062235410834150415),(1449,3911039375384070),(1451,2002028710249897476),(1458,31321315493),(1459,8953351683198996),(1460,2273154701307704062614),(1462,8316454741559341),(1465,3753621669412905005),(1469,2253895473235128244773),(1477,2069716689086887008295),(1483,1034912703361620644356),(1485,1034912703361620658697),(1486,61165733),(1488,2217291274581610386016),(1491,2162420405603339433626),(1495,32676090024),(1501,17074537040),(1502,16591643570349),(1503,14183638325391),(1504,32405561025),(1505,25854390610505),(1507,17067965460),(1508,15188925001),(1512,28104034969),(1516,4331844944100693134),(1525,9023789153482921),(1530,15418978271790),(1532,1116640152277191303955004),(1533,1921853866328222618151),(1534,34425663201),(1549,9295900658642953),(1552,1182883608864115171401),(1553,63012993),(1559,29578589855),(1561,28508219982),(1563,2217886914535896995994),(1567,4259608949863830696),(1569,8811376986659482),(1570,9024755113737870),(1574,9022687090401449),(1576,4313724856513950899),(1579,1958963672950701828617),(1581,2198555455842092605487),(1596,34150121601),(1602,8459669873147949),(1607,2272956331814239162006),(1608,2273154701308775977110),(1609,17622439400078),(1611,67224148),(1616,2198555737317069320239),(1618,17553716243632),(1621,4186670233060135433),(1625,17555872907959),(1645,12885122160547343),(1648,2021311946117892623),(1650,3591766269508623),(1651,51025052219),(1658,1168651557805832794610825),(1659,16452052925583),(1660,1840990801943611913),(1663,4185967226499658288),(1680,13378873078350395),(1697,596053197844496596880902),(1699,2273762495512464905),(1703,8177439544283784),(1709,15829280312975),(1710,2227128405556388515493),(1712,12667106699399),(1744,51159276105),(1762,61164169),(1767,2143575159334322085929),(1777,2365442813545666369577),(1778,2365586928871181183017),(1813,8812476094559374),(1817,3397683928014426265680),(1826,7188074471636504),(1827,5316995106446513158),(1830,15420584689760),(1848,20075359783428),(1849,32405565645),(1851,32264769641),(1866,2198555455845058501162),(1895,32122162831),(1932,32805065412),(1938,28509049029),(1939,13288275007135),(1941,17209721459866),(1986,6803588990398512),(2002,11052161374640666),(2025,34288006815),(2027,6633810031202556457),(2028,4511719954354744),(2029,32405560001),(2036,25855734098488),(2037,19633345156),(2073,13378872677529133),(2088,32274501292),(2096,2310319410451101784),(2109,16524545200300),(2114,21310432104991),(2118,15829951401615),(2136,529846984853993590640679),(2159,28639065753),(2162,5857215542374697988),(2165,23129574037),(2195,2310319822226881592),(2207,539384709837193783826472),(2222,28639063705),(2234,8811239547181722),(2239,8811953031224),(2245,1913118077396995599),(2250,5378642594998538279),(2254,34135409192),(2255,4510227163391790212),(2256,33200091784),(2259,28636689032),(2265,1737170469836129591343),(2266,31998188233),(2268,4511425704496552090),(2274,17551303479983),(2282,7895063665613336),(2293,923708835994003573764),(2298,16387099433670),(2300,26130469132845),(2305,58818718),(2306,100204142),(2307,23380216818244),(2309,26267917804111),(2311,17209450118810),(2321,8988604247671471),(2323,17626471975095),(2324,16383207119502),(2328,11689679224095309),(2330,8742971160638),(2332,2254760801820231104557),(2338,16383072362119),(2344,3898159619438356612),(2347,53565093),(2351,8354667072948872),(2359,14039194305081),(2363,27020186634756),(2365,17557084275375),(2367,6485621688262183),(2377,16383072345223),(2391,1182631054339324796969),(2399,27017947271),(2400,3823564205579083832),(2418,14112774775982),(2422,529875341137308909849092),(2424,32124522121),(2427,66962073),(2444,10488934797694479),(2449,2365441265849369393197),(2454,3699591021080585),(2460,22279223282185),(2468,1967268544432590345),(2470,20969114578953),(2480,17626476174523),(2489,2003119425784651268),(2494,13766487779977),(2501,16039733695110),(2520,48589976),(2521,81550),(2527,4294759446740548746),(2532,1736990112672211292710),(2533,34284612289),(2547,17273598334602),(2556,32405557953),(2570,12805221734031),(2577,30659676804),(2581,27678523985),(2582,16524545202344),(2587,17487022115502),(2588,17694657200315),(2590,17209454072986),(2594,27694540431),(2600,27694538377),(2603,16591650660033),(2604,3754080438353204356),(2605,16042559885449),(2609,20080190573060),(2611,3910831337905670),(2612,20081801185813),(2613,16524004139688),(2615,7259544751772292),(2620,7259952758678031),(2622,16317849100968),(2627,34426678943),(2628,13288005787801),(2630,30249678495),(2632,12736898866825),(2633,10386267629963780),(2636,1921853942472090087977),(2637,3392558803611570697),(2640,4295746327954907708),(2641,9056771813760172),(2642,28495637022),(2644,16868546291884),(2645,80961),(2646,7612010441550996),(2647,7190827285659712),(2648,2355930157188232076954),(2649,78453),(2652,4006950936773473429),(2656,2143215012239865051183),(2660,8953355317894287),(2661,7612489326465156),(2662,109215),(2663,32271335577),(2664,17549418646681),(2665,2272956331817458013316),(2668,12185803234954),(2669,14045668520580),(2673,7367579016694916),(2676,9056771813759144),(2678,6239682897714825),(2679,17691025178801),(2680,16797136160921),(2686,31326310597),(2688,4294759099380866698),(2690,10382554892604422),(2694,8947705400836173),(2695,67224272),(2700,12805624387215),(2702,34418825881),(2704,45656349257),(2707,23395378831),(2708,7895344994361928),(2710,9057804894703793),(2711,1035020967604187580937),(2712,1025201040409753293830),(2716,529930752651280512196105),(2718,8318034482592301),(2719,55385737)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x68a84b60b7836616984b117bcb622d68b462ce8d3212885ed17ee9fa2d68ea2620a7c63e48f8e8d181d217285bea2180da12da73a134855627084b224e86f65c589de520459f167883e1459c3d169c59e145847e763459f7ac852e6fe455775f847e7a844d37a9847e76044b768a8b5a2ce90d2047819226e8ace4f444b373d847e77b431304680a716f98f1000c4b21d180a601e8002134859e32383122e39a0a6838c6e34b81261888de6155815205384620a584b63e491b5155cb8e5479f262f38b0e85944d31d184b2029800201e84d2155859f1679f29155cc8e0c4cc4e0c444d37cb8c6e15584d27ca455738b85a5134cd2e2e38c8e13485fa62685567c79c0e1bc92ca7cda7661f082ca59544b31d184b20299f2a167807912cc00212c874513ad03213a477305e880d1d5c37e6cf4747201870b07480791bdd02e63e46f33238dea649a0dd1bbc6ee0dd838e76146ef73d83a678740a701e80a620198451afc0be84546b3379865f547aa1d025d02a02546232e38c6e34b8c8e84d97f20a58f922ed955e916a41917bc1265d38461169c80685b44d33238cfa5d28de90c4e3ca33a42a72eea9a506ed4b20b640a701e81ba029420b86aa4d106ec80621681d1029c80601e800213485a602981d22e396f217b8ebe9308b8e5bc810217b8e0201ea4ae4b2820a2e38dca3738621029e4ae0a983723728dce38083120298f5206e83ca13997ea2e3918e4b294124fa93e634a93e10c4cdca373977e0c48a5d0a9ce72a8787e20a945a720185a5190d88201e463f87081d5139c63e6fe84e66fb463f13b969918edab213b9b21188e26aa22828a954420b1b0820a06e8f5202945ef3238cdd169c07a1f884eb4029465134c00201e88060748b8e463a4c2134810212c811240c96b9134c1d22e38c6e0498d2e1348dce372a61a9d3892a3e48296a1ea355134c1d216381d21348b8e463a4c231b84b23af8a1a13a841e01480fa900802a11a85ee28684ea049892a12c83729308b8e2eb8e021ad86221698b660a592ca37d84e21f89f7a80b9e2a31fa16117bda563d09a71169cb8e9308b624b2a55113acd2e3288dfd134cb8e463a4c2a1284b339caa1d074d0320a9408b0169931000c4d2022807a00081d27ca84b213a459f3d09f36163e4ba2c08ef913acf428a29f3512cdf2a7cb84ea6269f3238284b285b44eb96584b33d09f3631884b2a06409740c8095074c4d207484ea8f28cf913ac08a00083d277f84026cf81d262683722e384d27cb9f32341807a38284ea3f4a16d13ac0866829a0e0249a8e1389e5e12a953d074c08a134800201e9f325ce83fe2039f067cb8e0a1f78095070c1d207044d313480023ab973a0ff880d134ceae3ad807a00084ea28984d113ac0023ab808a01e858e0ff84ea93086c113acc4e0ff954601e98f213a8c4e0ff8cd26d397b61ac44eb8f084e9163ceae3138eb67cb9f061638a2a93085a633d81023269b3e77f839216745a73ab9f2e0dc84020f49b3e167df3277f8e0a0199cba797900a6a3459740c902e5be458f3ab84d331389d5024cc826a1408b01e800202484d202280660548315022c08a220989a2c2408b2208089160cabe2d48ff113ed02e4fb44eb44e98f1134c0920008eae313815288044c332ba4e9127c132197446740c946110cc25e20341d340f8f01070d8e640498dd024c1c2024800201e8eae22081d20199cba201843110ee4c28f2810110cc4329308b0910cc0f6a0fa71a056858e5aa41d33ab83fa2208b0a4b2a80a3bea02e3d49f9d070c0926e28001025d02e63b4093024800201e809607081d26dc838e6c241d30ef838a78741c301e800202481c2025c06672e8882074856605680965aaa2de3ab40970199cba074815a15988820258eae4fc412f40b9801025c06672e81d2056856622083fe06e87da025806672e8eb62d08ce622081d20ff81ba1f6815a1598432286989a5f8812e5f797da0508d2a47097e510cc80e5fa42df40b900a60141d30199cba220811e055846a0b78eae10c81d24e84433220903210c41d3074989a0b78eae2208b09074c06604781560b78eae10e846a72e888207484668f292ca87e849d119ceae410888211981ee5b7849d074c06604781560c482de3ab843a11a9cba07496dea11884629da4ba410846622a84b39298f1e3fc41d33ab88820748fce127cefaa02a02e78aa03a8029eb63078d0a22889f9074d0423f484667808efaa0281d1119d06e1ad42df10e80660b7443b047880e04b44336c89b7a6c284e6165912e449907e0c3e1f28ca430740b900a971990e22ba00904bc066055846a50088821f69b527e6812e78141d378aa0426a39eb5024c09200081d201e42a740b945d070c06607041d30dc8066a1d81d220182a5074c7be07442a722080660708eae518420b0829b720ed9f91082c3be0ee9b51070c3728b74093000807a22080920708eae4e841d37fc8faa7fa41c35ce80930f483ca02441bb7049f963659e81) (ReplayFast.packedGroup 6 0x5fa470b30d825e96a44e7139a365190d02e4e74623020875674e412f40a812d17eca3a9498a3d115cca658c845516ccc9a37c45a7978a8869bd41c307781c1144e9b2836a0e112cced685a82c1070e0f207043673858e2e80d434b014a8050c5de220de9f950c1e9327e342a7225aa51080c062a1341af7a09f9611f9d5d000c00240a8079000c0022c28079064c2a68764093024a7927814093024837ea4d9d5d024dae60de9b51000c1ae000809228887461c285be173807a0648eaa328a5e29c288f220aa44e62041af00087461c285ce054814e0c580021d1870a16f807a054814606ba62e17e41af000809228887461c285be173807a05480da05184d206486f606b83060d2820212c434b02480021d1807a05480da1c285be288862213443075cc8306975420316c83821ed41af01e800205480da12c81921bd8c7e1e880922888eaa134887a1d1870a16f814638088f21f781fe256882a33392528a6923e14481ae4a18dbe0679b4e86841af01e87461c285ce8ce41930248cda01e815f2979881024c7461c285ce000814e054831600087461c285ce06b85be0548202024a2ae064a5ca1938801024c152051807a036814e173a80616f87de1bd809239f8ca29c29d9e13483668368792229834a4f8946e057935d0d2c91a99e40931bd85be173892e3aa8a0e2598556024a6722289192487938e0ec9d8a763834a75e8d424a9420301e87461c285ce06b85be39da73aa21988106bc7461c285ce000814e05483161d1870a16f85ce01e800205480da05181ae39d8e7e07786f613484b2080a79e2f087b60e085b24fb420307f87de229938d06bc6421d1870a16f85ce01e800205480da0518e0283ca8868ab82023a8896606b85a6040420305480da13484b22f0939e4fb832e50b41af24b87de08087ea19899be6619a4e06b9a591fad9ba65f9a4a69581af22881ad080c92e07f82021f747e326298f1080c6f612c80921e88c7e22882011f7d93a64d8662174455702b90d1024c556800400300080921c287db17385ca88447bf1ef9ffe2299b691efc8922259b71024c07a00080921c285be17285ce68aa6da17280da39f81de13485be1738e761ed80da07784b21bd83827459d7a14386211edcbc24e747a33078c2a76246f71efa025144c4b21e4a98216c851230a9b22229973517ae01276083b26db45d36b99b7611f9b2116cdd1673d85126f644d3134a015167c59e7619ae60f09d5d167c59e0ea83ae6dc459f7e483b26d4436380a9eaa1489c350d7de9e75e847e7fa4093024800212f80660d785ce0c5435f024806600084be055811ea25800212f807a0d785d20f1859e5fa435f00084be01985ba0c5434b7639bda14c9d790c1c09a015834907fc7a21fa41930d78362009a21d029cff29b08459024c07a0008092380819207f84e216c85ba16f80da68a80a63f4a88694086f61e487c212c8306023805205580fe00b810a21e87b61ef8c1e31f99c27639d163418da24a0927e41fa19288983423b0844217a861e75647c3a2192420da46f70368542a76830716586f60c184b312c9e211efdd8611f9ea91ede02676299c278847a31bd83070e0839a6b941ff064807a00081fe1c29a2a0c187a262047ab0b09ca63f745a778085a62bd47a3173a8860d7859e13e47931d89c390c1c0923aa9a2a047977e88e8156285828a018806a0b582c22e58efa0c147636f6847e6fe46f77619b720df9e1d12dc6f612d9e261439eb11bdde9e7fb851678441ff00085c6172819201e98f25fa81fe16786f31608bb6a218ffe2ac950507fc002172807a63c97ea1718596050814a064809207f8ea917be79e285a8a1169cefa31a41ffa21a70607fa79e285a8dd07fdb1207f84b714a851e77b41ff7f99e120e69b65064c002128807a06485be8ab85ee01e4193128812606498f294081c39f38ff9064c092a25805201884a268a811a174a2ae30298f25a3a6c20dba4861ad8421024cea238081c280da01676281927ab8d0e02485ce17285be68aa6f27888c8214581fe70e810e2638a02a9c8da60de9b7649f9f9601480f6889a1261a984422949fe907fc5ca68a85be805a03612da23a836828a0b5870e7fa8bc23f58761024deae3438ea28059a6a6988e0216984e216c85ba68a86f2788809270e898e280aa720de9b767e5805203f88c623981fe67a8ad5024c4e2a769b767fa837e0218fd602446f316ea71e61398f1169c5a617483de1bc45a73a8a01611a85c616986f378885165fa45a78948c9a00d9c3a6dd807e263a8cd064c1c27628ea2805a0363808126128a89668a80526dd81d217385be888811a8ab813e7888d02064837e2809c39070cea216981c207485ce17285be0369a2a13498825eda1a29cea23a16786232f093ed070c4a207085be17ee2ae17be0f262041933ed819226e8ace6e941c312880da1698ffa35481c1169cea217e8ce63368cd2169459f1679e2677b85226fb45a717b9b4e63c85ca16f80da)) (q (ReplayFast.packedGroup 6 0x44904e5074113a55a3c6044905a380900608a8a262868e8e3a681810b6c2b662341831c581821cc914609586b64c6906a5048d9a10a940a4eb937e354a8a9060cf763c387161ce846a4c68afe1a593fe1d2a76a89392f64bf930650294065038cb63328cba49291da462875a706964206087e63b98d0689f429fa86948d08cc2ea4dc41ff492820a50441d32b98eee2df8a6d044cea608a8b8e3a9821607481fe3a78e7a41690062eb8bbe044819e9f6a7d650f829e35f8bd234e82322a985c64af42332e982310a7d55252d41133a981d2413905a401871616e811108cc6c21a49f7a3be9b61074cea608a8ea641381d108acb8e8348ab62f441d3085871635f81d107fd05a07f9401082cb7e24241ff2e38ea6085904e1c58d7e2f48ab60b681d34c4815f50482e241a9371044e3c635f8111056dc8a4c241572df8eee2b9a2d504bc07e5a941134e2946650494523c38f762b88b7e2ba40bb35f9411029d0a29ab407b0008079025c4c61a7408304b9fe1000c08202980ba1508002044809639b815a00080ba0258e6e04480a6020854202b85c663ca8860db8bfe32a8e9639b8542155a3ea2488d79025c112025412f806851e7a94113029800202e808215080ae0448e6e3a585ce1729ab69c18bfe3028caa35e8f06067819a08a829d044c08202980ba1508112767a706a21a595044c08202980ba15080ae00085c2965a0a20dba886047851102ec08202980ae02e9d9e044812e9bc880602585ee3ae412f044808202980ba02b88069b2aa7e592a79e2c5809663c984e94b8ad25c2411302080a602e9d9e04486f20c44113201808202980ba76784b600080ba1358082029880602ba11a9c78bfe044898a40740bb02e808202980ae04b877243498f2372a886490836d04bc09602080a602b80ba43480021ff86a20db8caa838a3ea3d740bb0298082000855a02e83ea0f887fe014811e0258eba25b98f20558d6626240bb02080a61538002201809602e83e60f298f22628c5235980da9888f4210740bb201800202e842a31087e102ec0960008c5a27540a7020815e02980ba0f6a5e204b815b1bc98f104bc0a6020815e02e83da9bd800253a80a2169a5960b7a33a172812e888845603d412f02883da9bca5e210c83621ed83ae65040bb02080a605780ba00d8ca29bd8002a21812d02ec1d2029850202040a705780a602080ba1bc988104bc20a0b740bb029815e02080029c280ba39b84ce17540bb7d0988202e86420748112316996502ec4e64bc40a702e81fe056808202e83d60f7815e04ba59602585c2a21a0f202983623d49941056c0ba0008e6e2cc40bb05780025e280ba05684f902ec15e000978a0208ca22cc8e6239a81d213e863a08c880e1a8836e02ea4be23ca62a228902e51d42330be9f29057c15e0208232151800213384da16e98f21f08af63589a29136c096057c08208c854616f85b605780a21f0a595115c6a6200415f08c85b616b85be0208546057800235d84d625e896e23c92f217a84561ef881d08cc15e1388082000858220184d6165811213b84da02880528eca8062c5809663c8746622984e3ae970a06aa64e08c8b621ea45e319685e1136c4da68245830748b326208dce93d8ffe2bd8b3a5f585632ac8a4113bda5a68383a666144e7135811112de88663c415f00084b6310815d12dc4b60008bf602044c324d94a912dc1d202083de1fa44337639bda1489d15107df365bd9d910bedc3613b9ea9082d78a056408300080826208b323738dca0be820a3598d625df420b62080822cc800236f8d1608242fb62080822cc8dce0008e6e5e284e5020c00202082fa83c95bd0bec2fa965441b2e6a5550bec2fa0c4c80663c4027009a5210bec0820008d220c442d7049a1dd020c00207382fa15884b60be988200080820b58d5a358896e1888eb90b5c2fa62081d21588002020841e10c841a00586ae13082d65f244c33ae85822ed86ee3578d661d588c286a84c11d5ca9a28b46ef014815668aa402845812aa718b962379e322d98a42929443310782fa0748792020441f0be988207485620008082107a51a139811e10c8d5e188e1aa1d5443305580620148416946801635e895654242fb10c82fa12dc4b604b44573918e2280a443302085b602582fb02081ff17381d1020c64207f808201486ee074800210c856211580829bf8bea55082fa3258622a9f994e6829a6e271a8f10becbea33e88e696a41ff1bb800213381fe6c38c0aa3e41ff0be81fd08fc14608f46ef07486ee0208562014843262088226d597c9208c6ee15884e713984f91bbc0020748e8a3a585be17281fe12d82de0148a5e3ff8d622ac8aca68a88ea03f46237c997f678644571bb9dfe95e9f29020c6220209dfd029c456029481f40b9901056c15a62d47b702887b68ec41130449d3a6cf83b27ca47eb0f9880d18ec63a6cf47df0f488e2016a8051edc6a69bd47a313fa2ee27f4793104880d1d5e7c63fc474763c8dce) (ReplayFast.packedGroup 6 0x15889da1e0877e24e95dd0cbc17a1ca867e1aea1be054832e4e98b762018af240b90524e68bc648c921a4e08f127f496c50cbd41e05482961ca8f9215e88061c39006414832e50c85523be93da55894261558d46a169f650cbcefa50495622b78f127f492b24b1914a04184ba0cb93f298593e50cbc32e8429e524d88d464db45633c38f764028eee9f29fd1156c6861df91528f74557330857e7d7455315f93d9086c21a2ed8f2a647a9a1147c02a23e451350793fa4598af25ee44ef27d8cbe3da44db362877e2999f7d119d3aa4f2436f7e9836e29244572de88b5105ce1a15441ab0f881a90d4c05ea7142db1a382d9074d00a0744073128807103cc3be03c434b4068e590c4c0265e542eb0f683490b3c542155408b0f38089095c39a5cb42334038e51084cb8623b40030009f39070d00600041a37a1824e6c941573dd901247c815502cc28602c415f2e6a2ea85040db1a381a2504409f16f809d02cc76e7d2409f4148dce93da52e2628b3a158407304981c1009c15e02c80262ef809e1cda7962518efa0848d7601c80da2fc831297da0b101cc09e1cd80b20848d76057a7963be80261cb87160958d520b3a0b240a8d5282ca4ba2acaa1e251a7968f28b8e9308bae01ca4f24fc944a08c82e901cda8a6a4a58e1058072533954a55a813655f407301c835281e441759f98ca6448f7e0a189069ba4353205985501cc07219c9cdd0bac42e7bf42cf9e59561095c09e1cd80b20848d76057a7963be89461cb80261c59562095865e9e5a58e92e8ab293c948a51093e60a1876e3f2425759d820a6c642332a98282116a14d084c09e009815e46ba796251872e8f280b22ef940a504934e50193fe084940d027c09e09582ea009a4c202c8bbe611823203a82cd095c0b205780268f2a482930a90e09542eb009a4c202c815e0ba8b8e463a482095d40a50086b650182560d4881650443533be95627ef42eb9308bbea43823250082ce40c80e90b3c2de57f423360f82070819521084c13603a418340a80e9057e54600992ca8f2a4c202c87165589412507940a2de815607490f209192ea060932504dc906274894102cc0262e2a336009a0ee02c9fb600987364b295623be941a40a94064eb8cbe352a0aa83da0b102cd40202c82324c440b340c80b20578136009a0ee216802664b86961c582ea084a1523df845504dc026132809e04d40b3009aa1e28980b240e846502cc02692e8b02a87815e02c81373be956204d415f08c80264b2871605742330099601068ceee2df9fd24b69b9504dc6b60959fd9027d2ca009c0260279401009c13697b80260b7411397b82dd009c1122e3813697b801a2c38bd2233a2f68e980264018716095931a30e940a4fe82ce2bf8b823c494125859b8504dc416009c136027904e0098b120d481a2739948e08c987a0baa1c659196726d099cd08cc13641382ea58690e2009c026413813608c40274138025105c09e418420b3528d5259d41a30858b122e3809e044a78678092d22338a968f64137a55a1c63f480270278112006a3c6418401b54c8026006809a06e409f79f809e415941d027c73641687ee1fc8112401871604d81a20279411068cf76296820a3be92d6068976235da40a8bd8d8250f84ed027cb8e2eb8b0235f8d9a02788ce0ada74104dc7361cb871604d899e5278efa50481a33dd8ae62df8eee08295c24b597624eba40a3528e1e7d941378718b128bd93865248136504409f4b48a4e04080fa915809e19241372df8f762b9820a57092d632f97629059662a0d98bd044c13650087360688112136899e1059419139d4d203a9575105c41697d84e5140d40a13ec0ea4d344e70ad9ad1136c736415872e2e381a219f8112401a2f613984da506941e13bcf0e4eb940e5018d4a36189e261044e706884161a393f9105c67e1059319136cbae4e1943e2a98aae2ac8ab65eba13e19d98a2328855a37b44cf2c4a49512dcb1291941a304d81a250044575a1820910cd4b2834442b300a5dd107cf861b841a340181121fc87ee415941a10784161cb81a210a82b68ef442b10a941d068c7363668d7e06882b63f3442b4c68afe4d393fe5b0937d107c716504815650744170ad826d0dbe2e692d41a310a84162328c9a06842fb2879a9d0b6cf128e842130ba9355081c2e25814137084879a044a99e2e3900604d82de0a2993e0b6a2f60be931a1e686b609593fe50193fa5038eca1cf8ba221592b268c82050b6c79a044a99e4c6879a044a99e1c5821204d82de0a2993e0958b8e40182da2c3a7822f489ce50393fe30e940a4fe89062bf8b821918f120b392ea6e194124738ee254e42db08482da50294065e4941104dc79a044906204d879a044a99e0b74213044941904dc28a2e38f9208481350d8c2e24dc43134ad95c50bec91a282938650f91e23faa8790b7d34e0b8931904dc28a3e49fa690781369d9421308a8952907418347eaa41044c1124169401044e95604482b60844113))) (q (q (ReplayFast.packedGroup 6 0x50687161ad922e2bca6151add1c6492a4623f1469300994151a1c72e79342bf031872e0af46770098b3119cc78a46090b5197c98a5a3465b66499962d942bf86981260ac82be57a44c3130920a19689e6521465b4829481054c1524eb44df13796da4eb464b35286d1061e7668c6a0d202a818643446472e3802664546432ffa5fd18edef680c46230709ff5180d8166098b2260341ff3e1a78603193ae1c7900a8f881fe4bd45ff3d29f6517ac5ea1f487d67e545eb7cb87ca7c445c31249d5516ec2ca6724597247a26e260435b0d6860115ecfbe4174513a68905d13bceee94f44bb0de9e1d107c776107a12911dc1ee623844b35f89663f3432f12384767aa9eb63d29e810a9e6460a99dde1209d310a9c47a1249f0108cd9566e7a35a6bb421b1209bd107ac53a17541cb594872612093b106ec13204f86de2d941932e4a9e1060cd7253641371128511031c13603183125de885e06480c62efa0da17f4143038969103bc2961c340c7031873604d900620040c7031873612e40c7031873604da2d250640c70548e02064a0da1cd813603b8a3e031905e20384ee1708cc233ea08a35c832d031ce0205480ee28f873604d87fa15e85c23308cfa050810206e869a7f09b5a031aa51050ce0233e819228f814aa6da2baa688efaa018142971a08681d82a66ee41433be8e0235c956282140ef1cd84ba05481921cd8136709a0da2ed8f2a1fe857a170821a06e81ca060814203b41cb04d81921cd9c261fe85c208681ba15e8f2a2ed8152836814a05081822e581ea0b041832bf94123bba4d64b18106072936a0609485072c2e617a41bb1cd819204d87fa0548e0283685564248af298f92364a69c663519329064c136064977a1cd8b8e050823216581520a282c205281ca071894650c81ba16ea77250445bb62798a65e498a9072c136064977a2e38232165815250ca782251943660481ca6054233165819225181365de885e064859608c87362e3828a0b081c6052815205081365de8f121a3a55a16e941206ecd7e07981ba28c45bb2e3894605481365dea782507940a50381ca506423306485963c485ba05481365de863a188a1c64ce93164ca93263628d4632f89ee08c463b2e3a782188863a4ce932a072932d18ecbaa91b4623251a1c64cf45cb1a296cd165c136064977a0c48152217859515fd78e504457b04d95ad13bc13653c880d064c57e1cd84ee12e814a05085ba2ee8a4e6d5a7662ad8ace2b4819112ec13612e44ef505857a13b931916ec73604d9c25169c69a1a2951115fc57e53c85ca505815216944ef50581361cd815213b857e53c85ca169d56216993f913bc4ee2ca45a7506868a3c49b06502457f04d87361fe45533bba469112c44a4d2877e154451350d93721de93f5140c5ba58f85ba5f4877a62444bb3f987f9086e9a20388b169b6958608644575b48cf9112c782154427f2ab8ace09f41bb06181b90cbe596726413705e845605e937e12e844a17287360cb8152140a862402937240198825238b8ea2ba7f24b2949a51f81365044503140902e14486a6a1045130dc867e1ae934ea189422144a7f616944ef5d681ee20c857d12ec32e4ff444b112a1c6836a761115e0da87186b9112c4ba13b86a21128622401902a4b2a80a2e390062f689ce8f292ca50493a20548455188c4ba2ef85ff0548501112c44a13b44bb17f8b3215e961215e84b917fc4ee1a9952e13b86a64c284ee1a9a5a517ae6164d844ef05e84ee1ae4457522947a33280c611544ef1cd84ee9e19e025d681ee3178152052a44215fe57e84544ef13b90069308b3113bc4ee1ab832e19f857e607980a51195f6606a5ee2b9969e609457f13b832e19f857e19f941697b934e1d985a750495ca507457f60b85ea57ea5ee60e878257244ef1ab832e4fe93fe40b934e1d984ee3be87f6558a06d13bcf1240b8b7619f8766960867e17f941a40b8b7613b89e627c94124df9562501940e50285a615f851117fd02e2ef867e417941a2dd8efa13b89e627c937e5589406503940a7d1857f8e2857e4f545ef84ea58618345eb633963e060815263045bb16e96261db97c516ec76630845af53586a65ac45a70dc8eee3309f6e8eb9f610cbc32ea46832e169872a2e3829605282c21fd84a236b81b654045a70cb872a054880640185972ef8501160cf0e402a559155d4ca03a956d12ec152531432f505872a0cb84467018dae97a8f9612ea0da15544bb12e857b0b9934d12ec72a0cb844616b857a36b864ea05865617f86521a985ae1ca8446157811e360a5ea95899460a58152201a55241784ba450933e5dda3aa548457b0cb872a111a5ea36b9c063e5855782da55512ec446a17855e37481950cbc32e836a76e835432f4d382e60cb844b1a993190cbc32e0a5872a12e844a90f44bb1ca958a955444b11281190cbc32e05e86ba86f815219f84ba4048af2a0ea4e64ac97628f885534f687864d444bb19f8f1a4048b765049562572a2fe) (ReplayFast.packedGroup 6 0x121c48665b999e123997d121c72e1218492689472f698848a6824013a9e8012698847e65f471704f894a9df469383e851e24946879ed94f5109de0a19d84261b6839a0f09cf1109c6da7829ae20e59ad50b6c4261a182da6b74687122848e6b944276d29af61219b750b6c4926cf42870c99456250425310385dd07fc11e02b8031061cc4657b41574d789f64db40db14ea765027c1ee22a404b2df90f1006c026505801a1cb8839006d3fe40b883a006804a4d39b562ad8686871a0da03193fa02781866eb9052094409f3c487160369319012caf2006883a0318b9e1c582869698b7640b8f7ea598fc24b592ea4b8916204191fa48680b298f93d6273809e5048a469039186204890224c940a2e6a446260941a012867e05e9b924df409f006883a0279e025068692209a0ce501401b50793fe055883a006934e40b8716a0d89724bda2ba492956254641574ff883a006934e055941e40ba8364bd924a1c58f861dd8b763f08ee207f415725c801b4ff902e5078b7620e80c6836a1c64fe898a50291664bd924a1da8f869d887164c681560b68fc2675868e504832a3b88cb27c28a8215d838e00684264df498b45992f6492907520ec83a0b189891ddc7661dd982520ed34e07ce1c607c93190bbc2ee4c6a1c68c741f30bb9401061dbae1a4818607c8839262c02690149773b8a786a524973009a86525acd2e118495b31690f9252cd2e11749433138eb124fc1c269e493b30988a2095493725baa1d11ac46aa74477311a877124ac46a8a842bf11a82bd1d5c46a1d5436f11a836d0aac46a0aa465f11a865d07ac46a07a41bb11a81b9248c46a3cb40c703193ad247c46a90d446711a8465244c46a828490f11a9a290b5c46a0b5490b11a91c9241c46a593466311a866123fc46a36648fb61f93ad23bc46a57348eb11a96c9239c46a88148df11a95d5236c46a58a413b11a8139234c46a6c348cb11aa2ad231c46aa8c471311a871109ec46a09e48b711a927922bc46a61b489f11aa1d5226c46a5df488711a91b5220c46aa76487f11aa37121ac46a3d1485b11aa951215c46aa51484f11aa7cd116c46a116484711aa82904fc46a04f483f11aa5b520cc46a4ae482b11a929d208c46a866481f11aa735205c46a9ca480f11aa1f51ffc46a44547ef11aa62d1fac46a97d47e711a95251f8c46a96e47d711aa4011f4c46a8c447cf11aa0bd1f2c46a45a47c311aa1a51efc46a85e46df11a86dd0c9c46a0c944ab12a93ad12fc4be4eb414b05293ad126c49a4eb44a312893ad0c6c46a0c6431f11a831d175c46a17545db11a85d9171c5c64eb446311a8461117c46a117428311a828116ac5aa4eb444711193ad1edc0520189b760909ccd1eac1c27ae47930aea0c51dfe1c64db423f053823d11bc0121df847211b997d1dfda0a11e996d1dcc0620aba27a4af476f7e58f4a80945ff17f876e120a47267f9f051dbde727968f4a799475b8179ec61209fe50c3e29a0c342bf72c875a733996265793ae88482be56d475b4eb84868849c811d5c1261989a291d2c3929b74747070a03d107c286107473b9cc83091cdc0c683ca87e36c845d0b6e3e245482d91cccf763c38eee9f297851aac9061aa8816354a3ed154cb7e15446f31c796b51bbc4729ef45ff7d685fe7c446e36b69cea0e49d111b6c4921b69b5e0de9b151b6c3aa0df9e0d0acc47a0ac46c31b09dc611e9ee91b0c4921209d2119dc6760eb904919ddcf60e59d5d12edf9212e9d85196c0c635d41a71969d860699f29196c65a12184927d6465b771848e7514597031a2110addd92776848e75442b30ea9b2d012c04a1cb95bd012c1ce1a4897a25b897e19d80c60ac92ba6c38d6e30682b69d7804a0b4c1460538431012c69224b82d20129f527d38f4a7c3404b1659c6e74d804a754459701385961969f561b89ca9196c596196872a7d7465b013872a1b89cad165c04e0099c9e7c58a6258398720b986ed0b4c69224b80c64eb865a1b0846e1b682d21659e910b4c46e0e782d21ca9c950b4c04e1ca830a0b49ef11b6c04e7249e8e1b89ee51b0c69224b86c276f9c7a0129d651b0c69224b86c25068e4e71f804a77346c375d9c722989411196c65a76b859676a465b11b9eda7b5859739394190acc1ce1a4897a257896e25f8676031964e346865a1cb8c0224b80260ac82b69078ef61bc85961b080126849f3e68086da4c746f365699726819a1a68b80461b8465b3468d1630081ce1a4897a257896e25f892e031964e4eb82b20ad8ef619686f211b99e667d8e2a50646f365499aa6639976012c04a1b8465b1a480c64eb8596004846e506865a38a99a51b8c2461bb467707380c659386e23bc87f219d869224b897e25b897a1bc9de66a99aa27f6a07e826872a82a82b261b472b30f804e0eb8892814a8c51bcc6e255846ef46789711b8c0c6593869225e82b62e4a23e2a346c32e681bf1f381bd1adc3aa6cc45bb31f85b91a4c0c61a48b7619d941a97d940a)) (q (ReplayFast.packedGroup 6 0x420941a06b88222e3806204da55616d8195056c02620092ca03a81f20318016056829e1ac85d5056d2ca00580ea07c80c6175a3ca33e82be14f81590afc1f2031aa1e8f28a324b2801633ea4ba2ab80ea1758b8e009942a59e80620b08b5e27281ea056d08207c80c600982a6056860d0a7cffe5fe8ff903ac0ea090c026201415b506901a33093a503ac1f203180262ef9006415908250684de0b588220498b8e0b6806a0188fce955864611887fa0059d3e56081a60a787ea33096360af824216b4023009867e1fe80c61aa8b8e00885b607c941a401867e009890e03a82c2955a116014821e05681970878052420853624a958210986f21fa87b6535415b06590820098bbe072815903ac0c61aa905606580ea2e3802216d81f22ef941a42090060098bae018a896247967a004a0c63dc82f2330860e33e8b0e2f489ce7eb928e5d8a6560a742f300990823529be608882ca4d041979d98646018891d03ac0ba031802607c9082506802216d8b8e243867e03a81ea047891e2208196018821e9e081ca33ea77618340eb2e3802216d80c607c908219f802624380ea0b5870a04985360a5846256084264df40eb2e3802216d80c607c86aa42090060098bbe03aa78233e974218340eb07c941a0318d4a00886aa3608572031802607c90822e385b61388bbe415941a401867e1e69be608882ca03a8cc21a6868a18382f233ea71e4358b0e45d8bd21e588e236184ce53040eb03a8d8656c402307c86aa415941a031908200980222e3a7821c1890e434a76604d8d4a6f982220b284da14c9349136defa80d847a775413723282961c2402303186aa41581f2175941a19f86c2103842a2e3a9fa0468a7e90e8022a46a556018967a04d84ce2a4413742080263528136088c41e7fa4023a7ea43a009908210a811a00485d60f7840e19f8bae4f587ea9f0802233a8c0e3238c923e782224338612a0e821e1a384da54d40230098bae301950e4338022018821e18681ca1b495151b0c6c200981f250680c64208b8e0a5870a47f860d1b0c0c61aa905607c85d62ef941a420900619f80262eb86c21ff8012183890e32f8f4a2e386d61f584228578ca28368dee52e8d260ab81c91b0c0c623280c61aa81f2175941a4209006009860e32f8f4a1b580ba1b046d703180265bb8efa1faa7c11b0c026243a23a2ef87d652e824e174966e1c797cd1aac67e009880107cc1f2031460f1b086f515fc8fe031455b2df8731154c91247b436b04080a29bea6520da44ef8bd9081119c02e008967910bc3ae740848273a441f107848211e9da1107dd1a1249ec908ed3d629495fa1de9809087c052018826d079c7ce301a0b5044dece10740b302c934e02e823a02c934e00681125008022031a0e6871821e7b393fe247a5d60799412507a0da4fe84ee4c6423b044940202c934e08e80c6006841e2329416044940203180b24d3823a4f5801a10793fe10ba0da18393fa871821e5078f1a4c6902e44f855a1c7937e79e817a1a386d5107e0da0a280c6617a5ea007846508ee0da871801a16fa7621fe421f0a290526d5888e087a99a95440b3044940202c85be0b1823a505841e4019052507a866006855271793f9154caf2006a1e24bea966486a4e619f87f9107c11250080b216f841b006880508ec5be006905a20140b3044940203180b250581f3012905a5028b828f2978250192ca558940e27486aa50440b304494020068bbe02c941e41481f24f580c600693fe1c7842e23287a907cd0520a58f929d6823a1c3a78a00b873502cd3d6044940203190121e181f24fe82e6878931a4bda22a49280b24ffa1be50480c65e3a3f2071841a50241f31e19012044940203181f24ff871e10b841d07ccbbe0b1811250080c607c940a354a86604494028ae855250441f304494020a58bbe0b1801a2e682c2071a8668ae857d044c79a0448bbe07ca405044d41604481d3074941d044c2ee505904e58081111c2c2c201888211a5cf4a7f9462b0de862913bd00a13b4657010893910fc39610f45632df8561160c90a03144fb3b7876913ac04e73844131958ed9057cefe05743630e389f9081c4121c240eb56880ea5c441d340581d22e3918e580a4c20128bbe3c3815a1a582e24d8935e7ec992d074cbbe40181d202e84f9074c04a0818362085a3c63a98efa009a48250481d207187a50d8c0ba01296060128206504875e93795c9081c80a01280ba9e88205074d78e074879e16040bb06c8645012dfb6500804a2408152289872241a80b9012c71a1e684ea054890228986961c883621918d7e07194123bb8a72956916e95392e245180490d8c71a0d889030549fb61c6917a1c69fb62408a264cf87224c4864635f81c60749411240c71a45e932122adab21209aad20ec0be00c482724a87c230099c5204de0e7f28fae7ee47776d784826c741af06b877674484927a5477711e848275b476b1bf961d012d4120129a42513472f0409f8a6d49f9e62b9cb5) (ReplayFast.packedGroup 6 0x6ba9afa6aa82ca18b8c82023834245f87890acc17200887f614ea766a19817f087a89505cc196008412f49184ba1249d69042c3960eb9d023819d05008c7f203183c204285be50687f61fc80c606b85b6008a2f633f82f1042c7f203183c202d85b61fd810a05f812e0c781ae05c8102238860e19d839610b412f03187f21fd80b60f0810a05f821a08882ca16fa46e4db8d4a03187f602d87f206b83c20ac900616d810a259817e08682220b2a46e16f936e15d85723608e564a881060ba812e03091ba4a397622549e0208f80e228e8de60d5966a3319542183435794e9682599a55e2bb8cc62c788510bad5aa780a53a56942b31fc87f602d810a05fa46e031821a08882ca06b85b616f82b27629e220de862e144958d0acc5be4db8d4a0314223107835d086dbe61d88492086417f03185b616f811e2208172088821e09b81e2917817e8448a3905cc17206b42230b4a685042c7f61fc80c606b80b616d85be28d8986042891e220818e087a68605cc09204bc6da0da86e20e48482740410b03187f224387f606b80b616da766042a6868ec8356024848212486e1042c0c61fc87f606b80b616d85be138821e59e810a04b81720889e9e11f9d79088e7660889bda0b28209088c47e6fe9dee0b2837a4db8d4e56741730889be67629e220b2837a18b808e723833104bc2361fd87f203181ae02d84e21e6841e04b847a1249df60de915504bc0c610787f21fd821e59e810a9d981ae02d85be138879a08682ca0829d02749862e02386ce19c817102dc5be1fd87f20318536151854202d82b204b83aa0ba821e59e812aa0497b2115c4c20f0c4d20f084821249d1d0f0dee211e9db50eac44a0ac80b6150853616d85be1fd87f203181ae10aa50a9d9a686352835708883aa0f0847a1ad412f0ac80b6150853616d85be1fd87f203183560ba81ae04ba50a10aa7669a1847635283ab17483aa762442b9d9a7ed04bc0b61fc85360ba83562ed85b616f87f604ba34208780c6004814608fa45e038845673b860d04bc7f204b42eb0d582b202d853616d85be1fd87f203185b2248808a0ba806605d42eb9a1a7ee11d8d4a0ba43c308682ca0da824e4c2436b6b684826bd421b0869be50d5c2b216f905d0c7e7669a142b302d853616d85be1fc80c650682b28bd8cfa11282f39f7860d0bae0266dd83c27e542b303185b68a4815902de35e0ac87f21fd80b616d84d6167937d0ace50a13d82e904be50a028823d02dc12e02d85b616f9ced04bc4f60bc40b70bc84f604b82ea02d427f316806e0c740b716fa88225f895e0bc87f609b85b616f87f2031891202d823e0ab905e0d5a9621bc412f0bc8542151853616d85be1fd87f2031836a41590829c9842a14782ea09fa3420aca4769ec8a3a346895a4429af26f89dca7489db21b3812d147c0c616f84ce420436b0bc836a13dc7f616f87f2a2084cf038823d0dac0c616f89121fd85b616f905e02dcbae2c4836a0bda34213380b50bcc54614d85b616f87f61fc857603184f6147941a24490829c9a2f650f836a9f7842a0bc855b4e9855a0939bb63619395156d4e60d294e1147e866150a76513dc53616d85be1fd87f20319056244847605d957a93344773ef9a99112c5b6165442b7a49f9211e84d675a42f31a69319065c7f6056a2f607c90565068b8a03181965e295be154896e16d85369558d7e08581c604096ce0afe7de782419705687f6051a2f607c941a2e280c62eb819616d811a0a08c02304842a3bd8d4a13d4197065815a077943e07c80c617581ea14d82be11d8a4e11282ae0bc447705681de50f81960af80c607c85d614da2f633e87f6051814e2e280262eb84761568b120858ac65e8a9963bea4a2254851e31a82aea5c835a5ca455b05681de50f81960af80c607c85d614d81ea8bd8cfa1fd814605380260408426156822e8e78abe2b286be0bc455b415815a8bd81f25069006031855a253447705681de50f8196031905607c85d614da2f633e87f6053941a401802619b8476040894e109855b9d196be352855911dc15a8bd81f2415941a4018b12085a4a227381c616942bf031905607c85d614d802605687f68bd941a4018b8a2d884fa0b0866e07182be11d8b1208589ce169c5ca180447733e810210996cd0afc476169937d065c02605682d21fd81468bd81f2415941a4018b8a0318bae0af85b614d8cfa0658b0211d844a35f81020ab89522598426795a5fa3dc84fa3b8866e16b8d4a7f245af5668cbe9dd96d65d4970d0afc1de046828210a82bd065c02605682d207787f6051a2f607c90565068b8a03185d633e81ea14d82be06582c20bc81c62138f9616b8efa31a89669f796ce085810278245af3bda7de529a94a7f34197053a2f62e280260a582ae24a88268f98bca25981950bcc146053a2f62e280c60098bae0b08b6622185820858bd206d81022ab8ab620e42bf68e9a3e3819a35065e4a21cb810210986f1056c1f2031802600880ea05687f6)))) (q (q (q (ReplayFast.packedGroup 6 0x1209b01025c7f21fd818e165802e24b81ce07183c60fc83f60dc80c60258246120826e079824e04aa65a78d41e7031848224b808604a81e608a827e81341e71e681e509bc48224b9e0e7ea850e5768811091c0961fc87f6063859600b81ce07183c603182467e59f86781850e9a4923e7e2910625992223ec9f8d091c1ce1fc818e1fd859600b892e07183c60dc824e091812a9969e15091c24e24b80c6021827e57680c62398f4a802409703181ce06387f21fd859600b81c60f180967a59dea0919e8e38c9419091de862599e8a9a4a4fe1499e9a0899bf5025c1ce06387f21fd859600b892e0718372093824602180967b2826e7b089667af827f228a672010a1c909bcfb26189835091c1ce06387f21fd859607183c603188e63d29df9025c79a0218095071c3c60fc83f60dc80c61e6875a091826e7ba9df27a4824e18b81c61a7852614a915a7009eee46582267b78fba5769ed909bc79a09b9f920799e1d09bc0c61e684827f281e679142476ec9b721209b2d079c50e071c086093862e1a784c60cc41a3031879a1a793b23d287e26df412b57680c5025c62e025843d01bdff21a59f8500bc1ce16583c60fc83f60dc818e00887f61fc80c600b81ca1f8806e04a81e612081a20919dea06c891e0719bf5091c24e6ce8f4a6cb41e70799f860939b65079c7e20799e067e49b527a0850e9a495da7e241e70939b723d29b7d04ac22a03181e604a824e6f0422b7ea824e6e3412b031812a079de0e7a59fca24785ba707412b0938f4a6ec402f16583f206387f61fc80c600b826e04aa89e1ef8066243891e845a1260b08b8e091412b031846603185960f187f619a802e06387f2a27861a301a2f100bc5960f183f21fd80c61f8806e00b866a87381b63d595da97e81f500bc18e1fc80c600b81e61c0402f031822a06387f284e802e415990a1b4983100bc0c601b827e0318022165822a0fc87f6401802e57485025f0806e0ae82ae139a2f208582f6543888500bc0c6165806e0fc87f6247967a00b812a0aa8bae8bc88fe54381f60bd87910aac0c606387f200882aaa1ba2f10aac0b65ec9ec281584827f8422b031806608a827f247a76508ac7f22ef818e15e87f201980c6165967a00b8bbe0f183f20fd818e00887f6239a2f25768c061868246a59a75608a8182a96a059091d572179422b19a8239071c5268d2418f008818e031401f6e9801e52c418f0468c028bc40b727384c283e8181008c1c600880b616fa76606382d213041c702d8022273822902dc5be50680c635281c616f80b6506905600889ce4018d7e5048b7e3308ae63bba0c250741c700889ce02d8d7e16f941a41585b603193a64d096ce62c94123528b7e91a81c615887820919382994930d02dc02216d85be1fd87f202da68608c84ce4e393a227d939d08cd39a4e740b711280b506bc2ca05fd366279936902dc23200880b616d85be1fd87f2031a866144817e35285be506417f506a86609f831627386da11e82aa06b853e14e817e91484ce04242ab0de9df605f888214f84ce08fa526042427f75b9da2740862e4fe4233a1985be031908200889ce1fd87f2133895e08f818a0429419062c87206289bd042c10a27889f661a410b61489e6612402300880c604285be42082d2a19823200880c616f908231485b61f9827e0428d3e02d87f615d9006415941a05c91f604082be4e98f0e453a7de397929648698b23d642331fc82f200880c616f90fa34680ee02d82aa15c908216d87e609f810a34f87f615d896e25e888208c82b200288f2415941a35f943e4cc93a61589cee15642f3031802216f82eb34890f90acd0820b4a6864c7871e024427f00885b616f80c62449a21042c5be16d802203189121fc87f642084ce02d896e085851208f802a241810a2fa861673b9db27f09e3a18a9f8105cc4ee031412f2448be9042d4ea09f826d008c44a00840e3352a7ed008c0220ac817214e853e16d85be1fd87f215d9006031814e9d980e204280c204b8cfa03fa48a17e938e2be93a24e5a7dea5091b21249db104bc4ce9a1410b038802214ea7660ac814e049817202d85b61fd810a02d802214e81260ac814e0c1817203187f21fd85b69d980e20ba8b9a16fa11691e82f204b831f2138b650c1cac22ae8a5620e42f3053812616081b600c810b04280bf2ab8ab602f42eb2aa810904bc296a1c8b65042e9969a140e30ac8172008853a14f80b616d85be13887f61fc82ea038867612e95420c140e31fc87f613885be16d80b6008853e14e81720ac82ea9d980c6038810a1249fc678395420e09245042dd6675c9d6e7589bd655082ca04b8e064db40e31fc87f613885be16d80b6008853e14e81720ac82ea03180e212483ae0de92465509e3d038c7f21fd85be16d80b6008853e14e81720aca766506810aa19823e92280e228e8cfa76c42eb031809210986da33e95828d182ea13384290bac0c60ba8d4a75b42eb1b180c61e682ea3529d010bac392) (ReplayFast.packedGroup 6 0x24a426f0ad84921229f35091c01200687f9090c95624a423b2cd8b9a5ec422b10181a1089ddb23839dc9088c22238c8e1a775422376d8e0676e40734158071087ce9e1029639086ce9e20b420b02c9419080cb9a12c41f702680a2157896a15b41ef1629401079d8c62d941cb02ca99d071c96e42041a302c963903de71a03d419f019891d065c93e66b84926a5417f73e849278f417325988b9057dda6188849281a41577749d0a0e69afd02fc1263fea0f221340730c480c6055815a057831202f809683b8b8a012814225180c600980720a792ca8d58bda08899ee005a8d6086a60a183415f02f809605080c600984de1979949025c06602540bf4218a0a83b8b8a012aa3a050831225180c60098bb609080720a792ca8d599ee19080162a98ab22ad8546648810202f815e18382229828219057d2ca00580c60098066227a479055c57e019814700588f5050c93601b413700fa6e504bcd2e34584dd000c01a00041070418801048d01a07c9419044cfd262081f221740ef1a981f5025c326031406f03180b2420402f02c8012031801a00b8096420896e5b9897a20c8d1a244806e09e846e65a8772044885a3f38e4a837a62203ba7ed044c0c6420897a01b8a8621640ef3938e1a03b40970068096041c0121fe40ef74a9f3211e9d4d025c0c600b801200680b219680ee258941a05c8016154809503bc02e02c865a05e8012031801a00b896e053814625e80b204ba62202a823e00aa8b273b40ab9fb8cc29a140979f7a621020c67e005941215893a501bc97e420402f004801a137402308295720b99909004c02e00887f61fc80c601b808202580ee0659052004a7668348ab62b380aa0f0810624781820149895041e0d22b3828a2e6891a3c18fea90740ab0b4a881004cbb200480aaa208b9a246814e91489be3fa8aba21c877291e40ab08883c208682ca4db936a27c81568409361004c5d62ec811e88e97caa6c80aa24388721088b9a2468f0632384ae3fb8012182898103bc06e3a9905e04480c60088ea617589ce03b80960208bb201b802e1fd87f215d900604d817e0678d822688fee37781060488146a20aa5a08880120868b661e482ca2da941a0828e564a4924a923a0664c74107031813617589ce0418b9a053896e004815e0ab828e91e82720d385ee0504107a20967a014821e01881060728555067d0022b2a10691d89ca080967905fc0c6047aa4e88e97caa6c822626a890e02a8916400a3ea3c7a342187814104de76683482262b49001044c7f22ce8b620b081b22d680223a980ee025808201b802e1fc81363fa81120478146a0441133e28b622ce82c201880c659e896e86780c60448221050e7ee192931d04acb625d68ef9044e866443823903bc096020806e00887f297a80ee3efa5562d68f9a06c811204a81373a9905d04ac9be270886e39e8ded044c11e4178e7a3a9a77d025c0221fc80c62328112031812600886de0208bb204f88ca0a59e56077806e1fd87163a98096a93a23a5f2a7da24387562e682f607da555025dc56a04408303180220659052175806e00b87f61fc808207788ca5e2809620a8ab22b48b9a0aea95a04d8129020c0c61fc8022067a7660659052175806e00b87f6020822208682ca0428146068877e25d817e35281426b0823d050c14207b8a3a3bea091068c19e9d9a865042ca361154083031819e175a882244896e051814e55680c62418fbe9d9941a4f581a2867a866050910e042823a0209d9a11e9ec1068e76691e802a09ca865065c0b2065419f0678899065c06e41741372268a36130a7660f08d4a04d82d6712a0560ae8726065412b04a889a10a412b067842901bc02e008905a415812a01b41970b2930904ac0c604a8b8e9e0815a282943e35f87c504ae882244a26650f406f416941a415802e00887f61fc90060318706056892e8bd819e9d9819634f978a04a896e25e85522b68b0221681a201b81c63d98b7e3bb81e632f947e36293e1079e06235a9ef2830851a57c41c747f9eee11e9dc901bc70601b81c67e6a0423d2a029071c5323d98eee80b8cbe4f841a31c181a2071847a70b9c36704872a70c41c76fa9be23869bdd068dc0a7008e1a6ff419f0b4819d065c7f200b905a415941a008815a8bd870615d80c69d98196088821a0b28d4a13685324f895f20d295e1063dc5a1249be904ae8822e2896e2f441074c7a7ee40d8af24ba810698f40974009b2a116402f1f687f61fc80c606385960fc81ce025802e1dd9b5100bc0c61fc802206385960fc87f600b81ce07180960f1812a0689b326c9941a4f58e32381852641c9b3608988a9068c1c603183f20f1812a31f83720799b6618b850e0cd90fe45781a1079c0c604a8c7e1e684826e3862e14386ce0cd90fe460878a0b182ca6af819e2e6898624695da18b86ce1438c7e0cd90fe460878a0b29abe1e38fd2441922643d9196889892e6e68982309a9926ef8d0e83a84420018cbe206412b6c59b0a)) (q (ReplayFast.packedGroup 6 0x6a0360dca016809a9422298c7230a82563339e2249783d64288d367e5415b00683be0e8a0262039d89055c01a36d8745053c7ba7fa41478098656576a001050cc7e18d8ccd04ec01a66c41371a9861503bdbc61248155018c01a01882ae0aea20aa1ea0b606da5fa03b4123352a0a502fc0527f5400b082801a14f812202f813600280c600488ea04e8e0a8088492770400b14d853a14f800904ee01a1249db904dc01a14f812202f820a3838e3a04d853614e800b00280b258e84a104dc0c600488ea811849277840bf14d853a14f800a02c84a202f81a200980b6914820aa15941502fc4a214d853a14f800a02c963a128853a712853e815820a009801282580be0b280da2664123128853614e853e002812204d820a02c81428238e1604ea095050c20a02c8e1a391a0ae04ec01258e4137006853e082a94204d84928a4822104dc53e38c853a3819c4e14d9e420238c7e138849a088838290ca5b1048c01a14f820aa50853614e800a04d84a28a4812104dc53614e853e00284a2827a0820828e228298012068400b082801a0dc840a10183ee16aa94204d800a048a0827149dc68279e4600f898e9b9940e3068c3e914a0fa910a07104dc2221248c2a04e9ba205fa08e04d9c4904ecc2a1248e1a0639bbe01f803e2298739048c492089400b6ec800a3839bb5025c96601a8821009c01e4b2809603180268bc812e04e812215d956206f412303180968bc815a007aa1e282812e04ea3ca08292ca01c941e0489406352834a619a0b104ec01e163412f0078141025c02602580c623f812e8a4409704e806e2ff8c06025801e2e280c60718bd904ec01e05192ca2e38efa31a80b204e41474b28b8e2f59e4a2f6413b00792ca2f5802633e812f0058105025cf3201b4083013a8c500bc7c20c7402b6688486198401f00680c6004801e00b802a020812601482d602599a2121866205d812e1fe8b9a031826208fa55607d412f040a2f6a19412b05a800e05b40df037823d03ac05a20f402b020802e006801e004809603182da00a80ea02c820a04a892a04b937d04ac01a8a7985d03ac13a04a802e006801e004809604980c603a884e3e5a4a63be8c4606980b203180aa506821201888220bea7dd04ec12a09186ba031801a025801e00481be00b812600a890a03a828e21386de2d88b3a1c2814e08b867a84b813a20d956104ec98231a8e9a1b28cfd04ac01a007801202580c603a812a05140eb02580ea006801e00480c604e8147a5981bd04ec02e006802a031a20a09040eb007809600b80ea9a1801e00b8096004801a03182da03a813a02c812e9fb413b00b809600680c6049802a882846104bc58604b958206983b27528e0675340eb416941a01c801a004802a031a20a03a892a1b295829f781a5025c24602080c6227802e0258319020c17a091402f0068012020801e03184de019883e00b4083004801a00784de01980c605e88f500bc6ea00b40337cba026387a03500bc5fe00b832e1bb876d00be47212384727bf401f01b82d200781ce00b401f04e978a00680121fe81ce56f812601b896e257897e25e803234f80620ab8ec68828b522d18f9600792125d69c5e08f81e2a2c82620968266062905e21d8e824988081007d5be018801ea19801a00495be00c806e1fe896e88291be3b18d2225e8d3e031905a90ea42e234941a0058082161a7de5589f5d025c0963008b9a9558929025c0660318096318a7fe051413b01b897e95595bd038c0ae88e4033073802b038812600a8ed600480c6006a5f2668848600ca16a04e81b649d907a0ae80621bfa91284886520a0a33e079826e10488726d1413b006802a3b5a16a0a482c100cc01200680c600a80e297c8486668820205380c6049866205d8b9a06d927641e82ae00c86fea44a122194864e8ee988610486a229e8d7e45092ce9a1818649840e3004801a137802e0b4806d00ac0e201b802a0b4802d00ac0c6038813a064806e2e6802a006a55203180e204e806e2e6801a06d82c1064c0e201b8b9a0318a4e09c802e04e819248e8aaa56f86fe89e427301b8b9a2ee828a836895ea5c8a89064c97a01b402b038806e2e680e209e827201b8012031801a25e896e064827e56f978a049a3d21bf829e89ea2ea2ed998a3719c5e08f82c205387fa2c9802a82d8262a2c975e64a938e17c89de4e7429f004801a71792a909fc27a8f4802d09ec0c604e828a00b413b2d88b4a2d58b3e04e4273038806e2e2827225b921104ec6fa04e427303880c6416890601b8b8a006896209be16a0b081b695441bf09b94f9038c01a004827a06f905201c80c609b95629e1a99a03841bf00680c6004827a09b848666884de13e827e55881be9e1a99a09c427f00680c6004827e09b427b031801a00494fa1378126668827a01c827e0a381be0db95629e1a8650a3cf92213427f2e5956109ec0c6006801253e848666884de13e95629e18b96a6681be09cc6fa21fa43aa1941bf1f081be) (ReplayFast.packedGroup 6 0x1f9b763608092025e94208240930068d82137816a029840e43681a20244057006802a01f9b760269d8a3608056025a02603090da03484de05a840e03f81a223588b1034c01a01f9b7600aa01636080d2042df2e38a8209034c16a14e80b209440c30068096809807e6dd802a7e59d8a8a680a60399e221819fe9029c01a87ca29a00a8d827ab84de05aa2521039e22068a329025c01a8058e1a082409300682fe762407f006802a76280c200f807e7cb8096042a2520349e227e580920bf801a0219d8a00f80a643a410b006a016360a026a508c2aa9740d3006809601f9f2e00a9d8a8949e2203480f31289ead034c37e031803e03c823661d4097006a01601f9f2e025810a69a802a14e9a622318d8204c813ea8082a206e87ca300a2527888086762837e00f87563a4819a800a49a30f88960459f9609380d293b9099045c01a102821a07081a1042c01a762802a8949e220df803e7ab80f20939f9610281cd03cc5169b7910242880860324097006807e7cb9d8a805802a360a026a508c2a31c83b22298cce49790a207181a20259eae1059e220f59f960939835025c1c614e80b2176407f006807e00a85761378096788849e1c491461f440970069d8a0e8a01638a814e1e8407f0318576045940100ac01a7629c3a0429f2e137850a00a9b7600f83a2025a0162638e2a01f85f644b912686b921e2f8a67d01fc01a7cba01638a9c3a0498d8201f824e7e580f27888a02340856e11740f30069f2e8058e2a70e898e36080f2270a4522cd8b5e1c240f3525a73e4e5407f006a01638a898e01f850a032909642890aa487913204a8daa168875e7fa40970069c3a0429f2e00a9b7676283a200f807e13780f208d80ca42690de03e8096059e00230f830903cc01a70e810a7cb802a6dd9d8a0e8803e137931a05980968008c3e0939f9603ca6e678840f3006810a7cb9c3a00a9b76137809680080f28099d8a0e883e605c80b24e841730068e0238988b6007a03d059c01a7cb83a214280fa437912a1648117006814e7cb40fb0068e6649aa0262d0a00100ac0b200a40a306a9f9500bc01a08f402b00680520429f2e70e8d8200aa0162638e2a525a0fa271a452060887208580f900ac01a014810a70e9f2e1429d8a36081660dc81160fa80a20f880327e5802a0548352800886649a402b00684de0499a6269a967a00aa1162e68346621802e7fa94321bf86267dc411700681660dc810a1379f2e70e9d8a3609e22023811632090f64378172025a00201396ad05cc01a7cb926a8008b4200c9a51059c01a014810a7cb9c3a7628166788808e0dd811643d90de05c926a80088ce5e8810105cc01a04284de0498d8259e856e00a4167006810a7cb9d8a360824a80980320e993a1042c01a70e9d8a3609a6269a810a6dd805205a81661289eae375911286b907e05ca016061818a0639e22092a81e06aa0262339f9630aa0020eb90c9062c01a0dc83da062418f006a6b60e0954280941870068ea6171874628a81ca040417302c801a0429b7605984a27ab9c3a375911e48999b6809840e444a1ae360816a0149d8a1778172a0788d613aa00105ccd8215c41670068d820429b7605a857670e9d8a6979a66068822a05983720f6840e7e5a016a509e228098a0214b8d0234399c27ab84962be8f3e3d28892222811a24a9122422a03a80080b20a581fa18c8c5e0d6943105ac01a00481e280f840e173a0260d99419059c01a0429b7670e9d8a20581a280983720f68c2a788816a2438352059416b006837270e9e227628966059c436800410b030801a0719b760069d8a00f9c3a01f8d8207981f608081a20dc810a059817217688563a7816905cc01a13885367fa81867884167006803e01f8986263a0163a9817228e8a36800887a24b818d042c01a0dc9d8a00f9c3a01f9eae042892e0598986263a0163a9896628ea00221e818f30fa3d5059c01a148810e0dc9d8a00f807e059410b0069c3a7ab85220438372762803e01f810a059c18e0599e2242c83de86ba8c6809410b0068986263810a3a9a015080c01a12881527aba8ce261898e8058ea628d41f7006900601f8bbe072931a07d81a212881527ab810e1488dd644690ba05882c60b8a95d07dc1ca4c681f6006837200f8d820939f9610283d6809816a7888c2a215a9269ad41f7006837200f807e36084e202c85aa0939f9610283d6809816a788923e44090a2033887a228a00202589667ab8a32043898606341e70069c3a3608746072931a02c81f607981a107dc01a1d1807e12881527aba8ce261898e547a015079c01a80f8746a87a3ca4b2824e7929f96800840a0f5a026788836619541e3006801210e8745071c01a07141cf06881c700481c30098745055c8d6990821a05541bf0128745069c07e14982caa82923d064c01a4018bde070418f023852ea98418b9ad9e21061e6b60b2910242e812905fc80e12a417750c88a61a0868e9a685a105bc38a02184fe1b9416b))) (q (q (ReplayFast.packedGroup 6 0x4fc40070068032805803600a84be12a9f2e7ab8e2a001a6a670e4007006802a12f9f2e12a9eae13c80328058e2a019803636080066dd800e3ac803a0f39e220c3a24500ee83e054821608c400f6e28029001c01a00a84be7cb84aa7ab84f200ca01638a803694d859a001800e44b9126427830e0339e2222983228094033006804a0109f2e00d8032053938900cc01a00d804200e804a0139b7600c9f2d013c01a17a940100cc02a36083fe0f2a02600c9e2213f89fe195a29a800912601d8c660c98599012c01a010801e201403b00680427cb802a360803a1e680c6207a02600c804a70e804e0228742788404f006801e9308745012cd8200a803a031805a047819e012a36a10ca689012c01a9e780de908403b006802a0108d8200e840200c820900ec01a0139e2200e809a0109f2e0129eae13c8d0e00a805a00d8d821d4a71621e88ce80980328008c26050836224b819d013c01a00a8042012803a02f809a0169f2e00d9a6269a83ce022a80606a8b1608388c27e5970a2b586667fa87021b487ae5b8403b00680420129eae00a805a7cb803670e810e0139e220f3a8061f7887a233a0268008c269af925287c88da00e404f0069c3a7cb9eae13c8d0e00d802a360832a32085668c5937a20783fa8099f963d288e680e404b00a84aa006802a207a02601283fa7e5804e3d2a039013c0ea00a404b23b8029010c01a00a8042126804a6dd83f207881a1012c1c6006802a010a1d27888086126803606883ee0fd9f96809824e01284e214e874a70e9fea44081a64288006032404b126a4ae00685da21581bd010c01a7ab801a00a804207384bd004c01a00d80121d1a03e04480724e94043006802a0119b7600d83ee0fd83c67e5884a788824e02185160ce9102428931a03280d68d3804221ea1ee800404700a83f2011403700d8372014802900dc01a0dc802a7cb80366dd83be056a02612a88f900dc01a00a80667cb804a70e837236080360228102788838e809817e23880f68058692a3c403700a83728a5801a00d9f9609a837200a80660979f2e0128d826989a6a7ab804e809838e788856a559404f00680367e58262733826a0dc802a019825ea1da03a0129c3a6989a6a313880e0818dd6a2d95ee444a00221e863d00dc01a00a9f2e012837236083ba0ed83868099b76788817e326856a00d404b006802a0129b7600683720139f2e014c4be07181a1013c01a0dc83be5cea025012c01a00a83720119f2e04780be013804a809404f0068372016a83e083809a03f8b166989a6a0ee838e7e59e225c2a31a17888629a2404b5ce8029011c1e206884bd00ac01a762802a01580460129b76026801a0dc9a6269aa71680983820eb80a2788404b00683b20e8837e0244047006802a012804e0119e22014814a07f40538c680e1011c01a011804a013802a7cb9fea00687ba0cf9b7602fa31a5f2404f006804a01184de7cb802a138854e1119e227fa87ba0cf9b7602fa31a0069f2e1ee80c6164935a50e912e1d9907e076404b006802a01184de7cb8056012854e7889fea1ee804e6dd87a2389a03e00781ed013c01a02680be0b580528c6823e9a88a06908404b0069d8a00a805601fa002013811e1379f2e6989a6a21186de1d5a23a0a8914662187d224782d678887b605b9b75011c01a02080466dd805600a9d8a01280c603e84a24369eae0c39e2202ba2520b380e2809805e0f585c67e58f5280f806aa77801a7e580c66dd8a1212d824e9f8954d01ac01a047887a228a002259806a210868628f405f00685de852805d012c01a07185da21587460128a1a22640830069d8a0119b7600f805600a84e21509e229b790f643780fa059807f259806a24740470118209017ca1a1d14047006802a0268056011a026103a715011c01a380802a0119f96360816a0159d8a0d9a03e017846a0f69fea7888606047805259e90f625990de020a001017c01a7628c2a00a8d8205a8302436805e17783da788830e03c405f006854214e9e220c39ead011c01a360816a015802a762a922101822a73380460178e02177854214e9e227ab830e55090da895a025017c01a762802aa489cce0118d8205a822a015805e21e88e28098c2a31ca5d9017c4069e74057006802a7628d82805807e6dd809a01580a6030816aa488406025822a733a026a50804630a8c7289590ee4888cce21e889203f805e80040c3006810a80540a70069d8a0299f2e13783a60dda0260399e21029c01a0dc9d8aa488096809838278885429c1864e0a640970069d8aa489cce011816a08a9a6269a8c36055a00230f80529e7820621e819280f8e9e129a03a93281d5015c01a00a9d8a7e580560e783ae0de80937cba0268949e21015c01a00a807e6dd9f960269d8a0159cce011809202580a6a34830a80e8c3e80088d6990805e90a8a76947820e09d40a7006807e6dd802a7629cce01190e642fa8a602f801a22f9ccd025c01a3608095024c01a76280567338046) (ReplayFast.packedGroup 5 0x1fba0f2965400b02c8002009802a00180c6965a41a83c84ca9d68f1e9838949000c0b2009802a0018032031801286fa76e3be800201b8d2224182ea2e6841a0468c56955895e0038061000c032004802600aa76e1ab800601580c6000813a00685d60028006077802600a829600c80c6005804e0039885004c02601580c6004801a01580c600480060098002077802a008801695581b2a19401700180320318b9608e801607a402301580c600480060098002077803200b8b9a2e5801617581ea03680b6008a09500bc0c6009805600480020148006077812604e802a0a5a556013828206c853a9fba452352a09606b9c61004c02601b82d2a194007001812e02c802a0a5803e3e4a596015800601b8b9a031802a0a580b200c8906955803e2d18b5222b82d2012803606d813682d86a202a400702c80560318046001802600a4007010885d000c002004800600e40130048f61000c0020049f69003c02a1138b462e68b523e4a5963e58f9a0a580c6955841a1f28536962800e20c88aea198262027937e5589bc9003cb9a00aa5563e4a596031802e003a7ee02a8121003c0c6015826200380ee4df402f2e6802a9558cfaa198262096a7aa00b4057165817a00c401b0068195014c01a057404f0068709012c01a18e404700682a5010c01a3ef403f006870d00ec01a7654037006870100cc01a0414007122800500ac01e00680c64ff871e01e401312385c1003c01a01e4007006800e001801200a904e40ca03d00ac00600381d2004c00600381f25004007006800e5069fea00180265004007006879a40a800680f400f0068746007801a1d194027fa8007006800680d87ba1ec9f2e7e58e7a00385da177837210284060f583ee8099b767889d8a31f808600fa25630a90da67ca29a1d38339003c01a1ee9f2e001a036138854a151853e70e9e227ab82ca023810e003816242c90ae41fa2265d5a6322fb873e0d0400f006800680d8e7a21a9c3a176853e7ab810e1519e2202384e20688372672816231f90b2809907e08784527e5400700e800600a800e0f18011003c01a7cb800e1419fe9003c01a01180328059f2e38a803a00d802a3608042003404700e800600c802a36088de3ac404300680328058e2a00e803600a93a20f383ca0f483466dd9f9605da02500ec01a00ca016788803a7cb8e2a001802a360941a019828500ec00600e801300481a100ec01a001802a0119b7600ca0160fd8b1a051400f4de9aba)) (q (ReplayFast.packedGroup 1 0x600082ee001400350580ba0b78002072400750080030078006031802600a800202c800a113841a) (ReplayFast.packedGroup 0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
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
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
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
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z800:=zl 15 0 [14,13,11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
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
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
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
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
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
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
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
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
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
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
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
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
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
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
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
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3069:=zu 59 0 [63,51,43] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3163:=zu 61 0 [60,57,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  intro h8 h16 h26 h70 h72 h78 h90 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u17 := (R (R (R (R (zp true [7,25] [16] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)
  have u81 := (R (R (R (R (zp true [7,25] [16] 1 0 (by decide)) u8 8) u26 26) u72 72) u90 90)
  have u33 := (R (R (R (R (zp true [7,25] [32] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90)
  have u97 := (R (R (R (R (zp true [7,25] [32] 0 1 (by decide)) u8 8) u26 26) u72 72) u90 90)
  have u60 := (R (R (R (R (R (zp true [7,25,59] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90) u124 124)
  have u62 := (R (R (R (R (R (zp true [7,25,61] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90) u126 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s38294 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zl 62 1 [60,58,54,46,30] (by decide)) u95 95),(zp false [29,33,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1031,(R (R (R (R (zp true [7,25,31] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),Z1031,Z1031⟩,⟨(R (R Z1674 u80 80) u95 95),(zp true [22,47,55] [] 0 0 (by decide)),(R (R Z1674 u80 80) u95 95),(R (R Z1674 u80 80) u95 95)⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,20,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R Z192 u72 72),(zb 18 4 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1156,(zp true [11,22,31] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1890,(zp true [35,47,55] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2681,(zp false [17,18,53] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zb 42 0 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1293,(R (R (zp true [14,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1293,Z1293⟩,⟨(R Z2075 u8 8),(zp false [23,24] [40] 1 0 (by decide)),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2840,(zp false [18,23,51] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R (R Z905 u17 17) u26 26),(zb 62 4 (by decide)),(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨(R Z1513 u95 95),(zp true [19,31,62] [] 0 0 (by decide)),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,18,20] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [20,53,63] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R u60 (zu 63 0 [59,55,47] (by decide)) 60),(zp false [29,54,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R Z1068 u17 17),(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨(R Z1779 u97 97),(R (R (zp true [25,31,41] [] 0 0 (by decide)) u26 26) u90 90),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨bk113.1.2.2.1.1,(zp false [6,29,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 24 2 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1180,(zp true [11,28,41] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1964,(zp false [3,39] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨(R u62 Z2743 62),(zp false [17,23,39] [] 0 0 (by decide)),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u16 Z576 16),(zb 48 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1378,(zp true [14,28,55] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨Z2102,(zp false [27,57] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨Z2856,(zp false [18,39,54] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R Z962 u17 17),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1574,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1574,Z1574⟩,⟨bk109.2.1.1.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u60 Z3063 60),(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),(R u60 Z3063 60),(R u60 Z3063 60)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 0 4 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk1.2.1.1.2.2.2⟩,⟨Z1104,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z1104,Z1104⟩,⟨Z1840,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u26 26) u90 90),Z1840,Z1840⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z343,(zb 30 3 (by decide)),Z343,Z343⟩,⟨Z1212,(zp true [11,41,47] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z1990,(zp false [17,29] [46] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2787,(zp false [17,29,39] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z617 u80 80),(zb 54 2 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1420 60),(zp true [14,41,62] [] 0 0 (by decide)),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2202,(zp false [29,63] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨Z2877,(zp false [20,27,29] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨Z993,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72),Z993,Z993⟩,⟨Z1591,(zp true [21,26,38] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp false [3,29,63] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨bk45.2.2.2.2.2.2,(zp false [24,39,51] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z141,(zb 9 4 (by decide)),Z141,Z141⟩,⟨Z1134,(zp true [11,14,38] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1870,(zp true [28,37,47] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R u60 Z2646 60),(zp false [9,29,33] [] 0 0 (by decide)),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z455,(zb 37 0 (by decide)),Z455,Z455⟩,⟨Z1238,(zp true [14,21,38] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z2046,(zp false [20,23] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2819,(zp false [17,39,63] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zb 59 3 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R (zp true [19,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk107.1.2.2.1.1,(zp false [3,6,54] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2893,(R (zp false [20,30,39] [] 0 0 (by decide)) u95 95),Z2893,Z2893⟩⟩,⟨⟨Z1009,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u72 72),Z1009,Z1009⟩,⟨(R u16 Z1635 16),(zp true [22,26,28] [] 0 0 (by decide)),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u16 Z2455 16),(zp false [3,53,57] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u62 Z3181 62),(zp false [27,39,51] [] 0 0 (by decide)),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u62 (zu 63 0 [62,61,47] (by decide)) 62),(zp false [29,39,51] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1035,(R (R (R (R (zp true [7,25,41] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),Z1035,Z1035⟩,⟨Z1731,(R (R (zp true [25,26,37] [] 0 0 (by decide)) u26 26) u90 90),Z1731,Z1731⟩,⟨bk113.1.2.1.1.1,(zp false [6,27,29] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 20 2 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1160,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1160,Z1160⟩,⟨bk45.1.2.1.1.2.1,(zp true [38,41,55] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk49.2.1.2.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 42 4 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R (zp true [14,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2080,(R (zp false [23,30] [40] 1 0 (by decide)) u95 95),Z2080,Z2080⟩,⟨Z2844,(R (zp false [18,29,30] [] 0 0 (by decide)) u95 95),Z2844,Z2844⟩⟩,⟨⟨Z922,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u72 72),Z922,Z922⟩,⟨(R Z1518 u95 95),(zp true [19,37,38] [] 0 0 (by decide)),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,18,51] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u60 bk43.2.2.2.1.2.1 60),(zp false [23,27,53] [] 0 0 (by decide)),(R u60 bk43.2.2.2.1.2.1 60),(R u60 bk43.2.2.2.1.2.1 60)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zu 63 1 [62,55,31] (by decide)),(R (zp false [30,33,57] [] 0 0 (by decide)) u95 95),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1083,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),Z1083,Z1083⟩,⟨Z1784,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u26 26) u90 90),Z1784,Z1784⟩,⟨bk113.1.2.2.2.2.1,(zp false [6,51,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 26 5 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1187,(zp true [11,31,37] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨(R u70 Z1973 70),(zp false [9,17] [46] 0 1 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u62 Z2754 62),(zp false [17,23,57] [] 0 0 (by decide)),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z589,(zb 51 0 (by decide)),Z589,Z589⟩,⟨Z1389,(zp true [14,31,38] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [29,39] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2861,(zp false [18,53,57] [] 0 0 (by decide)),Z2861,Z2861⟩⟩,⟨⟨Z971,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),Z971,Z971⟩,⟨Z1578,(zp true [21,22,55] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.1.2.2.1.1,(zp false [3,27,29] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u60 Z3070 60),(zp false [23,33,57] [] 0 0 (by decide)),(R u60 Z3070 60),(R u60 Z3070 60)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(m.conC 11 (by decide)),(zp false [39,53,57] [] 0 0 (by decide)),bk1.2.1.1.1.2.1⟩,⟨Z1113,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),Z1113,Z1113⟩,⟨Z1849,(zp true [26,28,47] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.2.2.1,(zp false [9,20,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z347 u72 72),(zb 33 0 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1222 u8 8),(zp true [14,19,28] [] 0 0 (by decide)),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2017,(zp false [17,39] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨Z2801,(zp false [17,29,57] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zb 55 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u60 Z1431 60),(zp true [19,21,31] [] 0 0 (by decide)),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨bk43.1.2.2.2.2.2,(zp false [53,57] [46] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z2881,(zp false [20,27,51] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨Z997,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72),Z997,Z997⟩,⟨Z1596,(zp true [21,28,37] [] 0 0 (by decide)),Z1596,Z1596⟩,⟨bk109.2.1.2.2.1,(R (zp false [3,30,54] [] 0 0 (by decide)) u95 95),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [27,29,51] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z165,(zb 14 2 (by decide)),Z165,Z165⟩,⟨(R u70 Z1138 70),(zp true [11,14,62] [] 0 0 (by decide)),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1877,(zp true [28,47,62] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2660,(zp false [9,29,54] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 38 0 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1248 u72 72),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2050,(zp false [20,29] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2823,(zp false [17,51,63] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(m.conC 1 (by decide)),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1471,(zp true [19,26,28] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,9,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [20,30,63] [] 0 0 (by decide)) u95 95),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z1019,(R (R (zp true [7,21,62] [] 0 0 (by decide)) u8 8) u72 72),Z1019,Z1019⟩,⟨(R u16 Z1639 16),(zp true [22,28,47] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2483 u80 80),(zp false [6,17,20] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3211,(zp false [27,53,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u60 (zu 63 0 [62,59,31] (by decide)) 60),(zp false [29,39,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1039,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),Z1039,Z1039⟩,⟨(R Z1756 u33 33),(R (R (zp true [25,26,55] [] 0 0 (by decide)) u26 26) u90 90),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨bk49.1.2.2.1.1,(zp false [6,27,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 21 1 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1164,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1164,Z1164⟩,⟨bk109.1.1.2.2.2.2,(zp true [47,55,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 44 4 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1360,(zp true [14,26,31] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2087,(zp false [23,51] [46] 0 1 (by decide)),Z2087,Z2087⟩,⟨Z2848,(zp false [18,29,53] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R u62 Z1534 62),(zp true [19,38,55] [] 0 0 (by decide)),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨bk45.1.2.2.1.1,(zp false [3,20,29] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [23,29,33] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u124 124) u126 126),(R (zp false [30,51,57] [] 0 0 (by decide)) u95 95),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R Z1093 u81 81),(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [25,37,62] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,53,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z321 u8 8),(zb 28 0 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1196 u95 95),(zp true [11,35,38] [] 0 0 (by decide)),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1981,(zp false [9,53] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨Z2772,(R (zp false [17,27,30] [] 0 0 (by decide)) u95 95),Z2772,Z2772⟩⟩,⟨⟨Z605,(zb 51 5 (by decide)),Z605,Z605⟩,⟨Z1400,(zp true [14,35,38] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨Z2175,(zp false [29,53] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2867,(zp false [20,23,39] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R Z984 u81 81),(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1583,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1583,Z1583⟩,⟨bk109.2.1.2.1.1,(zp false [3,27,57] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u60 Z3075 60),(zp false [23,51,63] [] 0 0 (by decide)),(R u60 Z3075 60),(R u60 Z3075 60)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 3 4 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u70 Z1124 70),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1853,(zp true [26,37,47] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,23,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z351 u72 72),(zb 33 4 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R Z1226 u8 8),(zp true [14,19,38] [] 0 0 (by decide)),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2025,(zp false [17,53] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨Z2809,(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),Z2809,Z2809⟩⟩,⟨⟨bk109.1.1.1.1.1,(zb 55 4 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1444,(zp true [19,22,37] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨(R u43 Z2225 43),(zp false [57,63] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2885,(zp false [20,29,33] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨Z1001,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u72 72),Z1001,Z1001⟩,⟨Z1627,(zp true [21,37,55] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,39,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R u62 Z3160 62),(zp false [27,29,63] [] 0 0 (by decide)),(R u62 Z3160 62),(R u62 Z3160 62)⟩⟩⟩,⟨⟨⟨Z176,(zb 17 2 (by decide)),Z176,Z176⟩,⟨Z1148,(zp true [11,19,35] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1882,(zp true [31,37,55] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2670,(zp false [9,53,63] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z486 78),(zb 39 4 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1253 u72 72),(zp true [14,22,38] [] 0 0 (by decide)),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2055,(zp false [20,39] [40] 1 0 (by decide)),Z2055,Z2055⟩,⟨Z2831,(zp false [17,54,63] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z783 16),(zb 61 2 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1490,(zp true [19,28,31] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,17,27] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2946,(zp false [20,39,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z1023,(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),Z1023,Z1023⟩,⟨(R u16 Z1645 16),(zp true [22,31,38] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,17,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3234,(R (zp false [29,30,39] [] 0 0 (by decide)) u95 95),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u62 (R u60 (zu 63 0 [61,59,31] (by decide)) 60) 62),(zp false [29,51,63] [] 0 0 (by decide)),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1063 u17 17),(R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1772,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u26 26) u90 90),Z1772,Z1772⟩,⟨bk49.1.2.2.1.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 23 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1168,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1168,Z1168⟩,⟨Z1944,(zp false [3,23] [46] 0 1 (by decide)),Z1944,Z1944⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,20,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z559,(zb 47 2 (by decide)),Z559,Z559⟩,⟨Z1368,(zp true [14,28,37] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨(R Z2098 u72 72),(R (zp false [27,30] [40] 0 0 (by decide)) u95 95),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2852,(R (zp false [18,30,54] [] 0 0 (by decide)) u95 95),Z2852,Z2852⟩⟩,⟨⟨(R Z957 u17 17),(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u78 Z1553 78),(zp true [19,41,62] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3047 u124 124),(zp false [23,29,54] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 0 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1097,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),Z1097,Z1097⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,17,27] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z326,(zb 29 2 (by decide)),Z326,Z326⟩,⟨(R Z1200 u95 95),(zp true [11,37,55] [] 0 0 (by decide)),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z1986,(zp false [17,23] [46] 0 1 (by decide)),Z1986,Z1986⟩,⟨Z2783,(zp false [17,27,54] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨(R Z613 u80 80),(zb 53 4 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1409 u95 95),(zp true [14,35,62] [] 0 0 (by decide)),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨Z2179,(zp false [29,57] [40] 1 0 (by decide)),Z2179,Z2179⟩,⟨Z2872,(zp false [20,23,57] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨Z989,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),Z989,Z989⟩,⟨Z1587,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1587,Z1587⟩,⟨bk45.2.2.1.1.1,(zp false [3,29,51] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3105,(zp false [24,29,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 6 2 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R u70 Z1129 70),(R (R (zp true [11,14,25] [] 0 0 (by decide)) u26 26) u90 90),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1862,(zp true [26,55,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2628,(zp false [9,23,53] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 35 2 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1231,(zp true [14,19,62] [] 0 0 (by decide)),Z1231,Z1231⟩,⟨Z2038,(zp false [17,63] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨Z2815,(zp false [17,39,51] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(zb 59 0 (by decide)),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (zp true [19,25,26] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk107.2.1.1.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2889,(zp false [20,29,54] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨Z1005,(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u72 72),Z1005,Z1005⟩,⟨(R u16 Z1631 16),(R (R (zp true [22,25,26] [] 0 0 (by decide)) u26 26) u90 90),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,51,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u62 Z3173 62),(R (zp false [27,30,57] [] 0 0 (by decide)) u95 95),(R u62 Z3173 62),(R u62 Z3173 62)⟩⟩⟩,⟨⟨⟨Z187,(zb 18 0 (by decide)),Z187,Z187⟩,⟨Z1152,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1152,Z1152⟩,⟨Z1886,(zp true [31,47,62] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2677,(zp false [17,18,27] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨(R u78 Z503 78),(zb 41 2 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1276 u17 17) u26 26),(zp true [14,22,62] [] 0 0 (by decide)),(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,⟨Z2063,(zp false [20,54] [40] 1 0 (by decide)),Z2063,Z2063⟩,⟨Z2836,(zp false [18,20,51] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),(m.conC 6 (by decide)),(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1500,(zp true [19,28,62] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨(R u60 bk43.2.1.2.2.2.2 60),(zp false [3,17,51] [] 0 0 (by decide)),(R u60 bk43.2.1.2.2.2.2 60),(R u60 bk43.2.1.2.2.2.2 60)⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [20,51,57] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z1027,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u8 8) u72 72),Z1027,Z1027⟩,⟨Z1666,(zp true [22,37,47] [] 0 0 (by decide)),Z1666,Z1666⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,18,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3258,(R (zp false [29,30,57] [] 0 0 (by decide)) u95 95),Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.sepC 63 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1032,(R (R (R (R (zp true [7,25,35] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),Z1032,Z1032⟩,⟨(R (R Z1675 u80 80) u95 95),(zp true [22,47,62] [] 0 0 (by decide)),(R (R Z1675 u80 80) u95 95),(R (R Z1675 u80 80) u95 95)⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,20,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R Z193 u72 72),(zb 18 5 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1157,(zp true [11,22,35] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨bk45.1.1.2.2.1,(zp true [35,47,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 42 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1296,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1296,Z1296⟩,⟨Z2076,(zp false [23,27] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2841,(zp false [18,27,29] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R Z906 u17 17),(zb 62 5 (by decide)),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1514 u95 95),(zp true [19,35,37] [] 0 0 (by decide)),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [23,27,29] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R u60 (zu 63 0 [59,55,31] (by decide)) 60),(zp false [29,54,63] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1070,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),Z1070,Z1070⟩,⟨(R Z1780 u97 97),(R (R (zp true [25,31,55] [] 0 0 (by decide)) u26 26) u90 90),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,29,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 24 3 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1181,(zp true [11,28,47] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨(R Z1965 u6 6),(zp false [3,51] [46] 0 1 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u62 Z2748 62),(zp false [17,23,51] [] 0 0 (by decide)),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u16 Z577 16),(zb 48 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1383,(zp true [14,28,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [29,30] [46] 0 1 (by decide)) u95 95),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2857,(zp false [18,51,53] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨Z967,(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u72 72),Z967,Z967⟩,⟨Z1575,(zp true [21,22,28] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u60 Z3065 60),(R (zp false [23,30,57] [] 0 0 (by decide)) u95 95),(R u60 Z3065 60),(R u60 Z3065 60)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 4 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1106,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),Z1106,Z1106⟩,⟨Z1841,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u26 26) u90 90),Z1841,Z1841⟩,⟨bk49.2.1.1.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨Z344,(m.conC 5 (by decide)),Z344,Z344⟩,⟨Z1214,(zp true [11,41,55] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨Z1996,(zp false [17,29] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨Z2795,(zp false [17,29,51] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(m.conC 3 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1421,(zp true [14,55,62] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨Z2203,(zp false [51,53] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z2878,(R (zp false [20,27,30] [] 0 0 (by decide)) u95 95),Z2878,Z2878⟩⟩,⟨⟨Z994,(R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72),Z994,Z994⟩,⟨Z1592,(zp true [21,26,41] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk109.2.2.1.1.1,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [27,29,30] [] 0 0 (by decide)) u95 95),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨Z161,(zb 11 0 (by decide)),Z161,Z161⟩,⟨(R u70 Z1135 70),(zp true [11,14,41] [] 0 0 (by decide)),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1873,(zp true [28,41,47] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2647,(zp false [9,29,39] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z459,(zb 37 1 (by decide)),Z459,Z459⟩,⟨Z1240,(zp true [14,21,55] [] 0 0 (by decide)),Z1240,Z1240⟩,⟨Z2047,(zp false [20,23] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2820,(zp false [17,51,53] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨Z724,(zb 59 4 (by decide)),Z724,Z724⟩,⟨Z1466,(R (R (zp true [19,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1466,Z1466⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk49.2.2.2.1.1,(R (zp false [20,30,51] [] 0 0 (by decide)) u95 95),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z1016,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u72 72),Z1016,Z1016⟩,⟨Z1636,(zp true [22,26,47] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨Z2456,(zp false [3,53,63] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨(R u62 Z3182 62),(zp false [27,39,53] [] 0 0 (by decide)),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u62 (zu 63 0 [62,61,31] (by decide)) 62),(zp false [29,39,53] [] 0 0 (by decide)),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1036,(R (R (R (R (zp true [7,25,47] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),Z1036,Z1036⟩,⟨Z1742,(R (R (zp true [25,26,38] [] 0 0 (by decide)) u26 26) u90 90),Z1742,Z1742⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(zp false [6,27,33] [] 0 0 (by decide)),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 20 3 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1161,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1161,Z1161⟩,⟨(R Z1913 u33 33),(zp true [38,41,62] [] 0 0 (by decide)),(R Z1913 u33 33),(R Z1913 u33 33)⟩,⟨bk113.2.2.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 44 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R (zp true [14,25,55] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2081,(R (zp false [23,30] [46] 0 1 (by decide)) u95 95),Z2081,Z2081⟩,⟨Z2845,(zp false [18,29,33] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1519,(zp true [19,37,47] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk43.2.2.1.2.2.2,(zp false [23,27,57] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zu 63 1 [62,47,31] (by decide)),(R (zp false [30,39,53] [] 0 0 (by decide)) u95 95),bk65.1.2.1.2.2.1⟩,⟨(R Z1089 u81 81),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.1,(zp false [6,51,57] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zb 27 0 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1190,(zp true [11,31,47] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1975,(zp false [9,20] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨Z2757,(zp false [17,23,63] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z593,(zb 51 1 (by decide)),Z593,Z593⟩,⟨Z1390,(zp true [14,31,41] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [29,51] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2864,(zp false [18,57,63] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨Z979,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),Z979,Z979⟩,⟨Z1579,(zp true [21,22,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u60 Z3071 60),(zp false [23,39,57] [] 0 0 (by decide)),(R u60 Z3071 60),(R u60 Z3071 60)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 3 0 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨(R Z1119 u6 6),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1850,(zp true [26,28,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,20,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R Z348 u72 72),(zb 33 1 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1223,(zp true [14,19,31] [] 0 0 (by decide)),Z1223,Z1223⟩,⟨Z2018,(zp false [17,39] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2806,(zp false [17,29,63] [] 0 0 (by decide)),Z2806,Z2806⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zb 55 2 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u60 Z1432 60),(R (R (zp true [19,22,25] [] 0 0 (by decide)) u26 26) u90 90),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨bk43.2.1.1.1.1,(zp false [53,63] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2882,(zp false [20,27,53] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨Z998,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),Z998,Z998⟩,⟨Z1597,(zp true [21,28,55] [] 0 0 (by decide)),Z1597,Z1597⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,33,39] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨bk109.2.2.1.2.2.1,(zp false [27,29,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 15 0 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u70 Z1140 70),(R (R (zp true [11,19,25] [] 0 0 (by decide)) u26 26) u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1879,(zp true [28,55,62] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2661,(zp false [9,29,63] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨(R Z483 u26 26),(zb 38 2 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1250 u72 72),(zp true [14,22,28] [] 0 0 (by decide)),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2051,(zp false [20,29] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨Z2827,(zp false [17,53,54] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(zb 61 0 (by decide)),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1472,(zp true [19,26,35] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨(R u107 Z2241 107),(zp false [3,17,18] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,33,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z1020,(R (R (R (R (zp true [7,22,25] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),Z1020,Z1020⟩,⟨(R u16 Z1642 16),(zp true [22,28,62] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2484 u80 80),(zp false [6,17,27] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3220,(zp false [27,53,63] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zu 63 0 [62,55,47] (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1040,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),Z1040,Z1040⟩,⟨Z1768,(R (R (zp true [25,26,62] [] 0 0 (by decide)) u26 26) u90 90),Z1768,Z1768⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,27,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 23 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1165,(R (R (zp true [11,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1165,Z1165⟩,⟨bk109.1.1.2.2.2.1,(zp false [20] [40,46] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.2.1.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(m.conC 4 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1361,(zp true [14,26,47] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2089,(zp false [23,53] [40] 1 0 (by decide)),Z2089,Z2089⟩,⟨Z2849,(zp false [18,29,54] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [19,38,62] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [3,20,30] [] 0 0 (by decide)) u95 95),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [23,29,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u124 124) u126 126),(R (zp false [30,53,57] [] 0 0 (by decide)) u95 95),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R Z1094 u81 81),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [25,38,41] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.1,(zp false [6,57,63] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z323 u8 8),(zb 28 1 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1197,(zp true [11,35,41] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨(R u70 Z1982 70),(zp false [17,20] [40] 1 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2773,(zp false [17,27,39] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨Z607,(zb 53 0 (by decide)),Z607,Z607⟩,⟨Z1401,(zp true [14,35,41] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨Z2176,(zp false [29,53] [46] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2868,(zp false [20,23,51] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R Z985 u81 81),(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1584,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1584,Z1584⟩,⟨(R u109 Z2328 109),(R (zp false [3,29,30] [] 0 0 (by decide)) u95 95),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 Z3076 60),(zp false [23,53,57] [] 0 0 (by decide)),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 3 5 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1125,(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72),Z1125,Z1125⟩,⟨Z1856,(zp true [26,37,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [9,23,30] [] 0 0 (by decide)) u95 95),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z406,(zb 33 5 (by decide)),Z406,Z406⟩,⟨(R Z1227 u8 8),(zp true [14,19,41] [] 0 0 (by decide)),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2026,(zp false [17,54] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z2810,(R (zp false [17,30,63] [] 0 0 (by decide)) u95 95),Z2810,Z2810⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zb 56 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1445,(zp true [19,22,38] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk107.1.2.2.2.2.1,(zp false [57,63] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2886,(zp false [20,29,39] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨Z1002,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72),Z1002,Z1002⟩,⟨(R u16 Z1628 16),(zp true [21,41,55] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,39,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u62 Z3163 62),(R (zp false [27,30,51] [] 0 0 (by decide)) u95 95),(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩⟩,⟨⟨⟨Z177,(zb 17 3 (by decide)),Z177,Z177⟩,⟨Z1149,(zp true [11,19,38] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1883,(zp true [31,37,62] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2673,(zp false [9,57,63] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨(R u78 Z492 78),(zb 39 5 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1254,(zp true [14,22,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2057,(zp false [20,39] [46] 0 1 (by decide)),Z2057,Z2057⟩,⟨Z2833,(zp false [17,57,63] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z784 16),(zb 61 3 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1497,(zp true [19,28,35] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨(R u60 bk43.2.1.2.2.1.1 60),(zp false [3,17,29] [] 0 0 (by decide)),(R u60 bk43.2.1.2.2.1.1 60),(R u60 bk43.2.1.2.2.1.1 60)⟩,⟨(R u62 (R u60 Z2947 60) 62),(zp false [20,39,57] [] 0 0 (by decide)),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z1024,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72),Z1024,Z1024⟩,⟨Z1647,(zp true [22,31,41] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk49.1.1.1.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3236,(R (zp false [29,30,51] [] 0 0 (by decide)) u95 95),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u62 (zu 63 0 [61,55,47] (by decide)) 62),(zp false [29,53,54] [] 0 0 (by decide)),Z35⟩,⟨(R Z1064 u17 17),(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1774,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u26 26) u90 90),Z1774,Z1774⟩,⟨bk49.1.2.2.2.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 23 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1175,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1175,Z1175⟩,⟨Z1949,(zp false [3,29] [40] 1 0 (by decide)),Z1949,Z1949⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,23,27] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z565,(zb 47 3 (by decide)),Z565,Z565⟩,⟨Z1369,(zp true [14,28,38] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨(R Z2099 u72 72),(zp false [27,51] [40] 1 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2853,(zp false [18,33,53] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R Z958 u17 17),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u78 Z1559 78),(zp true [19,47,55] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk109.1.2.2.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u60 Z3054 60),(zp false [23,29,57] [] 0 0 (by decide)),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 0 1 (by decide)),(zp false [33,51,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1099,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),Z1099,Z1099⟩,⟨(R Z1833 u97 97),(R (R (zp true [25,41,55] [] 0 0 (by decide)) u26 26) u90 90),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨bk49.2.1.2.1.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨Z340,(zb 30 0 (by decide)),Z340,Z340⟩,⟨Z1201,(zp true [11,37,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R u70 Z1987 70),(zp false [17,27] [46] 0 1 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2784 u126 126),(zp false [17,27,57] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z614 u80 80),(zb 53 5 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1411 u95 95),(zp true [14,37,55] [] 0 0 (by decide)),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2195,(zp false [29,63] [40] 0 0 (by decide)),Z2195,Z2195⟩,⟨Z2873,(zp false [20,23,63] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨Z990,(R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u72 72),Z990,Z990⟩,⟨Z1588,(zp true [21,26,28] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp false [3,29,53] [] 0 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(zp false [24,29,63] [] 0 0 (by decide)),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 6 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1130,(zp true [11,14,31] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1863,(zp true [28,31,35] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R u60 Z2636 60),(zp false [9,27,29] [] 0 0 (by decide)),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 35 3 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1232,(zp true [14,21,22] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨Z2041,(zp false [18,20] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨Z2816,(zp false [17,39,53] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(zb 59 1 (by decide)),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (zp true [19,25,28] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,6,30] [] 0 0 (by decide)) u95 95),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2890,(zp false [20,29,57] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨Z1006,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u72 72),Z1006,Z1006⟩,⟨Z1632,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1632,Z1632⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,51,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R u62 Z3176 62),(R (zp false [27,30,63] [] 0 0 (by decide)) u95 95),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(zb 18 1 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1153,(zp true [11,21,28] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1887,(zp true [31,55,62] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R Z2678 u124 124),(zp false [17,18,29] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z509 u90 90),(zb 41 3 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1278 u17 17) u26 26),(R (R (zp true [14,25,26] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨Z2066,(zp false [20,54] [46] 0 1 (by decide)),Z2066,Z2066⟩,⟨Z2837,(zp false [18,20,53] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨Z883,(zb 62 1 (by decide)),Z883,Z883⟩,⟨Z1501,(zp true [19,31,38] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,17,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [20,51,63] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z1028,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72),Z1028,Z1028⟩,⟨Z1669,(zp true [22,38,41] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨bk49.1.1.2.2.2.2,(zp false [6,20,27] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R Z3260 u95 95),(R (zp false [29,30,63] [] 0 0 (by decide)) u95 95),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R u62 (R u60 (zu 63 0 [62,61,59] (by decide)) 60) 62),(zp false [29,33,57] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z1033,(R (R (R (R (zp true [7,25,37] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),Z1033,Z1033⟩,⟨(R (R Z1676 u80 80) u95 95),(R (R (zp true [25,26,28] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,20,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z194,(zb 20 0 (by decide)),Z194,Z194⟩,⟨Z1158,(zp true [11,22,38] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨bk45.1.1.2.2.2.2,(zp true [37,47,55] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,18,63] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 42 2 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1299,(R (R (zp true [14,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1299,Z1299⟩,⟨Z2077,(zp false [23,29] [40] 1 0 (by decide)),Z2077,Z2077⟩,⟨Z2842,(zp false [18,27,51] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨(R Z1515 u95 95),(zp true [19,35,41] [] 0 0 (by decide)),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨bk107.2.1.2.1.1,(zp false [3,18,29] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z2999,(R (zp false [23,27,30] [] 0 0 (by decide)) u95 95),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R u60 (zu 63 0 [59,47,31] (by decide)) 60),(zp false [29,57,63] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1077,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u72 72),Z1077,Z1077⟩,⟨(R Z1781 u97 97),(R (R (zp true [25,35,38] [] 0 0 (by decide)) u26 26) u90 90),(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨bk113.1.2.1.2.2.2,(zp false [6,39,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 26 0 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1184,(zp true [11,28,55] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨(R Z1967 u6 6),(zp false [6,20] [40] 1 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u62 Z2749 62),(zp false [17,23,53] [] 0 0 (by decide)),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z579,(zb 48 2 (by decide)),Z579,Z579⟩,⟨Z1385,(zp true [14,31,35] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [29,33] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2858,(zp false [18,51,54] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨Z968,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),Z968,Z968⟩,⟨Z1576,(zp true [21,22,31] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk109.2.1.1.1.2,(zp false [3,23,53] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u60 Z3067 60),(R (zp false [23,30,63] [] 0 0 (by decide)) u95 95),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 0 5 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),bk1.2.1.2.1.2.1⟩,⟨Z1108,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u72 72),Z1108,Z1108⟩,⟨Z1843,(zp true [26,28,31] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨bk49.2.1.1.1.1,(zp false [9,20,23] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z345,(zb 31 5 (by decide)),Z345,Z345⟩,⟨Z1216,(zp true [11,41,62] [] 0 0 (by decide)),Z1216,Z1216⟩,⟨Z2002,(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),Z2002,Z2002⟩,⟨Z2796,(zp false [17,29,53] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zb 54 5 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u60 Z1422 60),(R (R (zp true [19,21,25] [] 0 0 (by decide)) u26 26) u90 90),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2204,(zp false [53,57] [40] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2879,(zp false [20,27,33] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨Z995,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),Z995,Z995⟩,⟨Z1593,(zp true [21,26,55] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [3,30,51] [] 0 0 (by decide)) u95 95),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [27,29,33] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 11 5 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1136,(zp true [11,14,47] [] 0 0 (by decide)),Z1136,Z1136⟩,⟨Z1875,(zp true [28,41,55] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u60 Z2648 60),(zp false [9,29,51] [] 0 0 (by decide)),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z463,(zb 37 3 (by decide)),Z463,Z463⟩,⟨Z1242,(zp true [14,21,62] [] 0 0 (by decide)),Z1242,Z1242⟩,⟨Z2048,(zp false [20,24] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2821,(zp false [17,51,54] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R u16 Z732 16),(zb 59 5 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1467,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1467,Z1467⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,9,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2916,(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),Z2916,Z2916⟩⟩,⟨⟨Z1017,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u72 72),Z1017,Z1017⟩,⟨(R u16 Z1637 16),(zp true [22,26,62] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2478,(zp false [3,57,63] [] 0 0 (by decide)),Z2478,Z2478⟩,⟨(R u62 Z3183 62),(zp false [27,51,53] [] 0 0 (by decide)),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u60 (zu 63 0 [62,59,55] (by decide)) 60),(zp false [29,39,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1037,(R (R (R (R (zp true [7,25,55] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),Z1037,Z1037⟩,⟨(R Z1754 u33 33),(R (R (zp true [25,26,41] [] 0 0 (by decide)) u26 26) u90 90),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨Z2522,(zp false [6,27,51] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 20 4 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1162,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1162,Z1162⟩,⟨bk109.1.1.2.1.1,(zp true [41,47,62] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 44 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R (zp true [14,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2083,(zp false [23,33] [46] 0 1 (by decide)),Z2083,Z2083⟩,⟨Z2846,(zp false [18,29,39] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R (R (R (zp true [7,11,25] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R u62 Z1523 62),(zp true [19,37,55] [] 0 0 (by decide)),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,18,54] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [23,27,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zu 63 1 [55,47,31] (by decide)),(R (zp false [30,39,57] [] 0 0 (by decide)) u95 95),bk65.1.2.1.1.2.2⟩,⟨(R Z1090 u81 81),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨bk43.1.1.2.2.1.2,(R (R (zp true [25,35,62] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,53,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z300,(zb 27 1 (by decide)),Z300,Z300⟩,⟨Z1193,(zp true [11,31,55] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R u70 Z1976 70),(zp false [9,23] [46] 0 1 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2763,(zp false [17,24,29] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z594,(zb 51 2 (by decide)),Z594,Z594⟩,⟨Z1394,(zp true [14,31,55] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2155,(zp false [29,51] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2865,(zp false [20,23,27] [] 0 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨Z980,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),Z980,Z980⟩,⟨Z1581,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1581,Z1581⟩,⟨bk109.1.2.1.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u60 Z3073 60),(zp false [23,51,53] [] 0 0 (by decide)),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 3 1 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1122,(R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72),Z1122,Z1122⟩,⟨Z1851,(zp true [26,31,47] [] 0 0 (by decide)),Z1851,Z1851⟩,⟨bk113.2.1.2.1.1,(zp false [9,20,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z349 u72 72),(zb 33 2 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1224 u8 8),(zp true [14,19,35] [] 0 0 (by decide)),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2022,(zp false [17,51] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨Z2807,(R (zp false [17,30,39] [] 0 0 (by decide)) u95 95),Z2807,Z2807⟩⟩,⟨⟨bk109.1.1.1.2.1,(zb 55 3 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u60 Z1433 60),(zp true [19,22,31] [] 0 0 (by decide)),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨bk43.1.2.1.2.2.2,(zp false [53,63] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2883,(zp false [20,27,54] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨Z999,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72),Z999,Z999⟩,⟨Z1625,(zp true [21,35,55] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,33,53] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨bk109.2.2.1.2.1,(zp false [27,29,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 17 0 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u70 Z1141 70),(zp true [11,19,26] [] 0 0 (by decide)),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1880,(zp true [31,35,55] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2666,(zp false [9,51,53] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 38 3 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1251 u72 72),(zp true [14,22,35] [] 0 0 (by decide)),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2052,(R (zp false [20,30] [40] 1 0 (by decide)) u95 95),Z2052,Z2052⟩,⟨Z2828,(zp false [17,53,57] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(zb 61 1 (by decide)),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1477,(zp true [19,26,38] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨Z2242,(zp false [3,17,20] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨bk113.2.2.2.2.1.2,(zp false [20,33,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z1021,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),Z1021,Z1021⟩,⟨Z1643,(zp true [22,31,35] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨(R Z2485 u80 80),(zp false [6,17,29] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3229,(zp false [27,57,63] [] 0 0 (by decide)),Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u62 (R u60 (zu 63 0 [61,59,55] (by decide)) 60) 62),(zp false [29,51,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1041,(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),Z1041,Z1041⟩,⟨Z1769,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u26 26) u90 90),Z1769,Z1769⟩,⟨bk49.1.2.1.2.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u95 95),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 23 1 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1166,(R (R (zp true [11,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1166,Z1166⟩,⟨(R Z1939 u97 97),(zp false [3,17] [46] 0 1 (by decide)),(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,20,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 47 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1362,(zp true [14,26,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2092,(zp false [23,53] [46] 0 1 (by decide)),Z2092,Z2092⟩,⟨Z2850,(zp false [18,29,57] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z936,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),Z936,Z936⟩,⟨Z1547,(zp true [19,41,47] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [23,29,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(R (zl 63 1 [62,59,55,47,31] (by decide)) u124 124),(R (zp false [30,53,63] [] 0 0 (by decide)) u95 95),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1095,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),Z1095,Z1095⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2574,(zp false [9,17,20] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨(R Z324 u8 8),(zb 29 0 (by decide)),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1198 u95 95),(zp true [11,35,55] [] 0 0 (by decide)),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u70 Z1984 70),(zp false [17,20] [46] 0 1 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2781 u126 126),(zp false [17,27,51] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z611,(zb 53 1 (by decide)),Z611,Z611⟩,⟨(R Z1407 u95 95),(zp true [14,35,47] [] 0 0 (by decide)),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨Z2177,(zp false [29,53] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨Z2869,(zp false [20,23,53] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R Z986 u81 81),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1585,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1585,Z1585⟩,⟨Z2329,(zp false [3,29,33] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨(R u60 Z3077 60),(zp false [23,53,63] [] 0 0 (by decide)),(R u60 Z3077 60),(R u60 Z3077 60)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 6 0 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R u70 Z1127 70),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1858,(zp true [26,41,62] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,23,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zb 35 0 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1228,(zp true [14,19,47] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨Z2029,(zp false [17,57] [46] 0 1 (by decide)),Z2029,Z2029⟩,⟨Z2811,(zp false [17,33,39] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zb 56 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1447,(zp true [19,22,55] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,6,17] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2887,(zp false [20,29,51] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨Z1003,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u72 72),Z1003,Z1003⟩,⟨Z1629,(zp true [21,47,55] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,39,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R u62 Z3169 62),(R (zp false [27,30,53] [] 0 0 (by decide)) u95 95),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨Z181,(zb 17 4 (by decide)),Z181,Z181⟩,⟨Z1150,(zp true [11,19,41] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1884,(zp true [31,38,55] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R Z2675 u124 124),(zp false [17,18,20] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 Z496 78),(zb 41 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1267,(zp true [14,22,47] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2060,(zp false [20,51] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨Z2834,(zp false [18,20,27] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z787 16),(zb 61 4 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1498,(zp true [19,28,41] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,17,30] [] 0 0 (by decide)) u95 95),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u62 Z2952 62),(zp false [20,51,53] [] 0 0 (by decide)),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z1025,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),Z1025,Z1025⟩,⟨Z1662,(zp true [22,31,47] [] 0 0 (by decide)),Z1662,Z1662⟩,⟨bk49.1.1.1.2.2.1,(zp false [6,17,54] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3239,(R (zp false [29,30,53] [] 0 0 (by decide)) u95 95),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(R u62 (zu 63 0 [61,55,31] (by decide)) 62),(zp false [29,53,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R Z1065 u17 17),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1775,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u26 26) u90 90),Z1775,Z1775⟩,⟨bk49.1.2.2.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 24 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1177,(zp true [11,26,41] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1955,(zp false [3,29] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨Z2731,(zp false [17,23,29] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z566 16),(zb 47 4 (by decide)),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1371,(zp true [14,28,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R Z2100 u72 72),(zp false [27,53] [40] 1 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2854,(zp false [18,39,51] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨(R Z959 u17 17),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R (R Z1567 u90 90) u126 126),(zp true [19,47,62] [] 0 0 (by decide)),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨bk109.2.1.1.1.1,(zp false [3,20,57] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u60 Z3057 60),(zp false [23,29,63] [] 0 0 (by decide)),(R u60 Z3057 60),(R u60 Z3057 60)⟩⟩⟩,⟨⟨⟨Z88,(m.conC 1 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),Z88⟩,⟨Z1100,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u72 72),Z1100,Z1100⟩,⟨Z1837,(R (R (zp true [25,41,62] [] 0 0 (by decide)) u26 26) u90 90),Z1837,Z1837⟩,⟨bk49.2.1.2.1.1,(zp false [9,17,39] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z341,(zb 30 1 (by decide)),Z341,Z341⟩,⟨Z1205,(zp true [11,38,41] [] 0 0 (by decide)),Z1205,Z1205⟩,⟨(R u70 Z1988 70),(zp false [17,29] [40] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2785 u126 126),(R (zp false [17,29,30] [] 0 0 (by decide)) u95 95),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z615,(zb 54 0 (by decide)),Z615,Z615⟩,⟨(R Z1412 u95 95),(zp true [14,37,62] [] 0 0 (by decide)),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨Z2197,(zp false [29,63] [40] 1 0 (by decide)),Z2197,Z2197⟩,⟨Z2875,(zp false [20,24,29] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨Z991,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72),Z991,Z991⟩,⟨Z1589,(zp true [21,26,35] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk45.2.1.2.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u62 bk45.2.2.2.1.2.2 62),(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),(R u62 bk45.2.2.2.1.2.2 62),(R u62 bk45.2.2.2.1.2.2 62)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 6 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u70 Z1131 70),(zp true [11,14,35] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1866,(zp true [28,31,55] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R u60 Z2642 60),(zp false [9,27,53] [] 0 0 (by decide)),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 35 4 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1234,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1234,Z1234⟩,⟨Z2043,(zp false [18,29] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2817,(zp false [17,39,54] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zb 59 2 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R (zp true [19,25,31] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2891,(zp false [20,29,63] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨Z1007,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u72 72),Z1007,Z1007⟩,⟨(R u16 Z1633 16),(R (R (zp true [22,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,51,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u62 Z3179 62),(zp false [27,33,53] [] 0 0 (by decide)),(R u62 Z3179 62),(R u62 Z3179 62)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(zb 18 2 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1154,(zp true [11,21,47] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1888,(zp true [35,37,47] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2679 u124 124),(zp false [17,18,39] [] 0 0 (by decide)),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z512,(zb 41 4 (by decide)),Z512,Z512⟩,⟨(R (R Z1279 u17 17) u26 26),(R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨(R Z2072 u8 8),(zp false [20,57] [40] 1 0 (by decide)),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2838,(zp false [18,20,57] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨Z895,(zb 62 2 (by decide)),Z895,Z895⟩,⟨Z1509,(zp true [19,31,47] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u60 bk43.2.1.1.2.2.2 60),(zp false [3,17,54] [] 0 0 (by decide)),(R u60 bk43.2.1.1.2.2.2 60),(R u60 bk43.2.1.1.2.2.2 60)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [20,53,54] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z1029,(R (R (R (R (zp true [7,25,26] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),Z1029,Z1029⟩,⟨(R (R Z1672 u80 80) u95 95),(zp true [22,41,55] [] 0 0 (by decide)),(R (R Z1672 u80 80) u95 95),(R (R Z1672 u80 80) u95 95)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(zp false [6,20,29] [] 0 0 (by decide)),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨(R Z3261 u95 95),(zp false [29,33,39] [] 0 0 (by decide)),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u62 (zu 63 0 [62,61,55] (by decide)) 62),(zp false [29,33,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1034,(R (R (R (R (zp true [7,25,38] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),Z1034,Z1034⟩,⟨(R Z1677 u80 80),(R (R (zp true [25,26,35] [] 0 0 (by decide)) u26 26) u90 90),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨bk113.1.1.2.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 20 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1159,(zp true [11,22,41] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨bk45.1.1.2.2.2.1,(zp true [37,47,62] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk49.2.2.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 42 3 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R (zp true [14,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2078,(zp false [23,29] [46] 0 1 (by decide)),Z2078,Z2078⟩,⟨Z2843,(zp false [18,27,53] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨(R Z1516 u95 95),(zp true [19,35,62] [] 0 0 (by decide)),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u60 bk43.2.2.2.2.1.2 60),(zp false [23,27,33] [] 0 0 (by decide)),(R u60 bk43.2.2.2.2.1.2 60),(R u60 bk43.2.2.2.2.1.2 60)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zu 63 1 [62,55,47] (by decide)),(R (zp false [30,33,53] [] 0 0 (by decide)) u95 95),bk1.1.2.1.1.2.1⟩,⟨Z1082,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72),Z1082,Z1082⟩,⟨(R Z1782 u97 97),(R (R (zp true [25,35,41] [] 0 0 (by decide)) u26 26) u90 90),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨bk113.1.2.1.2.2.1,(zp false [6,39,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 26 4 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1186,(zp true [11,31,35] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨(R Z1969 u6 6),(zp false [6,29] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2750,(zp false [17,23,54] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R u16 Z582 16),(zb 48 5 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1388,(zp true [14,31,37] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [29,33] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2859,(zp false [18,53,54] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z970,(R (R (R (R (zp true [7,14,25] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),Z970,Z970⟩,⟨Z1577,(zp true [21,22,47] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u60 Z3069 60),(zp false [23,33,51] [] 0 0 (by decide)),(R u60 Z3069 60),(R u60 Z3069 60)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 5 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1110,(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72),Z1110,Z1110⟩,⟨Z1847,(zp true [26,28,41] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,20,27] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z346,(m.conC 11 (by decide)),Z346,Z346⟩,⟨Z1219,(zp true [14,19,26] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨Z2006,(zp false [17,33] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨Z2797,(zp false [17,29,54] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zb 55 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u60 Z1423 60),(zp true [19,21,28] [] 0 0 (by decide)),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2206,(zp false [53,57] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z2880,(zp false [20,27,39] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨Z996,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),Z996,Z996⟩,⟨Z1594,(zp true [21,28,31] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [3,30,53] [] 0 0 (by decide)) u95 95),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨bk109.2.2.2.2.2.1,(zp false [27,29,39] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 14 0 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u70 Z1137 70),(zp true [11,14,55] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1876,(zp true [28,47,55] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2651,(zp false [9,29,53] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z474,(zb 37 4 (by decide)),Z474,Z474⟩,⟨Z1245,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1245,Z1245⟩,⟨Z2049,(zp false [20,27] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨Z2822,(zp false [17,51,57] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨Z750,(m.conC 0 (by decide)),Z750,Z750⟩,⟨Z1468,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1468,Z1468⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [20,30,57] [] 0 0 (by decide)) u95 95),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z1018,(R (R (zp true [7,21,55] [] 0 0 (by decide)) u8 8) u72 72),Z1018,Z1018⟩,⟨Z1638,(zp true [22,28,35] [] 0 0 (by decide)),Z1638,Z1638⟩,⟨Z2482,(zp false [6,9,29] [] 0 0 (by decide)),Z2482,Z2482⟩,⟨(R u62 Z3184 62),(zp false [27,51,57] [] 0 0 (by decide)),(R u62 Z3184 62),(R u62 Z3184 62)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u60 (zu 63 0 [62,59,47] (by decide)) 60),(zp false [29,39,57] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1038,(R (R (R (R (zp true [7,25,62] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),Z1038,Z1038⟩,⟨(R Z1755 u33 33),(R (R (zp true [25,26,47] [] 0 0 (by decide)) u26 26) u90 90),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨bk49.1.2.1.2.2.2,(zp false [6,27,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 20 5 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1163,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1163,Z1163⟩,⟨bk109.1.1.2.2.1,(zp true [41,55,62] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 44 2 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1306 u81 81),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2086,(zp false [23,39] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨Z2847,(zp false [18,29,51] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R Z932 u81 81),(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u62 Z1528 62),(zp true [19,37,62] [] 0 0 (by decide)),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨bk45.2.1.1.1.1,(zp false [3,20,27] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk107.2.2.2.1.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u95 95),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u124 124) u126 126),(R (zp false [30,51,53] [] 0 0 (by decide)) u95 95),bk65.1.2.1.2.1.1⟩,⟨(R Z1091 u81 81),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨bk43.1.1.2.2.1.1,(R (R (zp true [25,37,38] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.1,(zp false [6,53,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z320,(zb 27 3 (by decide)),Z320,Z320⟩,⟨(R Z1195 u95 95),(zp true [11,35,37] [] 0 0 (by decide)),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u70 Z1979 70),(zp false [9,53] [40] 1 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2764,(zp false [17,27,29] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z599,(zb 51 4 (by decide)),Z599,Z599⟩,⟨Z1395,(zp true [14,31,62] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨Z2169,(zp false [29,53] [40] 0 0 (by decide)),Z2169,Z2169⟩,⟨Z2866,(zp false [20,23,29] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨(R Z983 u81 81),(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1582,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1582,Z1582⟩,⟨bk109.1.2.1.1.2,(zp false [3,27,53] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u60 Z3074 60),(zp false [23,51,57] [] 0 0 (by decide)),(R u60 Z3074 60),(R u60 Z3074 60)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 3 2 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1123,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),Z1123,Z1123⟩,⟨Z1852,(zp true [26,35,62] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨bk113.2.1.1.2.1,(zp false [9,23,27] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z350 u72 72),(zb 33 3 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1225 u8 8),(zp true [14,19,37] [] 0 0 (by decide)),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2023,(zp false [17,53] [40] 1 0 (by decide)),Z2023,Z2023⟩,⟨Z2808,(R (zp false [17,30,51] [] 0 0 (by decide)) u95 95),Z2808,Z2808⟩⟩,⟨⟨bk109.1.1.1.1.2,(m.conC 9 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1434 u26 26),(zp true [19,22,35] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk43.2.1.1.2.1.2,(zp false [57,63] [40] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2884,(R (zp false [20,29,30] [] 0 0 (by decide)) u95 95),Z2884,Z2884⟩⟩,⟨⟨Z1000,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),Z1000,Z1000⟩,⟨Z1626,(zp true [21,37,47] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,39,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R Z3153 u126 126),(zp false [27,29,57] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z175,(zb 17 1 (by decide)),Z175,Z175⟩,⟨Z1143,(zp true [11,19,31] [] 0 0 (by decide)),Z1143,Z1143⟩,⟨Z1881,(zp true [31,37,47] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2667,(zp false [9,53,57] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zb 39 2 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1252 u72 72),(zp true [14,22,37] [] 0 0 (by decide)),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2054,(zp false [20,33] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨Z2830,(zp false [17,53,63] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R Z776 u95 95),(m.conC 7 (by decide)),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1483,(zp true [19,26,41] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,39,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z1022,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),Z1022,Z1022⟩,⟨(R u16 Z1644 16),(zp true [22,31,37] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R Z2486 u80 80),(zp false [6,17,39] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3232,(R (zp false [29,30,33] [] 0 0 (by decide)) u95 95),Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R u62 (R u60 (zu 63 0 [61,59,47] (by decide)) 60) 62),(zp false [29,51,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1044,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),Z1044,Z1044⟩,⟨Z1771,(R (R (zp true [25,28,41] [] 0 0 (by decide)) u26 26) u90 90),Z1771,Z1771⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 23 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1167,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1167,Z1167⟩,⟨Z1943,(zp false [3,20] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 47 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1365,(zp true [14,28,35] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R Z2097 u72 72),(zp false [23,57] [46] 0 1 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2851,(zp false [18,29,63] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨Z941,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),Z941,Z941⟩,⟨(R u78 Z1548 78),(zp true [19,41,55] [] 0 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2312 45),(zp false [3,20,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk107.2.2.1.2.2.1,(zp false [23,29,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u124 124) u126 126),(R (zp false [30,57,63] [] 0 0 (by decide)) u95 95),bk65.1.2.2.1.2.2⟩,⟨Z1096,(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),Z1096,Z1096⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [25,38,62] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2575,(zp false [9,17,23] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R Z325 u8 8),(zb 29 1 (by decide)),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1199 u95 95),(zp true [11,37,47] [] 0 0 (by decide)),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u70 Z1985 70),(zp false [17,23] [40] 1 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2782 u126 126),(zp false [17,27,53] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z612 u80 80),(zb 53 2 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1408 u95 95),(zp true [14,35,55] [] 0 0 (by decide)),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2178,(zp false [29,54] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2870,(zp false [20,23,54] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R Z988 u81 81),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1586,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1586,Z1586⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u60 Z3078 60),(zp false [23,57,63] [] 0 0 (by decide)),(R u60 Z3078 60),(R u60 Z3078 60)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 6 1 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1128,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u8 8) u72 72),Z1128,Z1128⟩,⟨Z1859,(zp true [26,47,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2626,(zp false [9,23,51] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 35 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1229,(zp true [14,19,55] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z2032,(zp false [17,63] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2812,(zp false [17,33,51] [] 0 0 (by decide)),Z2812,Z2812⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(m.conC 2 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1456,(zp true [19,22,62] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,6,20] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2888,(zp false [20,29,53] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨Z1004,(R (R (R (R (zp true [7,21,25] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),Z1004,Z1004⟩,⟨Z1630,(zp true [21,55,62] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,39,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R u62 Z3171 62),(R (zp false [27,30,54] [] 0 0 (by decide)) u95 95),(R u62 Z3171 62),(R u62 Z3171 62)⟩⟩⟩,⟨⟨⟨Z182,(zb 17 5 (by decide)),Z182,Z182⟩,⟨Z1151,(zp true [11,21,22] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1885,(zp true [31,47,55] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R Z2676 u124 124),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u78 Z498 78),(zb 41 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1275 u17 17) u26 26),(zp true [14,22,55] [] 0 0 (by decide)),(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,⟨Z2061,(zp false [20,53] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨Z2835,(zp false [18,20,29] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z796 16),(zb 62 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1499,(zp true [19,28,47] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u62 (R u60 Z2958 60) 62),(zp false [20,51,54] [] 0 0 (by decide)),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z1026,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),Z1026,Z1026⟩,⟨Z1664,(zp true [22,31,55] [] 0 0 (by decide)),Z1664,Z1664⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3242,(R (zp false [29,30,54] [] 0 0 (by decide)) u95 95),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(R u62 (zu 63 0 [61,47,31] (by decide)) 62),(zp false [29,53,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R Z1067 u17 17),(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨(R Z1778 u97 97),(R (R (zp true [25,31,37] [] 0 0 (by decide)) u26 26) u90 90),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 24 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1178,(zp true [11,26,47] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1960,(zp false [3,39] [40] 1 0 (by decide)),Z1960,Z1960⟩,⟨Z2734,(R (zp false [17,23,30] [] 0 0 (by decide)) u95 95),Z2734,Z2734⟩⟩,⟨⟨Z568,(m.conC 10 (by decide)),Z568,Z568⟩,⟨Z1377,(zp true [14,28,47] [] 0 0 (by decide)),Z1377,Z1377⟩,⟨(R Z2101 u72 72),(zp false [27,54] [40] 1 0 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2855,(zp false [18,39,53] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨(R Z960 u17 17),(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1573,(zp true [19,55,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.1.2.2.1.2,(zp false [3,23,29] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u60 Z3061 60),(R (zp false [23,30,33] [] 0 0 (by decide)) u95 95),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 2 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1102,(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),Z1102,Z1102⟩,⟨Z1838,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u26 26) u90 90),Z1838,Z1838⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,17,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z342,(zb 30 2 (by decide)),Z342,Z342⟩,⟨Z1208,(zp true [11,38,55] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨(R u70 Z1989 70),(zp false [17,29] [40] 1 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2786 u126 126),(zp false [17,29,33] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z616 u80 80),(zb 54 1 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1413,(zp true [14,41,55] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨Z2201,(zp false [29,63] [46] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2876,(zp false [20,24,53] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨Z992,(R (R (R (R (zp true [7,19,25] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),Z992,Z992⟩,⟨Z1590,(zp true [21,26,37] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [3,29,57] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (zp false [24,30,54] [] 0 0 (by decide)) u95 95),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩⟩,⟨⟨⟨Z139,(zb 9 3 (by decide)),Z139,Z139⟩,⟨(R u70 Z1133 70),(zp true [11,14,37] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1869,(zp true [28,35,38] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R u60 Z2645 60),(R (zp false [9,29,30] [] 0 0 (by decide)) u95 95),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 36 5 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1236,(zp true [14,21,31] [] 0 0 (by decide)),Z1236,Z1236⟩,⟨Z2044,(zp false [18,29] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨Z2818,(zp false [17,39,57] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(m.conC 8 (by decide)),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R Z1464 u124 124),(R (R (zp true [19,25,35] [] 0 0 (by decide)) u26 26) u90 90),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,6,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2892,(R (zp false [20,30,33] [] 0 0 (by decide)) u95 95),Z2892,Z2892⟩⟩,⟨⟨Z1008,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u72 72),Z1008,Z1008⟩,⟨Z1634,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1634,Z1634⟩,⟨Z2435,(zp false [3,53,54] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨(R u62 Z3180 62),(zp false [27,33,57] [] 0 0 (by decide)),(R u62 Z3180 62),(R u62 Z3180 62)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(zb 18 3 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1155,(zp true [11,21,55] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1889,(zp true [35,37,55] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R Z2680 u124 124),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 41 5 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1292,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1292,Z1292⟩,⟨(R Z2074 u8 8),(zp false [20,63] [40] 1 0 (by decide)),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2839,(zp false [18,23,29] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R (R Z904 u17 17) u26 26),(zb 62 3 (by decide)),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨Z1510,(zp true [19,31,55] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R u60 bk43.2.2.1.1.1 60),(zp false [3,17,63] [] 0 0 (by decide)),(R u60 bk43.2.2.1.1.1 60),(R u60 bk43.2.2.1.1.1 60)⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [20,53,57] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z1030,(R (R (R (R (zp true [7,25,28] [] 0 0 (by decide)) u8 8) u26 26) u72 72) u90 90),Z1030,Z1030⟩,⟨(R Z1673 u95 95),(zp true [22,41,62] [] 0 0 (by decide)),(R Z1673 u95 95),(R Z1673 u95 95)⟩,⟨bk113.1.1.1.2.1,(zp false [6,20,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R Z3262 u95 95),(zp false [29,33,51] [] 0 0 (by decide)),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
