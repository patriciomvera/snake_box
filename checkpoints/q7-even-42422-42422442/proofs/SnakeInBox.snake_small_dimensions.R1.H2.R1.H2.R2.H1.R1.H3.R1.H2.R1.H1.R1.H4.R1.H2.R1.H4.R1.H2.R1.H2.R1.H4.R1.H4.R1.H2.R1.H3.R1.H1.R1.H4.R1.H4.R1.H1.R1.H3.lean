import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s28151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 57349) (lf 57349)) (node (lf 10847144904496058220550) (lf 113259361976384) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928551661581) (lf 1117002666804314176) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807456308923179341512744) (lf 6272631653468280750094) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 92919001325703) (lf 3228009) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315218445) (lf 9371846792941266337816) (lf 7315218445) (lf 7315218445)) (node (lf 132505178546321) (lf 1004392886252634124) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192058063) (lf 1044931881311469616) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 114910844559501) (lf 927831144039825438) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104703966975552176150) (lf 9371864810638310735902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564368537) (lf 140751649767472) (lf 14564368537) (lf 14564368537)) (node (lf 8523800691) (lf 7674701308757696561188) (lf 8523800691) (lf 8523800691))) (node (node (lf 6789122479188201341064) (lf 1117009268907638868) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 55531042054213) (lf 954863182198341686) (lf 55531042054213) (lf 55531042054213)) (node (lf 9445746397716005126304) (lf 9002947931467330224136) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304358969585))) (node (node (node (lf 1597579) (lf 3522881) (lf 1597579) (lf 1597579)) (node (lf 31339370061863) (lf 1117005966950203470) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306960629901) (lf 1117009263874179136) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150666052579048063176) (lf 936836693356052500) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7379454317793767399556) (lf 3195253) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11476983951) (lf 1143997876692549656) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726248130400632900) (lf 1004407180038225934) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 1098979474886524984) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 7822239234749645635624) (lf 1515577) (lf 1515577)) (node (lf 1007643) (lf 140753327874156) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466033208) (lf 6789194546121779052586) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1269901) (lf 900803498022076440) (lf 1269901) (lf 1269901)) (node (lf 13893181639) (lf 1116992771468492854) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 936836692819181580) (lf 1990891) (lf 1990891)) (lf 3293443))) (node (node (node (lf 11074084997) (lf 3490125) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 711652312329994264) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125297806) (lf 1117002667073142856) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943787) (lf 936838893184614436) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940485) (lf 3416479) (lf 9731940485) (lf 9731940485)) (node (lf 11879653521) (lf 819742001921966110) (lf 11879653521) (lf 11879653521)) (node (lf 581655) (lf 122607895838776) (lf 581655) (lf 581655)) (node (lf 141303419314385) (lf 1062977066146562152) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268876933) (lf 14228676692) (lf 10268876933) (lf 10268876933)) (node (lf 136901614297257) (lf 918826688061112360) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389402717) (lf 882793497022201864) (lf 8389402717) (lf 8389402717)) (node (lf 9187586568371679461560) (lf 8707691961886615994416) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8191210140627843104918) (lf 11275468840) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485861384) (lf 136352864600136) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6778560549) (lf 6494019602851450667020) (lf 6778560549) (lf 6778560549)) (lf 3178773))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 128105521225897) (lf 136349643374616) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912858317001) (lf 1144027563506499662) (lf 114912858317001) (lf 114912858317001)) (node (lf 131957302051044) (lf 140748629737510) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 113810124972175) (lf 10939924544) (lf 113810124972175) (lf 113810124972175)) (node (lf 2007219) (lf 1080950779504230430) (lf 2007219) (lf 2007219)) (node (lf 2023575) (lf 140752454975524) (lf 2023575) (lf 2023575)) (node (lf 68727597867093) (lf 6789167521225479897124) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671546503) (lf 109964249595968) (lf 10671546503) (lf 10671546503)) (node (lf 139650796011678) (lf 9150666016837537234984) (lf 139650796011678) (lf 139650796011678)) (node (lf 2089183) (lf 8781397851398063046664) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902398014) (lf 8707908139066776682552) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 319523) (lf 1080963975791640630) (lf 319523) (lf 319523)) (node (lf 7969930299079227113608) (lf 136353669906516) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 8707718963693170966540) (lf 16040927463) (lf 16040927463)) (lf 3522847)))) (node (node (node (node (lf 548883) (lf 3309875) (lf 548883) (lf 548883)) (node (lf 15503532199) (lf 136349106503744) (lf 15503532199) (lf 15503532199)) (node (lf 100344827939107644646129676) (lf 954875276826345536) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803303) (lf 8560036925811680657422) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 110510650499205) (lf 3195245) (lf 110510650499205) (lf 110510650499205)) (node (lf 7315169293) (lf 9150503878454858579992) (lf 7315169293) (lf 7315169293)) (node (lf 8855378520966094717072) (lf 950363984375562252) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194319) (lf 828760198708920370) (lf 16175194319) (lf 16175194319))) (node (node (lf 114910844690577) (lf 1008913529518686238) (lf 114910844690577) (lf 114910844690577)) (node (lf 135802505339063) (lf 8265096195010743402526) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885001) (lf 1004410481391730744) (lf 16711885001) (lf 16711885001)) (node (lf 17114800375) (lf 8707908128071660404772) (lf 17114800375) (lf 17114800375))) (node (node (lf 7969822190145161576584) (lf 1144037463741677664) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 117111747322053) (lf 9150485880549023481910) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 8559928838321111941132) (lf 942183) (lf 942183)) (lf 141304291852528))) (node (node (node (lf 872488965) (lf 3227973) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 1117024658647875696) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132620) (lf 1117024657037197376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579047833768) (lf 140748226986004) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 16040386703) (lf 7379454321087469649950) (lf 16040386703) (lf 16040386703)) (node (lf 134704470204565) (lf 122606285127700) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488242360368) (lf 1062953976402378814) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10182981044251920580612) (lf 1080963977066709046) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772715033) (lf 9371765736944066543656) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056413) (lf 7674476113383164837896) (lf 2056413) (lf 2056413)) (node (lf 141303956300009) (lf 9002803834970951778346) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1810593) (lf 1116976280136253464) (lf 1810593) (lf 1810593)) (node (lf 1646665) (lf 13825065024) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 140748226920460) (lf 1990819) (lf 1990819)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3457359) (lf 13221601413) (lf 13221601413)) (node (lf 101716705222823) (lf 756688308603781144) (lf 101716705222823) (lf 101716705222823)) (node (lf 44535523156041) (lf 9150539935839179931724) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930667) (lf 1098968479770247204) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 131953274978448) (lf 113260301500446) (lf 131953274978448) (lf 131953274978448)) (node (lf 1827033) (lf 129757338665068) (lf 1827033) (lf 1827033)) (node (lf 9445818464107210014928) (lf 1099008062188847212) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1745045) (lf 15033983072) (lf 1745045) (lf 1745045)) (node (lf 16711622809) (lf 92367298756648) (lf 16711622809) (lf 16711622809)) (node (lf 15101305045) (lf 1071944681372106760) (lf 15101305045) (lf 15101305045)) (node (lf 8523849851) (lf 8781505959779352690736) (lf 8523849851) (lf 8523849851))) (node (node (lf 10805829785) (lf 927833891879370792) (lf 10805829785) (lf 10805829785)) (node (lf 114912455614601) (lf 123158993305676) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241445) (lf 8707628891700623392780) (lf 15638241445) (lf 15638241445)) (lf 3293461))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560118009301034123428) (lf 918817891968090136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 123709085573321) (lf 1117009264142909524) (lf 123709085573321) (lf 123709085573321)) (node (lf 131957302001868) (lf 882798996190953514) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 10671480967) (lf 13087473688) (lf 10671480967) (lf 10671480967)) (node (lf 2007225) (lf 7527172388865490616350) (lf 2007225) (lf 2007225)) (node (lf 5973385289) (lf 140752454991910) (lf 5973385289) (lf 5973385289)) (node (lf 13724936103172250566740) (lf 8781415881189735350308) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1253401) (lf 116561319460928) (lf 1253401) (lf 1253401)) (node (lf 175926223028280) (lf 12214337590) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 7674638242969750470664) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358985967) (lf 8707746012778725933118) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1368227) (lf 1179712) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443753096) (lf 136354475212896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 1153051256375050252) (lf 16577781927) (lf 16577781927)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 954873081829687368) (lf 15503646887) (lf 15503646887)) (node (lf 112713566560397) (lf 112158508154944) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803301) (lf 8707908115977032499214) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 110511187435657) (lf 3342703) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040468651) (lf 8855392002071987912728) (lf 16040468651) (lf 16040468651)) (node (lf 942163) (lf 1044957718492545036) (lf 942163) (lf 942163)) (node (lf 17114718439) (lf 1062947379332612146) (lf 17114718439) (lf 17114718439))) (node (node (lf 7674638256168252850316) (lf 89620801880094) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 100617327796375) (lf 9371900839435329765406) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 1062972119954849848) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 1153051257985663012) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080595979) (lf 1144046257687216240) (lf 2080595979) (lf 2080595979)) (node (lf 117111747289221) (lf 918834387863830582) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 7231790286609372577804) (lf 1925349) (lf 1925349)) (lf 141303889133792))) (node (node (node (lf 1409392645) (lf 3408201) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 1144050654458658936) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197523471) (lf 139646433460288) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315742763) (lf 8707691946493453205524) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731369614) (lf 9150341752166807830558) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 9002984002601856041108) (lf 122606553661476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 1044942876427747396) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1243039678253408260) (lf 548928) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 66524816023593) (lf 113260972589096) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056403) (lf 7674512142180183867400) (lf 2056403) (lf 2056403)) (node (lf 141303956283577) (lf 8707691958588081111082) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1302559) (lf 10604380190) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 16643981376) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 6789140486433576091660) (lf 7852597349) (lf 7852597349)) (lf 3260681))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402121) (lf 819738703387082776) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843434569) (lf 1080976069077368908) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194637) (lf 801732003874881574) (lf 7584194637) (lf 7584194637))) (node (node (lf 1216014782356905990) (lf 3441023) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1378164161560985618) (lf 136350046027806) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1728711) (lf 950356289404665892) (lf 1728711) (lf 1728711)) (node (lf 16846332147) (lf 140753864228980) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691192343) (lf 16107724912) (lf 3691192343) (lf 3691192343)) (node (lf 35738356211743) (lf 8855355982071061905448) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810645) (lf 6493992579054663139336) (lf 1810645) (lf 1810645)) (node (lf 139654823035114) (lf 8707908134668730171440) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 123705863954585) (lf 92368641425448) (lf 123705863954585) (lf 123705863954585)) (node (lf 128107668906181) (lf 139651667968076) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 7231916387398939181068) (lf 16443547845) (lf 16443547845)) (lf 3424537))) (node (node (node (lf 9740061028098481635332) (lf 3490145) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560118009301034107016) (lf 1080947480969347096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 132505178595473) (lf 1144046255204171888) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826572574799) (lf 1071950180540858410) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97316511015053) (lf 1080947480969371672) (lf 97316511015053) (lf 97316511015053)) (node (lf 2007189) (lf 9150485867354883948574) (lf 2007189) (lf 2007189)) (node (lf 8120967257) (lf 1004403883784994864) (lf 8120967257) (lf 8120967257)) (node (lf 16712114389) (lf 8560081973902582349860) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330573011789929414664) (lf 131954482479168) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1597507) (lf 116560447045686) (lf 1597507) (lf 1597507)) (node (lf 141302345474257) (lf 7674674271766769500168) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358887615) (lf 1153051260938453072) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6778331173) (lf 14228258900) (lf 6778331173) (lf 6778331173)) (node (lf 15772262603) (lf 16107143280) (lf 15772262603) (lf 15772262603)) (node (lf 66527500755017) (lf 747685508603494414) (lf 66527500755017) (lf 66527500755017)) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 1144024266179592264) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301325) (lf 1117005965339246656) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905372803273) (lf 792721505279934484) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819243151) (lf 9150666008041444212760) (lf 12819243151) (lf 12819243151)) (node (lf 1990867) (lf 122606285078542) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 882806692772347960) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 1144021519011135528) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 1116979577328959518) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007699) (lf 1099000917779185732) (lf 1007699) (lf 1007699)) (node (lf 2039929) (lf 8707691956389057855526) (lf 2039929) (lf 2039929))) (node (node (lf 10671579283) (lf 756688309945958424) (lf 10671579283) (lf 10671579283)) (node (lf 8412670170696942895236) (lf 9150539923744552026166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 792721504743063564) (lf 1925351) (lf 1925351)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 3375437) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 86871619387416) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405666967755) (lf 8855392028460266979400) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906726091) (lf 801730904363253796) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 4362477609) (lf 7379517371482252951582) (lf 4362477609) (lf 4362477609)) (node (lf 729111) (lf 116010289201200) (lf 729111) (lf 729111)) (node (lf 141303419347177) (lf 1044949473497514064) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295408787) (lf 13691543628) (lf 14295408787) (lf 14295408787)) (node (lf 12416639145) (lf 136350717116456) (lf 12416639145) (lf 12416639145)) (node (lf 2056347) (lf 792721504474628104) (lf 2056347) (lf 2056347)) (node (lf 136904835801273) (lf 8781695107665167712298) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10551960982613777367054) (lf 1080950781652107294) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135754527527676485877828) (lf 113263120072776) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 8560027917512914272268) (lf 7315693637) (lf 7315693637)) (lf 3244301))) (node (node (node (lf 2617368583) (lf 3490133) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 113259898847256) (lf 101716168319113) (lf 101716168319113)) (node (lf 62128917192781) (lf 9150666037728258162766) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824881924623630630988) (lf 1044926383753330726) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 87420906365063) (lf 1179683) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515699) (lf 918821190502973470) (lf 1515699) (lf 1515699)) (node (lf 2023647) (lf 1004410480049553444) (lf 2023647) (lf 2023647)) (node (lf 2007157) (lf 8560036937906308562980) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 1597564) (lf 10268893319) (lf 10268893319)) (node (lf 12819292319) (lf 9150539916047970631720) (lf 12819292319) (lf 12819292319)) (node (lf 1040479) (lf 1153011673687425032) (lf 1040479) (lf 1040479)) (node (lf 1711436586065690716) (lf 8560172056890246201400) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 15100813457) (lf 900819990696493110) (lf 15100813457) (lf 15100813457)) (node (lf 119311039013001) (lf 13825441870) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 1153018271025725452) (lf 7449944167) (lf 7449944167)) (lf 3359007))) (node (node (node (lf 9740205152083657170950) (lf 3228003) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3288686605) (lf 7600959361861928157208) (lf 3288686605) (lf 3288686605)) (node (lf 123709085556881) (lf 1004417075240370184) (lf 123709085556881) (lf 123709085556881)) (node (lf 13503521126143666995278) (lf 828759099197292592) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 114910844559503) (lf 13087522846) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339772796967) (lf 7822338308443889827870) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 1004417077924724784) (lf 8120901657) (lf 8120901657)) (node (lf 8121147507) (lf 8707664933691781955620) (lf 8121147507) (lf 8121147507))) (node (node (lf 101715094462601) (lf 1080976073842098252) (lf 101715094462601) (lf 101715094462601)) (node (lf 1630403) (lf 12214829110) (lf 1630403) (lf 1630403)) (node (lf 141302345375905) (lf 9002893888271801679880) (lf 141302345375905) (lf 141302345375905)) (lf 9445881521099733975230)) (node (node (lf 1026913085091496068) (lf 1179772) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1679437) (lf 17046683772) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 1062937482520002574) (lf 62129453998121) (lf 62129453998121)) (lf 3162411))))) (node (node (node (node (node (lf 548869) (lf 3195187) (lf 548869) (lf 548869)) (node (lf 88859811120682653817520134) (lf 116557896908864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114947140) (lf 109959484866624) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751456828358694338600) (lf 7010501416418004992014) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 110511187370119) (lf 3260777) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288637453) (lf 7822338305145354944536) (lf 3288637453) (lf 3288637453)) (node (lf 132506252353681) (lf 1004396184787566604) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 1062946279820984368) (lf 16175194343) (lf 16175194343))) (node (node (lf 97317584773257) (lf 927848736225869854) (lf 97317584773257) (lf 97317584773257)) (node (lf 93696104730989123407757334) (lf 8855364983772758523934) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272265) (lf 140752455073840) (lf 15101272265) (lf 15101272265)) (node (lf 8523800679) (lf 8707718976887310499876) (lf 8523800679) (lf 8523800679))) (node (node (lf 7969714099905612644488) (lf 1117015863829921888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97926681079912863791333380) (lf 1008906378532094006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397715736690848) (lf 1153035862943596552) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 141304358969569))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 113259362353230) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132676) (lf 116556554731584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579048063144) (lf 1044923084413141012) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1138699) (lf 3277173) (lf 1138699) (lf 1138699)) (node (lf 12819193999) (lf 6715371534432717832222) (lf 12819193999) (lf 12819193999)) (node (lf 102762089264516544363790356) (lf 1062972117136277518) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992464) (lf 140749837697080) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46730922074131) (lf 100066497396790) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953558569) (lf 8264961092519480180776) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608356753915930) (lf 140753462091886) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543862660726840) (lf 7010555475006696325162) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805747853) (lf 918817896531591192) (lf 10805747853) (lf 10805747853)) (node (lf 13490512007) (lf 1144014369366966326) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 1044923083876270092) (lf 1925315) (lf 1925315)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 3359055) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 92369177608216) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092566125265038) (lf 9372062992111659581512) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250155) (lf 1044925284241702948) (lf 16846250155) (lf 16846250155))) (node (node (lf 13758505101) (lf 3441021) (lf 13758505101) (lf 13758505101)) (node (lf 16174686377) (lf 10603724830) (lf 16174686377) (lf 16174686377)) (node (lf 974871) (lf 122608298491966) (lf 974871) (lf 974871)) (node (lf 141303419314353) (lf 1099005863165591656) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295441557) (lf 15033172003) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297241) (lf 954855485616947240) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241820749) (lf 936836692550746120) (lf 6241820749) (lf 6241820749)) (node (lf 9445854497302006923448) (lf 1153022671488221232) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8191210140627843104910) (lf 92368640933928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147973) (lf 13422788680) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 6567806579146423091212) (lf 15906709733) (lf 15906709733)) (lf 3195157))) (node (node (node (lf 13355786375) (lf 3490135) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289417) (lf 10201563160) (lf 128104984289417) (lf 128104984289417)) (node (lf 123709085573325) (lf 9150593983432754987092) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080994218402152652) (lf 792727003643379754) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13892722831) (lf 13087408192) (lf 13892722831) (lf 13892722831)) (node (lf 16443138213) (lf 1116979577060065310) (lf 16443138213) (lf 16443138213)) (node (lf 9076798002143725928598) (lf 1004399485067329574) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13724936103172250681444) (lf 7010528450110397169700) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282224791) (lf 112163272884288) (lf 12282224791) (lf 12282224791)) (node (lf 35738356228145) (lf 1080956277868068904) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826975) (lf 7674611221371986198536) (lf 1826975) (lf 1826975)) (node (lf 14093884496544365527102) (lf 8781695115361749106744) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 352291) (lf 1116992772810670134) (lf 352291) (lf 352291)) (node (lf 8560226109437932765320) (lf 14228095060) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 8560226075896518934540) (lf 16577798375) (lf 16577798375)) (lf 3178789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326259) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 9664692288) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344827939109294114897932) (lf 1008918473160097856) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404841) (lf 8560054940210190172174) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92919001325701) (lf 3162479) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879669927) (lf 918817895189413912) (lf 11879669927) (lf 11879669927)) (node (lf 8855446076609906933904) (lf 1004407179904008204) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140203773485263) (lf 882803394237464626) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 6493974569610265067656) (lf 1080953531370700830) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 101717107859607) (lf 8855392005370522796062) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564270233) (lf 936849883133509688) (lf 14564270233) (lf 14564270233)) (node (lf 16712130791) (lf 8781695104366632828964) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969822190145161560200) (lf 1117024659922944112) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 112713432342661) (lf 900819989354315830) (lf 112713432342661) (lf 112713432342661)) (node (lf 876611) (lf 720657313635139596) (lf 876611) (lf 876611)) (lf 141304291852512))) (node (node (node (lf 1409359877) (lf 3260741) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 131951060025456) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854107422429315212) (lf 131949717749824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052578913616040) (lf 7231862348601457147924) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 855780697633505422) (lf 7527028273677414498334) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 9003002018649834406084) (lf 1004399483859370004) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312604388730732592) (lf 1098982773421408318) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1243039678253408274) (lf 1080971125167358006) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 66524279136297) (lf 11274813480) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810587) (lf 720654014831771656) (lf 1810587) (lf 1810587)) (node (lf 141303956299961) (lf 1153018273038991402) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1220749) (lf 83572548403224) (lf 1220749) (lf 1220749)) (node (lf 57729259987013) (lf 14227767360) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 6272631652368769122316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3490127) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824393) (lf 100065759117336) (lf 97318121824393) (lf 97318121824393)) (node (lf 53331750412365) (lf 954875279510765644) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792478797) (lf 140748495519780) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43432789794827) (lf 3359103) (lf 43432789794827) (lf 43432789794827)) (node (lf 1378131176212152338) (lf 116558836432926) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1777863) (lf 17181696160) (lf 1777863) (lf 1777863)) (node (lf 8892402629997261095088) (lf 140753327358060) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14295408773) (lf 16107044899) (lf 14295408773) (lf 14295408773)) (node (lf 136901614182553) (lf 1144006672785080360) (lf 136901614182553) (lf 136901614182553)) (node (lf 15101305037) (lf 1098966279136378888) (lf 15101305037) (lf 15101305037)) (node (lf 8389615723) (lf 1153025970023153712) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805829777) (lf 954855489643642920) (lf 10805829777) (lf 10805829777)) (node (lf 128106595147913) (lf 131955086458956) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 1153014972490792972) (lf 16443613413) (lf 16443613413)) (lf 3326229))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 927825091357048856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912858284177) (lf 9372062998708729348180) (lf 114912858284177) (lf 114912858284177)) (node (lf 1957999) (lf 936842191719497770) (lf 1957999) (lf 1957999))) (node (node (lf 13892837519) (lf 89620398735384) (lf 13892837519) (lf 13892837519)) (node (lf 16443187365) (lf 7600959365160463040542) (lf 16443187365) (lf 16443187365)) (node (lf 8120901717) (lf 1004399485335765034) (lf 8120901717) (lf 8120901717)) (node (lf 16712114419) (lf 9002776810074652622884) (lf 16712114419) (lf 16712114419))) (node (node (lf 31337759301653) (lf 123156241842240) (lf 31337759301653) (lf 31337759301653)) (node (lf 175926223028272) (lf 109963377180726) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348696) (lf 8560081958509419560968) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358985919) (lf 8707908145663846449220) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1400995) (lf 13422952520) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 15033401440) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 1153055654421626892) (lf 15503777959) (lf 15503777959)) (lf 3326245)))) (node (node (node (node (lf 1597573) (lf 3178809) (lf 1597573) (lf 1597573)) (node (lf 15503515783) (lf 1080973871396290632) (lf 15503515783) (lf 15503515783)) (node (lf 130305886871693) (lf 1144026463994478656) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789388457) (lf 738678309751390228) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 110512261177481) (lf 3375473) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819243175) (lf 9150539907251877609496) (lf 12819243175) (lf 12819243175)) (node (lf 679955) (lf 1062972117002059788) (lf 679955) (lf 679955)) (node (lf 17114718415) (lf 1098976176351641650) (lf 17114718415) (lf 17114718415))) (node (node (lf 7674638256168252850312) (lf 107212987924510) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135801968418983) (lf 9150666011339979096094) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007709) (lf 140752455139384) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 1153055656032239652) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302683) (lf 139648916504700) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167502018) (lf 9150512902146787754038) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 738678309214519308) (lf 1990885) (lf 1990885)) (lf 3162371))) (node (node (node (lf 2483134469) (lf 3424585) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 139647641436284) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465414) (lf 8855355999663247949896) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960491) (lf 747687708834709540) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176731336846) (lf 756691607138664478) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 9003002017000365523092) (lf 122606687879206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 1062957274937262148) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268876947) (lf 1597504) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023577) (lf 116559507521576) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728667) (lf 738678308946083848) (lf 1728667) (lf 1728667)) (node (lf 136905641238713) (lf 1153022671085568042) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960965571011592206) (lf 86871082795038) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535120437257) (lf 1015872) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 7010501415318493364236) (lf 7047258181) (lf 7047258181)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 10201071640) (lf 101716705222821) (lf 101716705222821)) (node (lf 62128917192783) (lf 9372062994310682837068) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389501029) (lf 828753601639153702) (lf 8389501029) (lf 8389501029))) (node (node (lf 87420906365067) (lf 3473791) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282388627) (lf 10604216350) (lf 12282388627) (lf 12282388627)) (node (lf 2023635) (lf 1004399484933111844) (lf 2023635) (lf 2023635)) (node (lf 16577880243) (lf 6272640672762163413028) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691241495) (lf 16644333688) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956087) (lf 918826691282436136) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810637) (lf 7674584199774221926408) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675347548) (lf 9003074054247129382960) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123705863954577) (lf 1144006673993547816) (lf 123705863954577) (lf 123705863954577)) (node (lf 119310502109321) (lf 116562057658446) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547813) (lf 8707655913298387664908) (lf 16443547813) (lf 16443547813)) (lf 3473689))) (node (node (node (lf 9740205143286557491204) (lf 3514795) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1342130965958639626) (lf 1116976278525181976) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085556937) (lf 122606285029384) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438324303) (lf 1098971778305130538) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114908697059469) (lf 1116976278525206552) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098979476094877844) (lf 900806795214782494) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 6510288921) (lf 1004407182319927344) (lf 6510288921) (lf 6510288921)) (node (lf 16443547861) (lf 8707655926492527198244) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330573028832560988180) (lf 10939760704) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 565315) (lf 123157516910646) (lf 565315) (lf 565315)) (node (lf 141302345441489) (lf 1153022668803866632) (lf 141302345441489) (lf 141302345441489)) (node (lf 140204578889919) (lf 8781713156148537688168) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10773348921001831055364) (lf 15033565280) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758980235) (lf 139654083887216) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738633) (lf 765699907113009166) (lf 66527500738633) (lf 66527500738633)) (lf 3260711)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 1080976070419546188) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323533) (lf 113258019799104) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803241) (lf 801728704534691860) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040583345) (lf 1080947481775046680) (lf 16040583345) (lf 16040583345)) (node (lf 1728659) (lf 1004392886386851854) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 936849888300892216) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 12214255651) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 9372062969021915398174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679963) (lf 1062972121565462608) (lf 679963) (lf 679963)) (node (lf 66528306077753) (lf 8560226090190170095654) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671579275) (lf 819738704729260056) (lf 10671579275) (lf 10671579275)) (node (lf 8412670172895966150788) (lf 9371900852629469298742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 801728703997820940) (lf 1990887) (lf 1990887)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 57728186064937) (lf 711652308303462424) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405666967695) (lf 9150593976835685220424) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726059) (lf 828752502127525924) (lf 15906726059) (lf 15906726059))) (node (node (lf 1207006482449645572) (lf 3219847) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7583703081) (lf 7527091324072197799966) (lf 7583703081) (lf 7583703081)) (node (lf 974931) (lf 122607358967856) (lf 974931) (lf 974931)) (node (lf 132507057856689) (lf 1062963872007028816) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268876933) (lf 13691805772) (lf 10268876933) (lf 10268876933)) (node (lf 12416639129) (lf 11275305000) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956932425629850) (lf 801728703729385480) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445854497302812360920) (lf 9003074050948594499626) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86441664369572064459407374) (lf 1116979578671136798) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135164195684672269221896) (lf 116561655005256) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693605) (lf 8707601870102859120652) (lf 7315693605) (lf 7315693605)) (lf 3162383))) (node (node (node (lf 4764852231) (lf 3539285) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160357) (lf 116558433779736) (lf 128105521160357) (lf 128105521160357)) (node (lf 62128917192777) (lf 1080977168588996686) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873101) (lf 1062940782262845478) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731956871) (lf 1335440) (lf 9731956871) (lf 9731956871)) (node (lf 16443187379) (lf 927828389891932190) (lf 16443187379) (lf 16443187379)) (node (lf 1826967) (lf 936838888017231908) (lf 1826967) (lf 1826967)) (node (lf 68727597867123) (lf 8781397866791225835556) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282175639) (lf 17046986878) (lf 12282175639) (lf 12282175639)) (node (lf 17114325175) (lf 9150593959243499175976) (lf 17114325175) (lf 17114325175)) (node (lf 778271) (lf 6494001586253917896712) (lf 778271) (lf 778271)) (node (lf 1711436585663037532) (lf 8560226100085774745656) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 123705863905425) (lf 918834389206007862) (lf 123705863905425) (lf 123705863905425)) (node (lf 128107132035209) (lf 139651802185806) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 8707664920497642422284) (lf 7047274567) (lf 7047274567)) (lf 3408159))) (node (node (node (lf 9740205152083657170948) (lf 3309923) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7315267627) (lf 7822320290746845429784) (lf 7315267627) (lf 7315267627)) (node (lf 132505178579089) (lf 140752454746120) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735787) (lf 855780696961564720) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 97316510998665) (lf 107212987432990) (lf 97316510998665) (lf 97316510998665)) (node (lf 34638441930791) (lf 8855355976573503766558) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272277) (lf 1044957720908464176) (lf 15101272277) (lf 15101272277)) (node (lf 8523817079) (lf 8560118002699601379364) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715094446217) (lf 112163273277516) (lf 101715094446217) (lf 101715094446217)) (node (lf 1663171) (lf 139650191573046) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191888) (lf 8560226073697495678984) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 9445881521099197104318)) (node (node (lf 1368103) (lf 17046831230) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 918844280247222336) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500509225) (lf 1098966279539032078) (lf 66527500509225) (lf 66527500509225)) (lf 3195179))))) (node (node (node (node (node (lf 90119) (lf 3227955) (lf 90119) (lf 90119)) (node (lf 10847144912192639614982) (lf 123154966773824) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344237589254090412032012) (lf 1144024264971190336) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205487591464) (lf 8560027918612425900046) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 84122371432581) (lf 3309929) (lf 84122371432581) (lf 84122371432581)) (node (lf 7315267621) (lf 8265060162915189489688) (lf 7315267621) (lf 7315267621)) (node (lf 8855446076609906966728) (lf 1004399483322499084) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203907735759) (lf 1098975076840013872) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114909770817673) (lf 954852741804097566) (lf 114909770817673) (lf 114909770817673)) (node (lf 101717107957927) (lf 9150512888952648220702) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 140752455090226) (lf 16711950553) (lf 16711950553)) (node (lf 8523800631) (lf 8560226089090658467876) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969822190145161576596) (lf 1117015865977405536) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926681115941660810297348) (lf 1080963973643763766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 8781695088973470040072) (lf 843877) (lf 843877)) (lf 141304358904033))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 1144027564714475598) (lf 57727649128487) (lf 57727649128487)) (node (lf 8117504253868195217548) (lf 1144030862041055296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855486620552901755048) (lf 1062937482922655764) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1006739467) (lf 3309941) (lf 1006739467) (lf 1006739467)) (node (lf 16040419471) (lf 92369580261406) (lf 16040419471) (lf 16040419471)) (node (lf 102762974726248130400632852) (lf 140752454795278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992432) (lf 882809991307231294) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 46730922074117) (lf 900819991971561526) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953558553) (lf 9150404808059149271080) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 140753864745076) (lf 1827037) (lf 1827037)) (node (lf 13872496542763149099064) (lf 8560081977201117233194) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1319061) (lf 927825095786348568) (lf 1319061) (lf 1319061)) (node (lf 15503843527) (lf 13422362688) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 1062937482385784844) (lf 1925283) (lf 1925283)) (lf 3326211))) (node (node (node (lf 10000375941) (lf 3408207) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 7379454317788934766616) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092016033906830) (lf 1144024264971616328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15772246187) (lf 1062939682751217700) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472325) (lf 3473789) (lf 13758472325) (lf 13758472325)) (node (lf 16174686353) (lf 109961766567966) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038938879508502) (lf 107762877620292) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132506789224625) (lf 140753058922600) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220741) (lf 15033720928) (lf 1220741) (lf 1220741)) (node (lf 12416524441) (lf 1080956277062369320) (lf 12416524441) (lf 12416524441)) (node (lf 8389369941) (lf 1044923083607834632) (lf 8389369941) (lf 8389369941)) (node (lf 9445854496202495295672) (lf 8560145030894435418160) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8191210140627843072142) (lf 900812294115098664) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 139651399532616) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 6789167508031340363788) (lf 16443580645) (lf 16443580645)) (lf 3227925))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160329) (lf 139648178307096) (lf 128105521160329) (lf 128105521160329)) (node (lf 132505178595533) (lf 1008922873085821012) (lf 132505178595533) (lf 132505178595533)) (node (lf 131957302051020) (lf 801734202898137130) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 10671480971) (lf 131954482741360) (lf 10671480971) (lf 10671480971)) (node (lf 1515685) (lf 86869740617758) (lf 1515685) (lf 1515685)) (node (lf 1777753) (lf 1004403883113906214) (lf 1777753) (lf 1777753)) (node (lf 13724918087124272316500) (lf 7674611236765148987428) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159239) (lf 113262784528448) (lf 12282159239) (lf 12282159239)) (node (lf 1441187619047669808) (lf 1116985074887098408) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843297) (lf 1153014972222357512) (lf 1843297) (lf 1843297)) (node (lf 14093884494345342271550) (lf 8781713129760258621496) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 417827) (lf 100065222819894) (lf 417827) (lf 417827)) (node (lf 8560262138234951729288) (lf 139652204838996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 8781695091172493295628) (lf 15638257831) (lf 15638257831)) (lf 3227941)))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 139647641436224) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724082829) (lf 1080976068271767616) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915977) (lf 8560117990604973473806) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 110511187370117) (lf 3244399) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819243179) (lf 9150512885654113337368) (lf 12819243179) (lf 12819243179)) (node (lf 8855446076609772716176) (lf 936825693877698572) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718443) (lf 936846589766008882) (lf 17114718443) (lf 17114718443))) (node (node (lf 7674566190327676371080) (lf 1080971123556745246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669479) (lf 9150539910550412492830) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711884953) (lf 1004417078461595704) (lf 16711884953) (lf 16711884953)) (node (lf 16712130743) (lf 8781713118765142343716) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 1117024662070427760) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 9371846809433940754486) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 6051198665889813790732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304291786976))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061861) (lf 1144046256412147824) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854109071898083468) (lf 136347764326464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1925227) (lf 1153014973027663892) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176731369638) (lf 7822176178857304195102) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8117540287063797563540) (lf 140752454844436) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363565) (lf 140750240350270) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10182981044251920580612) (lf 524323) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279136281) (lf 109962437656616) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827019) (lf 7674485120582419595272) (lf 1827019) (lf 1827019)) (node (lf 136905775456441) (lf 8707664936990316838954) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1810573) (lf 1143997877900525592) (lf 1810573) (lf 1810573)) (node (lf 40136939708425) (lf 15033172032) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 6493992581253686394892) (lf 1876069) (lf 1876069)) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289447) (lf 7527091320773662916632) (lf 128104984289447) (lf 128104984289447)) (node (lf 62127843434573) (lf 9150593979034708475980) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930637) (lf 765703206855852070) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43432789794823) (lf 3383707) (lf 43432789794823) (lf 43432789794823)) (node (lf 1378164161762451490) (lf 123155906297886) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 2023641) (lf 1004393987374891044) (lf 2023641) (lf 2023641)) (node (lf 9445818464107209818288) (lf 1099009161700474990) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1237015) (lf 16107462768) (lf 1237015) (lf 1237015)) (node (lf 1116994424628641944) (lf 7527172394363048755240) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1843421) (lf 140748226887688) (lf 1843421) (lf 1843421)) (node (lf 17114816755) (lf 1153029268558086192) (lf 17114816755) (lf 17114816755))) (node (node (lf 15100813471) (lf 1080956279210246184) (lf 15100813471) (lf 15100813471)) (node (lf 128107132035269) (lf 136353133035596) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 6789194529629104635916) (lf 15906676933) (lf 15906676933)) (lf 3375385))) (node (node (node (lf 40133852209157) (lf 3440993) (lf 40133852209157) (lf 40133852209157)) (node (lf 8560118005452542083208) (lf 954846689523925016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 132506252353743) (lf 1144030862041382996) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856929871) (lf 1044928582776586282) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7600770206283894702214) (lf 918823944382414872) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1351829) (lf 7822320294045380313118) (lf 1351829) (lf 1351829)) (node (lf 5973385241) (lf 1004407181917274154) (lf 5973385241) (lf 5973385241)) (node (lf 16443662549) (lf 1153014974101405732) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759285257) (lf 123158389325888) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187619047669808) (lf 112162400469046) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348688) (lf 1153018270757289992) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358953199) (lf 8707908152260916215888) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1466531) (lf 13691387980) (lf 1466531) (lf 1466531)) (node (lf 5302231115) (lf 139653010145376) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 720657313769357326) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 1117002668415320136) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323589) (lf 954876376337989696) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899593) (lf 747685509006147604) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 110512261243017) (lf 3408241) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879637135) (lf 954846692208443416) (lf 11879637135) (lf 11879637135)) (node (lf 1745107) (lf 1071979316256817164) (lf 1745107) (lf 1745107)) (node (lf 9372026984762366017742) (lf 140749435043890) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7674638256168252833928) (lf 13087604776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7010591510958326464662) (lf 1080950780309930014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 1062972120357503038) (lf 761883) (lf 761883)) (node (lf 17114783927) (lf 8560081975002093977638) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269907) (lf 139651063988348) (lf 1269907) (lf 1269907)) (node (lf 7822338331541218279556) (lf 927841587118587958) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 747685508469276684) (lf 1876163) (lf 1876163)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 3457353) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 6198817661073102192664) (lf 57728185999397) (lf 57728185999397)) (node (lf 100948774286038799349235726) (lf 9371873840927309676616) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 765702107344224292) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3506553) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176328683662) (lf 100066161770526) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 729159) (lf 116009886548010) (lf 729159) (lf 729159)) (node (lf 141303419363505) (lf 1098986071956291652) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268876947) (lf 13423108168) (lf 10268876947) (lf 10268876947)) (node (lf 66524279021593) (lf 123156577386536) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056395) (lf 747685508200841224) (lf 2056395) (lf 2056395)) (node (lf 141303956185305) (lf 8707718980185845383210) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10551960982613777399830) (lf 900806796556959774) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 17046683712) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 7231862344203410636812) (lf 7047258149) (lf 7047258149)) (lf 3326217))) (node (node (node (lf 1006706695) (lf 3424597) (lf 1006706695) (lf 1006706695)) (node (lf 97318121808009) (lf 109961363914776) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750395977) (lf 1144026463994871884) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315693645) (lf 882796797167697958) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956875) (lf 3506559) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 139648580960286) (lf 16308953267) (lf 16308953267)) (node (lf 1728663) (lf 1004403882979688484) (lf 1728663) (lf 1728663)) (node (lf 16846315699) (lf 6494001601647080685604) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 16644595832) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956063) (lf 8265096200508301541416) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 8560027915313891016712) (lf 794719) (lf 794719)) (node (lf 1711436586065756268) (lf 1153051258790969392) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805780625) (lf 12214992950) (lf 10805780625) (lf 10805780625)) (node (lf 128106595131529) (lf 131955220676686) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 8781442889593360089100) (lf 15369543845) (lf 15369543845)) (lf 3490073))) (node (node (node (lf 9740205152082650513412) (lf 3539297) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128654337392778) (lf 83571205734424) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912724066449) (lf 1004407179635572744) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826438291535) (lf 140748898172970) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114908697059465) (lf 83571205759000) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 9371846796239801221150) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 950367285326413872) (lf 8120901705) (lf 8120901705)) (node (lf 1117027414004498644) (lf 9002803831672416895012) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10330573028832560988168) (lf 13087244352) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 581699) (lf 131953610063926) (lf 581699) (lf 581699)) (node (lf 123709622460577) (lf 7674701293364533772296) (lf 123709622460577) (lf 123709622460577)) (node (lf 140204578824383) (lf 1153055660864077932) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15369314469) (lf 16107307120) (lf 15369314469) (lf 15369314469)) (node (lf 13893197963) (lf 16644014200) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642313) (lf 792721504877281294) (lf 66528037642313) (lf 66528037642313)) (lf 3309863)))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 1117004867438575692) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629957) (lf 1008922871206674496) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789159081) (lf 828750302298963988) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454317793297612932) (lf 3506545) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040468623) (lf 9372026936926361485336) (lf 16040468623) (lf 16040468623)) (node (lf 1744981) (lf 1004396184921784334) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 1044936279357980728) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 12215148598) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1144001175227432990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007691) (lf 1062977062656868435) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466164312) (lf 8707908129171172032550) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1319067) (lf 10201727000) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 1008906380411404342) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 828750301762093068) (lf 1892547) (lf 1892547)) (lf 3260675))) (node (node (node (lf 9463472261) (lf 3440973) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 8855148807692109463576) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297862) (lf 9150666034429723279432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846282987) (lf 855774099891798052) (lf 16846282987) (lf 16846282987))) (node (node (lf 9731940491) (lf 3375485) (lf 9731940491) (lf 9731940491)) (node (lf 7583834161) (lf 7822239229252087496734) (lf 7583834161) (lf 7583834161)) (node (lf 778263) (lf 116010423418930) (lf 778263) (lf 778263)) (node (lf 141303419347153) (lf 1098992669026058320) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1253525) (lf 13826023502) (lf 1253525) (lf 1253525)) (node (lf 16711622839) (lf 139649252048936) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 828750301493657608) (lf 6510321749) (lf 6510321749)) (node (lf 9445854497302812360888) (lf 1153055656434892842) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014031999119) (lf 86871083286558) (lf 105014031999119) (lf 105014031999119)) (node (lf 99135754527523827993837576) (lf 123158724870216) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852564549) (lf 8781388846397831544844) (lf 7852564549) (lf 7852564549)) (lf 3211535))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 123155503644696) (lf 128104447385737) (lf 128104447385737)) (node (lf 12396716465226540220488) (lf 1117005965608026190) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057823949) (lf 1071947981517602854) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113809185431687) (lf 1179715) (lf 113809185431687) (lf 113809185431687)) (node (lf 1466533) (lf 954849988058808350) (lf 1466533) (lf 1466533)) (node (lf 2023623) (lf 1004417077119418404) (lf 2023623) (lf 2023623)) (node (lf 68727329415253) (lf 6494019616045590200356) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671546515) (lf 17047249022) (lf 10671546515) (lf 10671546515)) (node (lf 140200551833759) (lf 1008898683830009896) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843423) (lf 7674593206973476683784) (lf 1843423) (lf 1843423)) (node (lf 2089087) (lf 8707800052675719594040) (lf 2089087) (lf 2089087))) (node (node (lf 1008894837821472912) (lf 927841588460765238) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107668906121) (lf 123159530176596) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 8560117989505461846028) (lf 7047274535) (lf 7047274535)) (lf 3440927))) (node (node (node (lf 84122371432583) (lf 3178857) (lf 84122371432583) (lf 84122371432583)) (node (lf 2885984269) (lf 9150485864056349065240) (lf 2885984269) (lf 2885984269)) (node (lf 132506252353737) (lf 1004380791624548364) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194347) (lf 882802294725836848) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697043081) (lf 900809546275553310) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638307680295) (lf 9150503881753393463326) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 1062972119417978928) (lf 14564368585) (lf 14564368585)) (node (lf 8121147495) (lf 8707691955289546227748) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715631349897) (lf 1008922875703066708) (lf 101715631349897) (lf 101715631349897)) (node (lf 1613893) (lf 900819985864589366) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 8707800026287440527368) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 9445881518900173848766)) (node (node (lf 10846928731713944436742) (lf 109960827043904) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535388872717) (lf 954873077803057216) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487820872) (lf 140748226936846) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3244331))))) (node (node (node (node (node (lf 155655) (lf 3277107) (lf 155655) (lf 155655)) (node (lf 12282306727) (lf 131951059927104) (lf 12282306727) (lf 12282306727)) (node (lf 100344827939109294114947084) (lf 927853678659469376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751488355205353373736) (lf 8707601871202370748430) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 92918464454789) (lf 3342697) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315267597) (lf 8855355973274968883224) (lf 7315267597) (lf 7315267597)) (node (lf 8265082710607389065360) (lf 1004403881369075724) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114734831) (lf 140749300826160) (lf 17114734831) (lf 17114734831))) (node (node (lf 114910844559497) (lf 1008895937332641822) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015777091751) (lf 927828392979054622) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 1004407182856798264) (lf 15101272217) (lf 15101272217)) (node (lf 16712130803) (lf 8707800041680603316260) (lf 16712130803) (lf 16712130803))) (node (node (lf 7969822186296669536392) (lf 1144037461594194016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97926681115943859833552900) (lf 1116992771199598646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 6051171644292049518604) (lf 876647) (lf 876647)) (lf 141303956250849))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 1117015862554853472) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707800064226900869260) (lf 1117015860944044096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150634525732254580904) (lf 1098966279941685268) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2885804043) (lf 3342709) (lf 2885804043) (lf 2885804043)) (node (lf 12819161231) (lf 756691603112132638) (lf 12819161231) (lf 12819161231)) (node (lf 134704738771141) (lf 116009215361044) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312605488510795824) (lf 1044939577892864062) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1243006692703223812) (lf 900827140072210486) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524816023607) (lf 819747499480105000) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810635) (lf 720652915320127496) (lf 1810635) (lf 1810635)) (node (lf 136905775554793) (lf 8707655929791062081578) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319053) (lf 954846693550620696) (lf 1319053) (lf 1319053)) (node (lf 13893165191) (lf 13690830912) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 1098966279404814348) (lf 1990851) (lf 1990851)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3440975) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 7527028270378879615000) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 8855392030659290234956) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 1071946882005975076) (lf 1941613) (lf 1941613))) (node (node (lf 918813498284261508) (lf 3506557) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030800529) (lf 112160789856286) (lf 132503030800529) (lf 132503030800529)) (node (lf 1777875) (lf 129756533358700) (lf 1777875) (lf 1777875)) (node (lf 141303419117745) (lf 1071986464424575084) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14295408773) (lf 15033172035) (lf 14295408773) (lf 14295408773)) (node (lf 16711622825) (lf 1116985074618204200) (lf 16711622825) (lf 16711622825)) (node (lf 8389369933) (lf 1062937482117349384) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 8707718983484380266544) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140077751713934) (lf 918826692624613416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035271) (lf 116561923440716) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 7010528436916257636364) (lf 15638241477) (lf 15638241477)) (lf 3277077))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 900803493190172696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912858316945) (lf 1080980467123880020) (lf 114912858316945) (lf 114912858316945)) (node (lf 130307833233612) (lf 828755800662409258) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 13892706443) (lf 10939990040) (lf 13892706443) (lf 13892706443)) (node (lf 1515669) (lf 1144001175226941470) (lf 1515669) (lf 1515669)) (node (lf 6510288981) (lf 1004407181648838694) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101522781798484) (lf 8707628904894762926116) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6715326495144419672198) (lf 116559171977280) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1441187619047669808) (lf 1144006672785571880) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 7010555456314998652936) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358985975) (lf 1153051259327840312) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1351843) (lf 1144014370574942262) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769480) (lf 131956428636256) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 8781713105571002810380) (lf 16040911015) (lf 16040911015)) (lf 3260709)))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 12282290311) (lf 927851484065415240) (lf 12282290311) (lf 12282290311)) (node (lf 130305886871749) (lf 1117004865827602496) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835915945) (lf 8707691943194918322190) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879669903) (lf 927825094444171288) (lf 11879669903) (lf 11879669903)) (node (lf 696403) (lf 1004417075508805644) (lf 696403) (lf 696403)) (node (lf 140203773452495) (lf 1044932980823097394) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7674638247921714299016) (lf 1116982328389730334) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105015642841255) (lf 954849990743326750) (lf 105015642841255) (lf 105015642841255)) (node (lf 9150593986187708924056) (lf 1044957721445335096) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 17114783987) (lf 9003074047650059616292) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080595987) (lf 131954482577520) (lf 2080595987) (lf 2080595987)) (node (lf 125908377247941) (lf 9150503894947532996662) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 6493920523659648335884) (lf 1892581) (lf 1892581)) (lf 1157564758855909600))) (node (node (node (lf 4630585349) (lf 3375433) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 136349106536568) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028331806735) (lf 1144050653250650176) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976939) (lf 8707655917696434176020) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 1071953479747289230) (lf 8855193846986918133790) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9003002018649834406036) (lf 116009483894820) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107185) (lf 936856485370658884) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1243039678052057092) (lf 1335360) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737953443865) (lf 112161460944936) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 720657313366704136) (lf 1826971) (lf 1826971)) (node (lf 141303956283625) (lf 8560118005998136262698) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 990879889287708812) (lf 756691608480841758) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 57729259986953) (lf 16107044928) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 6567779557548658819084) (lf 7315726437) (lf 7315726437)) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3244369) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160359) (lf 8264961083723387158552) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750412361) (lf 9371954907919625748556) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389533805) (lf 792724804620124198) (lf 8389533805) (lf 8389533805))) (node (node (lf 1216014781350232070) (lf 3408255) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 11289920813158002606098) (lf 131951999451166) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777815) (lf 1004396186398179364) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 140753461575790) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080579607) (lf 16107044931) (lf 2080579607) (lf 2080579607)) (node (lf 1564735) (lf 7822320299542938452008) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045)) (node (lf 17114816747) (lf 8707800048277673082928) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357598865) (lf 1116985076229275688) (lf 88521357598865) (lf 88521357598865)) (node (lf 114912455598217) (lf 13691224140) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 7010555458514021908492) (lf 15906676901) (lf 15906676901)) (lf 3408153))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 1008889885857677336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 123709085573265) (lf 1117024657305698416) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856897103) (lf 1062942981286101034) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 79724190736521) (lf 918841536568459288) (lf 79724190736521) (lf 79724190736521)) (node (lf 2007205) (lf 8855337962174994251806) (lf 2007205) (lf 2007205)) (node (lf 6510288969) (lf 140752455024682) (lf 6510288969) (lf 6510288969)) (node (lf 16712114405) (lf 7010555471708161441828) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330428896601853558792) (lf 131952334995520) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 175926222979120) (lf 113261912113206) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457315920) (lf 7674647250169005228040) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358953151) (lf 8781713142954398154832) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1351717) (lf 13825605710) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 136355548954736) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 738678309348737038) (lf 1908841) (lf 1908841)) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 109960827469896) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 1080977167783411776) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899561) (lf 765699907515662356) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 6198790635083801870468) (lf 3441009) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040468647) (lf 9371900836136794882072) (lf 16040468647) (lf 16040468647)) (node (lf 1728707) (lf 140752454778892) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 855785095008075832) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 92369916002344) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 9372026940224896368670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 140752455188542) (lf 680011) (lf 680011)) (node (lf 9372063017957968363702) (lf 8707655927592038826022) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269899) (lf 711652313672171544) (lf 1269899) (lf 1269899)) (node (lf 8412634141899923931268) (lf 9371873831031705026614) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 765699906978791436) (lf 1876131) (lf 1876131)) (lf 3195139))) (node (node (node (lf 2483200005) (lf 3490121) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 6715326495137909162008) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 8265096218100487585864) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846266603) (lf 792723705108496420) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3539321) (lf 13624500363) (lf 13624500363)) (node (lf 1450033) (lf 819741997895434270) (lf 1450033) (lf 1450033)) (node (lf 974937) (lf 122606956314666) (lf 974937) (lf 974937)) (node (lf 132507191877809) (lf 140750643003460) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220755) (lf 13423370312) (lf 1220755) (lf 1220755)) (node (lf 11511308765289750265880) (lf 131952670539816) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1663131) (lf 765699906710355976) (lf 1663131) (lf 1663131)) (node (lf 141303956185273) (lf 8560226092389193351210) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10551960982613777399822) (lf 927828394321231902) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874249) (lf 112163608428616) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 7674584201973245181964) (lf 7852630117) (lf 7852630117)) (lf 3195149))) (node (node (node (lf 2617319431) (lf 3473749) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289445) (lf 112160387203096) (lf 128104984289445) (lf 128104984289445)) (node (lf 62127843418185) (lf 8855392031758801862734) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389501005) (lf 936839992696242214) (lf 8389501005) (lf 8389501005))) (node (node (lf 113809185431691) (lf 1597475) (lf 113809185431691) (lf 113809185431691)) (node (lf 1089971177395601554) (lf 900806791725056030) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827015) (lf 1004407181514620964) (lf 1827015) (lf 1827015)) (node (lf 9224480056519836713138) (lf 7674593222366639472676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671562903) (lf 1335420) (lf 10671562903) (lf 10671562903)) (node (lf 69823216672799) (lf 8855392010868080934952) (lf 69823216672799) (lf 69823216672799)) (node (lf 778319) (lf 8781388844198808289288) (lf 778319) (lf 778319)) (node (lf 1711436586065756252) (lf 8707908135768241799218) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 15100813465) (lf 100065222328374) (lf 15100813465) (lf 15100813465)) (node (lf 128107668971721) (lf 136353267253326) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 9002803818478277361676) (lf 1892455) (lf 1892455)) (lf 3522841))) (node (node (node (lf 79791760605869319544422404) (lf 3195235) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288686629) (lf 1143997876692058136) (lf 3288686629) (lf 3288686629)) (node (lf 132506252353741) (lf 950373879711924232) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503584177088541573222) (lf 801737501433020464) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 97317584773263) (lf 10940039198) (lf 97317584773263) (lf 97317584773263)) (node (lf 34638441930803) (lf 7600977379558972555294) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973286937) (lf 1004410480854859824) (lf 5973286937) (lf 5973286937)) (node (lf 2023543) (lf 1153018272636338212) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560971784) (lf 139651063988288) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1614019) (lf 136351656640566) (lf 1614019) (lf 1614019)) (node (lf 141302345441441) (lf 7674728314962298044424) (lf 141302345441441) (lf 141302345441441)) (lf 9445881521099734106334)) (node (node (lf 15369281669) (lf 16644178040) (lf 15369281669) (lf 15369281669)) (node (lf 8634004080183119200394) (lf 139654620758136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642281) (lf 828750301896310798) (lf 66528037642281) (lf 66528037642281)) (lf 3326247)))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 954876380364570702) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886822541) (lf 1080980466318344256) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835670185) (lf 882793497827508244) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7379454317793767399558) (lf 3178869) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819194023) (lf 1116976278794076184) (lf 12819194023) (lf 12819194023)) (node (lf 64327135043605) (lf 1004399483456716814) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 1062950677867495480) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7748434236364146507923) (lf 12214362166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 100066832859176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 614427) (lf 1099008066416705644) (lf 614427) (lf 614427)) (node (lf 13872496543863466164280) (lf 8781695105466144456742) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269909) (lf 83572547911704) (lf 1269909) (lf 1269909)) (node (lf 5302198343) (lf 1080963974449463350) (lf 5302198343) (lf 5302198343)) (node (lf 1892515) (lf 882793497290637324) (lf 1892515) (lf 1892515)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 9150296712871999160344) (lf 57728185999369) (lf 57728185999369)) (node (lf 8191291231262545068174) (lf 1080973870054113352) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943819) (lf 882795697656070180) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758472331) (lf 3391869) (lf 13758472331) (lf 13758472331)) (node (lf 62126769446953) (lf 8855256897381701435422) (lf 62126769446953) (lf 62126769446953)) (node (lf 974919) (lf 122607493185586) (lf 974919) (lf 974919)) (node (lf 141303419347121) (lf 140751448309840) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14295441557) (lf 14227767331) (lf 14295441557) (lf 14295441557)) (node (lf 101717107875993) (lf 900812289283194920) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321741) (lf 855771899257929736) (lf 6510321741) (lf 6510321741)) (node (lf 9445854497302812229816) (lf 8707664940288851722288) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8191075032088930599054) (lf 1144001176435408926) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877768) (lf 131954818023496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 1153011673955860492) (lf 7852564517) (lf 7852564517)) (lf 3326223))) (node (node (node (lf 10134560903) (lf 3408215) (lf 10134560903) (lf 10134560903)) (node (lf 101716705222793) (lf 131951596797976) (lf 101716705222793) (lf 101716705222793)) (node (lf 12396716473473078771784) (lf 9372062995410194464846) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1080994218402152652) (lf 1098969579281874982) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671497359) (lf 1597584) (lf 10671497359) (lf 10671497359)) (node (lf 1466517) (lf 1008893184392560670) (lf 1466517) (lf 1466517)) (node (lf 1630359) (lf 1044957720103157796) (lf 1630359) (lf 1630359)) (node (lf 68727597867109) (lf 6567806592340562624548) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282159251) (lf 109962102112320) (lf 12282159251) (lf 12282159251)) (node (lf 17114325151) (lf 9371954888128416448552) (lf 17114325151) (lf 17114325151)) (node (lf 1827023) (lf 8560036922513145774088) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902529118) (lf 1153035866164822072) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 303139) (lf 1008906381753581622) (lf 303139) (lf 303139)) (node (lf 8560262142083443769540) (lf 131955623329876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 8707691942095406694412) (lf 7449927719) (lf 7449927719)) (lf 3490079))) (node (node (node (lf 92918464454791) (lf 3211625) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315218469) (lf 900803496679899160) (lf 7315218469) (lf 7315218469)) (node (lf 123709085524113) (lf 122606285062156) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735783) (lf 936845490254381104) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 114909770817677) (lf 900827138461597726) (lf 114909770817677) (lf 114909770817677)) (node (lf 93696104730989123407855638) (lf 918821193724297246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 1099000916437008432) (lf 16711885013) (lf 16711885013)) (node (lf 8121147447) (lf 1153022670682914852) (lf 8121147447) (lf 8121147447))) (node (node (lf 119309428007049) (lf 1008922877850550356) (lf 119309428007049) (lf 119309428007049)) (node (lf 46734412161093) (lf 918834384642506806) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191840) (lf 8781587002582412951560) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 9408965512754617893054)) (node (node (lf 10847144912192706764834) (lf 112159850332224) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 59928820162573) (lf 1080973869248479296) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487820840) (lf 6125057700878335901710) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3260715))))))
set_option maxRecDepth 524288 in
private def p28151 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa6c6968d7f0c66177c7da87ed0fde22e445d87e310ee0c446c085bf0d9e07cc001858c862310746a981df18ee31e401385cb03e61704333841f1aed0bee20e8d5303d60a346b48283050a3f14694426d84da3f9c6b4426d84da10746a98fbd1a520a3413e8d6284db0c4410b841d1aa635d417d8d7b0b6a0c4c3f48867105a0b641368fd31afa0a2c6b1827d1a52360c35f866505c20b7c1fc841f1af10c4e20e8d5303be0e6a17dc21705b235c41268d5d05f6401c20e8d5303be07fc0fe85df00b23fd2188cfc705b235c420e8d530436357411a8d7b0bca0c4c0f68c7718f2400c6be90050d76170c312850905c21cfc39482c90622198433283c30c72154c0618424862707b436983131fd208527e3c41d1aa63f1c7f78d629f8f0b646b88fc7200f1fb445c87e3083a354c0ef82e105be360469885bf006e07ca802c6bb0b8617941268622a00710746a982d91ae2086c6ae8fd3883a354c13f8fd287370e6c0f9500185ea1c6c19b4575899613342ba4fff8e1a3ff6284861f0e813f1e20e8d5305160a346ae8d7504363f1a7fdc58704093fe61b98401070d35e66bc8d769fef219c41644219fae1f8a209c413084214ea7facd7f053a34b27f9c24904293fc6208853a9fdf09f47de8d289fdb178c2d54feb86e6127c1c24fe9802e0b5a7f3c1ed083a354c1418277050a34a46b18fc59afa10b60568fc4873700dc019842d1a61009e2e5841d1aa6009c01d8037006635dc6988d2906ee12a41cd4fe589fa138a453c7331ae11e9e03382148e8b1e9c453473d8e7a13343a24881915222027f1c6ad0cc13f863198d7e8f271e4c00548038f2e002a20ec8031ad2079c7f0841c9f8f078417d81ff03fa177c02c8d7f054a34b220ec8031ad2079c63b8c7905da34c420e8031007234a46bb8fc71afa09ec7f14fc7883e3f1a20ec8031ad2079c63b8c79083a35f4143827b1a523f8e6b187c5815a06b40d080b704ea190c29d441d85da34c420e8d29008e0bbc16e82e51b0235bc6b887c51f8e0fe420f8d770b7a3f463ca87989f8f31dc63c86669143228445d887e8ccf06b40d08fd50ccd3ef60d38d428f8b127424f8d770f6f0ddc1cdc41f07351e661b985bd093e0e1a20ec2ed1a623f444018d6904f2358c0f3863b1f7a085c16e82e51ade35c408c866707f209d405186610d2e02ec20e87b71f8e1e641d4861d10fe35ec38d8584883b04bc05d87c511521ee2207c41d081e14ea7dec8031ad2079c7f181f9008e34a413c8fbd1ac53f8e4018d6903ce3f862c885cf1afa0a1c13d8d291ac6200605682748faf22e440047ab8f561f5a7efc53508513f76373812f1fb71e8c4524735900a22a43fe47298bca0854311806500ce1cd439484e29fb30ddc1cd48a390561e7e44788a28f2b046436781e5104a20ac3ca879f10021f1c45182cf0dca0cb40964fd791721fb27eac6370c7214ea7e1c16506393ef60238d29001e200c6b481e7050e3f146be47fb91761fea401c8031f7a200c7e181e31fa53f0e1728d711faa0bdc7e14fd585da200c12086451aee0bbc16e8d311b02127c01c8d6f02320b2c40087950f8204ba7e9c28b1ac5200e4018fd185de3602165c11905953f3e6c1863b0d7e19827e6c79f100d204e40088b910253f2e1bb804f0baa0e5a7e4c5a10cc13f1e24e849f1aee0ddc02785d507313f1631d82749007200c6ae47c983c207fa3d1c7a30f91200e4018fc385ba35ba3fcc8b90ff1227e31d8660900707841768d3105ca35c408c86cf05f20b3c4008795104a227c40186451aee0dcc2de8039093e1b941c287190e360ea46bd8d830d8618a2401c2e51ae20be40f086cf05da34c408c82cf10061e643f7821704ae35ec2ee81fe9f831fbc7dfc8bb10053ef61498d7487d3079411482f907d110b669481a31a850fa61f48007059d109e2168527084d3eee27e8fb98aa212ba414c8a9105119160f3804f0baa07e205bc645016e09d23cdc79b10f216327dbc54909f615f2332c6650b2219a27dac1e300b208027d9c8cd0fb13ec629b84249f5f015c2ee82009af30dcc01d8387070635e41d8849f1a6135e66c083b11af13eb65b18b610dc22d5a08dc1ed1f3a009408d81ae9f571bec391836d156322bc458881c8aeb15742bb85750eee14d421e4aa995622aa457885f715dd3ea64598fa7913620d2589c55d0a0611fc2be40d981b23b4a558cb13156217d45574b138bf217ec589462b8d8218a6315858f0c513e3e2ae849509f6138a6aac22504323552769c193037d33de2af8f8e87a307840ef81e31da50f0e1e883c309c533d667b8cf509c532266448c8b09c53e967d086949f0f3e1c0e38fa3833600921f4c5dd04050f8e1f484cb07c51e3e3b7878e9f4318fc31e853a9f3f142c0c34f9d832a065c0124f9b8a160622303c86b0c0b230442945858c0e16143024f99918221aa7cbc3f508893e560f381e904d9212e2b084e30ece14ea3b9c56109c61dcc29d47a98f52212a25ec4c3097a1d827c9c55f07420fbc230843e9f2315742348f8f8742110a7c6c3430a1a06220c5c7610fbe21cc46a41818316133c0c04f8b816a09d27c4c5d90c6619e27c3c15d0332071a7c2c5c50c413e0e04a83e49f0313e419687209eff0d447bc4f7d8aaa139c29e856a9ef7064c0e04f7982a606d27bbc4f30acd02ae05580af0a75) (q (ReplayFast.packedGroup 6 0x34e0ab8563039e06fc0c4818501a604d4818504d919a206445587cd06da1c8c11e81748bd7156c2f5504b867610b245fc721062f0c5c45f5049900e206a0c5c5590315411e8198720914f15644535045826e05140125043829604e2820c6870f2134b62aa85410e9234b23ecc7d9119606d42908760862f23044564315862a138418b500fa01e1c720c5c18b036940fe09f815b207b14040c2503b891e1b8425250398a0e40360ad833b2019162e0da858b06d940de2c3836a9f3702447cd50359f3a06ba819c605115940c6042807d004940be37d87f08da7155427885410da53eee24a8fbaa05b142c0c2502b807a031a406c8cd101940a645687208d1b1a348124d6f9ade0602813cd2911552176466885d0989409638787130b553ee624a8fb8a047148463b5021892a04fc28084ae9047157423e85030af5208641188209093226c4244d2d8ec234b42b5501f8906160280ec4f5203717d4391501980c6026a809c55d039a404a2b3c4ef08b6159a80bc5e50c4940560558024a027058c1ac8f7aa02311c4221500f897e0efa806c13d0309402e3a48c76a013152c23b857aa00f19ac1584d7f9032207c46688730fb221c46bf81b48fc322a40a78875036a208c3f050038a9611e42be480f9162203a7fdc86d0e1722c43e847078e161c1c2d54ff58a9a3f4a09cc139004917ae2f581b49fe7230445f87589fdf206440f88cd10e61f6443881b50a2a15aa7f4c353113e31e22c3c58711953f9e3a7874d0b55357624c874d0dad1f7e3ef8d5d06d53f8624a854f095d3f4e24a84ae9f9f030c2a9846707de1092350c5410aaa206443488bd06d615b435087589f8f170c3304fc582c6360a7dec49509553ede43988709f3307642bf4d8383963dea6c0c56106be0286343877c813f027c00680a08c1318443044d7f897215aa6bec68d0d2216aa6bcc6eb0dde16aa6bbc6870eed35d633d867f0b5535c628681848f2f15642b58869119a1f6446587969adf01f40428f9c9ad31434334413b8ab204ea06cc16101b1066e0cd80d3037d1f3e276848f0f9d358e7be836910e23576439881e90a7142430c87428fcb1f944294d318e923df463b8d2d90d234a646688ca98f3156438283530ec131de2ac870506ae1d82454c4f30ad5229e3b0889f9196233440c836890f30d542ad813b8a82104c3f888bf096e2304435856a826704ec099802490ab0e841f3482d8d5e1d5a403c8c1117d20164298801918220c23fec8b110a91fce17083188fe315643a484130ec21fb645f87e59182233a3e7c4a502e61e9e42988c10f9d1e5e0da84c30ec11ca60ab81848da71d5c2b586af9f3222fa304c7090ac218242d5874f0cf61dda334c15b0309199e36c87568c7321cc3ef46378e4218b64388873116917ae1b4858b8fb2161e4668818885b056c38a8318883f0d441938e9688271d243ab43c38aba3eda1cdc4fd0aa212b2189c54f071212b2188c33309f205d217dc5eb0bd2138a136c7150ef107fe0f485eb0f4d001620e8d53000a35a413b82850506358c6be8d2903e307ac21641df916a028e43987d480cf170c31140278b8e0f0c313400983d62002002c26d1ade009c6c086cf083a354c2df81f11aea077c63b8c790146358c0028d5d03d20a5c14a83131afe34b405382730ffa22a44028879059a0b4417a82f7001235c42c6827f0bae17646be8ff31af6401403380650e5a1ce427140058146358c1368d6f004e3604367841d1aa607c46ba81df05fa0b34403888f0fe61ffc0ff8d2d053a35fc31985df000907fe05380591ff609ca051c26d1ade009c6c086cf083a354c0f88d7503be0a3c14582911a5a35746bf82fd00b2177c1668fc10409009e20e8d53004e07fc2d685bb0b6a35f46bd86bb113e358c20e8d53004e07fc2da8d7b0b760bec6be40278c5a009c6bf83111afa172c3578660804f09b46b781f11aea0c4c6ae82fd0b0e162c316841d1aa6077c319862f1ac635f40f5828f004e34b402c82050fde22ec3cb82750146002c08c82f11a610c4e14582971fc2358a0ffc1f11aea09b46b7841d1aa607fc1cd82fd05ee35746b8828b052e358c6bf85d91af61ccc80283128737175c20e8d5303be0e6c6bf8291052e0a746b18d5d1a5a177402c80a71af609cc2e286b30ffa22a43f881fd042e086c4538622873716241368d6f083a354c0ef85df1aba0a2c14a8d631a5a029c13987fd115220141664311883a354c148831083ff07fc6be841d1aa631dc63c827f1ac607ac3e282891a510c4613f8d6283ff10746a981df004e172c1888d7b1f9e358c0ff8d5d052a34b405382730ffa22a43f28413046a0e6a209c41d1aa607ce0ef81f283ff07c46ba826d1ade0c446bd8027083a354c0ef82fd043e07fc21081f286231aec2e5841d1aa6198431d8d6305f70bec13e8d2885f71aec2e586610c6e199463b8c790342104a002c205000a09ca0f8c41d1aa6077c18882fb1ac609dc13f827d03e235a46be8d2905260a6414d8d5d1a5a35fc10d821f014e18cc2ef8d711af61aec13987fd115221e4174826d1ade10746a981df1b02107c367858c883f170c1b98d77083e19a21cdc2e91ae10c4620e8d5306223574149829f1ad209dc6b14311883a354c17d8d6306220c4e13f8d7c86230bec6b1826d1ade10746a981df04ee09f46b48d290532) (ReplayFast.packedGroup 6 0x403e37085f5201d43862e58740a1bf14143c385829177059445d50dd8ebe1c743a9866b0bde191c36550db91aa18e40dc4139858e030c08a807f010e04e286cc6890881435e29e86e11efa181e30384a082730fbc2a980c31f9e3e742148111035e197406b8139073140d62a980c3206943561bf84a3080620fc42b50cd81b203cc05e80c12199434e21986a30f531ea444e47d587721f5420150d181fa433e2a69034a19b3b4c865c15d0049432637d90c78e921d82862c37f1d65430e2f78740a1830b4c08f50bf8ba20e5a819d033094140a61f7843c8f9f13b43708545094a1f3c30284c3205142f62a6857c875b1bfc276848f0dc215147c088ab115a217430283ad094142ee06481b2a173057408f50b78f42163285ac3af10b942ce2e383968f4f1e9c0b850b1840e0c727e1c20b1f85425684a871ca11f219c847909106fa42be36c84b2a15b1e4c3e050ab8dc23e02854c62d0add425625f83b8a12317d4392508fa0e6219c2fa83b9097e1c8a843c3ed0865052e7de8fd302960e5a808c20706293fe633884329fdf171c1c948038056048c03a88030f5d3ebe1d083de9f330ca48474f87807e010c2564d7f82ca355603184e2919b0b1473f48c18a9215ea45dc15f004922e6226864d080610cc0bb88388fa31e043e848b18aae4242457c1cb21291f4e28687d2913715547f748918aaa35fa447c5631f0d222e28590868c131e0430448898abe4042443c55d1f3121ee2dc8ff88447088c6aa42cb83ca0b2a439c22b1f5d06de2ad81b683fb07840fe456f8aaa15ba167c1e5059d0b360f282cc85a30794168420183c20802102c1e1040909ce0f1827287070dcc1c1438586e60e121c3c373070d10d62ab8434894b123c25244a1891e12822b6c5550ad91d862ac87608377156c0dd41b38ab606ca0dcc55b03711d8e2ac87628ebf15643af44378aae10da219c5570865217e439885e906f21cc41b486191762182401c8bb1005209e45d88268f8722ec3e148779176222241fc89b107d131645884c490cf22c4457483b918220ea291c8cd0a45205e40b889090cb205c44347b390ce1eca40ac88f10291f1e44787c68f2722e43c948639172222a3ddc8b90f75163643d858c90c321dc2c6452390ca148a262c8610989217e43184c48f4b217c262400b8f4a002a3cec79d0015429e2ee820383c2080a2b3c5550acd42960a981b58ab606d22b4c5550ad141ae0c981c902ae07023b2c5590ec93e0637f8f809eff156c7bf50038aba400a81cc50b20d53ffe0eb90389ad30d0c6b4439b892a0e6a3ccc0390f313e5e1a08ffe81b3158c06c4ed38ac63b4a7c5c55f1f2d0e4e1bb839287330ddc1cc46d789321b5a6a9c1eb1f15047e24d811e83f3079c0fc421583d208522c0c55d0b0115fe2ae857e8afb15742be457b8aba15ea259c495096512b624a84ac8963125425843f786f60fda1cac37707290e5e1bb8396887f157c21f45838aba160a13ac1eb04e911062af8440887b157c21e44438abe110a222c55f08891dfe2b0877e8eef15843bb477b8ac21dea20ec41d1aa50b5e0f682d69f1b056c7c641c58ac607127bdc5631ef506fe2b181be8383158c0e041c38ac6070a3bcc5610ef11df62b0877c9153140c4544d5d8e1e357205bc1eb016d428e0ea80c1017a4286012813302aa060a80fc54d0aba076480f509f8086109284ec5090c321d0284dc121035d35e63a7874d0cfe18246bc873c838f158c0e340a18ac20d3c0504d838ac6058c1ac8d82a133158c6c144af89fe154424a8149095d425e0909092a12b158c06c80bd01de00940ae8ed2a127154c06181aea12306cc28f8434895f1bc4257508f82a23dde279855502ea3fec7bb508d87de10a27e2c56106ba3f12845c2110bd9422601e8096a10715440608147035d0ef62fd83bca0b3157c1d084e28337158c0cd500986fa0f82454c55d0a9611cc2be4833a0b220ca438c8c7108321cc420483590b2231a400c55d20111f56400883a8fa71c241a487d18e7e1d0c375860889571554454887110da21cc45888b50fa2417a1dec49500de13e419a9083098612fc0ba87d30faa226c4398835116a0ef4392837d0db212aa82fc4f9066a01bc2fd905e8ad715542b55087890202440c184df07cd421618b8756a107125427c83350bf6420439184c1116622d444d8873106a1f541de816f06fa0484256508189f20cd403785fb20ff05d40ef8722a0fb22b438e503f867640fa83dc55b029e06d283cc44f20b941de0908fd28b0f161c1b3507590320daa839c8b1106541c67fd816ea0df41540ba506d8fa222c440e8368a0bf417c0ba506b82ae073c0488182a0d3037c08948cb919a156446587609aef15846bb47978f2e12e425b818aa0cf073c0ab8563058a037c08981bf00fa02140cc8fa2a0cb0cac831c6ff0e4541862b1906084db158c1ae826ca0c30d7c0e0482f82ee20ba251c48f0945162e2ad858aa0bf130c391505d873e0efa82dc6ab115e41664588896a09b1c2439f47d986aa1bec198855b029e13e482687d88f43002c43387a08fc3156c3f05057829e05ca7bcc55b06ae3de26b0c4df0305216643988589aaf18a476248439b0a355c10f8d6082ef2334421416f82ee12e40b750558e162072189c4950625414e43a905190420dba44cc89b1131413e26784e10e7d))) (q (q (ReplayFast.packedGroup 6 0x47c614f831aa3cb15842b191e4a3df13642b084db0ac60d84153831aa3db0d5c56151eb86c20a4c18d420380ae080a8f4c55f0ac602a4077823aa3bf01648ef51e780c200928f2cb2b154a478e1aa8b3ca3c3016410051df8bbe08028eec33922f9476e2ee8200a317139c8c551d98402343e3008cfb90ca1fda11dc05d01d908c611d8d0f19e208c466a4cdf8a0e15fa11dc23b19f608d4669423b845a08ec66f51d79f960e5c0218270a3ab0f3c7e551d38a0e076c8014681873e113c21a43a58d020e9421e51d187aa171c02183989e5b075c88b4f1189de113c2b44f0f89de15ba77cc4f50bea457277ac8d311aa21247db8433096a15a2775c13f0aa214042568fd30ba2420c0d79093017a0e5c04890a103053b7e02185c707aa0e5a6e1c13f0959356e2d185950cc5354644c886e9a9f35441188225047a353a6a8cd51046e087c6ad4d519b8635426c8c03f0139173e71c8e51043e3a3a01dc5cf03f100ce01b803b0066364276aceeb1e1e09ec77a4dbf9dee36fc1438f108c8302dc3208d530a75376e13f8e249b8708ac76a4daf9b8636bc13f827d1bb536be77c82811b5d370e7968edf0512370a8d4c54909f615fa8cfc5e30e2d463e29f856884d707a40f3826aa153195c765507782a61bfc2788357233e13168c7856a86eb00ac83d81b90a3606440c78055098a04bc1ba90aca037219c3859076860313c422d90a9203507960f081e5060117c68d4886a8b1b17c42c651cf89f205ca83bc4f91f0241dc0b950278e921c84813875ea39b0fd4012431389fa0c4a7d1c045009212b20b0c15d038a070c0b08fa2a39740943be40d581aa036c01251c98aa23dec0ae8193099e05840e181af095a02a40248024a38f065c0ca8087810e01fc012468d8ef21a343bd47a389e615aa2c6c4550a8213cc2aa8f7702e600ac1d783b510ba145c24984030c9616343d1812ea38b044408988af818222ba005c00b0c01470e26784df07c91ef641387bca3830e9c06e843ea37f0a14771461d812618728dec481022942e60cc90b8a3771c8418b875a82bb05747bd51b98a6a1dea865c16121953fe622b83ed073e3fe28dbc0df038546c62a591b094f713ac27a8a7aa2eb45d439150478dc2411a8cec54b233946d6281847f0b0546ce4338722a36311e42c051af86fe3ada823d04709410a9613a82a50e9e1dfa8d6c6570eb1187630e848107c546ae267857e87af144c2b543c787ae0f1c27151a99076101a8cbd1970ad1469e0a8817289470dfc25151a5906a104a7b4c65706fe3da2624c5450a8e31228d1c4f910ce1c2c39184c302e546862368580a33f1454289818a910f1534443511f89d61b842a2911ea33b11dc2c0519b8a0615fa8ccc35102a60e3644d8368828f0e340a3839aa32f232c43451958e1621b47be51938dc21c821efc5090c320f7a6bcc7090ef235e43be5191801e026286ac4e921a943968728602a31f408c434508980c242228c6c37b0a7542ae343877c80172194005462da15618b47be518b8a7a15a28c4c685087943de37090f6a30f403c0b69090a30b1d0c3bc877d0dde17847f3518389c2071a8c0cfe70eed2046408880f0c723de64688f78a2ff1bec390517d840e09a28bdc58d1fee0e0a8bcc3350bee1c927a1c22f1e851a3e30d873c8d171a3c34585aaa2ef201c3d2517590be22d28b9c15320161c1426288d0a09b1e0c82651719f3a00948b7c0bf035d45b67db856aa2d70d140c0516982b2026a8b3c3a108794596040916382b2060a8b0c54f1fc212b436c837d2129457e28e8406a2bb219c8399094a21f19348878402a2b707540488180a2b30dfc74c515787da148a8a2c47b2289455626684e10305454e0248394a2a313840c2514f8a6e10a28a6c39f210d0d2e286861b06961d0a8a5c55301863f3c1f7914987321734214514781ca03a40125145818610a286cc46507de43628a1c7810e121d0a8a0c87d0bfd1f4638487d091131a24444513f811e0602099c15703360364099513d8e121dda89dc705218d403e8398867201d44e62ea8fd8a26f2124437513582ae0622899c44b210d44b609e912ca1430564850513189a614ea897c66b0efd44b61a48180a2570184134512986fa1b647de5127869e3f0a892c4dd088907061ae81c0a247125429d84ad035e012420890faa24321244698764a23f411c252511d80920e5a205c83b0c0a102c251911b8172426a88cc0a9018d445e23e854d0a0615f288ac19302c6444e1ac81c08f4f1e9c252511182c63b4a887c51d0ea513060b1871506ba0c621e0c4f70db212cc1be83c109820eea886c71506ba1dfa884c7490df64422885c4fd02920c4a884c6710ebd441e26e8742a20b0ce485851038bde0f92880c359216143fe38882d50dad43f62908760a1f702ac06350239f6634a47bcd0231ef1230627d88c0a1bb1bec3a484c510be234446188b521b943e63a486fb0ebd430601f80989f0b17147c2859b0de9057e0af90c0a1df02fc87748478fba211c45850f7a1da077c7c0500989da123c0a7855b0dfe3e0445588ad10ba18141ce90090941436e1ab90db18ed1306260871b02e943d637d8760a0ef1b6483b5063865a418a879c0bf004943c61bf90d6a1df0fcc21250ed82a20cb40ba50eb8df634b2874c39f0869439e2ff90e590c221fa871c0430729) (ReplayFast.packedGroup 6 0x19f42d54363840e0c6a187cb4716861b845a443078732109205dc0470175088636b85aa83c3078443941fd884207ca0a5c0fb2111040e0f582750b46009205dc5d303f102962e481f8807702ec01d85610ac614942648221014a0b7417082df1fa6069c6618361061e0bd46548cb1196600dc08181f30fc63f5c0fe805700b231cc8f48c98820716b42e085bf0b76346468f80490f6d029605d803b034e330c26d803b034e029426c85610ac6052c1b0831b053e332c65d8cb704ee09ec65881031991088605d80a50076136426481a718ea0c1c16e82e10e7e1d048ff8221199a0c3c67c8cf2860f029401d81a70176330c0a582b9197507c62e4804703f102ee052803b09b2136c1a78ce5063a0c6410382df23ca07c405d832f034e33020f8c4db0992069c0c240a58aba158c29284c906420b9c1748fd3014a339419c91e505720c1c56681f115950c1e2b0855d06aa2fb45f281f1a0a63df205dc56101760d5453240bb8ac628e2052c0a50076069c66140a585ca00ec2b0855d0ac60d8419e80a503e202ec3c58ce119de09dc68140bb8ac615841b08307067a029417a82e905ce0b6414c829b1a1a32b46828d2519d2329469181190d9e01642ef82cf1f820812052c2e5014a3384690828504fe340c1468cee814b15842ae878a80770294308803b09ae02ec64f8283050e326c6518ca502070bbc29740bb89ae00ec30880a509b2136c081855f0176482c29787f306c633f41448cd305ba48223f9ccf1050e3442297c4d90ac21574264852e8abf13642b0855d099233cc141828719ae345468b82ef0a5f1e2c3c686b90e81135e01d8611014a31f46438c8506c6322c081c10305ba47ba01dc0a509ae136426d84c9007631f414c82951912338c672403b8a5e18442af855d09b6158c26487f301ee07748f98299052a0a3c0c38ce300ba33940768ced001e09f41408cd71a2a095401d47f38c22029426c84db166232846528ce50fe647fa598cc7b191e326a308c0a50c220b945988ca1193631f46728ca10672479415c827d193e32741458ce2966318441728c7f06720cec64091e50572338c15082951661320626b84d90aba136c2b184c91986322466b81dd01ee0a0c6794c7f85ca184426b84d909b613246728c8919ae09f41418ced051e33ca308c2e5014a040c30882991935184605281030c2231f463dc27d051a3272308c0a50532040a118c6cf05a1040e08182311936334c13c82a3199d08c6141827d193e0a8c675410398fa321464082770546320a052c5610aba0294081878b0f1a0cf426b84d90ac2136c2b184c906c2339464482e519ae0a0c67986bf05123452081cc97014a14bc1188d03020631ec014861105ca0b9c16c82e919c232b46828d250d9e04642df8c7f05ea0c1c1678ce90fae08743f181f298ff15842b183608c23345c64b82e519c23394671827d051633ba081c55d0ac605f408181dc8463029464b82e505063382052c52f09b2158426d8563014a08c463f8d03192e32441418ce10c220d82648cd03192e09e46774c7f8a5e08c40528c8f051a31fc64b4c8f85ba052a598cc8519a609f4675461185ba47c2118c52f014a18445988c8f09b215842ae84c90f161d0436c82ef046215842ae8563167a2cd455288791675323e26c85610aba158c264878b0e820bbc8ee836096632cc42b0855d0f16186c3c64b318ac215743c6852d0d82149435c84290a5e02942b185610192184464781a50f720d842af855d0f161cbc30c8cd5199a2cbc5988b2d1676195c2248d1a8f7317243dc4c8f89b6132464781a5030d323e2b0855d0ac6077408786c10f191ee612e804103f1094612892028c2302948ff82e1029713642b084db0ac647aa052c0a51916321c1b18c85192e321c2b0855d0f161e348fa8d0d23fe1c6434b86b50d86323c64982ef192a324464085d90c5e10bc2da82350bfe19e4431887c814b48140528d170177340c1b18d12814b4814903920b014a14b426c85610aba136c29284c90f161e343a086c10d72186c30886190852052c1c981a519ca479418c82dd19b200d466e80bb0f7220a415c8cab0f3233fa905c4d909b60b84904c31919c9481e9028cf3240e0bbc1418cd6a40f13642b0855d09921e2c3c687410d720a1c68a520589b2136c9028d0d23fe0b84177831919ca34541448cd6a40b345c26c84db19ca338c18c828b05ba31fe670827d19dd14be63f852f0a4a06bc17682e705e232c466591ff050632ea8ffc4d90ac21574264878b0f1a1b0c3a051f58ac21574363878c9a1b15842ae86bf0f19342635d82c89a0f179c10a4cf99a0e08b466b4c758aba15848ff4221842e15842b1836119e6341c110823918e9084e2ce8213004933d62f2821499cf018402e82ae99bb3374673822d19f20ff46424ce7990e0ff46864cdd99020ff466e4cd989ae136426d84c919b233d41168d0899cb15842b191f519ca47b45da4ce5a3ea2da2671c4d909b60c7c16c831c99ab0c3c18382f2999b33346788cd30436338a666ccd5199a08b46724cd58442086466a4c7599ce31d4901c5e52403018410a51ff8f16332a83fc14f20fd47f62178f8880eb015403a51fb8842477a8fcc5bf0d9e1b8a8fac56323ea47de1aa8353156947d62b08b7b0ac2158c1a88ad4859b1f8c3eb82cca3e715742b1813d03b9)) (q (ReplayFast.packedGroup 6 0x169c2d1837b191118862ca859d0c41361609e8d211b09491e2cb859f0c4549162cb859f03d2079c3108268a4870074063524184aa02ea91fc0bd206146f604891bca47b34a43b2523b809e44e291cc65121ad48de39088ab1f6634a487e907aa46b0f6c31452338b22164c3a8523182923eea917cefd0506377a916c4fb1fea42fc308522b879e3e1c1cb43a387463272914c0b70a75489e31d8274969f17dc5a750b3879a42ca912c4471eb9488e107831ea44313ac81d521f8da21d4290ec05d012d2a0654b837f1501486e90b8e9ea43316442d086f4a42f389490ac16d1a8d484e0af871511760094107831ca3ff17440248fd88cbf197c8ff52118e922fca907c55105d646aa906c6651d951326264853a815b158405b80ad0a761d3c13a520b9f7213343bf465f8b26168432f52098e2a1dfc3a78f15040e0024156520789d613d461b518f8896463a902c0ad018d11c62388440a40715448d5cfbb235547fe2e586f49ef31f747bc51f7900e46b28fac175076e3a6a8f9cbbd0bf62cd28f8c5fb0a860dfc692512b81660aca138d12b04e145fe433917e8e1f1c3c855512ba25602620afc19502bd473637091cca3df195c68251ed826640e28f5c1cb140d47363a491cca3d3142c806460788aa0dfc3038568a3cb195c29251cd8cae1d4a8dbc2111fcd46ae7e584b2a30b14046894edb87463b6a8bcc4470bde0f8a8afc4f902ea1c8c03585ef04dd454626b8760a28b14fc3d14ffba0ae3fec3d1513d857e27426a7c6e11a9d27162fa85f7138943c61a88b7aa1df47dc56a50ed86ce412429250dba0920daa42ac50308d221527d5c355119612e47d550d7a0b61c8a868cd7d0efd3d3e7a78f54a1233ecc6949090a19b0d542f58521114d42c636c86e119ca2dc27a7ce830af23d3a850c54706de206c41d880721421d627aecf5d1d3d4286289915e91971bec1aa836d0b16206429088caa1230d54844d0f50a4241ea7aecf670af23d7283fcfb31a5206dc29090f4931f153427d898ea0c713e41998722a09b13e483f461383d6433c05680248c17182c3098fe6a06711b4344857d0996110a68ac13d1a2940ae1bc849709c5409e32886a69a4b13ac6924f3b98f6140485f8d129e53133c8504ed5898e13540c14dd79daa375c14282771e75375e7a9827f1e51363e6eb849f1b1d3f962c885990c4d047e0aa811e9f53131c26a81849e3f13348a842138426085278ac5290a7206ba775c1ed03d20c6a6b0c4cb1ac13b6e1f383e10b8e3f6276cc05d007a026a6e6c13d18f615442808d130ba20e5c7c38dc385d206026c2c197027a0d1481581809ad70ae45914d5f832a07b416b85a71f3901ee2bf857d08fa1e2203cc1431a41000603c800100f51c7e38f84b70e49353e2a184eb1a9d340e37f83270dc2340a6a7c5f506fe349681987249a470d6c38a815b067e42c2690c345227d347e06381ae81cf039c7c54d1b86a2275268cc1590106060a68bc5070a9a15f4042807d21a1345604a916a9a2704fc7dc4d11827a0d140c241c58386071429591aa9a1b1bec1aa87f09a0b151c278856910d6201c370875a99e711341f6864d0bea33ca681c4eb237533fe28184690af933f62a3837f208d33e636c8ce499e713d42a386e106fe457441e840299cb15346724cf1838a070c267852b0af933be41a84a099db11bc67584cb0af933ae0718693088533a67e986110db20df43928fa90771339627d81491fa5338e338844d0d4d3386237857d0996133c21f8537037d128e2a184a299bb167c0f481eb0b4a1a541564cd983aa3baa66bc6fb204d0a9605982a481ff03fc8664133839604ca66ac4ef21e1334e27c9178999f054c86d47d38f021f4a666c4ef21211f160f587c4842707a41094cc386a647b2660c4e721ad32ce27c9062995b154c8a24cab89f243b233ec54d0cf912a62e884a8994b1d2463c414b8496052a53dc4f914f5328e2a990ee8383058c0e0487b806a21ea64cc54d1931184627d861089b3075c26c40d9839603623cbc74906aa1e5a650c7df036d327e2218441074e47323bdc56708b621bc44c86aa8e1f1c4c3878fe71aea1dea64ec4951fc9326e227839f086522fe37d88bf082532660ec8b128e53072439448b987da151c45c4c97839e055c0c4819b206132561bb8551131f0524256497b8396064c8db497992f225ec328898e990f168c2ca8c870cc2324e1bb837b0aa6030c23d84248eb7151c3ad49798cae193c4bc4c878aa6321a648c13d1ad131ee2a88c7a991f13ec2a48fbc90870dec1bc846f01c610fa211c37706f6152c23c8422845f08bc421822b046e3b6a645c37718f532263a8853a930313a427a8980990f0ddc1bd80c3085532162fa87b6968709540fc422f9b0a3c7c10e8f0a8447353c5a182231db208bc6af4c8386ee0de428583e499031d8463fc4c3036931f630d826e98f714046e14c7588e22d22639cdcd1bbe09ec6e24b4986f60de48c44b439a9e35ac778821d1e290f7e1bb837907bd2cc612b81f090e7143424b83790e1a056c271483382c60c723f9c333239d1ede228905d10661aaa3aac0d707ea10fa36bc781227919f623781d90b0118462a484ac895312a41cc455f8bc218f42d5452f8a0a1e0c3849185209914963aa85130eb5136e32786a689b3153466f44d78a2614843f044218d06) (ReplayFast.packedGroup 6 0x298a540c5f70e3d101e2038165193226723f2c3552191101e0b28a81080e33e43f28a5514b633cc52c4cf994f6151c4d389a106fe1b842fa845722ba499a3f2c7e50a9a1c640ec867d19da1e22203ca8102ca101c4ce4a97873e1f52203ca9703b219342a38a5514b233e427a85f5080e149254bc1d924c12a063f2816514bd1f962a38fa302ca1f9454b8a7b1502269c4d089a506fe1b846a74a81928e195c5404a9782ca3fbc4a3899c8fcb151c7d181650a9a15d47f78a7b152e269c4d689a106fe1b841aa87e4952f15340ec83bc8fcb43243f284a09503151c54083550e9243247f988ce950329ec2a38a81152e1b84677ccef0a493fbe0b2871924c626727d1c16514a5101e1cf83ed08ae22f446388c502ee210441b8899086a101c82e86ab019202e403582b70215287e50f89dd1446283c37f8cfc875b0eb487b4cd389f63fd25dcc8070a4924fe4e586e113a1225e32385248f4f01ac3d347ab89f63e8c916468b90ce41cc39291290771059627c90590666059434587ab13f120c61bf8be28f570fe464c81d9128e2f0c5f885f508ae1eac5f1854306fe3fbc237883117b11eae64c8bc303b2153427d8149078633a4237839f17b11a2e0b290590666053c5fc85f38df643320b2d05902ca1a2c2f987ab112e24fc37089f0927f27d43268bb919a60ccc0a783f9138224fc68d876099a70afc2fb905b19a52ee622689ee912f1eac2f9833309f232640ec8bb90dc22eec5e98bdf08ae17d41f6864d21a619ac44b8867234632cc09090b1201220f244bc457112e0af435550098c9a3c5405c82bd21413be675c8e9b067218a25dcc1d919320ccc1fc8ef90c9a40245dc844d0cca3b241748f5ca01319342fa871f115a201c3ad4ef98a8e13e45ef8bbf17aa0dfc6a7c44907da128442b883f0cae100a3d5c7ab1932140c234854709f227c4370869322ce14d441e89d521ee01ac804483d8e2a0d6c3bf47ab8be60ccc3d5883c927f0ce43328f5c90b717d4355483d93e21f764f58d4f13e91eae2a681d919d917ce2a6894724ca15d42f9464b8e2a0d6c85545f38666151c0a784f913e2237446c89eb13de1b843e7837f089233f41cf83ed024604942508d250dfa1be442b87fd0be620fc42384030196033432590b68d1705941fa833317ca1a2c5f98d4f0fb91a2e3d58bc50d16120c93647dd978a1eae64c926c83bf1c940ef83108d171b841998547029e13e41bf8cfd0942349437f885b0bf62dec3d58b3d067247d40ec926c87eb05cc1fa86e1127d0fd619984f90df60d5491b43bd81c640ca0b2d271131e0df41bb8ce50dda1bcc36c84fb0666151c0a784f90a9a0ef464c926511b627d4326816513de0fb42268403107a20fc433901b118a1c844ea87530dee0d6c3a390d082cb326446d814709f61254199814f0a9a059434589d51a363e4480d80c90fba06e21ded271131e0df467286d90666151c1fc83bd07ea27ac77c89f487eb33941fc81d907e90ef64c78ce50de6052427d833309f215344a387850aea27ac46089ef077a111c1cf89c119d217bc16182e923ad49c638c926324d949be103833904cd49b64fd88d902e549ae3c290aaa0b341645d951cd819219ac7c851a19846150c1fc8c9903b2251c6018c2b06fe115c2fa8fef08de306c418c3ed073e0ee4418883b0ca2100a7f7ceaf1fde3ae282cd05913d115d63c2868508da46842ba857aa0b341642a38c99239a251c5d58ba5175e1b841bf8ef988ae3be4933c83d1186443a8e6cc9920b2151c27c8bab176a2e9437091cd06fe33ba82cc71920b2499c4f452698c9a1d4a933c14909f6263c672854d07f232640ec9263217e251c7c386650cae485a82cc71913d20764931894707f233941fac6650cae0ba474f41658e2a15342ae9059074211a40b288bb0af63e741fa853b0ed210f2932c7851045323e1be86d9191d498e0ec925aa4c311bc1e1525f8a4a230c4338725175e49762fa8ba4a4b746a41e1925989061e227e0c7491769251e3c2901e841b083418d405b80b6063c0c8879d0f8e049a407c6ff064e1c82305c5f521ad0e9e1d38a5c85ff0ccc433870b101e32cc7c087f306220bfc18186cf0232182a2c5d2510666053c27c855b16e6251c4a18be70dfe0af42c5836d0322206440e8fb3101a219c38581b906061c8c80e87f306220154115880306e9182e1688fc103c10e9e3058bad066649441d35257829233da305c60b175a0ccc1d3460b975a182c5f55255904247de15c836e8c17151c1a78333029e1c649298949128a1c5432b87a10e8e1d6446388c901462084188836f00d60adc15c82bd166a2f9c137c339040e182c13750898dc21d5a3b0c5470ec10e9e0a783690bd62fac40d8515074d410640d85211fe51fd609081490fea2faa3b0c3690ec217aa034c069004933de3798fb88feb1f3c5ee47a18ef241043bf476190360e9e29091f684171e843fa41738666053c27c855b0df60d543a487610416234446a88ab0f9a18e4390831102e61b841ba420b9f6634a484440dd88d633da03fcff7070901a645d820b00fe03741d38068a3671b647dd50d38d46434c44b84bf2365494e5d6835517d949461a88b7288e31a14238520985861a1c90443a391760e8a927c64d0eb5493632b8c6685f70bec10a524b8b2a167431152498b3a169c38b902a9913)))) (q (q (ReplayFast.packedGroup 6 0xbbc6ce8e9f051238ea5a8c4fb13320d6c103831505c20b7c7fa468b8d162d8c5e8468b96c61a2c4a389ec8d172d8c345833314ad1a2e5b18bcb0d162f1c370905116a22eda828c5f50e3e22dc41082bd06dd1a2e5e58b510786111c67286d909f615345db868b1186323e32785248fbf100c64787528eef1f7c0da45758aea1a1423685270a5210f426e8776a0871d1c3ac4fa7889245327cfc2070e2a0d6c18e46f78fae0b2a0c5c4f106aa1bec0a7909109ae21a437b818a9ed713c462b4d6b8a9635aa79dc54524413a9e20b81ae9b870e2463d4d6b99be20142be48b3878646a4402c4770f110efe37f832722e906263708545073e13d4459871f064206140c4812100d6488440283be9167151427a88ad116618147d3922120ba048403581829a3b030c37085450e3e3494456837d0c0a10949108537212d328e66c8501027e31ec0cb81950722009481891629867032c85b414787120c4c651814696a332644f64b4d969a30cc2fd8b50969b17dc2fa8b4c88e30fbc2384d038e8e1d5a66bc6291d4d0e8e231857c828f051c1d1904295630d444078ab106d1333e40788ab116a3ecc7db8f7f0def14542b546378dee1c545b984f10c6e315e2a0856a8d531a1c41e44378d521ea421b4c39a0a222da5c2c78523392df615e84da96c715942184b578a8e1d6428e8402969f2264462468b8bea13d4433868b097e40725a2c34f0f412cfe15f836e9653120c3c285829643115c82d4b13869e4822528c6ff06a20bfa50fc327066629421d3c4f1064e466203dc3a7062e01ec283813f03ae0fe463d854d0afa3fd44f3c5d12456370a03dc07b175610c61d383170a0e15340eb857d07f204f42188c7b1fea37341e78dc288630e9c18b81d70a9a3ffc09e807b0a0e15f422384d90e32279c23f846f090634843158a1f0ab62dc437f8153162610c415e8bbb17c613d432690d696270fe43328c3916ae315c92684f50bf60e7c68e9174943f0cc41938b2093cf01ec4f8492b86a22dd2492c6ff21ad182e27a860a8fbb31ec79d813f00860602218c5f5169d01ee1d383170a0e15340eb857d09b21c643ee807b0f12120c4f4435786ae2da203dc7dd074e0c5c283854d03ae15f426c871924b224943ee8317074e3ffc0d881d70a9a0d84283857d09b21c6403d87890a861b0419383551d4e1c6c6868b7880f7249403d87dd062e0e9c7ff81d70a9a141c2be84d90e321e24275849d091e156c236892b13f2287c37091730e92335c2188cce92571bec27589d919fa27e2492c07b0fba0c5c1d38fff0362075c1b0813d093a0fe4878892b124a0c84198832703022e34594808b06fe0e54752492b83ae1534283857d09b21c6492c49258fba0c5c1d38fff00f613ac4f386ff124a28ca03dc3a7062e075c2a687dd0a0e1c6403d492786fe3e7a492ccfd14311f7624e83a7062e141c2a681d70afa13641fc87190f0a1f7409e8fff124a0c840c0892708fe348404286650c560e54495865116260dfc2fa8f6a96272df41958b3e92572e141958b44924f1f744f44925874e0c5c0eb854d1ffe04f43ee84d90f0a13ac24e85070afa111c4f4847f1a42249449386e12341249e32884eb20b6497c6014925924e2ffc8f88b448fbb0c5c1d381d720b21f74370813d124a0c84198832703022c9c04789e4924b0e9c18b81d70a9a141c2be84d90f0a41643ee813d0dc213ac2238925124e0af45bc86ff178624a62fa9238924f1b84275849d091e1c642ad8b9f145630fc37f815308de348462d8fad073e17ec8ba4925874e0c5c0eb854d0fba1b8458989f88fbb416418b83a70a0e15340eb857d088e1f7482d813d12520c841938181125624944938d1713b124ae58989d492530e9c18b81d70a9a04f4283857d088e1f7482d90590a8613ac494892b0c9a35ac5968d211a062762495c929074e0c5c0eb854d0a0e15f422387dd20b62f0a494c3a7062e075c2a687dd20b213ac5898d1513aa346c37f8721115a22dc4038821249e44f41b347dda0b20c5c1d384d90f0a075c09e87dd06420c9c0c089e1125624a468b47dd874e0c5c0eb854d027a13643c285070afa2d8c84a87dd1a422efc8f88b36a12b075c2a68b1313e92d8e515847f1a422d8a6b5c2bf0bee35aa5b1cc3f23e22d8a82dc54306fe17d46325059862e3ffc1d35027965a17dc5df4f9f89d6150c2504d6ba0b61c9264ec13d193a31ea689c5510a023cec7c38186993b15840ad8715067632741e28f9e99e717341c94c6589ea33ca18bc31713e52d5628581d5027e051c68c8c7b06ee409a18bc3a7175a0c5c5aa8321027a456a5aac3a7027a0e9c68981d517ba34845f586e10a8613ac1d3850b03aa02440c1815b1ac249445aa86ff208e1c841be88ad07c2201c240924f17cd2d566b5865721d90c5e5d683a703aa416418b832106622cd409e913e862f0e9c09e831717ba1b845f54317874e2d5418b4c378dfe46ea5aac3a703aa34845de854306fe47cc6924317a40e07546328c371a422d5432b85fb0a4a0c5c392505987f2373219fc15b012a0cfc7cf5033867e44fa813cf9d19b1344e2808d13027a0ba48ad501b86c23ab2804c8cf100e3fce2a391ac9fdf07544f9440782b60cec0c343a7880e0e9a6a7c2bd204d33e637d8d2920fe47343b24cf38942215c3028fa7115a4252203c40702ca) (q (ReplayFast.packedGroup 6 0x1e823eec50111660c8419883270302061458f8921123a02540aa8159011615448b887dc916714042788c5710ea208443588070a820e9c1b48921123a0d3c8c28cf70db21bb46be8d030c6e1dfa1bac1df067640fc2a084f101461c641ba878b12b625745f28ea3027a40340af86e1066206042858b3d011602045e28f9d004a181c5e886f38aa645ba1bac6f3066213c462b886b100e1504051871906ea1b84681880d8e2a0d6c3d04375a07e0dd2379c4f118ae21d4410833b207e0da41b7834f20960b8475086e105720dd66918b3283bf0dd40ef80a30e3220343798a5d014649441998b730feb0da43fa881c8de71bcc42fc3a7149520360d890f10f16406a379c4f118ae21b4385833320ae048443a88210fea248448e86f306de0ae458f89d5075b11ec1d647f5829e2942379c4f118ae21b4385833320ae048443a882110d6201c05183a706d22db41a787190cae3fcc29287470db21b843d08b71099a3ee21bac1df01461c641ba833309f21bcc62b887510421fd43c58ea3067247dc59e47f589f20ccc62b886d0e16415c0908875104206c43fa86a90a7214c41ad868700763c5484987c5017e0dbc15b82ad056207a4107865f01da11945a447f5866613e462b886d0e16415c09086a90e8e0d6c43a882110d6201c2a0920906de1d6432b82b9165d1bce19980a3086225144a48bed17921fd432fc6a90b170d6c38a815f1e2a02fc06292131176009416c9222882b1bcc1c784b286eb077c0518a5d09e2150462b886b14ca0dd440386e11a061aa21bac8751042296c0a4835b2412290c19891f683cb11ec08841df81461c643c881df0cbe217c1998ea303ca1b841748ed083cb028c20a833309f2053c2ad858b18ae21a44368fb3101a1c2c8e783110242154c45986ff06a207941ba48b396e20c4c3458b6a882b13e40a78b75082a2f9a42fc85f00b6292a32fc71901461e4445986e11da2197c45986e109d6028c52f8a5d18ae21ac4038c8e9167077c38c80a30f2222cc199814f09f23a8c19c88b50aa622dc62b886d10ea1c2c41091cf0242237459f8b3291bb1c64189868b0c52409c76248b78e322f7459a81490bee0c4c6ab48b597be2f9c59b8149062615042558bbe9167077c051885f94be217c52e48ad857a0daa42fca5b02920c4c52a85f50a82193c15e877a882b1bfc1a8841518ad1a2e22d908e8cbf0ccc1748ea28bd704848d141df8e32028c3c881df093a1b84768865f1d96195c3278bca83bf028c2f581df1796295c19984f916da2f1c5e481490dfe333c18086d91f762eda0efc71901461e440ef855b17be01ec0a484f118ae38a4434886d1f661c2c52f8333029e05d45ba894b0dfe0d441ba45eb8e32028c3c885eb1796295c19984f91d462f2419c854118ae2cbc43684ab0bee219c5db871f0db248c45e345eb8e32028c3c885eb03be2f7a2f5c71901461e440ef854700f605242788c5710da219c3858a5f0666053c1888ea30672483c59b8e4b095608dc5df91b30e3d105617f886c83bf193490640a38aca028c0b485070bd61f944678605082a211c34585452442016c09081df11651a2e28390bd0aca11f403d8dcd178d17ae05181690aca10542f5805b1ffe22cc5c28b7a8bd710540518507217a11dc4564415814605a42b2841500b63ffc45991d313a91056051885f13e222b405185070a9615f47ff885f0286322c3088391082e1054345832706a2054c0d7818d0bd51a2e283891d219e459434548ad8146141c85e8565115a028c2838549028618444f38fd2916710c45b6485f8a0e42f48e9856508fe217c456c431178d217e8e98dcc908f152c23b857c80b71b842a284eb091e156c37f832706a2054c4079047223e22ac1b980391f66203442e8f7f0372079402d47258f82049a345c2c913c20af43278e828cd30ae415e89cc87eb0df42f78d2483bf0cec33440a38e32028c3ae81df07ea05cc92d88d883bf028c0ef85450dc234320efc0a30eba1c640ef88b314b5077e051875d0aca1c640ef925b0c9301ec4d141df88622a0a051c68b1152028c23b919d07861e1453d8a650666053c5f2895b12ba2f1437087cf03be048459e926d075b030c1639093238e04520efc33300de17ec0ef40a38d161c64051878923620e0693689ac814722a45a88a7b075a22dc4fa89f10dc215140a788a90702028c4f5438186661f3c09181250dc21514247814f0ab6111c2318ced0bea319439288d911ba27bc1c088ad116a219c1cf880710be211c37e86f9019a032c85b874b0c921d4a676c8a913d522de4ce83ad91522d4453d855b08f24144199814f19da22dc2a286e1075a028c5588b6a875b2dd41d68bbe916f0ccc5ef8b711776030c37f83510bea407482688b700d6208408a82b706d933b6199814f08f2152c454871919da151437087cf0242415405180c31a3a424c81385371df141563708719177e030c68e90930bf614dc59b8ef9884a10a419c85cd1d4248643304ced88f2152c454871917be2eec2fa8ef908a233b45e950518a962d44454847914be1c6452d86e114aa17d47c2845119da2962051c3330e3217d46928725116a028c18883b31f093fd682a836e9f0b3af47c28eb896c7152c6764b5187862d441998b6296a30f0c23c8ff506420cc41938b5113353fd61e18b63931e339420b841505d2) (ReplayFast.packedGroup 6 0x201c41d805b05fa2eac8a2886b0c0a0cd402d87191982335479d8b2b06fa2e940b6861d01261e446a642fd8292195c2a885470a4a1d6436c851d09663eec1be8ba508aa100a085c50f00b62eb4255875b11ba13e40a7805b0e3215043d189a310d221ac43681211f66201c433870b02ea01ac4a388b7139a030c849818d20f606cc064810d021611ec3c88ea31da20d3416c82490dc23a5473082fd1701251e27c870b02ea219c4e68fb891bb016c5d684f9029e016c38c85410f46268c435886d0242201c433870b02ea27347dc88dd17561b84660871f1da20ed44a3878a939b1b6438f86d905de0ba42928e3b0c9e08dc1d6475b89f20c5c0a7914510da1c2c0ba806b10ce12ac02d89cd0eb62e9466a8baa939b13e418b91451346048443588071f721b648f248b796fe18b460444ab8956143e02d8a5289571c64255850f09ca016c45b88dd02422eb44d1c5411ff523765d688cd97562e9c66085530186424c23a837d1f6122de0a787190956143c272805b062e451443688670e1605d4035875b97561b8466091ef0e3e0df48bc44ab80b6294c27284fd029222dc3ad805b175a15442a087a310da2e9434584ab075b24bc4998ba716560eb45d7475b80b60c5c529849d029e4514434886b10da20ec40388670e162e9432b8b69126224b43ad86ff19661b6c36f858c916f13f402d88b714a6016c5d2805b0e321e2c5d6854109563a8c19c8b2a916f052427e84e500b61c6445b88cd11ba29a2466c14909fa016c38c89471346052406187191199268e2678c0b0a8212ac5a0898786723e7a4a3cbfb11bb030c466cf15101922de02d831714a6151c2a88149228a21b45d2865709561a2c22a8b2b175e0ce47518e9f0d7a3a6a45ad003099a11e41e180c31932153440890931e2a251c29b84250852173433083990c6a010c3bf811505320432418c4eb2325204664c854d24b6030c23c91b121261e2429b8cad084a197435f8399008604523fdc6e116411f762a3910e8f9b13d467e4431a1e6433a20fc66b0d490c0e2a9813d068a06040a080811f3a06bc08f90f2844b2d546e640a38dc2203a047c6f505e5016e2188565011e0894051875d00b61c640d883610fba0d143e6841f06051f76047805b143e1f72218c08f0e32028c3ae878b03620d5480d408f88623ffc04747cd8a0e35aa379c02d03e5023e05183550e321d743c58ead044a085c1038e61011e3a1c146829b053239d47678dfd014e18cc8ef87ef0ff609ca047c225040e10c402d82b713f20ce4819808f05da099a218c4310666016c5314431844a0ce4051875d0e323a8c3c486f308620b0c73c46f38e32028c3ae82250672237225ccbc310622f3a218c2b70146089419c805b040e298c37d814f212222ac3e6915e844b016c37988b700b62cec25c86f301460d5437d805b044a0db44658fab1032054c2fd85f71a5241fc5cf8b8b0eca11f467c8b95085e23344f242258972016c05183550de60892181c4311721089637d875d0e322de44fc81531ef22044181925b10ce089445a8be289731bcc051805b130e0cc402d80a30de6261c1aa82b906da232c40c881f0972054c6948fb7173a26261eb90f4930f2c9c83b8b5c8de7016c379833116751bce37980a30eba016c38c88cb029e298c19d88dd9d463ffc3c546f380b61bca45bc331064e2c9a45ac4eb0e45162e8a484248147016c05183270b162de20a0c08b028206023fac6511d05162e05183330662016c5fc805b0b16298a0b2c4790785028e05181650fba159402d807b179e474c4fc47dd80b62de453183510fe90596051805b17f2016c7ff87dd14c605945e788a917861c5438c835b24d63a5c5f883390bea335a3eec34f0e2a016c531816524d62f3c5f888a917860af43ee881d06dd1f76433870b20be2cec19c89f9058239e2051c05b17d6028c02d83a716f105ce1a88b788147016c38c80a3067605cc3c58ea306622d9c09e8d211465197e233875482e7016c0b983310b17348c59d417380b61c6419d815b0e2a3bac81f813d201a142c3ee8bc317c6256438a8b451e2a162c5e7915322b1028e02d8bf900b6197c0518173024213c402d8a6317c622ce8ca90568de70ae459d465f8292028a1bac5391019028e02d80a302e70ccc53140a389e2016c38c8a630146053c19c8ea30f222c4c1c640a394c62cec0a7838d12ae256438a8b450b162f3c8a2925510e9016e38c81b10146016c3ae83550f163ab41b08173027a1f9446a8fb71ed605cc81f833b1d460cc459a820702b63c7c18d82e11da21b845ee41738fca23547db8f6b128605cc52e41df88f6109a02dc1df027a197c1ba81df0146016c1908331064e0604591808f13bd016e0b486f317ba016c5b946f396e610c463d918517920e2436c8bbd09ea2ac232fc37503be028c38c833b0cbe1e2c751833116be26244c3833b027a01ec0af8181189e022c04086f28cbf077c09e81df06ea028c32f833111651bce0128f9d0de522ce6918b348cbf077c19d815b0e2a3bac1ba80a30e323a8c3c884311292197c5e447dd86b63a5a1bac1df06ea0e9c3ee8b7a8c6f13c462b886b100e15043ab874710ea208438c83690c6e2d123eec13d0fba0cc41938b1f1a4227523eec0a30fba13c462b8875104221ac403854101461c641d3836916e20d3c3708d030c6e))) (q (q (ReplayFast.packedGroup 6 0x15940ee8069175e21ac23d80c317562ecc0dac8070dc233041be8897084d01a6278806916b9042e26784cd220901a627880c30aa605241898ba510da1c2c839886710d205dc7d989e502be2ebc529847b029e417c59582c700d21b640858bb280d324bc7f084b309960df41c8806917520e7c22783bb116201ac064810e82170ce40a78553125e21ac40388691f6612540af8307176a158438a810b0da614943a384d70c8e14ec1a7842707e63f0c4f0410b831a042c89381b4860f1504435880708250c0650f83a7143e0c1c18081d5175e22cc1d58f7d14050eae5d788b30dfe054c278855b10d221b44338a5116562eac247885d14160e761ce84f10dc2330438e837d075617bc5d2850b1f0522ce09e84f1062622cc5a5cc57119a300a459d1850db204f418986ff10da219c92e871c8603287c18384f10aca06c40ee8b4b02420524459830114da14f47be886b0c0a40ec53a4301a0ee1bfc278832d20ae0c04385886d1efa15bc6128bfd088e114c2cc8c14916713c45388c1f065a22ca5a5c553175e2d2c5a88a5296bb315c5d94b51975618b45d94b4b8626294c1968b3317491fce0a787f293470ccc4d14b49829e46543f94a1f93aa0754183885f89e22da45ba885f103e3edc62b8b7890bf0af41b7833314951abe35787588c6f1f1c41545db96f21b845b84307860e176c0ea885f14a5176e4f4851f874e275228dc7470da50c1e2b281b102d2077418386ff16f20c1c37f86fb0aca147c5b483330a362dec37086368a3f13c462b886d0e16219c43481771f661bfc23d80c3029e052418985db06222dac035905f163e0b1c08780c90366147c071868116dd176e37f8b68860f0c1c0b484f11766287c8cc8b78860f053c34b83f90ab6176c1838bab0a370e9c5b8430789e2315c436870b10ce21ac40388691f66150423d80c3029e156c0a48313060e0e9c831831116d601ac1d782c510ba043c28d90ba860f053c2ad8ba5060e1c8c0ba83b7075e217428c8c8d1a161d6414482e519b52d1610882ac8bb713c462b886d10ce21ac30288690dc21c7439083350bb5068e1f7846103452cce27885f5119a116c43685eb211d176e2a084f1091e40ec660885d007216cc2ed83ab0c020e0c593c82710fd057e09b815e96470fbc230916696431c5410382b3054a0ab20d1c55307120c4c0d1842488cb0fbc2329188962735ec782821d1e352ac62fa877a82830d140a04a9789aa056480a4a838ce244848434a7b827a0602528c5f720c9279e0aa813503052796649897093c30e4401249df805a16ec0f9465f864e0ccc52740698cbe01a2254c04d095127368a2807a9313468c40e494785123a0a46ec2bd14bd233622d856e916f17541cc48b5902e1fda256c4ad217e3f4a455c39f1e1e21a40bb9132911345b440f481189e2206440f8d291f6e26223d3c1ed03d20c7a3adc35521e1173623d86cc8b970d545e24599874233aa287c2990efd01e603c805b176511c609e8d20811f038c444407d80f6304203cc07900fa023c287407da3a601f20c4c0e308e101e6047805b0ab601f403c859914d2302424786e109d632645fd85cb181a17d40c48b7f02a61bfc38e88ab1a522174805839d073e304c603846f19d5062660685f50a0e056c85e8507088e11bc0c48c068b97141c24190bc88ff0e7c22483ba80f301f4047805b0b3229a41e1847f17f611bc603839f09ea120c60685f5088e152427d8079207e050c5a08b7f065633a22ccc07d07eb159403d43e78bea0fb454b43ad8b9a172c7de408f80b6023c5d9431788a24172049c5cd0cc1023e03e805b011e0c5c049807d00b61b845d7900309f611e44548719174a17d47c288b508a205148a58ba8862f400c27d8baa827313e419686ff22e9024e09c805b01260c1e1968b68812701f40478b8509060f0c34b80928273023c03e9003099e13345c288a909060f0c34b84f9029e016c2ad809306420cd4775830712662eac5d28b2b091e151437082c7027243741cf8ba8860f2e1424183c309f21c646128b4b018620442a286e1058e04843d38114812701f445483f9029e016c18386fb17562e94840809307590c1e38c8c251022024e09087ce811f016c0b4807d1f462e9a03ec05b00fa0c5c0498719181625ac4b68ca3183a13ac3708545018604f4849808f0a6e22dc3ad8790844b1664330411b8186154c8498181011e14dc0428597060d023e6b7909280fb0894049805b0186154c2a084f10e3204f48498c870a6e065c0ca83e707ea1b843ad8791116e0604042807d2062046c2cb81e70b52023a45bc2e905ca37ac789828904fa3dd479e87e18c76354a3adc0c30aa611ec65684250c8e0df467743f597560f9e4978ca2844b024c02d822517562e9c370813d0a8213c432b86071a0a2e94223850b0122456c6b083e107ce0c841fa4225925e089230ec5530a6e427c7ce42fd8c8e31cc14082871e41042e2a985371f3a0e4421240938a1e042c04982fc895715043f042fd80b62eb42a087a310da21ac30282fd09f20cd402d8bab1e7604840b688cd075a2e9422d900e85fb016c5d685410f4621ac403805b02920cd417e85250c9e0eb217ec5410f4621b4385907300b6052417e43c18d861e4217ec6d91f76154419a8719075a2e9434b845b07821e440b68e288127042c18b914510d6) (ReplayFast.packedGroup 6 0x246c48f81b5069e41ec0dc836d0322063c02a879d0f8e04bc3708cd5041a1c7a0dac4f118ae21ac40383a710be3fcc8f286870e8e1b6490585da83471c6452b8b6d029e0ccc406831100d624ec49c836f056e0af415c8bcb04de2cba085c4f118ae21a469487e517a229940a783330ec20ccc1a781b509e2315c4348d290fca21d4410886b100e47941b786d903460ae47dc810b1679083611e8802828f2ecc2a084f100d2051c435880701c6075438c8565041a0c04189880d0e8e46b2189c30109e201a40a3886b100e15047e091ac860301a45d3420d89e2051c436870b10ce21ac41d8869174e2da40a986ff14a624b4498832d1f0232cc31686d90dbe1b6c5d58fbb0b1a2e92071c1b10aca0774034830113f20c4c07187190aca13c462b83a710d621b44038867041a147c1bac80d067f1d1c7f9420d93b6348c1068b2f17962f1c370868a86271c642b284f1028e2ebc43588070626282c2a089ff067e193440683a10e8e1d4a19fc4f1028e21b4433886b100e20ec4348baf0ab615044ff84590c9a0e845b487530fba054c37f8a510a320df4595885d18f60e745d5431389e2051c435880717660e845d38fc10a8249a2180c06913d2038c28f89f90d521d1c2788c5710d6201c7f989ec841b0cec0ad8c9d1a2506d62788c57074e21a45bd8d290fc9051e62b856b0a7e3042087c2bd06660dba06bc497231901a60a381d513f21c6418080d7028e0754106813d021e15943c8871500d2154c2788c5710d621d44038821034e27c43708cc10da614941be87470c8e1de4233834f067e19a41b54147821e159418080d700d206c40ee8147024205240c48a6316922f8a0c4c4f10a82315c435886d0c0a1c2c81d87f314b5051e278814717e2298c19982bd06de207c7db8f7d119a0c4c5f141478e3215943c884f10a82315c4358875100e20840a3836906d60ccc46e414781861c542a9834f0ef21df43a385350eae1d6464386d90dc2191c21581890d22051a0c4c64f17bd051e38a8fe1071e133c3d38fe6821f035c18087190aca043c0ea820d13f227c4370851b1019043e06b8069060213c42b281b103ba030c23d810f06ea051c7be886b036a298c1998368828f13c41c8810f0e3215940a3818886eb207c44d8fb7029e315c53141478ac2154c278814706ea298c0a7833307190dd6323854118ae21ac40387590e8e135c4598a5a828f1c642b28374821f324c23d80c30e2a1c642b2834f028e3df4435886d036a1c2c5318957029e20341628687062214d40358cad021e19741528b451fcd051e2788147072304840a48a5b13462f8a0a3c7190aca051c0c4ccad0a6a20320a3c5530e2a0d3c1c88c930ac213c438c86470312051c36c83af118e3edc62b856f17c62f64227831386262f0a1d7c6470aca0ebc5f18541208620321d7c65d0cb61c542b084951fc212cc20784cb099e1d343d38d750b561df435c908a828f324c23d84f1075e315c2b78be312ae2f64227814717850ebe649847b018621a4435886d1f6605dc40388670e1614945318be312ae2f640a783330622051c162871f00d62f0c1d7810f089e032445843918a6e14e4656877f0d5a1de2106c15b0e2a0cec775813d02be15842a98495230a140463d8dc319ee322c0c383911afe026c7ce802507e614ec170820d1fcd1a2e1988a8081af01a406b81d501c7038c4fd41a38dc22f92071c4f10df60d5469689f881af01a42b281b103ba035c0d180e314ca1c74436886701c60ccc345896717ca2fcc3708ccc8e3b13c462b8f7d0ea91a2e07180c310d221ac34584751789038e278818b0df60d54696875515363df4071923d10d1068e44b8a65112e035c034855309e20ccc4b48c570ade31c42298b3318c2068c38e496980d20ccc44b80d70aa621b438587f302420c4c5f98b331789225e06b81b10aca077403484f103161bec1aa8d2d1536038c3b288d51f6e15bc46684530e3a068c54740e38cd619c40718a8e8eab2a540c58c6c81af13c406b8c5712ce01a206bc0d710d221ac0d8856503ba11ec06180690d1734a44b387e5036a2f9206bc06912ce1d544348d2910da06c42b281dd00d20c043f2910b0d16113c3858867192611ec061815f14ca2f6c4ad814f0622417c7e783ef238201ac59e8391004a0b1c06b810e8eab1c642b2878b00d2442c3aa889712cf298c0c58bf8912f06c42b281dd08f601a444b830091671254323840f215e149244bc8691a521f9443a882110da1c2c4338a650666417c7af83690672478a3aac68b0e3b31140c58a7e8d1721a469487e51789119e215842707de122a1d5c74710190e8636c86e1230a2eaa034c069071707544f440698602057c27885650362077403483ab08ce3df42b788cd12ce25a45fe844708a630547e783ef074247043aa838b0049119e18081b10aca077403483ab0d162ecc22d886d10ce13c42338bab14a61b848c3468b860206c42b281dd00d20eac5d9886b01862eac5d284750369119e2a0886b0c0a13c481d8baa875713c40a48313169621b4839886702920c4c2a984f1174a294c2fa845b0d16458419084cf176621b4433870b20be2cac22d85f510de22644348d290c9e1a8c33583ab1f3e2ed21d5d1091752038e0718467060f0fbc2204069836215940ee830109e201a41838c571efa308a183c3010362)) (q (ReplayFast.packedGroup 6 0x1b0c31482c9051e040406e8df11cae1a6c2178c5900f22c0c81c911106990a4639b8e6084cb178414841ff8e6e38a2052c3051d2901fe10c81bf1c32393c0ff80a5060a01fc73b40a58bca085400680a480ff17242f282650c4e0ea465d8cb905ea0c2c0138e7d007204641758e85126216f424f807f101109962f28cbb19721ce419e806483ff099439b8e8680cb07fc10a806509c5099670c8e37006e393c2f28cbb197208640df8265042a0d34032816909fe009c31386290b5a17142e183d105b239da1e8ce191cfa3a1424f8e8302323a1c42f86c107f639fa132c5e5197632e417a830b060a009c73b8e7d04ca0ba474242658b82046401b849f0d9e24c4404880b1fee1d143cc83850dce0ea432b86270b863a0a10cc219134606fc186872d099a13840c1834c843306fc727821904ca178c39680671cb6137426686290c4617242e38e3307c20a246ca829b82020b22148c0671cb61acc14886231c9a172413f8e32843306fc72782190592393c132c6c31cc1086639685e300ce396c07d8d950f720a2471940678d76019a018c299053600c20dfc261049e393a0bed1fb03e500c618489a30e5a178c132834d02f605f417282e9037e160c01886290c46019c3c783db07aa16441e8828d0012109c10c43d185920aba018c58304ca1cb44d18309069a05ec0be82e505d20b6401883db07aa16841578d09139a0ff413282af1a1218ec725803906e60f442e086cd1d923a447378e5b1d8e37e4367811900b2177c31980a7216d1b3613f8e748c77237470945a1851a18ec2d086cc91bb0abc70b8d091bb500c62c183090e5a099416c82e905ca0d340be817b02d2178c7f2862711ba27942c985ad0b861c5c3b78031007a002406383f907fa280c70b8e2504fe384a501c0390c563b24748849f0232217a315ce7504fe392a1fece3f00673acc13f8e68806300c46cf8e3f05123aca018cda9006200cc14686c51b5e18ac08c8a03093e217c1fe8ebe94073b241448e488c57385c1408e24806700cc743458384ca1cb44d18309069a05f417285e30122280c7f28627055e170c2d080091d0e36a4019c283006506fe2f184cd037e024431386290b262ca438b41bf99a647442668583055e18ec0df83db1fca18a43158009108e086610c8e86943f362c4498d9a8433392c7658eb71cc236a42008219138d160e26e84cd139a337c2c185270a960f6c3628445091127362f1876f0d862732501c091058a18a20dfc4e1099a160c2be876f0a5606fc1b045a189c21dbc8cf83610b42354c0df49e5802a003c04d463b83d613842e1863b04ea354c01081bf204a0d824f0c015001e025a4e6d19f0b26188a4d1c30d04a125a690e805d20d603b24b3c17f07ba027a49cc119025924c636782ce925b16fc01b81f284070be4101491f843607ca48dc325234d23762e38626880b20ec3028404919b072c76948b382c603ac458c193038d038623780e0913706148b48180912f0d6483548938232127c367812d1fb61b9a42fc12d0c6e0e1a42ec119024d200e00f8011018d1fce2268a828fbb2acc557864d155517c61f6844b0c9a17c42b646678cce334a101cfd70fae080c2c482ce880b0dfc251911b0809079606181e48f2f07648d4477d83aa328a3bcc5af0bba0edc34e86008eb716cc0f08383104e1fba3aad12b04e91c7632182748dbf158c0c980d68db713e419987208af714142a6857a8d53143439f40339c6e146c7224031806600c46c680391b6900c601880351c55070e0c981c28a370a1c6c944b59c92384c24f8e3e825342b4094446188c23eba219c893113a05dc7db856d0ade144425a8432887f155c29f915681c3038428d81d30a4e14ac21f84df037d1a860e691168d2307347bd4029805216bc200868b876a0e0a306c353206e32920ccc48321bd034e1a480d30332325a2edc5050f0615fa1a5c7090f020d2a0dbc355036d166630a860d1fcd06de6948fb3036d16365da8671175d156e2a0856c8a3f1d6c877451b83a63382251c4e9094514660778ed889ff142c68c440b8a86102a235c5512245119e2a0879688b31e046bc440f8ab245ca049c09308490f5e892877c875f132c88343a786aa19c41c643a1a3a2010c1cc85d10e8106de0db81b90a4212f21cec7410d821ae4213439188a62df21c7c61b0e850e367d98d290ec61d942908c7e86eb34a4350436d86aa206440f889b1a523edc1eb84bc862717e43bd43018c9e09be3a48758841b3edc62b41b589e60c948cc41a39f260a74591419189fe3f820c4c06f1f3101b6036812502e1051e0a781b8821711ac2cc40e386660cc452340cb819619d485b40698312042c071812100d213c409e8149028e21b438587f314c506260858bb2828f15ac7be853f1895042e071810b024204f40a481888217038c2a084f10242315c4358605207605245d540e381c6042c0ea8a6301c6051c1d3810b03aa01a438c8565029e0ccc4b38b79101a2f3c4e6886d10ea1c2c410831112ae2564035836f056e0af415c8bf104de2cea085c06901c607540a3810b09e2315c43a882110da1c2c4358807074e1c642b281a303220dd452541918aca01a407181d5028e0e9c2788c5710da1c2c43a88210216068c43588070e320dd42788c5710da1c2c3f9814f062200ac19988751042219c4348fb3074e) (ReplayFast.packedGroup 6 0xc3e32082b31d01093e59c8713145217e45e0419583ae010c283813d0306055c0ac8ed503023ffc26c87850bc616b42b2856108361f1417282e9230a06546eb830f0bd207a410a824f0b3a179c85182b101523ca407680c508d21c4c55482b3180217e461445e98bc6075c26c8043027a06041749185032a158476a87c50b5a1e1420d82e51bae0c3c0d0854d044617a431441958086075c09e85611daa1f140d08507030605647ff854d09b21e142f185ad032a18a467a85e9915210e415641958086075c09e85611daa1f142d6850709b206840c1815702b215340ca91d308c602fc20680ed134614ea0cac04303ae04f40c082e9230a0b942b08ed50f8a16b428384d90f0a106c0d0818302ae05647ff854d0bc610e415880a901e603b423485e90e262aa40ca892b1ace08dc7774195832a17dc2fc835117111c4e77888a31ea117a66eb8fad032a17a4320caa90fba3d422f4c351163d10e62b08769015610e429d41959e8a3d2434c8f46815b16540fc404383ae16b444881210086023445988a909b21e1433280ac8087075c2d6819501ea010c39645338bf2285221dc1591aa90ace03d8b4c832b224409081d70ebe15340d78193031a3c542d685e309b21e1491a8d991d022aa40218df500ba02c404d843b107a010471b81950efe1c4c10a82ad0fc2251a0cacdf5069e0a9c6508e4f043e270a021c1d7112204842a6875f035e06540cb84d90f0a141c2f180c905663ffc02185e910210ace448812103ae1d7c78a84d90bc61e14159877f0a9a06bc29985070ac2010c3de86410f1d0ace06482b28ebf075c2d684d90a0e00f407e85190136056403180610ac232e43af84e285671dbc38a876d056522ce07a805d0a9a026c4548469016206bc0548d1e816302c40c980ec9123075c09e8e18815b075c2d685e309b21e14283854d008604f42b08891035e03f405688b3079222a40639205015e23747d490fb134f1dac4d1c769056122ce07e89e51136026c063817905ca018c20688b291bb05e417288b399a2212a451c27f1e4902b6448854d03ae04f405681ae9027105c1e78dcd072902b665c8e83015a204a448c50703ae13642f1854d0f0a010c2b0853903421ef42f4878e902709fc731478f8f1e38da408c771055e339c10945e98a7214cc09e8fff0a9a15843208d530bd2168c39947bd827a075c28381e705ca07e40c285950de5010e09e8f87011a010c020803d0c523c540d78e810f7a38da3ffc2811db91ef629b85330ac21ef42158e83051209fc6e88dc10c82354c6ea92190d32363c6338657188d1ef63f0878f9cc609f46cc45e98a0e13643c781d70b5a158439a8d1705661dbc27183c920310ace3bf82b30bd248023c7c5610036167481582150ebf1dbc3b682b28e6713642b087330de61dc439a4739a496491c379473382aa05640eb86f30c2607a415546f38a9a075c0ac8733219d16fe2df86f28e6b07a40f582ae8837106c332473382aa2a5a21ccfa108720fda396c1d71be91ba6408836a849f093c67a46e7866e204c49845b1805616c41da849f070a2c9c30146cd82ee34a484384bf0ebd1aee2a681d90af918ee0ad83188747152c1d1420d841a231a319c4f121d5189e444836a860f118c18345e58a9a07342bf45e38f0613622e0c35f20d516b628390bc8b43055c2c1c13d09bb0d246b8449b80d2016a1b6c81906da224469484b721f912661ac88b288bb0c947f443e18df60ccc45343c782c6261a185d1830efd0bae1aa838d20e90b6e32e85aa85233e1c25642198a923e1c91641ff86e645ea0dfc5bd052103762cc877e8113269c4e5806f142101fe2e3839880cf0fec1d98382804f06fc10c807f05ca0224013806703fe037467a828b05b613fc1a642db8c521b0c725827f05a30b6473240dd860a38e414580dc83ff07fc2f287370e720a2c6658065060a38e406ec27f1cc9019e16c8e50804f0374172802700cd0a4624f8feb11461ba2052c49f1fd6228c3724027804e07fc05282d9197d07fe24d8499197a0c1416b40a58e721cdc2f280a500c9009e14a85e5200a39147488cc7199237e401b83050616094467a83c7004e351c145829700a63aec7598e6f1d8e0b6c1d985c1014e10bc76480cf0f7a3faa06ec2e51952329c7098e1b1c2a0c142f2806501ba1ce48028e24811301fc17280891c26385406e8e2503fe4012132c69b05210376145827f1c2d02260df821900fe0b9406e808904ca0bac2f285c50c461b0c1684291885e1172132c08904ca0a2c14843c78d8a0f1c3144265811216dc36782eb052a179408c828b04ca09fc65b8cb50616009c734849f07c20bd4498880910163fdc3a284758f32195c37343e1996a32dc2f280651cea1b0c3c8850706990f4636781191fb90c2e267830b00c909966f78e350c620992175c73705a30a2c31542919c9209fc739408981120a5408c85c50b863b246fc86cf05160a5c7378ec70c66099605382730e6a0b42044c5e50232022413286230d863b2a132c2951bf2332466385e50e661ce4764806505ea24c47e6828b052e1ffc7378ec70c660896053827281131aec3328d090bca1aec3128475052a07a433085a3018604340308089206903760df807f01ba019e72d82910b861aec112806681bb06fc03f82e51c660a441328e5d04fe39341448d951cc2))))) (q (q (q (ReplayFast.packedGroup 6 0xace2a286e1205d093e3a4903721e904d60aa813509b90506838856a81cf0d1c34740d7864e3fa2032c5e3049e00244fb404386a22dda004c0e7049e035c00484d90f0a075c2f185c100b60acc563813d056e075c2d6850708c60b24688814100ca45940aa806b061e010c1a28911122610c2021c043121610c21a2c4f50bea0efc218834512010efe48183458c9e1eda187c8ff11fa10c2073c24f001213643c281d707f2039c1598dcc81cf0efc0eb85ad061e11a426c856500f60fe412780d70012111c3c285070a9a178c7ff813d055e170427f8327079a085c688814100ca092c12a834509be138433286570d263bf478c8e311ec23d9407385b5006e05f468f8e0f0a72143a1e6c24f001213643c282c8877f159403d824f0b8226f21b3c19303810c3e0eb84d90f0a002412783f9061d0ace0eb82b2861f16b41598488849f035c00482b703ae16b422384d90f0a141c07c810723a63264237824f061e05340ad83cd06ce01e41df84ff064e1bfc23944ff957a2ae45608abf0dc2416a239c07908e62bbc58587cd162911ce03c8473161e2bb4326860a88e701e4275854308e62bcc32686e1237511ce2758928877f2ba457b8af915f62aec27a85f5073e155c24783be86cf178c28381d709b21e141e685ad088e002406b810723a6326423780f9049e0c3c5e68367064229ea1e6cc9923a6075c6e6436782b60adc5f783cd18ba31046348b1917420fb4274837f073e150c1a883671032206c40e8177107641cc7d384030d320ee21e6cbd717c20fb42a3864d178213a41bf839f05821f542fc8b38861f04f40c140d780120adc0eb85ad088e13643c285070bc6159418780f9020e474c64c80d7049f055c46640d7827a06040c1832102b62ec403c824f01ae2b645728ab709ea17d43268924861f0c3c09e8fff001213643c281d70bc60b241a28d1500ca092c15783cd03da165c2d2895f12de25cc49186610bea193c7ab8f6105f23c721e6c1d7001213643c282c900ca01ac2838d1102aa137c09e9165028234542e0830f056e178c2d68565079a122434980e7004a23ec03d8962879b15340eb85ad08c610c4645897512e225844b289810c9e3212187c5e317610ace68a82c8855f18a413082630301093e5fd807b15ad084e2a384e906fe128442b87fd107e230c5ab40d7981a02b603d8ae08087243402d898c8013010c26c87850a0e075c2a685e30ac204f400481af1e2a064c06b8213015a0d1468a814122ca49147ce82bd11c9084e09e81d71a420af415c8b6100b62aba06bc13d03ae159406b91d31a42084c15d8c0d15c201ec614421384262a9a06bc13d03ae141c06b83451a2a34440a0924511c61bca004c13d008613643c2850703ae178c2d6800909fe45940ac818301fa146476980d7015b075c12782af135d002626c878503ae00248e985ad0a0e153402180ad1ffe030407e89e7020604f476a8d21034210e42f340098a0e075c26c85ad0a9a1e1402180ad027a3ffc2f18561027e0d1468a8d11028201947d4924502aa204c0128c7b0b2a169c2d1837b0dea0b5c00482f30342091429d876b0ed20ab2157c1d7057a016c5b0424f857e28a402d89b884272d1c03d8b40815b02f40568d15027f19a406bc9c30576281a056c0a9017a02fc0cb8021003e0074007813d0ac2122406b8f8b0ed210e454b80ad1da9035e09e84df1ac202b668889e4808713643c2850703ae15342f185ad008602b409e83451a423454688814122ca3ea426f815501ae118c6c284391a3e02a47c540d7868a49142b08489027e02fc08180250342269c06b413f815203cc2e080ec815b010c26c87850bc602b409f80950116020410b854d03ae05a47ff813d068a06bc92285371abe433c2ca85a70b460ddc31086f50cc20bcc215824512f23c5c7a98e2f1ea23cfc7a081190e36065617c86e6827f0254045808103ae141c64a813f219e0d1492240ad8086075c032c13d22d5010e26c878503ae178c2d68043027a0604174918500ca11cc8e986291d0a3a04056893f138a17ec50940ad945214cc4e740658086075c09e8181015a0ba48c282e50a9a06bc0cb85070306055c0ac8ed522aa279c7ff84d90f0a178c2b285610cca084c64c8629032a01441c9858f0b2201946a982230e262aa41598b388427010c0eb813d030202b4174918505ca15340d781971e2a141c0c1815702b23b548aa89e71ffe13643c285e30aca1584109824f0e72470c6418fd90b2e3e72127c043015a075c283813d0306055c2a681af032e05642d685610aca178c26c87851ffe279c8aa8ed503020b941749185042601441e68e81049e0abc03d89c70bee286a157c9af0bee26e2127c5e313ed084e3328629032a01441c9858f00ca088c1878b38832b18a4081871315520acc59c8213044502b602181d7027a141c0c184d90ac206543b5824f03ce011c05686f2849f15840eb8043027a3b543e2856103ae010c09e8ed50a9a13640ca876b01563ffc283818302ae1dc40ac89e70f0a178c2d685e70bd2093c3148cf508d20aba2f4c5e7018a118c10982af81da0aba127c1d70b5a3ffc021850713ce04f40c1815909b206543b8854d02ae158476a876b0156179c3c285e3049e122407691c31906012439945e781e6030410982ae849f1594234846f0cca093c38982b31551) (q (ReplayFast.packedGroup 6 0x39b42ee83b50d3e180201bc02b005a38d41778e730b6e3fac3cc83b50cae39b412d8e6705ba05b44498e64806700b471a864700821ee473685af00661e3c73187710d3e0bbc7398037042e091412c8e4d1cce177438d85ff10fa21fc7eb882723c237cc077805d0ca602648c281ab07f222dc70b87991cd100de1778e730f1e1dc43dc8e6d0c8a39a416e82ed05ca399470b8e670d9e00e424f871b0f2a02943cc83b107f239ac07e8652806700b471a87b91cda16bc02087d504aa174c2ea8e731cd200cc6cb82dd05da0b943ee403381f6279404f80c702d204f41fc8e170f3200e424f8636805b191c41f82850b7609fc1448cb71cc6365c0168d37007a03ec019825f0592025c040809b013e1464029806300c205ec0bf84e31c9a204c01b80311022087c2ee81fd040100c63598030810300f473180fb04be025c1648697196e20fc1d481ef018e06840d581a3023e07cc7268df3010239b44b3817c812f017c0bc809683e70a644b4411f84be00f40f48061029605e40bf82fb060a0c3408f902b004907be1d48e6304be03ec1648697196e20fc00a80a913c237cc0bc817b02fe05f440880811c9a0cec17d417d8d660f2c01384e303f600c601882b48103087c2ee805923b100ce13f82891b2e00cc01b87fc806709fc1448d970ffa07bc428827f005a34dc1448d97050a398c2dd8647024207cc3f187e70fd21fac7eb87c71fee21940be8811046a02041d482d1075209fc0168d370b76191c328869d070639ac1e78032810303ec01e821b049639342ee80810132014c1004081849639342ee803d02d2020415780a923c237ca157c85d024e399408b800703da009485385a705ea0b5a10dc0fb007a026c029806123b639320bec5bb04fe0a1473182891b2e00b469b81ef10a207cc3f48ff701f600f4323826307ba0ff404d8519113601846f9850d1c9a0abc10d817d0d6639c21fec27f005a34dc2dd81ef0c8e0ea41ea83db07fa39ac1fd838287bb00f404f89e107520f5406383fd04a30fe41c141f381f600f40f9891f042e08d47268e6d04a201840a5815b01360f740c2424da3a2098c1ea9185013d04be02c83be805b07bc23a88510466191c09783fd005a09fc1448d97050a398c2dd89df0fc61f9c3f487c71fee1ecc0338e6b0f9a0e0c23983a91cda1b143fe87991ce617141708e650232080c726824d202d1f36119802d0356204c0b681270262001c1bf807688eb191c0f7812f07fa09fc2dd828505d20b9c16c8845102621ec732892d093e1b3c3f387e90f3e3fdc23a42d18c0217742ec8e4d052e39c2097c27f0512365c1428647111e1f340d5881302da399c09782e91ce504be142827f0c8e0a246cb888f0f9a06ac409816d1cce0b44323828504fe0a246cb888f0356204c49687eb10ca1f9c3cf87c70fc61f5c3e6816d1cce00b47318119126204bc17a849d112247e43278e75114639b413086c30e6e2d82451c0490b0a0ea41db8395082e39aa448c647050a09fc1448d97111e06ac409892d0fc63f5c73187cd02da399c0b48719069a0984124881103c23932118c1190461223e0d5887a8f9b09fc1448d970ffa09fc1448d970b76191c024802d0f9a07ca43dc2370466087473680271ccd1f363f387e90f8e1ecc42b83a90262127403f83951022105c3e6485780ee001c09348519c7609fc7334849904e21941c186510c012116739827f1d9120fe65a827f198d204e6ed8e16902339b413f8ec09013171c1cbc049072e3eec7ec47fd8356385a3eece171cca399c24f80350f2a21ea3eac04116851f361db8e6a8f7b3f5c0f047b785da46aa32ac71b1cd918de31b81308ca71e3c3b886530caa39bc13b8e450356011c71282ef1d92480c89c8eb3093e27c232ac28504f638d402381ab1c2e0bbc9018e730b6e0b7473286550cae0b9473391391cd2127c01c8fd08cab385c9018e7307a244e473446538f1e1dc47318e83197632e413f8e37008e06ac0d68e1921f6194c3de865505ba0bbc73b8e8524061edc1e8c49f00720f423dec1ab008e0b7417287bd182239dc73c82f9064a0c8c7278a8b16a609140c046538356386402386570ca60b7417782e50f7a39dc74292031cf20be417b81191c9e39ec743876b246607e47ec82451cfa34e424f803902da217a3dece1905ba0bbc73b8e852406046449888091fee1e643dbd1391cf91e3e3c782870502398a3c7ce6f04f23a0a3b8cd991b4a09ec6cb42ff8dfe0bfa3b7d147111d0e361aa838c8edb075c2d6475f8aa206ba39cc4b702e918fe8608099007a06ba251c63f09451cce06f91108e5b075403c471386aa093a340c7590fda1d8a288c4f1089e14443408177109221a446985690a2643d2288c4f10df6147428891968de714640d7468f82ae072406f8ed28d17064c2b18641892e322231fc85102ee3e9a1ebd1b907ad064637881908c43223433c41878a1a0d240c340d38a1a034a305c39f0192211421a45f980d201e22f4c0df119916860e485a08bcf053c19988ca8bc705247dc43f78c7e0fda238c1d508e116d61a7897a8a671364287c0650f1113fe28487428267030c2a98193026606ba26ec1ed03d20c52239c5b30d1511a62348ed704562c4a234c1ef046e2c4a1e6c1c91da50efe1008cfb0bfd0d16034807a861f0d7c075877f0a6a14e422284df038d) (ReplayFast.packedGroup 6 0x5a405381288017127c16e8039000e0ec41da83a90b7200a4140800b0102349c6d08d9b04aa041c3ca809f070e05a432b8a1e81031c6c24f8047006601d469d82550136027c44d806102b235c4280804b1ca101d624f80390b721e541c3865707a100ce07d81011a85002e24f8039000e0ec41da85b900520a0413d86471b3234e473f8e7701fa1e5432983f9070d001e014827b005a001c71b82ef05da0b947428e1902f239e2003c007005218c40f180750436011c05d81f905da0b74172858f001607cc0ca80a7023e06fc2ee80590066389c7498ea100720be411481ef040900ce2dc8373006600e404080a5104a1c6c3c981191d1100ce70d8e1d0d9e1c6c019411f81f601840a582150136056c81640338bba08a4872400b80ea001c10d82e505ba0bb405d800b1a7a00cc6a5400b80ea001c10d82e505da02ec005811f037d002e0038075043602ec17682dd05ca08d4149800b04623aac74982f71d4108c60038075043602ec17682dd05ca08d42dc803301023a2441287d7046108d671380331c39002e0038075043602ec17682e5052a065402a8029014e0a5c01782dd0b720dcc0f182351d263a847668119047e1a642ec800a846b01d417282dd05da16e401980811d121bdc412421b805201d414082ed05de0b946c58da702f23672019c71b014a34bc70d86cf006506fe7298e1502f2397a0cacdfb1bda05e46fb4075800e00a4140802d1b2606547198075052a37bc14b8e47037e0fec720810103f70b243638e4a837f16e41c185d90d3218c44128ff710c6221433b8f890bfa392c3ae842f0e321e243638e40832b00b40ca8d33023f08ac08f4195832a177401680290502364c00385ef01f606fc71d80fb03e637bc164803d012e07ec6588caf0b7206b40d081ab1da6384c10d83f907f6031c72080af13ca1adc1ec83c9056a138c10fc3090ee60d8210dc059014e07ec1b981e3070620947eb87931f6a046416c85ce83e700f407d80a90a320a740f98b23018d06fe1408d93007a17742f7837d064208a40f78fb51bde02a428c805d243a031c28581ab0e5211840764195805a00a41408d9300eb00e411e400780520a040168007005e00e412c8075050209ec12a819480eb0a0413d81bf1a71001e014827b005a001c2c485dd00ea38dc7278243048a0bbc73c8d3900663a1203ac0070bba162401681fd00ea094c1208e5305de00cc72f4075805a001c2ee85d90435001e10b8029050209ec0168075000e087c71b8d99037e393c0ca824305de39e4742871b0b6206ac70c421f80ea001c10b85b900520a0410f8241040236546f88603008e02a4078887f018e209c128421f805a01d40038def02470a547194075842e07bc2dc837300520a0413d81e3005a029c7da821f10fa21fc44288270f660e1403a81fd00aa01dc3c98123046a090412ccd93047b06ac70942359b2a06ac70a4075842e00a413d802d1c6e393c12280751a71087e10b85b90c06180434c821f1c6e393c12182ef1cf21c6c742421f8402086e71982971c8d080612982411ca61c6c1778e5e83fb07f469a82411a6507f612582551c6507be2dc87ef10921fda003c217023e16e4014828104f600b40ca81bf04aa097c0d18d9310a20fe41c181ab104a20ac7fb8e131fae1f1c44282010f92180c003832d024d06fe71b8d9904b20bbc73c81ab1d0a05e470c41a384aa364c6f7803d01f644620cacd331a72349c1298d3d05de06ac6a58d2f02f31c6c052411f8bba0ed401785b90eb607843288d0e814b00e42dc8081037e02947fb864f0b1222142fe404b84522d62019c71b0b7200bc11f80330706195c32886e311421612019c82b1fee1e7c44286e30c9e1612014c0331cd216e401483a9005a012c71a408180723faa025c04b05da00e470b403380520ea40168e350baa191410b80811cce00cc69b87b90faa09147368e631c9a16bc34f85dd0c0221f417782dd1fae1f5c7398e650d9e0fa2019c0811cce00b471a803305de39ca040c02d05ca38d2019c02d1c6a191410b8029075200cc7268241048e398c736869f0e361614176887f110a385c3e187b3005605b442b4033805a38d4322821700520ea402b80331c2e00ac0b680770f5a047c01bc119040500ce01682ed1c6900a60168e35006634dc01b8029042e095c12082531cda393473380811cd20bb40bc8e730e36385c0b682dd1cca04640ca4179809e17541cc849d09520b8c70b8e65005605b408c893904061f02040c037005a38d401482571cda00cc2d78d37076a00bc025c2ed05de05e470b4029806634dc0168e350c8a39a42dc802f005239b42e481f103f2365c02582ef0802385c73980810f3100a60168e3505da00cc69b802d1c6a191473483b5005e16e470b81a31b2e00a43228e6901030bbc739849f0101068e3228e690b7202ec0bcce73093e3fac040c2dd05ca39943ca8e66806f00cc69b802d1c6a191c3c78e630ee200dc0f886451cda39a417682e5076a08f470b8e67030205b452240378c8e1e3c3b881ab042e00b471a86470f1e1dc402382ef1ce616dc0198d371c2e00ac01b8e69116e127416e82e51cca399c08c86cf02da04b43e087cb04061d1472686e5048e195201bc02b005a38d473182ef1ce616dc24f80371fee22140408e670f2a047e16e8e648103085c121825b1c9a))) (q (q (ReplayFast.packedGroup 6 0x1246588caf0202105c85980c71c8606b40d5801d015e02a40558e13006637bc1d483cf1a6605b4015823f00aa01dc3d787b10f862054098885d093a38e48ff86d51c92400416b40018016001c014828104f6000473e8d9f1d320bbc75a8b311d621c6c0138eaf020206ac70f82dd1d16046401b8eb70d8e0b2410b82550dce05b46a0403785ee0be475282931ca9009e1408d9f035609ec73e82811b3e2cc4758869d008e0bbc75a8e990e3616dc70f802703f20b742c78e8b0d9e046401b8d41023e39542ee8229010100de11f8058804f0a046cf827b1cfa2cc4758821704aa09046a080271ca900060058029050209ec016804f0c8a0bb4177821705ba012c6cc8e791d0a386473b85b70d9e04640008e7f012e3a0412e82471a72393c0b6802b006e015c3d687c100ee04b41d4849d116d025e08c86cf0b6e085c34e871b00b234e41228e4f0bba020617c85ff059e3efc43f40598e360162000c04f0c8a085c20b90b31f9644e48ea8e810752127469c871b0dca05b400087b31149012e2ea82dd0c8a085c17782ed05021f5412b8241009602940408d271b3a368c6d38d8b1b36025c6ca40a59d723a6c7468ebd083a388472b809785f21c6c0b681190dcd020620b83968097191412082570baa1f5416e821705da012c7118e8f1a8a3a7472c816d005600dc02b87ad00e1012e32282410baa1f5416e821705de0bb434e804b03fa080470a8e511ca601661db858502da00ac029c11910fe1f0c093404b8d3a16bc10b85dd004e34f46a58d3b0e3600c60529140804f02043bc400b800e00a4140827b005a0b9400585af195e38dc6c98e3f0092012c0138e41082e031c0d681a1035602bc054803103f6085c1248e330bba07843fb886500660ea430086030d2e1a6438c8e4b1c8e10e43c44033872a42fc66984ad091a121c26586b7088900c67208d33079e00ca013c04b009232c465780271a66097c04b80311c6601840a5809b02fe0f14271830d05f500c612f81f31bde0b2402480970d3a111c6588caf0b5e17bc318864700a61f0443e80590752027c4f2809b02fe031c031843b035a06842d6841100621b24425872b0f15016602c85dd014e08143fb881723fa00c472340a78bba17f438c825f03c60bd41a6816902f60ba416c8e131c9238e43678e4b0d6a391c2178f89111a1e6c001885c80a737bc05387f904e5009e34e85af076e009c6f78053052a38cc05d829d1c8d02ee2ec860101031ef443e40538456048a013c06b0192029c02a8026809716bc07d80f1020234cc6f78e41014e015434e8027804e391c2178f890096033a013cd331bde0edc01382971c6500c635a8e4a804f1774115860119f63ed2005c63100160b9471b8d931c8638fc13085c700a63904173802700ae00c40788def014e02ec0408e470bc2188c39b862a81031a6c04040bb8d2e1acc72380818bbe10bc06786790097205c3df403180620b2201cc0491fe243ea003c029050209ec0168007009600e4172802f0b7218c471b8d931c8609840298e4100ce20943fc8031059203c41128dee80a71b1414d4039809601ac0038029005a014c4288e4300720604709816d04f638dc017837301020b8471c81190e4a01d603a8def052a38cc113820281030df425a8e1302da0a046c9808104f638dc54a864f00622a4201cc02d00a600a4140803880eb078c05380550f25014e025800700520a040298da303560bbc7618e9d005e388c0b6807505ba3a3a03ac49f0b7201d2029c04b005e16e4014828104f60bb405d8d9d1b1605b417782dd1b4e366c24f8a1f0232014a05dc2ed005e16e40f882ef04ae0b7473c8e191d0a39dc0b6849f00eb046444980538cae217a025c00700520a0413d802d0016012c0298d391a4e2cc46a240538f723a741778ec305da0b7471180751d1d012e0168d33005a001c721802904f638dc1408d9304c603ec1648007005a390c014827b1c6e00c63618e4a80170b946578cb11c6e364c6998e4304be00f407d809712ce0b240f9800b013e026c03080310875002e173817c800f00a4140827b005a001c1d483b50762012c005803385ca32bc6588e371b2634cc720803304be00f4164809f13ca026c28c80970d6e05fc063806100c60f3415a843b081a10640d0821e80970bb401cc1ab1b25002e00383b5075200a4140827b005a002c7098d2f1c3a362c70c82550082490407d809f0136226c16e8e271e3e01840ac850d1c361c6c70a831b04520be4592400b800e0ec41da83a906fa0dcc014828104f600b401c800b1c6e364c6998851006600f40298e3905c2392425a80810e3602ec04f809b11360184286804b1c6502ee1408d931a6600f413d8e370072085c0fe80bb1bde068c02e83f901321e640b48636817717742dc80591f6a0efc3f78651104e1e62029cd33007a078c08c80bb10ba05a404f8099042e07f4029805d0bba37bc7da80a7041502ee08c8d33007a078c3e087c7014a026c28c80531bde029c3ce40a59fae085c0fe85dd05f21f22040c1ad0965002e01c8007076a0ea41b98029050209ec0f182ef05ba002c7428d4b1d26369c12a804101f6026c28c8119013e014c6fd8169014e42b442e400b85ba00e400383b507520dcc014828104f6078c24f800b1a7a39e46ce8e8904aa010407d809b0a32046404f80531bee) (ReplayFast.packedGroup 6 0x32cc03083b5198900d647c8933002e13c449e837702ae064c63d906b03920f344a0834f019214f401a89371e221444436895d10ce07044ac80a3124100d647c850b0392005c38c91150359005e06788f9126600d44aa801712ba1e0c282888711bd04263308422802f042401a8955002e1574439893d0026006c4748951023e048c023893b126e245404e844900de237c241800482130d5449e83a7020b20644564017924200d40678955002e25644ae83510aba125c65288d50c721534644818d2149005e282855d0e121e0c26c801681db000474140cf92aa04ac01ac035129100ee282812c806b237c01a803b00b2257201dc93d12aa078446f8035127614fc499803b0ce2254408c89371e2221a469481cb0e6624841a9913b12b100ee225853f07da3bd401d876506a624840768509115624da01dc44b0a7e12dc25f8569226e421a01ac1e1127625540f088df007623e449e80cf12a22564326844b0a7e0fb42b685f110d620ec4038403006a24cc082866b0cda19bc0f1844b07da14fc2b6886b1076100c40388691f66235c2b083711efe2484439883d11d21d1c0a781270ea606cc24884930b7a03346194105889610cc1c840cf92a2168c2ce8695127a04146ad844b0866353c22588ab06ee0de44b085090ca2033a082c5950b46198c49e867112ee1594225837706f226543c6864d1ee23b2c2428109020a14247aa83e5057e187c48c40cf9ede10cc76386a3020a440a01dc8f9127a25540f088df03de04bc08c893b126e24cc29f84ef231e21a4435886d1a52201c839870b058a07cc4ae86750ce6131449080cf007623a2067c35509de235c34b8371029e454438080cf00d601bc48a8207068231f20f9c6d7067e2562097c119025d07be08c893d0cd604be49d893709de3e9c0bb812e83c714847f941e1990e237a0dfc37706f611e42a58424835b158c0ab906b06be49220d1c81f1f6e3df44f841958dc2052a0c8c1cf02ae3e6a09cc151027105fe64988ee82fb1fb4137417b81921442094c5a30b4e04a20bcc48303a60f0a0b3c4fb1929052e3ab880720f904c62738606825f21a48c740bb81763bbc77182791b6504b60e99002812f19c404b412b8a0a158c24b854d032617943c18c8882531d442a686de824f112c21f88690ab5048e23e83de823f14143c38800823b0764801411989020f7a067c39f089e033c0ba83bb0b660cbc87340238682008a08bc509091503ee38487811b0103c61978b3e807700ec43940538de2140402940ed8e1a158c0b1902a819f13bc83c40bb81760a0c13e8f228177373c13b8dc6815f081c16440ab9b62371413f8dde814f3f547e340a58a0a1e0c39d4097873e0dfc45c400ba2a6002c0d74081873e0dfc1f6847f105e10d203fc143207901de62b84b7218d01d617f881c80e70dfc7a640478e1a0d04023407183b201e2030c1510dfe32cc85a8caa80b30d7c4bd40578f0a15d2029c1430961001e6888006809f050c0c8404d96aa1df46e6404b8f02192a023c5050f0e0e3a01cc2b313e100de226864d0e9209bc33880338d9a22f2018c157079900b67968532805713ac3708c36805340dc3b1402783a60662011c1630e1a440200fc00b21c6060200ec019003e03b439a40178036008c0b3902a801701341ca400782ae072476981930de6060a001d21f0ea21b541794001805a00a414080011b26001c71f800b10a209ec71b80271c82000c07d80f11a6637bc02a81ab0186384c0b6802b002e01c4039823f0752390c2e3911c802f06ac709802b02da1ebc3da87c310ca217471c82e11c922024721869d0e360edc11f8584800700b401482810002364c0038e3f0016214413d8e3700061c640138cb1195e06b40d081ab0072384c00b8e430b8e007436886f507860f04725401d8e3201244048e4b078222a4669807e802f1c6472086310d3a1c6c7248e4b05c2174436886f51c720f0c3c8878b0d6a1d743b58e471c7a176417b82cb0cee205c4054003800200b4014827b1c6e0a046c9800b10a2001c71f80271c8201246588caf000638e400b8e430b5e1a740d681a1035600e470982f30da200c472385d9003a0edc0b6802b00a617f2018ccb1195e3e843a887691c95007669985d9003a37bc0f98217006100762ec8d33003a07f471991fd00c2223404d8881075217f200ec5dd045204ba00bc02d0052002c0008851000e38fc13d8e370502364c0018e39009206ac17980171a660f5413191d1013e129c44d40179c2604641408d93009209ec71b806b02da00ac0c0885d0f8201d447a88f30c9e1bc4397872711e2214c03f4003804e39040248377196232bc0f682df05c2384c0018e430b8e06b40d0824d007234cc0c086d502da157c723869b1c961b0c1648a990c3e12bc03f4003804e390434e82e11c9216dc16f8e1303da01241bb8cb1195e18c40f181ad034200e429a86d5002e00cc001887d02d205b47eb8d33029638cc2ee8fb51bde02a402e921d018e009404c811d11520f4c1e28e4b10960b0c3c64017996232bc10b823f045234cc7198061023e052c04d82110a160b5c08e82fa80071a742db8e13006621fc44188770f86205419b82f505ae005c00e8117018e049c09583f9000600ac32c86dd10c2175c2ee81fd042a38ca019c5850bfe0edc2eb85dd1a6607f408f8e32804f)) (q (ReplayFast.packedGroup 6 0xf160a7807b066617cc5e8407586a201d2048c481012246f216dcafd05b62c321e0ca6900f629ca1dfc64913510eee579837f161d0dde1bb8b108767151c1374383936206148f185cb06aa01bc53241858706294a0aacacf17e60d545d740b586aa2eca059c5070aba3ea478f8181030a10ec0aa855d03de02dc08180b3016a04442b8853b0c86000a1bbc37716350ec617787b6875b164c7e443a98c861d420cac6fb0e9206521d3cbb1073b01e4561439b985a01e457241f18c8a07c4213432b954e0cac55b439797562ec43708bb2872b109c2128537061d0e4e1d6830e87230e4454d8657150d0e46327865115150e3e41a8160870f0e1c327865118210e1e615865718190e163a48cd30cce1b648bf88c28707270c03789fc86f716345d44227889a089a0a5c6e10bf6052a1bccb4f0eb10dde58e8b1716021fec57a437583162b4a12dc16306ba1c5412d407582a20ccc03a836886e71bfc193872285970b6485c42bf88a2216a143c3f30b15096e16582be84af30e439040378a8e00da0f5c257193d019e0f5825a805f00bc03341eb850e07aa152c2a30549090e0e5824284030d6410040cd8cfe19ec34280090b55018627c80608197033406543718a86101208dc1d5023500ae2a2802a81bb1c2406e436d80d611a2099c1c902650d5e02d8996869b4084174807e86870c9c1998a3683e710bc0f94341866617dc4c480f0867f0b7c1708cd284070b9c1748cd280530af4014418787da061a0cdc157039e066c101433785da0852156c3530e920dd4652420b84161a320c3c44921d1013e1a486f1009d014e1ad883d09ba0ab2027d04f0de2050c0298349009e061c76f873c86470cbc8fb431f8e1a0cf43a0418988aa0622187cfd50cc10206274844901010c3633884a280e70d54568401f803e01ca185c35316e50c268e8870d0a1a0e7413b43058e1a18ea17fc023027d0b4e1ac8319063a0b4c107876e85f70d4c4ea40d18f760342130c32504c10be6231902885ef469425242e38cca0af43fa42db86fe2bc214ec2b905390b462738626859f118c84642cb85b20c7a15fc71506ba20ca157c82d18ad09a600c81e90022079c7ca8269058e0262156c693001235f214ec32306c909e629282790d490a6e1a881530eed09b6136853903810a5e3a3912f07210a1682488ac841308247f34283864a41b448d42798db2430a13bc3430e1a1aa2139c47b20cd099632d82da84c7138426783470c361d02130c35309e60da422e85131111097e2a681cd0b01097619e852e84ab0c942c342278ce21d242a3864d07da1b3441c88bd0fbd074628381d102ae060a060c5a50b2e3f8a055c2271e6202ac13e8efc81230304048850b21462d5476d423984aa0ab2116c22d1dfe3bdc11c8d58845b09746b9822d1ad909761198f4284af0de41bd843d001109563448009084108f612a8256804308f40108e450506369211ece37128e36620f7c1ef0479096612c8ef6847b08f412dc25b05121ffa12dcdad04fe370212bc2571ddd0966795827d1bb1095e7a3827f1e45095612a8f0304ee3cd212ac27b237d094e1f6812684a30adc6df8285050637a2126c70909fd09262a6858081b3072c0c980d9033641140d742478afa16042828788848b402465242438326420a120c3eb087908f60f78ef31e4e09f46e940cf8a8a1d2419986fb019d08d61b58819103e01de6948fb700ed010e0218ad08463354c9144229845208c477182811b6508c6144827f1b8d08a66f08f0304fa3cd2113c0ab05020a247704225834a3dea10fc4d31f421c1a10dcff502e90866429850905d21cea10ac0011b4a39bc13e8e4484171d343a78d7d2395081622d8188840740c40c1409381261992100c16301be071a084c39502120e4a0fec3cf21c507ee26384c880cf0fec03341f38bbe477c45a867883df07bc141828704f23b9a0f7c1eb1b7609dc6e441eb84f60a146d541e386620c9c55141e18aa6162a0edcc0306fe308a0b6ce2d1aca05b4799406780ce0ecc414884f04c906ce3888fec835b15bc2a086ae82f715348cd41618dc2249a0aec35506d9050627d821880cf16e403341318a7e04c2052c709014904be4218008825b31d400440cb8ce6032a095c1cb238904a60ed8d1680db13b403641278a864352091c5490f5504661aa835680430a1428d400f83d605740078103003603a40b0400f83d6003c01080b302c104262c8800f04e9028e349830e806b0d7c34980eb07ae0c3c3b3830a802f168c2ca8108801300d40048017129201c446f40358012005c2fc88de8013005c00488e9006a252447c81930a9a073436f874712660ccc05181c112b2059c49089410dfe1514067c6e1210a20c2051c8f9006a04a44a4400991f200d400b89490012167400b871902ae158c283902b0b4e1c5c0c9815703a2444a01ac8f9002e13c449e837706f224cc01a88e90666028c067806b023215ac43681230db2049c4a084fd07ca12c42f785ea824f24cc474801702461b844ac4123802e13c408c856b10da219c40786db12421bec4ae8fc511bd033e06781198a822562067c33309e20ddc2b5814110da0484433870b07360c444a084c310622562051c8e9126e028c0e588de8147113c787886d0e16219c43484f10aae0ddc051892102c60d9c7bd8ed312ba0d3c0bd40a39956) (ReplayFast.packedGroup 6 0x64c0229117052611dc2418183133a033c4f841838a9a060a149c54d078615f40f584cf069e0acc2f489f0824706ac091428b890609fe35d84cf0bd108fe0ac8045005e27e410dc48320d1060e0a48123035d05660229117005e1e1410d876d0a0e04f480689e708ee11b435e818303023b541b0851f1b9a00240ac82e5047a15743e2810900a2184a10dc0450f0a086c02d823f09060f0c11b8ad484af0e3c068423f808a08ca11bca39019e2b2a119c05b1361086e4fc807915a507fe2a38bc6808b15e43b6804483a313ac370854505ed01160e68044824b0ccc3e781250a8a1b8427c836f0112095c40d881d0dfa1be4302880710ce128406891e50e3e16cc1da874b03fd01160ec8577005e1e1402289fb0f0a07640a5874907c206561aa89b0808b26ac4d6874901ae265c4cd804506aa0ae4159899913e249bc17785e282970ccc4de8a33029e17ca017c787029600bc1628a0880ab153406c84cf0d7500be01786c70436015207bca7714ea0acc53640558d8e1db40a5802f0f0a1e1c0e882c701ee326435d839b078601e42728aa715ce2b7402a819484572b9c03d8c12843b0f0451d41d1829627a20dcc50703a20b9c89a414b805e1b1c3c28787029606e410dc29903d506e63b680c9056e0b0c1628bf7145e1d240dc821b065e2ce210dc1b906de20647d98073028e26ea0dcca3f06aa0dac40c8fb31a5212f40dc420f93e20acc4fc414b8f0a0adc363802f053207ac162814a83d715340e68691099e15f20a5c76d13f601144d8402f858600ba068c5452111022627c8333029e086a022c5e706aa093c4d5402f8d8e1b0c35f86b5056e1e143c3802f01121db402281cd01a22ce4552823f16790346162876d008a073415b814b01a207ac183820e83e7053c1aa836b103a1c2c0f9420f935228bc51889bb143a0cbc0a783550ec1034602281cd058a0adc198836f103a1c2c433876d01a226d482f899681a30cc41b7881d0e16206469480d0829701140e6876d058a3e440a582b703d700144dd8a3106aa0bac1b588191f6607aa0f9c739219907ae51089a9085e051a0a5c045039a1db416282b706620dbc40c881d1a521c2c4d880d181a226b40a7831081a31f643f289aa808b15343b68697222e01142be84cf1da6052c06880051a92351c695862f000207cc1458d34829700146a48d471a5610bc62f8b0500020d541468d3e81a300146a48d451a5610bc2fd8c3514f21f645754045808a110a044c2c513d101562fd8233066a299a022c4410996149c2be402f8d8e1b0c35f86b5056e1e143c3804500aa0bbc162822b0c8a0f8c176876d0296022419882e5005d02263b6814b0bf602240e68a1714321c4c4da40898eda052c66980890a9a15f42678ed301a1052e50a806f135103462fd8a1906ae033c50b402f9eb63d8c7068f61005e3d6202ac0450d8e1b0c35f86b5056e1e143c380d1058a08ac10e81a700aa0e147824055843a07343b682b70d2e15940f583e90296083c02a830700de08be1df899682973e440a5421d8a9a1db488b857d0996110c10e820f83d6083c217822f1ee63c2c145838881a3011436382b70f0a1e1c06882c5045708dc0e6822a847f1c4c2f38a48846f15342be84cf1da608ae4e889cf13a61c4c4d740d1808a1b1c36186bf0d6a0adc3c28787046e0b1406883b7045608bc14582931dd20f9411f8a17142a28640d3871319e226d211fc1a7222d034616282370d8e1b0c3c2836d07f60a4c780823f01a208dc720423f8d8e1afc88b81a707e508ae16282370456011436386bf0d6a0adc3c287870d2e15941db823f00aa37fc1498e031bde03463b681cd0705015602a842f142e285450c845f0e260344426423f856e3e440a58e071bfe0a2c7009117034e0a046c3414b885e28845118a250d421c4c4db40458d8e1b0c3c28787008a0bbc176864519a60f8c162814a832b15140ca423397fa30146008c03030b151437084eb117d0116162823f0d8e1b0c35f86b50f0a1e1c11989c3030a07ac022821d9eda3c141b6827f05163cda0f5ce051c22087413f8e090516382a022c42f03d62804024804510aa18440a542338f0e1e1435a86bf0d861b1c11f8185138608dc11981a71bdd08ce11b83eb034e39020c2c3f907fa0e141ff89c3046606121ffcd89051238421c2cf6d0512378a0c2c42f1412282c5068a01060e21544ff814b13fa06142a384f502860e121fece051e0a36e4784842f07fe280418389fe87f3270c11b822b07f20fec1f58e01051637fa1fdcee505160db21fcc3f307d6361c1408e0687e736dc1408f0687d710bc1db8a0110aa27f211fc2c5047d0fa67b98f0b051237921f2c3e504fe09f46f3423f8d8e1b0c3c28787047e0bbc176864519a60f8c0a5c9c31412282c50689f113fa1bec3a484e90a8a052a11fc7870f0a1ad435f86c30d8e270c5048a0b141a08bc87c86fb05162344433823f1ee63c2c1c4c27f1e7108fe11f82370bf620c478689fd13e2195c1f1838913fd0f9678682811b790f7e537832d1705005600a919083d7238450081eb21b2490a1eec5291fbd0f66295914e856b00c41b082b487af470c24443d3a1963b4a1e8c8bb06350f360ec91b08797132c26685ed23010f262828886841f27244d2806f141d074e107815f004907160e980df06be0712185c30b17d9)))) (q (q (ReplayFast.packedGroup 6 0xd8401787890a9a001412380ab047e15340538a7502ce19941c3819f0356486a053c23f0a9a193c0538665033e06ac149419f835e0b340dc828d1e8102ae017854d048e003c1b08789000a067c11f80ab14ea059c33283872435059e23c8a0a8157193c9128665014f11e44f4400f82ce07ac2b98005005e1e2434884e109aa07340e181eb0a9a157400780f313d1003e0c981af028a0bb4178800f0156029c3a042cd835e0bb4055416782ce0764160c00513d1046608c8bb48533029c870830e82cf00145da802f0f1212bc01787890532001474b854d048e111c28282b702322eac11f8a5302ce193c2a2826f118a226435585ef063e0bc4170921b062a199423c80ae857f12541c94167816a2b9208cc11902cd0a662a68005005e1e24123912d13d211e433283871e8206e4149d21b14a506e60d582ed245d059e6618ab682a70d440a981478c9e0af445687770a2a4102002c005005e059c0a38789037214cc0ec829316c6016419a81d908f2030c08a81650c9e0af464c829900e22b145648acb057e1b845dc889485332f5c5e084511a8601bc1608b388527016410a402b864e00aa10ac53303b20cd4332864f03b20bdc3278c9903b2095c0848071158a1fec565410997822f841bf8eb322a648ec084821484af2b1c0e0c071179906e6017814702ce06e400b80c308f207644a6805505b506e601781470a661e240b381d90372016412b41b9805e00140b381d9028e1e243328bef17960b6c19986570326070417b8b7500562f7a0a3c167000a00bc3c182930a9a0764123846f0a0a047489681b9028e29920dcc64f057a199425781b903263a0c07c8101038606bc14683368373193c0dc82990a3e0d8475442999a8e0bd419e8e9f24360cbc17682f105be39147648e910b7e1b7416641b983722f92149cc99095e141408e854d03b2091c223846f2422061e5e58bdf177e2f542a386571fe60dfc1f6829282cf001401781870a660a640b3899d06a7069417dc2bd0c9e27dc199836f1036201c29286d90dc2334c4f84167805e061c29982fb1339044e0c9854d0aba059c27d814908d6044c0d7433594c2016c51c42fb8532001401781870f120bec0c981c10c9e0d4c33282eb06690d4e32782f7066b27c4183c9f713aa0ccc01542fb830e08ce11989f685ef052467282e924350bae2a68149131e3a9c1e142db97de016c56741878a9a00140178783030e0a6416d8579034e07340ce802902b315741f782cf012618d40ac8fd485b714141d1854d048e111c25782c793e215144fd874913de19c4327837916f900a64fd8749032a00a44f741878f0600140178299030e07344f682bd13f609040ca90da830f44b44ce89ed0c9a153412384470cca0af40c38e830642485c16481ab05da0b7c10a828d13f63aa480882fa853300bc4fa4253971a2e6c1298b96852721c42014257947a016c54c4255994a0d4c12a42418c9a0eca11fc1d71f1900a633880288437277401b89da83732f4c01b8bc6828f296401b8a56820b079c0f74005800a075c017912d0a6502e61b4881920462de2002c0b914c600140a381050f06016451741058a9a064c2ae8641005e0734123878913f23264070803b0b6a04144c98c4501fe13dc0d78121050606e2082cbd9020a05dc5e18ff9179d06e68098ba2830f19443328f5d1e9e060e1a382c88173001405c878317e90436328810c82b3134481440b997f200bc0a3854d0172091c4fc846f02a32b4c5ec8671057a0baa0a3c02f17e104367fc87a919c500160028719005e1e2405c89f9193201c408682bd008a13e4199805902732bfc57986510bea115c35590d7113a12fc41b83b906fa263c1dd40458aca0164022410d993215342b28a9b18a2043461f84f903260d9c070818316ea316c63386ff02a2155c1cf83ed0892123c1b887a482271dac40191c8821b2c5403d8c50808b2a2c03d8a40800b001427d811d13f10016022800500b227e2002c0450e3200bc05c88a913f201e40618479021a2c545208b0f15e6045406482bd091e17d45b18b070aae11441cf8139086e2b04335883d0582001414a8f150c522acc176836c817307644fc4045805e1c643c4402f8f0e01145d880450f0a00bc5da407d80fa2b92017c045005e1e1c05c848303b2326408a81130786030c06f812380f20e6c56b8add15b21d2412b40b993d201163c28787008a02e40ac802f0246445c6218a31090604541e180c322a631ac629837f0cae3abc6a08eb3076e1ae475841238f0a1e1c0ec8a308173056402287870372445c05c876d08ee120c236876d088e1d2450a8a21143a0fb42a38ff30cae231c420840306fa0dfc63d89f0817306e401780b9043602e40228787135205643a480450f0e117480989e2817306e488b8159008a00bc3c380b9078611dc35e81230a9a0ec401040b993ee445c3a484830d76045408984c7099602e406180c9189209040a38afd05b62bc47f98657117a231c0bb8d29108201cc0c38763081208fc5824147989215741aa81470fb6201c13787c5000109066248749147e2a4c5448a7d06aa0dfc7f98657117a231c0bb8d291082061c3b18409151a08fe3358240837301143c381d913ed0566022878717e901160228159037205640228785047e0a4c24189fa852715342be84cf0bd227ea11fc23f02b2) (q (ReplayFast.packedGroup 6 0x1e1c00784830d76131c0ec876d17ea1d241e18c990a9a00142ae802101de030c3e28c49004a233c4038100804b01cc803876280430024039874900d604440648021010231e4467889f100e0c947f98a888043044402e8011007e04dc1768287020602ea001c01900361e1c00784830d7607643b68bf5078632642a680050aba0ef40af8073099e133426387490eba0024010803d0356068406180bd0f8a009433583f71f421d8c0fd889f24661d4419085a90006021c0fc402580be3bac6738024804300240af80730222032402e8027002206bc624818d0072206445e826f0c8e0da41908eeb01aa0104010405f8672339c04e40398e9215647d98d29218e130c25d81bb0a462c141f68afc8023424c29b861d00220782013cd9105be0b9c1b1401b8326003c0ec854d000a006c3ae8027048e03f40d782ed00761994019c107004100c63b680f50061003e3ae8033024e00e4007855d000a153428381d70f1233fc80683610a3e0e8c2c1813d026a0d2433284d509be138402f808d035e065c04182290206022c164809481070bbc0414095813619a40208dcf1e8e0a24777408d807a031c87d80a91f1618f490f800301071ee43a0400f806604f4019876d000a00e405f848907b6020c046809500121d743c4812703ae35a428f836103ae141c2c181350692199416484e10c26003c3a040bf8eba00e409380330163075c45480090f12141c2a680050aba160c7ff813d095e04d41a484d509c2017c1b083a1016200f40d080bf0f8a10c411d859f03d23e9415a40b18f12160c02f8135027a00240d78537032e02c42159227075a0b5c0ac82c904960c0c06082b482b3002466e82b105560c0c6834141857a193c7a3412780661d74093875d0f0e001a040cb99171e2e240408b92824f16843c4403380662672071c1a7033a0562019c9f9007200cc06bc195018b26c44fa814f028d02e616786ad05f100e63c3801913ed00ce4fc80050a9a073400a911719fe22a405c875d0f1200e41c88ca5095e233c4038032817327e43a480050a9a073400a911719fe22a422e8039a22a086c5ba40198eba1c6400c876d24b200e2031c76d0a0e1534002918518f63e1c1e78805217d00e600c81d70a0e049c38c875d1ffe1e24016851f108e373401c875d0a3e15944de807b01720c9c5c84019803201c40ec81270e321d743c48483078608dc0314099826e0352031c01900e2049c569401980321d7438c8789024e03144fc805b046d00663ae854d0aba067432081a5034e15dc2bc8127000a27e40be92571f0e049c0be8ce50dda0bbc36c833f0406263c3a480d70df61c643ae854d000a060c864824f114e0f843f888cf056e151c40385250c8e038c04f8099028209c400c80630852467c1f881b281c7442c1ea80e323ba29320c1c34f0a3e0c5480884dd13c2074a0bec03906aa08da031c05f00c63e3a093c71900371d7400340158326005400d863e800f064c0e6854d000a15743c48641222e0a2c00a850702ae04f40034015832618fc00a800d003201741e940c589f60f0c42380c482270ae40f940c58a920ec427d80051f0e11f436386c1018903fe538878714e503160a0809f05ce09c2019c7491fe6044a017c1c301ea07aa007c2ef047900160178005001e0b0401980c50f060194614807101fe3f1457040c585823264002802f00662ffc0ec854d001e05f42828247023a111c2378c0d182e0fb4606912d095e19945388c1f070e4854093409794ee29d45348a6b044e025a019c2c1193207642a6800f000a00bc0c18665070e03143c1912d095e091c223846f012e485c09080331862308c6018c1b061a3042019cfc1006615140dcc759117a2ed45d3837b0d9a2ea2019cc25178e00cc60a409794ee29d45348a6714da025c53540c5800a00bc16080c50f11067e56b8ae30ff62b720c1c1d90a9a11e408e82470a0a01641d3411384de15145e340338ce200cc1204101800209ba07fca71065a2dd2076d1b7062903ae51d807914e503a60ad8f9e801f0b040078783000a031602c80a783b20e9a024c193039a0bac089400f800a00bc5d7854d000a00bc00780a7039a05f439b8247009204bc0dc810101fe07a40f3826b033d012601780a702fa003c39b80050372060c0e6854d048e106c0d581930aba0d1c16c82e50c8242e4024813f1da613543e280ec809307342a6824700920a9c11189c2809303ac07480a90d22337401280c500920f5a0dcc0a7039a1534007819305ce06ba0cfc223122d05f6017878882cf08ac61740a7801e001401787890e62029c0ec81a51416334c19e864f02f9029e007802f0f120cf401780050a9a091c053800f0f12067c20d816702323aa20bec9b3141a282c4eb89f1201615140be419f805e003c3c480050a9a091c0b3833d068e0b9417380a7023206bc75486650fc211e416480ba82cf0cf41b040a7870e193c0b3400f814e003c002802f0f12073428291350a9a091c3458193069e06e40cf81ab047e00ec07f8387243623aa11fca0b133e193c90d41b98a0a15743238665057e00ec2318a0d141627c450087490a8a19c4340419f839a064c2a681af0a0a157416682ed05e202dc1518ed309aa138429d874124660ea40cf829f051a166c1c3826711521892055cc0f00e22b62053c005014e07644f440a7801e) (ReplayFast.packedGroup 6 0x9400185e5099e17a40e685e5099e3dec1a789f1056627ea012c015000615742a685e5039a064c26786411ef63b4c1518027004a28ca013c1cd0bca133c769825f0a9a407c07c80f30cca041406c4025869e083a00bc1cd2351005600184d900060f344f4899d002a005c00185050af6118c2f2811f001227e44d8801b91b603141a7825d1a35005e00180150a0a17942bd8463023e27e401489f4802b267400a801713f2000c00d89f506a608ca00dc4771002230426789f113ee26c446c81250572270403a898713a9005600a8017802e000c00d8021118246a423b81a505f627d2010c01b13e227dc06789fa8037052c51740178006097c23b80170bca13ec2318447058e27e200bc0030bca13ec4f88a2d1452033c5154015800617940e680118326133c830400d84120f2a003c35b04150016384850500060294174874280070014001800d005a001c008876d0906041c07e8015010a019428381d9027a160c1a4866509c2020c0594015805a00340028003000e00443b684830a1d004664c81d90a9a004438c81990f0603fc123846f012d004664c8a6714d207642b2821d14e600bc070834f14d60e7c02c80e114d629dc37d87f314e205e407b400d800e000c00681d923a6047423c850504fe03aa006c00700060034032899e801b00440d8800d0006001c3c48505002a02c44cf4011800e000c002801100ca005a008c0111475005e0068003000a1e244d985a100210036001800708ee1db44cf40078006005c3c1802d000e06c40534007801a005c3c18785005a32640038003000a006c01080ab033e2b82006c0170f0600b40ec8003001a06c41d34021805a016400b400d805a030c23c8c9903b2059400281bf001a00fc0f083f10a6a153414382df023a133c26684c7002e1e0c3c280030aba04dc17382ed004e08c4010859700aa021c571832b0049005e01b8789095e00b4003854d03b200dc123846f088e005c00180311f820e1c0dc4037802e00b464c81d9000615943c38483078600dc055803300f62ec201bc28b005900ce0b3812315c5005e0168c9903b2001c001854d000a0474061816508f206fc26584cd099e1394282800d048e02e401f82df050e005c0388c2f1802308460c848f073e04dc173840f00422e1a00bc54d000e00b40ec8479048e030c08e84cb017214140b28c9900060a2c7e0801715cd00c62a281fe802b00541d1402d800627a200cc5250c9e2eba00bc55915c62b5c56e8adb09f21bec0e8818501a2123c1cf816b22ed0056231854d01c500462a681cd11520052003cbb30007004400c81d9000e000c2a68005002e1e0c282812f048e400c0838665006600b40188a651ffe0d8428f8140806300c4532402d9542264c0164033825e2a744c8802d827a04a200bc019002207640038533002e0cd2015c045153d009e1cc8394804b18a45548f2f1bba09f477d40219dd6479c1e8401b993207642a68024802f001c3c48059003100460028019000e076401080110f061414801801b1932000c257866521c62f443268be5218a2f12008c021000e1e24013801b003232642a680050022005c332802b09f60524148402b83b2193c64c810904ad005e64c81d90a9a01ac08e80c308f2005c0b28b6309ca0034090803f026e0a1c015814f02e21c2c40e80f112a6021c59c402b95e2243c582808708a218a45548eb88023009c00d802100320764003800500e20ccc00886650c9e3a7c17482031d921b845654011866632640ec854d018611e400b8165001a048401f81370f9e0d041438aad120a021a006c0c32126004429b800d03c1009e00c8059000a00640ec80e10326001c001854d0f12091c01d80fd01ea2f440d788cd02c6048400d80210c9a001c00c81d90a9a091c22387891932000c25782e70cca094c1928f5c8037001c001801b0f062fca00dc00717de001400380190f12006c00c8071000e2b3a012c4fb0292009200dcc9903b215340c9802f01c2006c7e2834f0012262c61e8b75115e13dc84d8282804300640ec8007000615340028021004e1e0c28282472006041c1718c54804f2fd40028003000e0064010833309f2006c00c80710e3232640ec8007000a01ac3c48af30bea0af409c836f16c620745839073062d00960b2829080430084637878318e100860388b1500370ccc0ec854d00d6064c017834f06d22074385816f062204840a681af01de3b4a00cc01900ca267400c878313ee00140358021003626c415e80888043006c0e6801900ca0d9c3c1804913e227e43278021135200ac4cd40218c9e0c1a00dc00713e9006600189fa800f1e143c380030032075c283884717a20014031876d03fa1af4241802d000e3ffc5198361003631ac02d8b108037147c00d8f691885006e02d89be803300643c287870006001c56a807117ed006600187870f0a006400389bf14621e141c040198f0a000c5fc400f95e62c1c57f8b15057a0432001c01b0006003c3ae854d03b2091c2378479003219940028107088e1e242578c9900420d8401287490282061a012c00f00061d742a681d9048e11bc00d815117e10086001875d000a1e24282870d067a020c001800f0eba15340ec824708f2199400280fd006500663ae835502aa2b1c564803715a5000e00782c5001e07642a683bd0eba006c00183610032))) (q (q (ReplayFast.packedGroup 6 0x14c37590fe805b005c5d98a5300020d1c2578bab005a1b6437586ef005e24bc2a0861b0f02033436b824d075e1d1c5d287570262231c5d38fb708ca3c445d4402f89e6083400c402d8a821c241a38ffd004e2e945d7864f0ace21ac40387590a4214743a385410ace21a40bb802b158612ac1a7877f0cd61a4c64d8ba8805701644f440278f02039a012d03905ce064200ec1cf02ae14040a1807f0596066a000c01d00022fd200ec0250002007402c85f915a50076000801c804b00044fc401d80062faa000c01d000201644fb401d805600b42a080270002000c017801d08e22ce415c802515a225544a9804316ee189c14d84e7031a33645f0401d805e00ac0168541004e0004001833515a21e8c0da886b16ee201c1d5801d1fe6030c5e6402f805a009c119402d80022ec2015c00300022fa2013c001004e072c4fb4029874a0992013c001004e07544fb4027834e000400181dd1762001c00e8ad114c206d45bb401d8002001c2a0800314c21e8c435880707561d647f986470c9e2f345f7847b07ba2032003c00317d1000600085c10056001c000813d005a016c00e8471004e00a447c88f7009a2b2a014c05b03c613c42a086e1005215a4223802f1186219c407871f154617bc2fb85fb16ea222c55c402fa3ca149456386472126030c1ec4027800200740158003004b04f419d8181201a132c0ad87151dd620340128f15001203f4675401d805600b402d80070002007427880271ed500b6015839d13d100ae00081c9000e3dac278800103aa01a4561801d004f21b443380291596461436c8026805321b443386e1004f203c55a401d8002001c2a08f6b10d6201c001880d06760d6c3a3842d21120b848c289f0800f00042e08006802b15441a6400780060054003801c804b04f4406815f06763c5491f8180803b000c56f800300f2281200ac00103aa001600189f280030054002800306be00747bd81c309c20a943d087470a820004005401d800a064c01a835f00b200542aa81a51ed621a4436817710ce1c2c00e899d13aa27bc3168f8113e21b642f18fbb099e27ac0e3844f00c2032428b90e8803b069c00a8541000a000c406801d0e8e002a00ec193006a00241af8003101a1c540af816304b61e9c0e382a104220a548a38fe703ee019a00ac0050006004602c89f2800b00142a0801d0936009400880150d0e0b14096802711ee00847b58ac710d621d432b88071042002c29283690e8e1b64370834f0efe2b2c26685e280430b142a980c30041004600284f1003a126c01281a51ed621ac4368875100e219c3858821002a1a1c162802706de0da415c834f14722a940088ab50c5a0dcc655880f15961b642f18fbb099a2b143bf83b70e8e14d40d68ff30c8e32b4563402786660cc41a18011146900560028f6b10ea208400e849b1472043c5674005803a000c002800780b62b32002c025003a000c0d38005058a04b452e8acd128a01ec03a8bc916e611ec40680150cba0f72002c1a5003a000c3c88a5d159a250c4a2894917ce01ec03a82bd17922dcc0928007000a2f72012c01d00060774119402188f6079408a80db0c3a06bc0a28098803b27a400b80591586006e03483a6802f000c5d640158d0e20341ad874d0e9e3f9c1088755047100461ad8b20801f193c005c6af1ed500162a784148007003c002800b000600540ec901f0cca0f248548bf48017000c00a800b038a07641248447110e139433e901f236a0f243cb856500220e1c00d80170159006e61181db1806306c615854307cd00460018015001607140ec8249203e199444384e5236a0f2426c80110cae0b6c10a82bd020e3d52008c02b06662fc403882bd02710016002800f002227a200bc07b033d00464fc8657002a19942a6800309b2002c00891a9049205ec2ed89f1088e27dc3708f7505d23d9c1098333134100464fc800309b2002c0e6801113ee26744d888df003500460d281cd0006136400a85650e3227d417d822e800b000c0078005001600444f4854d0bb6005c02d89f6802f195c2a6857f09ca133c12484470bb646a44118057002e27c44dd8a1514420dfc0c98ed307da102c30540178a9a15fc27291a9104627c437091e5118e230c42c886702c2203c4da826d13b1004600780050a9a002c2ed8011137a0fd4517401180060044002c00b00ae002400181cd00421414002857b003a005a010c021068a27da010c1cd13610046008800a801f002c00a800f0a9a176c01081c10a9a176c4ff805b14390086001800b002a2b1c008c54d002215fa007c1d9001d005e3e8860905d20b646ae400b801614140018887002d007636286b10039005e00b800309b2267200bc003001614142a685e50af627ec00b89e901ae27e200bc003104627a40b4800b002e27e43a4845d13a9005e28280030e1a0cf402387430e7e027c36282ef045a2702007c01513d9002e00780150006002c5fa89f7203e07643328bb11d96193c16d400b8a9a15742f281cd0326133c27d85030c823dec76982a3004e064c0058a1d13e246bc50a400f802e00540018565001e1364010879713d208bc1e289b08043000c26c80150aca008464c901f03b201e41bb82370065008600184d9002a15944f48021045d003e00b8015000627e480f867d19321594038807d001e2c7200bc003002e) (ReplayFast.packedGroup 6 0xc640d3813f05920a8416e8258801b111c8cb400b8002000c006801100161e340098029005e41ac1a7802a8027000c000878d001a002c0088013003200be0aa802b8c662fba00cc16317de00ac31940138e92150438684af067a004c0aa8baf02761b6439f84e50a12315c696886910d621b426187010e0634a4403870b0ec609bc31785b714be2b3c4a5894f17be2efc23381b70f3601b40c780cb0c41004e0b18013003200ae1a7909913e9006611a911503960bfa009d1eb2229002e0088749001a0004001878d0032004c01488970e92150432782bd001601cc11a4029867609dc36c82e102760d3c182402793e20acc4fb40198e92150400c84f318ae21ac40383008033150432780290016296c2578a6080271504327802900162eac2578bb0802300045f9800d0a820004001878d176a004438684af067a2f9432782bd09ce004c532815b04ee0b84313834f0631004e2a08f7d10d621d440388210a4a03c436c8b3d0e7a3e5c2f7877b178900462a08bf70c9e0af424d8ab1001e2b545e28a65039247a2007c4f106660042006c00d0026003c5ba826100921832007c749001e12bc156802916e1003e3a48541055a003c5bb401380022fcc000800d0a822dec32782bd0026299400c8bf7095e16845f2851f05a100664ae895b0a82126c5588ad5178a47b44fd401389e60c94008d05318ad00365d78001176a1d24006854116d2193c13788bd1a5231dc561400d976a2ebc5b485410c9e09bc45e8d2922760d3c4bd89e880030004001800d17d500060008709001a006400180110f0212bc4a2894917ba1f4c52e84ed01f6004c5668b350572012c0018a5d166a0cbc0a78b7300720d4401f8bbc802300640068001000600440138a5d12922f9c566850d027a054c5b98c91080e07540d3815b069214340234027802200640068001000612bc4a2894917ce2b345ee814f09da054c5b9802b006e2cd401d832f01e200f45de40118006003400840138f021c241a3834b004e186c021885305de004c09682c304e1003600c80010e1212bc01a802f0f0200c44ab8be315a6256400684e70fa62cec53182b9065e053c0508365103a1c2c0ba806f00722f0a021c7810e120d1c30d800d10a609a201fc365007b01bc83740318f0212bc384854100620d2435488530db235dc3a3802d09ce13bc5dd4031806200f44738a5b11d2139c7be800d10ea290c41082b90c4e0dbc1a7832108b100f60da87a310ea208401e832300962c7a01ec04b12422474006403191f223dc56587d314723df443a8821001a0c8c552400d8f021c241a380270c3635dc37791430e1e1dd4006402f806a00042578709003200bc5f8895717c62b4c4ac82bd09ce14f43138f7d069e05cc43a833d104200ac1b78b3b065e298c286813d02b6403401e8406805f00d400080190a8212bc3848031009200bc567894d12a22f7c52f84e70a1a0d2409e8627069e0d445ba815b201a101c015803d863a07540d380af008500be2a08031009212bc2b0864f00a600f4017850d069204f401f887302b6403420381d5034e011201fc1530c9e15045b88b1f09ce0c4c3138b6b22b6346a017c70914b623a452184e70626189c52a83510a12292c19e802f007d00f62578053007a296c23889f0807b0d1c10b854109ce3df4313886b10de0d4440388990079014e32785410e122b2c51c84e700523df428683490c4e1d1c435886f069e1dfc40388990cd609e2024c2bd05722cdc52f847113e900c62a084f318ae21ac43a886f100e208444c80310c4e0dbc1908325065e00f44a6895116ea00ac59b403d869e1504384864f0eb214943a386d90efe19ac35286a70bde116c3a08509165a2dac49b8935005500c615e82b9159e25344a88b37036a2dd4015c0310c1e185c7f3802a806b000407d8035007a0164515403d806a006415e80010b4212bc5318be31efa21d4410836f01e20c9459d83c716f100d600c8001095e168401e83c7006900f601e805913e900f6384805901460d7c15e803d13e23df4437889916de0a5c014403d807a0c944ce403d83460dba00cc03d0032000449789330fa5011e07480458592010e38a808306b600dc18e8741042200bc31289e50b22170c13a81ee807f00dc3a0403d80062eb45d98001003204f41a4803d175e15043278b2b05760c4c5d2915b13d100f600c847113d100a629e864f0d5e3df200cc003175a00a4000804b003100b62a082ae80330004014802d006a2b0c5d98a53165624bc4998baf0a821e8c32782bb10d621bc189880711322e9400c87590a121b6426b831f069e17bc20f80dc80771424017831e806f0cf41ad84dd0dde0b84076802a805f0cf41ad84dd005d00d6000833d0e2a1584001835d02c6096c7e283670982064c45882c90352069c16e82a1055207bc88685310a6a1d3c14c80930146045a017c6150b3200ae19e802e8053000c5d68a53000212bc384802d005600d43c080391aee14d43a68bb315862da4595892f12662e942a0814f065201bc7bb818913d2111c2278ba7175200a4656403597662ebc5618bab1656150432782bb0f4627a401a886b100e1d643a384d7069e1dfc085866b1752114c01b40398c32086201bd18b1aa2136a01acb69165608145d2403383da079c179403186721c544c3835b2022133c1708740805f)) (q (ReplayFast.packedGroup 6 0xc0ea847100121e2c1628ad300f23a1c15c8b648013075409e83490a1a12bc6488583225a3c7c8ad851f06c2137c1d0808f0012006425c8ea4801f0014006868f13f100360028007001a09845bc800f001a0014003801106ea2fd2008c00f000e003400284af00222b4c5f18b3b06aa0cbc6b140118036002a007c007001a09840028b790326001410089f8801b00145314007976600160028001000600345f6400580060034000800f000a001c009800b0f16005400882b313e61cb40ea8909120e013458440158022289c4c2898303aa11c45ad82b9058a00847a58091189a0d8461d8dcd0676007c6314013801a005a003c00d001e00040018005002e1d24003801107c22972008d253159900160018749001a00140ab906b039200541a78011056643244be897f119e201c7f98bc7026627c2008c00d001e000c002868f144d0016006800503260004001800f001a072c00980070df6360c32f85e90616061426790c911a2219c00e81490bc6424c36c86db002100760018bdc8027072c0c9800312d625b46138013183a0524121875f017a432c2f440138006061410083de801f1d24006800b0006003c1a48013027a12bc00b8b731292329446788071fe62f244f98019a2b611ec08d4013801a003c0018fef1921003e007800d0009003e3a4800d0006003c00b801908ba2dca008c74914de293c1228a84801f00340058003095e360c00786d905de2eb452e801317ba0d542a2841311922084191836b166a0adc01a400f9b060cf4386800d0016000c84e802900322eb40098bbd166a0cbc0378112801b0004006801115aa003c00e849b17ed007600e8001001a004400784af17ca3df443a882113f607542388c91167a2dec28f829c803b0044006800114ca2b5400e8bf70936003e008800e803b0044000800d15aa13cc0058bb518ae06d443a8b7b10420c8c59e801b8c3600a416182ef23b9004600d80110e920034005801d06aa119c43c849b046a00ac0c686d905723fcc8c2802313e2270469889d5005227da011c13d03aa11c48498b2e803b1d2400e8ad10da61b6437091851595007609e8749069214342578acb09ce3df4016886910d61b646948807194a3fcc55a8ac7201a101c18f81a70611006e0088749001a2b0c00d8bb100d21b4c01b903f072d006e2578bab1a622da41c58c90802300340018011003607743a4801d06aa21e411a86d90572267411989c108ba00a44ea401d801a26c400dc00d00221d242a0800b0002000c00d84f308ba315c016886910d621d436c8807104209bc7f983230c8e00740c58355071a08d433582b700461e2c2e68bcc8047002c0118b2f00522db2011c0c308f6154c018401d8c8e2b1c55a8aa5018600cc65682c506722b4405b833305f9006e3a4854114720d5424d88790056298436c826f1fe600cc52b401193d200340088ac300362ec2008c7490a82002c52987a309e621ac01688070db209bc32b8033174d0036006800113f60034000895b12ba002c0088a65004a034c00e8bc517ee2f94370813104e62f42008c00d000213cc0088c5710ea20846c18b7b064a16d41b44011801a003e0008bb4801b003400781570b4207248358015069e009a007c00d005e1d242a0800b0002000c008878b133a13cc22e8c57005a21ac36c880704de27542798c5710ea20840c9816302be445424c8359044a06a40d3800906b2058c0e3832300460a0413d800f1bb20b0c59c40118e92267422e89d509320024008400d8d1e00bc3a4800b039644544bd80df058a0d3c0f2813b00561b64006845d1fe62db2006c1cb222a1d242a08ff3001900be4f48039176213c43a48541005d00e625787490a822eac27389e9005f24cc497800b1b0617a45b4870512f60d3c0de9197058a00ba01bc00106c2000c3c581191d5900d630d91dc8067154c32382c508f6030c6498cad07b200c40ef83dd0a5a02dc1f8868300ce079c16e864503ea087c110402980160b0c19c870d005100c632384290d9602dc30d81f100cd00360e585e901be25ec162817f099e07941a785e3149a23b45e387050256139c006402f888e04aa015c8bd00ee231a014c2070c3645f413182dd0635008e32380e50ac6008c1728251005202dc147871d1a0214ea014cdcb05123bb2011c0e506b2058c2b180330052008c8a34029816e0a8438e91310639008e6e5816d05120104776401182c60d644589115034e06940c98201095e1c3419e80231dd60c7418c82d30542084414a82e105ba0b5484e81ef013e099467980508017000c0058beb001600040018bed0016000c5f380030022002c0098029002e0af43898be88053002c3278011000600043c6802900261d24027801706aa2f742a282850eb100a600580110026000c0008019029e2eb492981468033000c52e401380062b32008c01102ae002c2d081c920d600541a7800317ba0acc5f440118016000c5f380030326002c5d68a5d057a09545b9820113e5002e000800b17f200440058bb317e20af456980b506d620640ae8fb31a5214542898c808023002c0008bf900162fc4005801102d216848358bb300922fd41a786e88023002c5d98a63057a13cc1308b7900222fd437485b513f100460058bb3000600043c684af17c614f4313834f0b6a064c0b1870d067a445401181c7063a) (ReplayFast.packedGroup 0 0x3000a2fac002800117f200144fc800f000e0014006800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28151 : (runProg 6 (evenMask 217) (s28151,get4 s28151 0) p28151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h64 h78 h87 h90 h94 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z959 u23 23),(R (R Z4861 u8 8) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1962,(R Z5758 u96 96),Z1962,Z1962⟩,⟨Z2651,Z7069,Z2651,Z2651⟩⟩,⟨⟨Z175,Z3795,Z175,Z175⟩,⟨(R u22 Z1105 22),Z5028,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2094,Z6044,Z2094,Z2094⟩,⟨Z2819,(R Z7338 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z395,Z4226,Z395,Z395⟩,⟨Z1384,Z5291,Z1384,Z1384⟩,⟨(R u107 Z2272 107),(R Z6490 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3011 43),Z7462,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z612,Z4684,Z612,Z612⟩,⟨Z1745,(R Z5666 u96 96),Z1745,Z1745⟩,⟨Z2485,Z6872,Z2485,Z2485⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z994,(R Z4886 u8 8),Z994,Z994⟩,⟨Z1989,(R Z5776 u96 96),Z1989,Z1989⟩,⟨Z2675,(R Z7182 u16 16),Z2675,Z2675⟩⟩,⟨⟨Z193,Z3843,Z193,Z193⟩,⟨(R u87 Z1186 87),(R Z5056 u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2176,Z6140,Z2176,Z2176⟩,⟨Z2856,(R Z7360 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z459,(R (R Z4472 u29 29) u93 93),Z459,Z459⟩,⟨Z1413,Z5357,Z1413,Z1413⟩,⟨(R u45 Z2311 45),(R Z6700 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3075 u64 64),Z7568,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R Z4742 u8 8),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨(R u107 Z1815 107),(R Z5705 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),(R Z6926 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1016,(R Z4935 u126 126),Z1016,Z1016⟩,⟨Z2046,(R Z5814 u126 126),Z2046,Z2046⟩,⟨(R u113 Z2720 113),(R Z7301 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3875,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1233 87),(R Z5256 u126 126),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2223 43),(R Z6256 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2883,(R Z7388 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4532 u29 29) u93 93),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1448,(R Z5374 u96 96),Z1448,Z1448⟩,⟨(R u45 Z2332 45),(R Z6772 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3102,Z7648,Z3102,Z3102⟩⟩,⟨⟨Z773,(R (R (R Z4788 u8 8) u29 29) u93 93),Z773,Z773⟩,⟨Z1863,(R (R Z5722 u29 29) u93 93),Z1863,Z1863⟩,⟨(R u49 Z2532 49),Z6959,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1033,(R (R Z5009 u29 29) u93 93),Z1033,Z1033⟩,⟨Z2076,(R Z5852 u126 126),Z2076,Z2076⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R Z7319 u16 16) u64 64),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z335,(R (R Z4010 u8 8) u96 96),Z335,Z335⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z5273 u96 96),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u107 Z2240 107),(R Z6348 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2958,Z7413,Z2958,Z2958⟩⟩,⟨⟨(R u107 Z556 107),(R Z4556 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1621 u93 93) u96 96),Z5412,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6803,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3234 u64 64),Z7759,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4845 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1885,(R (R Z5740 u29 29) u93 93),Z1885,Z1885⟩,⟨(R u113 Z2602 113),Z7012,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3560,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z969 87),(R (R Z4865 u8 8) u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1968,(R Z5762 u96 96),Z1968,Z1968⟩,⟨Z2659,Z7090,Z2659,Z2659⟩⟩,⟨⟨Z180,Z3811,Z180,Z180⟩,⟨(R u22 Z1114 22),Z5033,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2098,Z6070,Z2098,Z2098⟩,⟨(R u87 Z2823 87),(R Z7343 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z399,Z4236,Z399,Z399⟩,⟨Z1393,Z5298,Z1393,Z1393⟩,⟨(R u107 Z2276 107),Z6544,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3031 107),Z7479,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z616,Z4708,Z616,Z616⟩,⟨Z1768,Z5677,Z1768,Z1768⟩,⟨(R u49 Z2496 49),Z6896,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z998,(R Z4898 u8 8),Z998,Z998⟩,⟨Z1993,(R Z5783 u96 96),Z1993,Z1993⟩,⟨Z2679,(R (R Z7187 u16 16) u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1193 87),Z5199,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2201,(R Z6172 u16 16),Z2201,Z2201⟩,⟨(R Z2865 u64 64),(R Z7373 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z481 u14 14),Z4498,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1421,Z5362,Z1421,Z1421⟩,⟨(R u109 Z2316 109),Z6725,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3083,Z7576,Z3083,Z3083⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R Z4748 u8 8),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨Z1837,(R (R (R Z5710 u29 29) u93 93) u96 96),Z1837,Z1837⟩,⟨(R u113 Z2519 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1020,(R Z4950 u126 126),Z1020,Z1020⟩,⟨Z2050,Z5825,Z2050,Z2050⟩,⟨Z2736,(R Z7305 u16 16),Z2736,Z2736⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨(R (R Z1253 u86 86) u96 96),(R (R Z5261 u29 29) u93 93),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u107 Z2227 107),(R Z6280 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2887,(R Z7393 u16 16),Z2887,Z2887⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4536 u29 29) u93 93),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1455 90),(R (R Z5380 u96 96) u126 126),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2356 109),(R Z6776 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3108 45),Z7664,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4792 u8 8),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1870,(R (R Z5727 u29 29) u93 93),Z1870,Z1870⟩,⟨(R u113 Z2552 113),Z6967,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3418⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨Z1037,(R Z5013 u96 96),Z1037,Z1037⟩,⟨Z2080,(R Z5860 u126 126),Z2080,Z2080⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7325 u16 16),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4080 u29 29) u93 93),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u94 (R u90 Z1346 90) 94),Z5277,(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u43 Z2244 43),(R Z6400 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2972 u26 26),Z7420,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z565,(R Z4568 u96 96),Z565,Z565⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5653 u29 29) u93 93) u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2457 u16 16),Z6823,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3239,Z7799,Z3239,Z3239⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z4849 u8 8) u29 29) u93 93) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1889,(R (R Z5744 u29 29) u93 93),Z1889,Z1889⟩,⟨(R u113 Z2616 113),(R Z7033 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z980 87),(R Z4870 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1976,(R (R Z5766 u96 96) u126 126),Z1976,Z1976⟩,⟨Z2665,Z7163,Z2665,Z2665⟩⟩,⟨⟨Z185,Z3825,Z185,Z185⟩,⟨(R u87 Z1178 87),Z5043,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6084,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u87 Z2831 87),(R Z7349 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z403,(R Z4246 u126 126),Z403,Z403⟩,⟨Z1400,Z5302,Z1400,Z1400⟩,⟨(R u45 Z2299 45),Z6556,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3041 107),(R Z7485 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z633 45),Z4718,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1775,(R Z5685 u126 126),Z1775,Z1775⟩,⟨(R u113 Z2507 113),Z6910,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3653,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1002,(R Z4902 u8 8),Z1002,Z1002⟩,⟨Z2015,(R (R Z5788 u96 96) u126 126),Z2015,Z2015⟩,⟨(R u49 Z2688 49),Z7253,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3861,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1198 87),Z5205,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2205,(R Z6236 u16 16),Z2205,Z2205⟩,⟨Z2872,(R Z7378 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R (R Z4515 u29 29) u93 93) u96 96),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1431,(R (R Z5366 u29 29) u93 93),Z1431,Z1431⟩,⟨(R u109 Z2323 109),Z6758,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3091,Z7593,Z3091,Z3091⟩⟩,⟨⟨Z724,(R (R (R Z4773 u8 8) u29 29) u93 93),Z724,Z724⟩,⟨Z1849,(R (R (R Z5714 u29 29) u93 93) u96 96),Z1849,Z1849⟩,⟨(R u49 Z2524 49),Z6936,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3355⟩⟩,⟨⟨⟨Z87,Z3707,Z87,Z87⟩,⟨Z1025,(R Z5000 u126 126),Z1025,Z1025⟩,⟨Z2055,(R Z5833 u126 126),Z2055,Z2055⟩,⟨(R u22 Z2750 22),(R Z7309 u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3883,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z5265 u29 29) u93 93),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2232 107),Z6302,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2924 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4540 u29 29) u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1578,Z5393,Z1578,Z1578⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6781,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3153 u93 93) u126 126),Z7678,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z810,(R (R Z4797 u8 8) u126 126),Z810,Z810⟩,⟨Z1877,(R (R Z5731 u29 29) u93 93),Z1877,Z1877⟩,⟨(R u113 Z2556 113),Z6975,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3434⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3762,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1041,(R Z5017 u96 96),Z1041,Z1041⟩,⟨Z2085,(R Z5871 u126 126),Z2085,Z2085⟩,⟨Z2795,(R Z7329 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z382,Z4107,Z382,Z382⟩,⟨(R u94 (R u90 Z1352 90) 94),Z5282,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u43 Z2248 43),Z6456,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2988 90),Z7429,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4576 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1678,(R (R Z5657 u29 29) u93 93),Z1678,Z1678⟩,⟨Z2475,Z6842,Z2475,Z2475⟩,⟨Z3246,(R Z7839 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u22 Z896 22),(R (R (R Z4853 u8 8) u29 29) u93 93),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u109 Z1924 109),(R (R (R Z5748 u29 29) u93 93) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2636,(R Z7054 u16 16),Z2636,Z2636⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,(R Z4875 u8 8),Z990,Z990⟩,⟨Z1984,(R Z5771 u96 96),Z1984,Z1984⟩,⟨Z2671,(R Z7176 u16 16),Z2671,Z2671⟩⟩,⟨⟨Z189,Z3829,Z189,Z189⟩,⟨(R u87 Z1182 87),Z5051,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6108 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2841,(R Z7355 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z414 1),Z4312,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1409,(R Z5310 u126 126),Z1409,Z1409⟩,⟨(R u45 Z2307 45),Z6648,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3052,Z7527,Z3052,Z3052⟩⟩,⟨⟨(R u109 Z657 109),(R Z4735 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1781,Z5695,Z1781,Z1781⟩,⟨(R u113 Z2511 113),(R Z6920 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,(R (R Z4926 u29 29) u93 93),Z1006,Z1006⟩,⟨Z2025,Z5803,Z2025,Z2025⟩,⟨(R u113 Z2713 113),(R Z7296 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R u22 Z1212 22),Z5249,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u43 Z2214 43),(R Z6246 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2877,(R Z7383 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4522 u29 29) u93 93),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1441 90),(R (R Z5370 u29 29) u93 93),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2327 109),(R Z6767 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3098,Z7624,Z3098,Z3098⟩⟩,⟨⟨(R Z749 u16 16),(R Z4780 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1858,(R (R Z5718 u29 29) u93 93),Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z6941,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,(R (R Z5005 u29 29) u93 93),Z1029,Z1029⟩,⟨Z2063,Z5847,Z2063,Z2063⟩,⟨Z2755,(R Z7315 u16 16),Z2755,Z2755⟩⟩,⟨⟨Z331,(R (R (R Z4005 u8 8) u29 29) u93 93),Z331,Z331⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z5269 u96 96),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u107 Z2236 107),Z6324,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2946,Z7406,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4548 u29 29) u93 93) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1615 87),Z5405,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6792 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7749,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z818 78),(R Z4840 u8 8),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1881,(R (R (R Z5736 u29 29) u93 93) u126 126),Z1881,Z1881⟩,⟨(R u49 Z2576 49),(R Z6981 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3460⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3769,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u22 Z1098 22),Z5022,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2090,Z6008,Z2090,Z2090⟩,⟨(R Z2810 u23 23),(R Z7333 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z389,(R (R Z4212 u29 29) u93 93),Z389,Z389⟩,⟨Z1362,Z5286,Z1362,Z1362⟩,⟨(R u43 Z2252 43),Z6472,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3002 43),Z7440,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z599,Z4636,Z599,Z599⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5661 u29 29) u93 93) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2481,Z6867,Z2481,Z2481⟩,Z3260⟩,⟨⟨(R Z932 u86 86),(R (R (R (R Z4857 u8 8) u29 29) u93 93) u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1943,(R (R (R Z5752 u29 29) u93 93) u126 126),Z1943,Z1943⟩,⟨Z2647,(R Z7064 u16 16),Z2647,Z2647⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3555,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z960,(R (R Z4862 u8 8) u96 96),Z960,Z960⟩,⟨Z1964,(R (R Z5759 u96 96) u126 126),Z1964,Z1964⟩,⟨Z2652,Z7074,Z2652,Z2652⟩⟩,⟨⟨Z176,Z3797,Z176,Z176⟩,⟨(R u22 Z1107 22),Z5030,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2095,Z6052,Z2095,Z2095⟩,⟨(R u87 Z2820 87),(R Z7339 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z396,Z4228,Z396,Z396⟩,⟨Z1385,Z5294,Z1385,Z1385⟩,⟨(R u107 Z2273 107),(R Z6492 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3016 43),Z7464,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z613,Z4698,Z613,Z613⟩,⟨Z1754,(R Z5667 u96 96),Z1754,Z1754⟩,⟨Z2486,(R Z6873 u64 64),Z2486,Z2486⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,(R (R Z4887 u8 8) u126 126),Z995,Z995⟩,⟨Z1990,(R (R Z5777 u96 96) u126 126),Z1990,Z1990⟩,⟨Z2676,(R Z7183 u16 16),Z2676,Z2676⟩⟩,⟨⟨Z194,Z3847,Z194,Z194⟩,⟨(R u87 Z1188 87),Z5196,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2177,Z6156,Z2177,Z2177⟩,⟨(R Z2861 u64 64),(R (R Z7361 u16 16) u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z463,(R Z4474 u96 96),Z463,Z463⟩,⟨Z1418,Z5358,Z1418,Z1418⟩,⟨(R u45 Z2312 45),(R Z6708 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3077 u64 64),Z7570,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4743 u8 8),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u107 Z1819 107),(R Z5707 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2516 113),(R Z6927 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,(R (R Z4941 u29 29) u93 93),Z1017,Z1017⟩,⟨Z2047,Z5815,Z2047,Z2047⟩,⟨(R u113 Z2725 113),(R Z7302 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3876,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u87 Z1234 87),(R (R (R Z5258 u29 29) u93 93) u96 96),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2224 43),(R Z6264 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2884,(R Z7390 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4533 u29 29) u93 93),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1449,(R Z5376 u96 96),Z1449,Z1449⟩,⟨(R u45 Z2334 45),(R Z6773 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3103,(R Z7651 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z774,(R (R Z4789 u8 8) u96 96),Z774,Z774⟩,⟨Z1866,(R (R (R Z5723 u29 29) u93 93) u126 126),Z1866,Z1866⟩,⟨(R u113 Z2549 113),Z6960,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1034,(R (R (R Z5010 u29 29) u93 93) u126 126),Z1034,Z1034⟩,⟨Z2077,Z5854,Z2077,Z2077⟩,⟨(R Z2783 u86 86),(R Z7320 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4012 u8 8) u96 96),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u90 Z1342 90),(R Z5274 u96 96),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2241 107),Z6356,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2968 u26 26),Z7415,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4560 u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1630,(R Z5413 u126 126),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6812,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3235 u64 64),Z7760,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4846 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1886,(R (R (R Z5741 u29 29) u93 93) u126 126),Z1886,Z1886⟩,⟨(R u113 Z2603 113),Z7022,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3561,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R (R (R Z4866 u8 8) u96 96) u126 126),Z970,Z970⟩,⟨Z1969,(R Z5763 u96 96),Z1969,Z1969⟩,⟨Z2661,Z7102,Z2661,Z2661⟩⟩,⟨⟨Z181,Z3818,Z181,Z181⟩,⟨(R u87 Z1175 87),(R Z5034 u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2100,Z6072,Z2100,Z2100⟩,⟨Z2827,(R Z7346 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z400,Z4238,Z400,Z400⟩,⟨Z1394,Z5299,Z1394,Z1394⟩,⟨(R u107 Z2277 107),Z6545,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3033 107),Z7480,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z617,Z4710,Z617,Z617⟩,⟨Z1770,(R Z5678 u126 126),Z1770,Z1770⟩,⟨(R u49 Z2500 49),(R Z6901 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R (R Z3313 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,(R (R Z4899 u8 8) u126 126),Z999,Z999⟩,⟨Z1994,(R (R Z5784 u96 96) u126 126),Z1994,Z1994⟩,⟨Z2680,Z7195,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1195 87),Z5200,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2202,Z6188,Z2202,Z2202⟩,⟨(R Z2866 u64 64),(R Z7375 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z4500,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1422,(R (R (R Z5363 u29 29) u93 93) u96 96),Z1422,Z1422⟩,⟨(R u109 Z2317 109),(R Z6732 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3085,(R Z7577 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R (R Z4749 u8 8) u126 126),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1840,(R (R (R Z5711 u29 29) u93 93) u96 96),Z1840,Z1840⟩,⟨(R u113 Z2521 113),Z6933,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1021,(R (R Z4991 u29 29) u93 93),Z1021,Z1021⟩,⟨Z2051,(R Z5826 u126 126),Z2051,Z2051⟩,⟨Z2742,(R (R Z7306 u16 16) u64 64),Z2742,Z2742⟩⟩,⟨⟨Z315,Z3880,Z315,Z315⟩,⟨(R (R Z1275 u26 26) u29 29),(R (R Z5262 u29 29) u93 93),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u107 Z2228 107),(R (R Z6292 u16 16) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2889,(R (R Z7394 u16 16) u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4537 u29 29) u93 93),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1459,(R Z5381 u96 96),Z1459,Z1459⟩,⟨(R u109 Z2357 109),(R Z6777 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3113 45),(R Z7666 u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4793 u8 8),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1873,(R (R Z5728 u29 29) u93 93),Z1873,Z1873⟩,⟨(R u113 Z2553 113),(R Z6970 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3420⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z1038,(R Z5014 u96 96),Z1038,Z1038⟩,⟨Z2082,Z5861,Z2082,Z2082⟩,⟨Z2787,(R Z7326 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z346 87),(R Z4082 u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1348 90),Z5278,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2245 43),Z6404,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2976 90),Z7421,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z568,(R Z4570 u96 96),Z568,Z568⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5654 u29 29) u93 93),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6824,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3241,Z7823,Z3241,Z3241⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4850 u8 8) u29 29) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1890,(R (R (R Z5745 u29 29) u93 93) u126 126),Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R Z7036 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3581,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z981 87),(R Z4872 u8 8),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1979,(R Z5767 u96 96),Z1979,Z1979⟩,⟨Z2667,(R Z7173 u16 16),Z2667,Z2667⟩⟩,⟨⟨Z186,Z3826,Z186,Z186⟩,⟨(R u87 Z1179 87),Z5044,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6088,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u87 Z2833 87),(R Z7351 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z404,(R Z4248 u126 126),Z404,Z404⟩,⟨Z1401,Z5307,Z1401,Z1401⟩,⟨(R u45 Z2300 45),(R Z6568 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3042 107),(R Z7488 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4730 u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1778,Z5690,Z1778,Z1778⟩,⟨(R u113 Z2508 113),(R Z6917 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,(R (R Z4903 u8 8) u126 126),Z1003,Z1003⟩,⟨Z2017,Z5792,Z2017,Z2017⟩,⟨(R u49 Z2694 49),(R Z7293 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1199 87),(R Z5206 u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2206,(R Z6240 u16 16),Z2206,Z2206⟩,⟨Z2873,(R Z7379 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u78 Z486 78),(R (R (R Z4516 u29 29) u93 93) u96 96),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1432,(R (R Z5367 u29 29) u93 93),Z1432,Z1432⟩,⟨(R u109 Z2324 109),(R Z6764 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3093,(R Z7596 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4774 u8 8) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1850,(R (R (R (R Z5715 u29 29) u93 93) u96 96) u126 126),Z1850,Z1850⟩,⟨(R u49 Z2525 49),Z6938,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,⟨Z1026,(R (R (R Z5002 u29 29) u93 93) u96 96),Z1026,Z1026⟩,⟨Z2057,Z5836,Z2057,Z2057⟩,⟨(R u22 Z2752 22),(R Z7310 u16 16),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨Z328,Z3884,Z328,Z328⟩,⟨(R u90 Z1283 90),(R (R (R Z5266 u29 29) u93 93) u126 126),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2233 107),Z6304,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2934 113),Z7398,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4542 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1579,(R Z5395 u126 126),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6787,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3179 u64 64),Z7683,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z812,(R Z4798 u8 8),Z812,Z812⟩,⟨Z1878,(R (R Z5732 u29 29) u93 93),Z1878,Z1878⟩,⟨(R u113 Z2557 113),Z6978,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3436⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3763,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5018 u96 96),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2086,(R Z5968 u16 16),Z2086,Z2086⟩,⟨Z2801,(R Z7330 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z383,Z4111,Z383,Z383⟩,⟨(R u90 Z1357 90),(R Z5283 u126 126),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 Z2249 43),Z6464,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2992 90),Z7430,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4582 u96 96) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5658 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2478,(R Z6847 u64 64),Z2478,Z2478⟩,⟨Z3250,Z7843,Z3250,Z3250⟩⟩,⟨⟨(R Z907 u26 26),(R (R (R Z4854 u8 8) u29 29) u93 93),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u109 Z1925 109),(R (R Z5749 u29 29) u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2642,(R Z7055 u16 16),Z2642,Z2642⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z991,(R Z4879 u8 8),Z991,Z991⟩,⟨Z1985,(R (R Z5772 u96 96) u126 126),Z1985,Z1985⟩,⟨Z2672,(R Z7177 u16 16),Z2672,Z2672⟩⟩,⟨⟨Z190,Z3830,Z190,Z190⟩,⟨(R u87 Z1183 87),(R Z5052 u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6112,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2843,(R Z7356 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4469 u29 29) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z5311,Z1410,Z1410⟩,⟨(R u45 Z2308 45),Z6660,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3067,Z7552,Z3067,Z3067⟩⟩,⟨⟨(R u109 Z659 109),(R Z4739 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1782,Z5697,Z1782,Z1782⟩,⟨(R u113 Z2512 113),(R Z6921 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1007,(R Z4927 u96 96),Z1007,Z1007⟩,⟨Z2032,Z5808,Z2032,Z2032⟩,⟨(R u113 Z2714 113),(R Z7297 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3868,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u22 Z1214 22),Z5250,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u43 Z2217 43),(R Z6248 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2879,(R Z7384 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4524 u29 29) u93 93),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1442 90),(R (R (R Z5371 u29 29) u93 93) u126 126),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2328 109),(R Z6768 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3099,Z7628,Z3099,Z3099⟩⟩,⟨⟨Z750,(R Z4781 u8 8),Z750,Z750⟩,⟨Z1859,(R (R Z5719 u29 29) u93 93),Z1859,Z1859⟩,⟨(R u49 Z2529 49),Z6942,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3715,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1030,(R (R Z5006 u29 29) u93 93),Z1030,Z1030⟩,⟨Z2066,(R Z5848 u126 126),Z2066,Z2066⟩,⟨Z2763,(R Z7316 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u87 Z332 87),(R (R (R Z4006 u8 8) u29 29) u93 93),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1337 90),(R Z5270 u96 96),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2237 107),Z6325,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2947,Z7408,Z2947,Z2947⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4550 u29 29) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1616 87),Z5409,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6794,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7754,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z821,(R Z4841 u8 8),Z821,Z821⟩,⟨Z1882,(R (R Z5737 u29 29) u93 93),Z1882,Z1882⟩,⟨(R u49 Z2578 49),Z6988,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3462⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3773,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u22 Z1099 22),Z5023,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2091,(R Z6028 u64 64),Z2091,Z2091⟩,⟨Z2815,(R Z7335 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z391,(R Z4216 u96 96),Z391,Z391⟩,⟨Z1365,Z5288,Z1365,Z1365⟩,⟨(R u107 Z2269 107),Z6476,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3005 43),Z7448,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z605,(R Z4644 u126 126),Z605,Z605⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5662 u29 29) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2482,Z6869,Z2482,Z2482⟩,Z3261⟩,⟨⟨Z936,(R (R (R Z4858 u8 8) u29 29) u93 93),Z936,Z936⟩,⟨Z1955,(R Z5753 u96 96),Z1955,Z1955⟩,⟨Z2648,(R Z7066 u16 16),Z2648,Z2648⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3557,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z962 u23 23),(R (R Z4863 u8 8) u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1965,(R Z5760 u96 96),Z1965,Z1965⟩,⟨Z2653,Z7077,Z2653,Z2653⟩⟩,⟨⟨Z178,Z3799,Z178,Z178⟩,⟨(R u22 Z1108 22),Z5031,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2096,Z6056,Z2096,Z2096⟩,⟨Z2821,(R Z7341 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z397,Z4230,Z397,Z397⟩,⟨Z1388,Z5295,Z1388,Z1388⟩,⟨(R u107 Z2274 107),(R Z6532 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3018 43),Z7474,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z614,Z4700,Z614,Z614⟩,⟨Z1755,(R Z5668 u96 96),Z1755,Z1755⟩,⟨(R u49 Z2490 49),Z6875,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z996,(R Z4888 u8 8),Z996,Z996⟩,⟨Z1991,(R Z5778 u96 96),Z1991,Z1991⟩,⟨Z2677,(R Z7184 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z195 1),Z3848,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1190 87),(R (R Z5197 u29 29) u93 93),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2178,(R Z6168 u64 64),Z2178,Z2178⟩,⟨(R Z2862 u64 64),(R Z7370 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z474,Z4478,Z474,Z474⟩,⟨Z1419,Z5360,Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R Z6712 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3078 u64 64),Z7573,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R Z4744 u8 8),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨(R u107 Z1827 107),(R (R (R Z5708 u29 29) u93 93) u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2517 113),(R Z6928 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,Z4943,Z1018,Z1018⟩,⟨Z2048,(R Z5816 u126 126),Z2048,Z2048⟩,⟨(R u113 Z2726 113),(R Z7303 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3877,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1237 87),(R (R Z5259 u29 29) u93 93),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2225 43),(R Z6265 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2885,(R (R Z7391 u16 16) u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4534 u29 29) u93 93),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1453 90),(R Z5378 u96 96),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2335 45),(R Z6774 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3104,Z7662,Z3104,Z3104⟩⟩,⟨⟨Z775,(R Z4790 u8 8),Z775,Z775⟩,⟨Z1867,(R (R Z5724 u29 29) u93 93),Z1867,Z1867⟩,⟨(R u113 Z2550 113),Z6961,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1035,(R (R Z5011 u29 29) u93 93),Z1035,Z1035⟩,⟨Z2078,(R Z5855 u126 126),Z2078,Z2078⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7321 u16 16),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4036 u8 8),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R (R Z5275 u96 96) u126 126),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨Z2242,Z6364,Z2242,Z2242⟩,⟨(R Z2970 u26 26),Z7417,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4564 u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5415 u126 126),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2435,(R Z6817 u64 64),Z2435,Z2435⟩,⟨(R Z3236 u64 64),Z7763,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4847 u8 8) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1887,(R (R Z5742 u29 29) u93 93),Z1887,Z1887⟩,⟨(R u113 Z2605 113),Z7028,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R (R Z4867 u8 8) u96 96),Z971,Z971⟩,⟨Z1973,(R Z5764 u96 96),Z1973,Z1973⟩,⟨Z2662,Z7132,Z2662,Z2662⟩⟩,⟨⟨Z182,Z3821,Z182,Z182⟩,⟨(R u87 Z1176 87),Z5039,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2101,Z6077,Z2101,Z2101⟩,⟨(R u87 Z2828 87),(R Z7347 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z401,Z4240,Z401,Z401⟩,⟨Z1395,Z5300,Z1395,Z1395⟩,⟨(R u107 Z2278 107),Z6548,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3035 107),Z7483,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z618,Z4712,Z618,Z618⟩,⟨Z1772,Z5679,Z1772,Z1772⟩,⟨(R u49 Z2505 49),Z6902,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3314 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1000,(R Z4900 u8 8),Z1000,Z1000⟩,⟨Z1995,(R (R Z5786 u96 96) u126 126),Z1995,Z1995⟩,⟨Z2681,(R Z7226 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1196 87),Z5202,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2203,(R Z6232 u64 64),Z2203,Z2203⟩,⟨Z2868,(R (R Z7376 u16 16) u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4513 u29 29) u93 93) u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1423,(R (R Z5364 u29 29) u93 93),Z1423,Z1423⟩,⟨(R u109 Z2319 109),Z6742,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3087,Z7584,Z3087,Z3087⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R Z4750 u8 8),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z1841,(R (R (R Z5712 u29 29) u93 93) u96 96),Z1841,Z1841⟩,⟨Z2522,Z6934,Z2522,Z2522⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1022,Z4994,Z1022,Z1022⟩,⟨Z2052,Z5829,Z2052,Z2052⟩,⟨Z2748,(R Z7307 u16 16),Z2748,Z2748⟩⟩,⟨⟨Z318,Z3881,Z318,Z318⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R Z5263 u29 29) u93 93),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u107 Z2229 107),Z6296,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2890,(R Z7395 u16 16),Z2890,Z2890⟩⟩,⟨⟨Z512,(R (R Z4538 u29 29) u93 93),Z512,Z512⟩,⟨(R Z1464 u96 96),Z5382,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6778 u16 16) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3143 109),(R Z7672 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4795 u8 8),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1875,(R (R Z5729 u29 29) u93 93),Z1875,Z1875⟩,⟨(R u113 Z2554 113),Z6972,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3432⟩⟩,⟨⟨⟨Z156,Z3760,Z156,Z156⟩,⟨Z1039,(R Z5015 u96 96),Z1039,Z1039⟩,⟨Z2083,(R Z5862 u126 126),Z2083,Z2083⟩,⟨Z2790,(R Z7327 u16 16),Z2790,Z2790⟩⟩,⟨⟨Z348,Z4090,Z348,Z348⟩,⟨(R u94 (R u90 Z1350 90) 94),Z5279,(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u43 Z2246 43),Z6420,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u90 Z2982 90),(R Z7422 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z579,(R Z4572 u96 96),Z579,Z579⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5655 u29 29) u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6828 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3242,Z7833,Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4851 u8 8) u29 29) u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1892 45),(R (R Z5746 u29 29) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,(R Z7037 u16 16),Z2626,Z2626⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z986,(R Z4873 u8 8),Z986,Z986⟩,⟨Z1981,(R Z5768 u96 96),Z1981,Z1981⟩,⟨Z2668,(R Z7174 u16 16),Z2668,Z2668⟩⟩,⟨⟨Z187,Z3827,Z187,Z187⟩,⟨(R u87 Z1180 87),(R Z5045 u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6092,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2834,(R (R Z7352 u16 16) u64 64),Z2834,Z2834⟩⟩,⟨⟨Z405,(R (R Z4272 u29 29) u93 93),Z405,Z405⟩,⟨Z1407,(R Z5308 u126 126),Z1407,Z1407⟩,⟨(R u45 Z2301 45),Z6616,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3044 107),Z7507,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4732 u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1779,(R Z5691 u126 126),Z1779,Z1779⟩,⟨(R u113 Z2509 113),(R Z6918 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,Z4921,Z1004,Z1004⟩,⟨Z2018,Z5801,Z2018,Z2018⟩,⟨(R u113 Z2708 113),(R Z7294 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1200 87),(R (R Z5247 u29 29) u93 93),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2212 43),(R Z6242 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2875,(R Z7381 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4518 u29 29) u93 93),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1433,(R (R Z5368 u29 29) u93 93),Z1433,Z1433⟩,⟨(R u109 Z2325 109),(R Z6765 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3095,Z7608,Z3095,Z3095⟩⟩,⟨⟨(R Z747 u16 16),(R Z4775 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1853,(R (R (R Z5716 u29 29) u93 93) u96 96),Z1853,Z1853⟩,⟨(R u49 Z2526 49),Z6939,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1027,(R (R Z5003 u29 29) u93 93),Z1027,Z1027⟩,⟨Z2060,(R Z5837 u126 126),Z2060,Z2060⟩,⟨(R u22 Z2753 22),(R Z7313 u16 16),(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨(R u87 Z329 87),Z3885,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u90 Z1284 90),(R (R Z5267 u29 29) u93 93),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2234 107),Z6312,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2937 113),Z7399,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4544 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1582,Z5403,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6788,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7684 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z814 78),(R (R (R Z4838 u8 8) u29 29) u93 93),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1879,(R (R Z5734 u29 29) u93 93),Z1879,Z1879⟩,⟨(R u113 Z2558 113),Z6979,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3437⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3764,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R Z5019 u96 96) u126 126),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2088,Z6000,Z2088,Z2088⟩,⟨Z2804,(R (R Z7331 u16 16) u64 64),Z2804,Z2804⟩⟩,⟨⟨Z386,(R Z4115 u126 126),Z386,Z386⟩,⟨Z1360,Z5284,Z1360,Z1360⟩,⟨(R u43 Z2250 43),Z6466,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2993 u126 126),Z7432,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4584 u96 96) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5659 u29 29) u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2479,Z6857,Z2479,Z2479⟩,⟨Z3252,(R Z7851 u64 64),Z3252,Z3252⟩⟩,⟨⟨(R u90 Z924 90),(R (R (R Z4855 u8 8) u29 29) u93 93),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u109 Z1931 109),(R (R (R Z5750 u29 29) u93 93) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2645,(R Z7056 u16 16),Z2645,Z2645⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,(R Z4880 u8 8),Z992,Z992⟩,⟨Z1986,(R Z5774 u96 96),Z1986,Z1986⟩,⟨Z2673,(R Z7178 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z191,Z3831,Z191,Z191⟩,⟨(R u87 Z1184 87),Z5053,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2155,Z6120,Z2155,Z2155⟩,⟨Z2852,(R Z7357 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4470 u29 29) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R Z5312 u126 126),Z1411,Z1411⟩,⟨(R u45 Z2309 45),Z6673,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3073 u64 64),Z7557,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R (R (R Z4740 u8 8) u29 29) u93 93),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1784,(R Z5700 u126 126),Z1784,Z1784⟩,⟨(R u113 Z2513 113),(R Z6922 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,Z4933,Z1008,Z1008⟩,⟨Z2043,Z5811,Z2043,Z2043⟩,⟨(R u113 Z2718 113),(R Z7299 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3873,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u22 Z1216 22),Z5252,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2221 43),(R Z6250 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2880,(R Z7386 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z4528 u29 29) u93 93),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1443 90),(R (R Z5372 u29 29) u93 93),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2330 45),(R Z6769 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3100,(R Z7632 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z767,(R (R Z4782 u8 8) u126 126),Z767,Z767⟩,⟨Z1861,(R (R Z5720 u29 29) u93 93),Z1861,Z1861⟩,⟨(R u49 Z2530 49),Z6943,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,(R (R Z5007 u29 29) u93 93),Z1031,Z1031⟩,⟨(R Z2072 u8 8),(R Z5850 u126 126),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2772,(R Z7317 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z333,(R (R (R Z4007 u8 8) u29 29) u93 93),Z333,Z333⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z5271 u96 96),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u107 Z2238 107),Z6328,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2952,Z7411,Z2952,Z2952⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4552 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1617,(R Z5410 u126 126),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6800,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3211,Z7755,Z3211,Z3211⟩⟩,⟨⟨(R Z828 u96 96),(R Z4842 u8 8),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1883,(R (R Z5738 u29 29) u93 93),Z1883,Z1883⟩,⟨(R u49 Z2579 49),Z6996,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3463⟩⟩,⟨⟨⟨Z172,Z3793,Z172,Z172⟩,⟨(R u22 Z1101 22),Z5026,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2092,Z6032,Z2092,Z2092⟩,⟨(R u87 Z2817 87),(R Z7336 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z392,Z4218,Z392,Z392⟩,⟨Z1371,Z5289,Z1371,Z1371⟩,⟨(R u107 Z2270 107),Z6480,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3007 43),Z7449,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z608,Z4674,Z608,Z608⟩,⟨Z1731,(R Z5663 u96 96),Z1731,Z1731⟩,⟨Z2483,Z6870,Z2483,Z2483⟩,Z3262⟩,⟨⟨(R Z957 u23 23),(R (R Z4859 u8 8) u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1956,(R Z5755 u96 96),Z1956,Z1956⟩,⟨Z2649,(R (R Z7067 u16 16) u64 64),Z2649,Z2649⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3559,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z967 87),(R (R Z4864 u8 8) u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1967,(R Z5761 u96 96),Z1967,Z1967⟩,⟨Z2654,Z7078,Z2654,Z2654⟩⟩,⟨⟨Z179,Z3800,Z179,Z179⟩,⟨(R u22 Z1111 22),Z5032,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2097,Z6064,Z2097,Z2097⟩,⟨(R u87 Z2822 87),(R (R Z7342 u16 16) u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z398,Z4234,Z398,Z398⟩,⟨Z1391,(R Z5296 u126 126),Z1391,Z1391⟩,⟨(R u107 Z2275 107),Z6540,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3028 107),Z7475,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z615,Z4706,Z615,Z615⟩,⟨Z1756,(R Z5669 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2495 49),Z6886,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3307⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨Z997,(R Z4895 u8 8),Z997,Z997⟩,⟨Z1992,(R Z5780 u96 96),Z1992,Z1992⟩,⟨Z2678,(R Z7186 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z206 1),Z3849,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1191 87),(R Z5198 u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2195,(R Z6170 u16 16),Z2195,Z2195⟩,⟨(R Z2864 u64 64),(R Z7372 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4480,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1420,(R Z5361 u126 126),Z1420,Z1420⟩,⟨(R u109 Z2315 109),(R Z6715 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3080,Z7574,Z3080,Z3080⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R Z4745 u8 8),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨(R u107 Z1828 107),(R (R (R Z5709 u29 29) u93 93) u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2518 113),(R Z6930 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3683,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,Z4944,Z1019,Z1019⟩,⟨Z2049,Z5824,Z2049,Z2049⟩,⟨Z2734,(R Z7304 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z296 u86 86),Z3878,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1246,(R (R Z5260 u29 29) u93 93),Z1246,Z1246⟩,⟨(R u107 Z2226 107),(R Z6278 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2886,(R Z7392 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4535 u29 29) u93 93),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1454 90),(R Z5379 u96 96),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2337 45),(R Z6775 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,Z7663,Z3105,Z3105⟩⟩,⟨⟨Z776,(R Z4791 u8 8),Z776,Z776⟩,⟨Z1869,(R (R Z5726 u29 29) u93 93),Z1869,Z1869⟩,⟨(R u113 Z2551 113),Z6963,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1036,(R Z5012 u96 96),Z1036,Z1036⟩,⟨Z2079,(R Z5858 u126 126),Z2079,Z2079⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7322 u16 16),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4078 u29 29) u93 93),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R Z5276 u96 96),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u43 Z2243 43),Z6372,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2971 u26 26),Z7419,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z559,(R Z4566 u96 96),Z559,Z559⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5417 u126 126),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2456 u64 64),Z6821,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3238,(R Z7765 u64 64),Z3238,Z3238⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4848 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1888,(R (R Z5743 u29 29) u93 93),Z1888,Z1888⟩,⟨(R u113 Z2614 113),Z7031,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z979 87),(R Z4869 u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1975,(R Z5765 u96 96),Z1975,Z1975⟩,⟨Z2663,Z7133,Z2663,Z2663⟩⟩,⟨⟨Z184,Z3823,Z184,Z184⟩,⟨(R u87 Z1177 87),(R Z5040 u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6080,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2830,(R Z7348 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z402,Z4242,Z402,Z402⟩,⟨Z1397,(R Z5301 u126 126),Z1397,Z1397⟩,⟨Z2294,Z6552,Z2294,Z2294⟩,⟨(R u107 Z3037 107),Z7484,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4716 u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1774,Z5684,Z1774,Z1774⟩,⟨(R u113 Z2506 113),Z6905,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1001,(R (R Z4901 u8 8) u126 126),Z1001,Z1001⟩,⟨Z2006,(R Z5787 u96 96),Z2006,Z2006⟩,⟨(R u49 Z2682 49),Z7234,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1197 87),Z5204,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2204,(R Z6234 u16 16),Z2204,Z2204⟩,⟨Z2870,(R Z7377 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R Z4514 u29 29) u93 93) u96 96),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1430,(R (R Z5365 u29 29) u93 93),Z1430,Z1430⟩,⟨(R u109 Z2321 109),(R Z6748 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3089,Z7592,Z3089,Z3089⟩⟩,⟨⟨(R u78 Z719 78),(R Z4768 u8 8),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1847,(R (R (R Z5713 u29 29) u93 93) u96 96),Z1847,Z1847⟩,⟨(R u49 Z2523 49),Z6935,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1024,Z4997,Z1024,Z1024⟩,⟨Z2054,Z5831,Z2054,Z2054⟩,⟨(R u22 Z2749 22),(R Z7308 u16 16),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3882,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1278 u26 26),(R (R Z5264 u29 29) u93 93),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2230 107),Z6300,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),(R (R Z7396 u16 16) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4539 u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1572,Z5384,Z1572,Z1572⟩,⟨(R u109 Z2360 109),Z6779,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3145 109),Z7674,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z808,(R Z4796 u8 8),Z808,Z808⟩,⟨Z1876,(R (R (R Z5730 u29 29) u93 93) u126 126),Z1876,Z1876⟩,⟨(R u113 Z2555 113),Z6974,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3433⟩⟩,⟨⟨⟨Z161,Z3761,Z161,Z161⟩,⟨Z1040,(R Z5016 u96 96),Z1040,Z1040⟩,⟨Z2084,(R Z5869 u126 126),Z2084,Z2084⟩,⟨Z2793,(R Z7328 u16 16),Z2793,Z2793⟩⟩,⟨⟨Z380,Z4092,Z380,Z380⟩,⟨(R u94 (R u90 Z1351 90) 94),Z5281,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u43 Z2247 43),(R Z6448 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2987 90),Z7426,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4574 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5656 u29 29) u93 93),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6833,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3244,Z7837,Z3244,Z3244⟩⟩,⟨⟨Z883,(R (R (R Z4852 u8 8) u29 29) u93 93),Z883,Z883⟩,⟨(R u109 Z1918 109),(R (R Z5747 u29 29) u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2628,(R Z7053 u16 16),Z2628,Z2628⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R (R Z4874 u8 8) u126 126),Z989,Z989⟩,⟨Z1982,(R Z5770 u96 96),Z1982,Z1982⟩,⟨Z2669,(R Z7175 u16 16),Z2669,Z2669⟩⟩,⟨⟨Z188,Z3828,Z188,Z188⟩,⟨(R u87 Z1181 87),Z5046,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6100 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2840,(R Z7354 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z406,(R Z4274 u96 96),Z406,Z406⟩,⟨Z1408,Z5309,Z1408,Z1408⟩,⟨(R u45 Z2306 45),(R Z6628 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3047,Z7508,Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4734 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1780,Z5692,Z1780,Z1780⟩,⟨(R u113 Z2510 113),(R Z6919 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3658,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,Z4925,Z1005,Z1005⟩,⟨Z2021,Z5802,Z2021,Z2021⟩,⟨(R u113 Z2712 113),(R Z7295 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1201,(R Z5248 u96 96),Z1201,Z1201⟩,⟨(R u43 Z2213 43),(R Z6244 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2876,(R (R Z7382 u16 16) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4520 u29 29) u93 93),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1437 u26 26),(R (R Z5369 u29 29) u93 93),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2326 109),(R Z6766 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3096,Z7618,Z3096,Z3096⟩⟩,⟨⟨(R Z748 u16 16),(R Z4777 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1856,(R (R Z5717 u29 29) u93 93),Z1856,Z1856⟩,⟨(R u49 Z2527 49),Z6940,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1028,(R (R Z5004 u29 29) u93 93),Z1028,Z1028⟩,⟨Z2061,Z5839,Z2061,Z2061⟩,⟨(R u22 Z2754 22),(R Z7314 u16 16),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z330,(R (R Z3930 u29 29) u93 93),Z330,Z330⟩,⟨(R Z1306 u93 93),(R Z5268 u96 96),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2235 107),Z6320,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2942,Z7405,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4546 u29 29) u93 93) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1591,Z5404,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6790,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7723,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z4839 u8 8) u96 96),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1880,(R (R Z5735 u29 29) u93 93),Z1880,Z1880⟩,⟨Z2575,Z6980,Z2575,Z2575⟩,Z3439⟩⟩,⟨⟨⟨Z165,Z3767,Z165,Z165⟩,⟨(R u22 Z1096 22),(R Z5020 u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2089,Z6006,Z2089,Z2089⟩,⟨(R Z2809 u23 23),(R Z7332 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z387,(R (R Z4210 u29 29) u93 93),Z387,Z387⟩,⟨Z1361,Z5285,Z1361,Z1361⟩,⟨(R u43 Z2251 43),Z6468,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2999,(R Z7433 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z591 u16 16),(R Z4588 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5660 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2480,Z6863,Z2480,Z2480⟩,Z3258⟩,⟨⟨(R u90 Z929 90),(R (R (R Z4856 u8 8) u29 29) u93 93),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1939,(R (R Z5751 u29 29) u93 93),Z1939,Z1939⟩,⟨Z2646,(R Z7058 u16 16),Z2646,Z2646⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,(R Z4883 u8 8),Z993,Z993⟩,⟨Z1988,(R Z5775 u96 96),Z1988,Z1988⟩,⟨Z2674,(R Z7181 u16 16),Z2674,Z2674⟩⟩,⟨⟨Z192,Z3842,Z192,Z192⟩,⟨(R u87 Z1185 87),(R Z5054 u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2175,Z6124,Z2175,Z2175⟩,⟨Z2853,(R Z7358 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z455,(R (R Z4471 u29 29) u93 93),Z455,Z455⟩,⟨Z1412,(R (R Z5352 u29 29) u93 93),Z1412,Z1412⟩,⟨(R u45 Z2310 45),Z6696,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3074 u64 64),Z7558,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R (R Z4741 u8 8) u96 96),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨(R u43 Z1789 43),(R Z5703 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2514 113),(R Z6925 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,Z4934,Z1009,Z1009⟩,⟨Z2044,(R Z5812 u126 126),Z2044,Z2044⟩,⟨(R u113 Z2719 113),(R Z7300 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3874,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1219,Z5254,Z1219,Z1219⟩,⟨(R u43 Z2222 43),(R Z6252 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2881,(R (R Z7387 u16 16) u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4529 u29 29) u93 93),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1447,(R Z5373 u96 96),Z1447,Z1447⟩,⟨(R u45 Z2331 45),(R Z6771 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3101,Z7639,Z3101,Z3101⟩⟩,⟨⟨Z772,(R Z4783 u8 8),Z772,Z772⟩,⟨Z1862,(R (R Z5721 u29 29) u93 93),Z1862,Z1862⟩,⟨(R u49 Z2531 49),(R Z6945 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1032,(R (R Z5008 u29 29) u93 93),Z1032,Z1032⟩,⟨(R Z2074 u8 8),Z5851,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R Z2781 u126 126),(R Z7318 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z334 87),(R (R (R Z4008 u8 8) u29 29) u93 93),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z5272 u96 96),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u107 Z2239 107),Z6332,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2957,Z7412,Z2957,Z2957⟩⟩,⟨⟨(R u107 Z554 107),(R Z4554 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1618 87),Z5411,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6801,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3232 u64 64),(R Z7758 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4844 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1884,(R (R Z5739 u29 29) u93 93),Z1884,Z1884⟩,⟨(R u49 Z2588 49),Z6997,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3465⟩⟩,⟨⟨⟨Z173,Z3794,Z173,Z173⟩,⟨(R u22 Z1102 22),(R Z5027 u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2093,(R Z6040 u16 16),Z2093,Z2093⟩,⟨Z2818,(R Z7337 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z394,Z4220,Z394,Z394⟩,⟨Z1383,(R Z5290 u126 126),Z1383,Z1383⟩,⟨(R u107 Z2271 107),Z6488,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3009 43),(R Z7452 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z611,Z4676,Z611,Z611⟩,⟨Z1742,(R Z5664 u96 96),Z1742,Z1742⟩,⟨Z2484,Z6871,Z2484,Z2484⟩,Z3263⟩,⟨⟨(R Z958 u23 23),(R (R Z4860 u8 8) u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1959,(R Z5757 u96 96),Z1959,Z1959⟩,⟨Z2650,Z7068,Z2650,Z2650⟩,Z3522⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28151 ok28151)
