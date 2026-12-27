import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s24210 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913531129298998) (lf 57349) (lf 57349)) (node (lf 62125695688721) (lf 92362869375006) (lf 62125695688721) (lf 62125695688721)) (node (lf 8855446076609906966672) (lf 927841584031416374) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 136904835801273) (lf 7010591500505180471332) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9887797105876965343236) (lf 774698303697960976) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 136901614297241) (lf 1117005965339246622) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555800657) (lf 1117002667207360584) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309867) (lf 7674701315354766327856) (lf 3309867) (lf 3309867))) (node (node (lf 352291) (lf 7822320286348798918672) (lf 352291) (lf 352291)) (node (lf 140750441922736) (lf 113261241024556) (lf 140750441922736) (lf 140750441922736)) (node (lf 66527500738633) (lf 9529573388) (lf 66527500738633) (lf 66527500738633)) (lf 3482023)) (node (node (lf 128104447385737) (lf 83571339804696) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114897932) (lf 1080987063388209198) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856913457) (lf 129753513033766) (lf 62129856913457) (lf 62129856913457)) (lf 13086703646))) (node (node (node (lf 13221568645) (lf 918841539252813888) (lf 13221568645) (lf 13221568645)) (node (lf 132503030800529) (lf 1116987273641295902) (lf 132503030800529) (lf 132503030800529)) (node (lf 778311) (lf 1008906380545622070) (lf 778311) (lf 778311)) (node (lf 14093884496544365527102) (lf 8707908128071660404772) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 9346855575561) (lf 7600815242275805528080) (lf 9346855575561) (lf 9346855575561)) (node (lf 35738222026797) (lf 105564391079976) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876163) (lf 9150666047623862812768) (lf 1876163) (lf 1876163)) (node (lf 3227973) (lf 855785088431390776) (lf 3227973) (lf 3227973))) (node (node (lf 1026913085091496068) (lf 1008885489824694288) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302198343) (lf 8855337969871575646252) (lf 5302198343) (lf 5302198343)) (node (lf 136905372803241) (lf 140748494503948) (lf 136905372803241) (lf 136905372803241)) (lf 3383707)) (node (node (lf 26941055131685) (lf 8264961083723387158552) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967695) (lf 12885426234) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057856689) (lf 12348522552) (lf 132507057856689) (lf 132507057856689)) (lf 92369916510248))) (node (node (node (lf 13356032135) (lf 1080976073842098252) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669491) (lf 14227767326) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385241) (lf 1117005965339246650) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 1153049059096592422) (lf 3514795) (lf 3514795))) (node (node (lf 114358941237384) (lf 79168729890832) (lf 114358941237384) (lf 114358941237384)) (node (lf 34638576148511) (lf 92367432925224) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852630117) (lf 101164197019656) (lf 7852630117) (lf 7852630117)) (node (lf 3375445) (lf 1062953972912341052) (lf 3375445) (lf 3375445))) (node (node (lf 22542605918217) (lf 1116976278524903448) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 13422362670) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129722662989) (lf 1062977062656868364) (lf 62129722662989) (lf 62129722662989)) (lf 1008913528579162128)) (node (node (lf 33538124849165) (lf 7822284261949826400280) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750395977) (lf 12885934144) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528306045013) (lf 130854635290686) (lf 66528306045013) (lf 66528306045013)) (lf 107214597963822))) (node (node (node (lf 110510650499205) (lf 684626310210977808) (lf 110510650499205) (lf 110510650499205)) (node (lf 35737953558553) (lf 131948912001054) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711884953) (lf 918839885556187200) (lf 16711884953) (lf 16711884953)) (node (lf 3359007) (lf 8560145027595900534826) (lf 3359007) (lf 3359007))) (node (node (lf 1261038683667218440) (lf 136349106503696) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 35738356260921) (lf 8855392010868080934952) (lf 35738356260921) (lf 35738356260921)) (node (lf 7449944167) (lf 1153012773199069192) (lf 7449944167) (lf 7449944167)) (node (lf 3490145) (lf 1153055657777070142) (lf 3490145) (lf 3490145))) (node (node (lf 57727649128457) (lf 7379472332187444281368) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262138234951729288) (lf 131948912001070) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826572574799) (lf 6789167509130851991566) (lf 69826572574799) (lf 69826572574799)) (lf 1008895936929988632)) (node (node (lf 34637770743847) (lf 7822347312344609701912) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858284177) (lf 131955220676686) (lf 114912858284177) (lf 114912858284177)) (node (lf 16712130791) (lf 6789149506826970382372) (lf 16712130791) (lf 16712130791)) (lf 13825761358)))) (node (node (node (node (lf 1597573) (lf 105564055535674) (lf 1597573) (lf 1597573)) (node (lf 35737416572945) (lf 1008898681950502942) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632900) (lf 100064014319670) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9187586568371679461560) (lf 9002839860469435924516) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 25840603766799) (lf 79168729759760) (lf 25840603766799) (lf 25840603766799)) (node (lf 136901614182553) (lf 1080987063388209182) (lf 136901614182553) (lf 136901614182553)) (node (lf 1585320401457348688) (lf 9150666036628746534988) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506487) (lf 9002866888664269963312) (lf 3506487) (lf 3506487))) (node (node (lf 1400995) (lf 900799098767605776) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 136350985551916) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 12348489740) (lf 66527500509225) (lf 66527500509225)) (lf 3252619)) (node (node (lf 6789194545579406164104) (lf 109961363914776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129756332400836) (lf 131949851967534) (lf 129756332400836) (lf 129756332400836)) (node (lf 62129454063665) (lf 114360618450986) (lf 62129454063665) (lf 62129454063665)) (lf 112163272884254))) (node (node (node (lf 1105927) (lf 107215269642304) (lf 1105927) (lf 1105927)) (node (lf 1080969475564830864) (lf 3892690974) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 103367511432038938879508502) (lf 954868679756480570) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17249018081) (lf 6494019617145101828134) (lf 17249018081) (lf 17249018081))) (node (node (lf 26939175837705) (lf 756683910691487760) (lf 26939175837705) (lf 26939175837705)) (node (lf 1564735) (lf 116559507521576) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 11811840048) (lf 1892547) (lf 1892547)) (node (lf 3408201) (lf 140749836877880) (lf 3408201) (lf 3408201))) (node (node (lf 88859811084653856798556166) (lf 756688302966554648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512007) (lf 8855364991469339918380) (lf 13490512007) (lf 13490512007)) (node (lf 9150666052579048063144) (lf 1062942977795899404) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506559)) (node (node (lf 33538124898341) (lf 864774695634288664) (lf 33538124898341) (lf 33538124898341)) (node (lf 130855776862350) (lf 14227767354) (lf 130855776862350) (lf 130855776862350)) (node (lf 141303419314385) (lf 129754720993336) (lf 141303419314385) (lf 141303419314385)) (lf 13087637548))) (node (node (node (lf 40133852274697) (lf 1008919579315667022) (lf 40133852274697) (lf 40133852274697)) (node (lf 101717107859607) (lf 1032222) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 116556688949306) (lf 8120901705) (lf 8120901705)) (node (lf 3178765) (lf 8707655929791062081578) (lf 3178765) (lf 3178765))) (node (node (lf 1253509) (lf 1008885487811018768) (lf 1253509) (lf 1253509)) (node (lf 69823216705567) (lf 8265042157312772997160) (lf 69823216705567) (lf 69823216705567)) (node (lf 6778560549) (lf 127552476479496) (lf 6778560549) (lf 6778560549)) (node (lf 3408215) (lf 1062977062656868412) (lf 3408215) (lf 3408215))) (node (node (lf 57727649128487) (lf 7379454317788934766616) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 15033172014) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177963) (lf 97866064740366) (lf 16175177963) (lf 16175177963)) (lf 107212048416784)) (node (node (lf 97318390292645) (lf 864774699795087384) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395921) (lf 123158724870216) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712114405) (lf 127557308317776) (lf 16712114405) (lf 16712114405)) (lf 136352529055790))) (node (node (node (lf 110511187435657) (lf 83572547584016) (lf 110511187435657) (lf 110511187435657)) (node (lf 66524279136281) (lf 954868679756480542) (lf 66524279136281) (lf 66524279136281)) (node (lf 680011) (lf 8265096213702441074752) (lf 680011) (lf 680011)) (node (lf 3490079) (lf 8781695107665167712298) (lf 3490079) (lf 3490079))) (node (node (lf 10330573028832560988168) (lf 8264961079325340647440) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11806208975238779568176) (lf 9150666016837537234984) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040927463) (lf 8560117987306438590472) (lf 16040927463) (lf 16040927463)) (node (lf 3211625) (lf 1153052360450097232) (lf 3211625) (lf 3211625))) (node (node (lf 101716168335525) (lf 8855211858086892765208) (lf 101716168335525) (lf 101716168335525)) (node (lf 7181279307) (lf 1116998268757737518) (lf 7181279307) (lf 7181279307)) (node (lf 110621361578709332567834702) (lf 1153018271159943182) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 1116999920173121560)) (node (node (lf 61026049777679) (lf 8265096191712208519192) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085556937) (lf 131955623329876) (lf 123709085556937) (lf 123709085556937)) (node (lf 1117028513516142774) (lf 6567806592340562624548) (lf 1117028513516142774) (lf 1117028513516142774)) (lf 15033720928)))) (node (node (node (node (lf 1089541) (lf 123158389325882) (lf 1089541) (lf 1089541)) (node (lf 106114751766697) (lf 94561087356958) (lf 106114751766697) (lf 106114751766697)) (node (lf 14564368581) (lf 9150503894947532996662) (lf 14564368581) (lf 14564368581)) (node (lf 8523833403) (lf 1062939679261163556) (lf 8523833403) (lf 8523833403))) (node (node (lf 81605370723237347941498886) (lf 1008885487810887696) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1116994424628641944) (lf 136347898544158) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 17181712600) (lf 954876379156611150) (lf 17181712600) (lf 17181712600)) (node (lf 3244349) (lf 1153049059767681072) (lf 3244349) (lf 3244349))) (node (node (lf 10773348923201055662114) (lf 918813497277120528) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 117111747322053) (lf 9150404810258172526636) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789404841) (lf 15838576652) (lf 132506789404841) (lf 132506789404841)) (lf 3449251)) (node (node (lf 8560118009301034107016) (lf 123155503644696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1695823) (lf 109963377180726) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 11811651632) (lf 132507192107241) (lf 132507192107241)) (lf 131954482479134))) (node (node (node (lf 9597689991) (lf 1008916280780783688) (lf 9597689991) (lf 9597689991)) (node (lf 16241811618) (lf 131948911902750) (lf 16241811618) (lf 16241811618)) (node (lf 2023623) (lf 1117002666804314170) (lf 2023623) (lf 2023623)) (node (lf 17248821441) (lf 792724797909237798) (lf 17248821441) (lf 17248821441))) (node (node (lf 10035389090457605750796) (lf 7379472327789397770256) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 69823350956091) (lf 11275321384) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925283) (lf 2097235) (lf 1925283) (lf 1925283)) (node (lf 3391821) (lf 8560172056890246201400) (lf 3391821) (lf 3391821))) (node (node (lf 127005875314855) (lf 819738698689265688) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874311) (lf 954857687458938924) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150666052578913616040) (lf 140749299908620) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 107212047630352)) (node (node (lf 59927477723179) (lf 954846689523875864) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434573) (lf 1032250) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464107210014896) (lf 13959299132) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 918841537910636588))) (node (node (node (lf 79791760605869319544422404) (lf 116561319805012) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7010591510958326464662) (lf 1116992771199516702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 1117024657037197370) (lf 14564368585) (lf 14564368585)) (node (lf 3375377) (lf 1153019372550635562) (lf 3375377) (lf 3375377))) (node (node (lf 1237015) (lf 9664151568) (lf 1237015) (lf 1237015)) (node (lf 69823216607263) (lf 7600977385056530694184) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638241445) (lf 6493992579054663139336) (lf 15638241445) (lf 15638241445)) (node (lf 3539287) (lf 8781532989073698357310) (lf 3539287) (lf 3539287))) (node (node (lf 31339370061861) (lf 8264898033328603856920) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035269) (lf 100059450884142) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175177933) (lf 127552879132686) (lf 16175177933) (lf 16175177933)) (lf 878296495538143256)) (node (node (lf 96768634470564) (lf 8855337958876459368472) (lf 96768634470564) (lf 96768634470564)) (node (lf 62127843385361) (lf 113263388508236) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023543) (lf 129757942218856) (lf 2023543) (lf 2023543)) (lf 1335354))) (node (node (node (lf 7379454313395251101828) (lf 7379382255796850196496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 66524279021593) (lf 954873077803057182) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321749) (lf 8855355999663247949896) (lf 6510321749) (lf 6510321749)) (node (lf 3309861) (lf 7674674293757002055728) (lf 3309861) (lf 3309861))) (node (node (lf 14564139161) (lf 918813493921529872) (lf 14564139161) (lf 14564139161)) (node (lf 1441187619047669808) (lf 94561892679724) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040911015) (lf 7674701293364533772296) (lf 16040911015) (lf 16040911015)) (lf 3244397)) (node (node (lf 101716168335497) (lf 83566776401944) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162629) (lf 1117002666804314158) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080995317913796814) (lf 93469494558756) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 107212585287704)) (node (node (lf 26941189365801) (lf 8855446045267516456984) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085556881) (lf 136354475212896) (lf 123709085556881) (lf 123709085556881)) (node (lf 13872496543863466033208) (lf 1153014974101405732) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 16107724912)))) (node (node (node (node (lf 2483134469) (lf 136352529055802) (lf 2483134469) (lf 2483134469)) (node (lf 132504104607917) (lf 900814488306286622) (lf 132504104607917) (lf 132504104607917)) (node (lf 974937) (lf 8265096208204882935862) (lf 974937) (lf 974937)) (node (lf 1999084) (lf 8781505953182282924068) (lf 1999084) (lf 1999084))) (node (node (lf 113259362508934) (lf 92368640737296) (lf 113259362508934) (lf 113259362508934)) (node (lf 33539064487979) (lf 927833887449923624) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 1008922873220038740) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440961) (lf 7010591508201761865778) (lf 3440961) (lf 3440961))) (node (node (lf 95119098552453) (lf 8855391997673941401616) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 1116987273641410604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803301) (lf 801730896981164044) (lf 136905372803301) (lf 136905372803301)) (lf 3187075)) (node (node (lf 11544125602) (lf 819738698957897752) (lf 11544125602) (lf 11544125602)) (node (lf 100948774286038799349235726) (lf 123157516910646) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419363537) (lf 129754184122416) (lf 141303419363537) (lf 141303419363537)) (lf 13087604776))) (node (node (node (lf 10134610055) (lf 927853686511222860) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123407855638) (lf 12885426206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1117004865827602490) (lf 1777753) (lf 1777753)) (node (lf 141303419248833) (lf 1044926379994873894) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 114908697059465) (lf 9150359758868735950864) (lf 114908697059465) (lf 114908697059465)) (node (lf 35738356146207) (lf 918826688061063208) (lf 35738356146207) (lf 35738356146207)) (node (lf 8929278100447367282850) (lf 855758700151930888) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408207) (lf 8781695115361749106744) (lf 3408207) (lf 3408207))) (node (node (lf 1035927981061849222) (lf 918817891967811608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 1116987274044571692) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 129749620326412) (lf 15906726059) (lf 15906726059)) (lf 878301992559493136)) (node (node (lf 59926672416805) (lf 83571339903000) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523123217) (lf 116561118134336) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 107764890763326) (lf 16443662515) (lf 16443662515)) (lf 1116999921515298860))) (node (node (node (lf 92919001325703) (lf 123158389571680) (lf 92919001325703) (lf 92919001325703)) (node (lf 9076653869361651826838) (lf 112155286781982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950553) (lf 7600977398250670227520) (lf 16711950553) (lf 16711950553)) (node (lf 3424537) (lf 1153022671085568042) (lf 3424537) (lf 3424537))) (node (node (lf 10268893319) (lf 113259361976336) (lf 10268893319) (lf 10268893319)) (node (lf 1573055) (lf 9150503887250951602216) (lf 1573055) (lf 1573055)) (node (lf 16443547845) (lf 1153011673687425032) (lf 16443547845) (lf 16443547845)) (node (lf 3375457) (lf 1153035866567475262) (lf 3375457) (lf 3375457))) (node (node (lf 57728185999397) (lf 774702701878804504) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035209) (lf 105557411708974) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307497500845) (lf 6272631653468280750094) (lf 130307497500845) (lf 130307497500845)) (lf 878307490654584856)) (node (node (lf 129754184655012) (lf 8265060162915189489688) (lf 129754184655012) (lf 129754184655012)) (node (lf 132505178595533) (lf 136353133035596) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121147447) (lf 17181802604) (lf 8121147447) (lf 8121147447)) (lf 13423108168))) (node (node (node (lf 2885787659) (lf 8855121781696298680336) (lf 2885787659) (lf 2885787659)) (node (lf 106115288719513) (lf 1008918473160097822) (lf 106115288719513) (lf 106115288719513)) (node (lf 778319) (lf 8855392028460266979400) (lf 778319) (lf 778319)) (node (lf 3260711) (lf 855780690384879664) (lf 3260711) (lf 3260711))) (node (node (lf 1288081174635470862) (lf 1116971880478621712) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 141300197695665) (lf 100067101294636) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 1153025967338799112) (lf 1908841) (lf 1908841)) (lf 3342703)) (node (node (lf 97318121808009) (lf 954846689523777560) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551661581) (lf 1008919572671741998) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877774) (lf 114360215797796) (lf 131407344877774) (lf 131407344877774)) (lf 1335326)) (node (node (lf 35737416622121) (lf 1080947481909264408) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178546321) (lf 16644030584) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303956299961) (lf 8560081973902582349860) (lf 141303956299961) (lf 141303956299961)) (lf 1597566))))) (node (node (node (node (node (lf 90117) (lf 1116999922186387510) (lf 90117) (lf 90117)) (node (lf 35737416605737) (lf 900812289282998302) (lf 35737416605737) (lf 35737416605737)) (node (lf 8855446076609772716176) (lf 954863182198292534) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9445854497302812360920) (lf 7674674287159932289060) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 9887797121270329483274) (lf 79167924453392) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 106115288604825) (lf 1008922871206674462) (lf 106115288604825) (lf 106115288604825)) (node (lf 12986944728738600517712) (lf 8855446073854818779212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457327) (lf 8560145030894435418160) (lf 3457327) (lf 3457327))) (node (node (lf 417827) (lf 8265042144118633463824) (lf 417827) (lf 417827)) (node (lf 140750441873584) (lf 116559775957036) (lf 140750441873584) (lf 140750441873584)) (node (lf 66528037642313) (lf 11006148620) (lf 66528037642313) (lf 66528037642313)) (lf 3506545)) (node (node (lf 128105521225897) (lf 100065759117336) (lf 128105521225897) (lf 128105521225897)) (node (lf 130306155323589) (lf 1117015860944044078) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722695761) (lf 17181229094) (lf 62129722695761) (lf 62129722695761)) (lf 107215269134366))) (node (node (node (lf 1351813) (lf 954870336271843392) (lf 1351813) (lf 1351813)) (node (lf 132504104607889) (lf 94566456066078) (lf 132504104607889) (lf 132504104607889)) (node (lf 974919) (lf 9150666024534118629430) (lf 974919) (lf 974919)) (node (lf 14093884494345342271550) (lf 1153049058962374692) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 26939175854093) (lf 7822176171160722800656) (lf 26939175854093) (lf 26939175854093)) (node (lf 1423172670715281452) (lf 109962437656616) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1876131) (lf 1080987064327864416) (lf 1876131) (lf 1876131)) (node (lf 3211591) (lf 936849882932019256) (lf 3211591) (lf 3211591))) (node (node (lf 1026915284114751620) (lf 9150666003643397701648) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 9150485875051465343020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789159081) (lf 792726996127137804) (lf 132506789159081) (lf 132506789159081)) (lf 3408255)) (node (node (lf 33538393350187) (lf 8855256894083166552088) (lf 33538393350187) (lf 33538393350187)) (node (lf 130855844044998) (lf 13422362682) (lf 130855844044998) (lf 130855844044998)) (node (lf 141303419347153) (lf 104465953177656) (lf 141303419347153) (lf 141303419347153)) (lf 107213659029544))) (node (node (node (lf 7305658333200028598407) (lf 1117004870861127756) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015777091751) (lf 15033171998) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 113258154016826) (lf 6510288969) (lf 6510288969)) (node (lf 3547567) (lf 1153052357631524902) (lf 3547567) (lf 3547567))) (node (node (lf 114361021636750) (lf 900799095143514128) (lf 114361021636750) (lf 114361021636750)) (node (lf 69823216705591) (lf 7527172394363048755240) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315693637) (lf 104462731952136) (lf 7315693637) (lf 7315693637)) (node (lf 3391829) (lf 1098982770468175932) (lf 3391829) (lf 3391829))) (node (node (lf 57727112241189) (lf 83571339673624) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 13690830894) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129722466349) (lf 140753058463756) (lf 62129722466349) (lf 62129722466349)) (lf 1080971122617221136)) (node (node (lf 59927477723173) (lf 8265006119719660945432) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843418185) (lf 112163608428616) (lf 62127843418185) (lf 62127843418185)) (node (lf 1675403390463279188) (lf 17181425726) (lf 1675403390463279188) (lf 1675403390463279188)) (lf 123156241842222))) (node (node (node (lf 110511187370117) (lf 6198790635077291409424) (lf 110511187370117) (lf 110511187370117)) (node (lf 66524816023607) (lf 136347495383070) (lf 66524816023607) (lf 66524816023607)) (node (lf 761939) (lf 7822347334334842257472) (lf 761939) (lf 761939)) (node (lf 3408159) (lf 8781505956480817807402) (lf 3408159) (lf 3408159))) (node (node (lf 1261056275853262856) (lf 9664708624) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 35738356260913) (lf 954855488435683368) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047274567) (lf 6789194527430081380360) (lf 7047274567) (lf 7047274567)) (node (lf 3514795) (lf 1153035866970128452) (lf 3514795) (lf 3514795))) (node (node (lf 57728185999369) (lf 7527046284777389129752) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769480) (lf 136347495383086) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826572574767) (lf 7010528438015769264142) (lf 69826572574767) (lf 69826572574767)) (lf 1008913529116033048)) (node (node (lf 25841409253391) (lf 8265069170114444247064) (lf 25841409253391) (lf 25841409253391)) (node (lf 132506252353743) (lf 136353267253326) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130743) (lf 8560036937906308562980) (lf 16712130743) (lf 16712130743)) (lf 13826023502)))) (node (node (node (node (lf 1335431) (lf 107215269134394) (lf 1335431) (lf 1335431)) (node (lf 62126769446953) (lf 1080956277062172702) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544200349672429731908) (lf 9150485880549023481910) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9445854497302006923448) (lf 1153022670682914852) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 43432789811215) (lf 900799095143383056) (lf 43432789811215) (lf 43432789811215)) (node (lf 864792845495894168) (lf 1117015860944044062) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1585320401457315920) (lf 1080976069211586636) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227961) (lf 1153029268558086192) (lf 3227961) (lf 3227961))) (node (node (lf 1466531) (lf 8265060158517142978576) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 11543756844) (lf 1613893) (lf 1613893)) (node (lf 108807456308923179341512744) (lf 491532) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375481)) (node (node (lf 8560081976655523119240) (lf 112160387203096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15839396045) (lf 136347898544174) (lf 15839396045) (lf 15839396045)) (node (lf 13577312605488510795824) (lf 129753781469226) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 116561319460894))) (node (node (node (lf 2617319431) (lf 918844288233209928) (lf 2617319431) (lf 2617319431)) (node (lf 63225878470707) (lf 105557411610654) (lf 63225878470707) (lf 63225878470707)) (node (lf 1777863) (lf 1008911876090232890) (lf 1777863) (lf 1777863)) (node (lf 17249018049) (lf 7010528451209908797478) (lf 17249018049) (lf 17249018049))) (node (node (lf 44531361882121) (lf 774698303832293392) (lf 44531361882121) (lf 44531361882121)) (node (lf 35738356244535) (lf 123156577386536) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892515) (lf 11811938352) (lf 1892515) (lf 1892515)) (node (lf 3424585) (lf 8560145035292481929272) (lf 3424585) (lf 3424585))) (node (node (lf 88859811120682653817520134) (lf 774702701744472088) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 9150512896649229615148) (lf 15503843527) (lf 15503843527)) (node (lf 8855486620552901755048) (lf 140748897206284) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539327)) (node (node (lf 24741897609229) (lf 900803493190123544) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 15033172026) (lf 1712209) (lf 1712209)) (node (lf 141303419314353) (lf 130854232637496) (lf 141303419314353) (lf 141303419314353)) (lf 819749701120606252))) (node (node (node (lf 40134926016521) (lf 1008922877850550356) (lf 40134926016521) (lf 40134926016521)) (node (lf 135802102669479) (lf 100059450884126) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 1080987063388209210) (lf 5973286937) (lf 5973286937)) (node (lf 3244301) (lf 8781442906086034505770) (lf 3244301) (lf 3244301))) (node (node (lf 1745049) (lf 1116971880478523408) (lf 1745049) (lf 1745049)) (node (lf 34638307647519) (lf 8855337967672552390696) (lf 34638307647519) (lf 34638307647519)) (node (lf 15906709733) (lf 129751499767816) (lf 15906709733) (lf 15906709733)) (node (lf 3424599) (lf 140753058463804) (lf 3424599) (lf 3424599))) (node (node (lf 31338833174537) (lf 7527028270378879615000) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035271) (lf 16107044910) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726061) (lf 9529950222) (lf 15906726061) (lf 15906726061)) (lf 89620398456856)) (node (node (lf 130304007577771) (lf 7527172385566955733016) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843418129) (lf 131954818023496) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712114389) (lf 129756331606096) (lf 16712114389) (lf 16712114389)) (lf 13087260718))) (node (node (node (lf 110512261177481) (lf 6715299469142098378768) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737953443865) (lf 1008911876090232862) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007699) (lf 9150539929242110165056) (lf 1007699) (lf 1007699)) (node (lf 3522847) (lf 1153049059365027882) (lf 3522847) (lf 3522847))) (node (node (lf 1261056277933662216) (lf 9150404794865009737744) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 11806208975238779568176) (lf 1080956278002286632) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577798375) (lf 1153022668803866632) (lf 16577798375) (lf 16577798375)) (node (lf 3342697) (lf 1153052362060709992) (lf 3342697) (lf 3342697))) (node (node (lf 101716705222823) (lf 9150359763266782461976) (lf 101716705222823) (lf 101716705222823)) (node (lf 1679437) (lf 105561572507694) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332567834670) (lf 8560117990604973473806) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 83571339714584)) (node (node (lf 61027123585039) (lf 8855392002071987912728) (lf 61027123585039) (lf 61027123585039)) (node (lf 132505178579145) (lf 136353669906516) (lf 132505178579145) (lf 132505178579145)) (node (lf 2039929) (lf 765702100633337892) (lf 2039929) (lf 2039929)) (lf 15033172035)))) (node (node (node (node (lf 872488965) (lf 131954482479162) (lf 872488965) (lf 872488965)) (node (lf 97318390276241) (lf 11543085086) (lf 97318390276241) (lf 97318390276241)) (node (lf 16443416773) (lf 918834387998048310) (lf 16443416773) (lf 16443416773)) (node (lf 17248985325) (lf 140748494700580) (lf 17248985325) (lf 17248985325))) (node (node (lf 113809185431687) (lf 1080943082922557456) (lf 113809185431687) (lf 113809185431687)) (node (lf 1116998273120665752) (lf 94569274638376) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 17181712592) (lf 1008919574685155406) (lf 17181712592) (lf 17181712592)) (node (lf 3326269) (lf 1153051258790969392) (lf 3326269) (lf 3326269))) (node (node (lf 88255274378863047984037892) (lf 7822347307946563190800) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 819749698637578284) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915977) (lf 2097164) (lf 136904835915977) (lf 136904835915977)) (lf 3473785)) (node (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (node (lf 61028331806735) (lf 112162400469046) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419363565) (lf 104465416306736) (lf 141303419363565) (lf 141303419363565)) (lf 136352529055774))) (node (node (node (lf 10134560903) (lf 1080973874818842696) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 136347495284766) (lf 1499191) (lf 1499191)) (node (lf 1630359) (lf 109959619084346) (lf 1630359) (lf 1630359)) (node (lf 141303956250849) (lf 8560081975002093977638) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 10035389090457605750792) (lf 7527046280379342618640) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35738356211759) (lf 819747495050919976) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990851) (lf 2097247) (lf 1990851) (lf 1990851)) (node (lf 3457357) (lf 8560226100085774745656) (lf 3457357) (lf 3457357))) (node (node (lf 819747502366670982) (lf 83566776270872) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120453641) (lf 1008900882987483180) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 97860561813516) (lf 7449976939) (lf 7449976939)) (lf 756694357259911184)) (node (node (lf 59926403964941) (lf 1008889885857628184) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523155985) (lf 109964048269376) (lf 44535523155985) (lf 44535523155985)) (node (lf 9445818463007429755056) (lf 15570108476) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 1008900885470511148))) (node (node (node (lf 84122371432583) (lf 1080987068958376032) (lf 84122371432583) (lf 84122371432583)) (node (lf 9076653869361651925158) (lf 100064014286878) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 131949851967546) (lf 16711885013) (lf 16711885013)) (node (lf 3457297) (lf 7010591503803715354666) (lf 3457297) (lf 3457297))) (node (node (lf 2080579607) (lf 105562780467216) (lf 2080579607) (lf 2080579607)) (node (lf 12886466742) (lf 7822338313941447966760) (lf 12886466742) (lf 12886466742)) (node (lf 16443613413) (lf 6789140484234552836104) (lf 16443613413) (lf 16443613413)) (node (lf 3391835) (lf 1153029269497610302) (lf 3391835) (lf 3391835))) (node (node (lf 26940786647049) (lf 8855193843688383250456) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 864791188308672558) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177901) (lf 129751902421006) (lf 16175177901) (lf 16175177901)) (lf 10939990040)) (node (node (lf 1062946280693907620) (lf 9150485864056349065240) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192721) (lf 116561923440716) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147507) (lf 130857453863016) (lf 8121147507) (lf 8121147507)) (lf 1597498))) (node (node (node (lf 7379454317793767399558) (lf 7526956208386795044880) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11511308769138242404392) (lf 1008916274136809502) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510321741) (lf 7822347338732888768584) (lf 6510321741) (lf 6510321741)) (node (lf 3326245) (lf 8560118009296671146032) (lf 3326245) (lf 3326245))) (node (node (lf 972878684850667656) (lf 954842291477364752) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115691389105) (lf 927836086473179180) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577781927) (lf 8560145008904202862600) (lf 16577781927) (lf 16577781927)) (lf 3162479)) (node (node (lf 128105521160359) (lf 900803493190025240) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388872717) (lf 109959619084334) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436268774) (lf 96768029491236) (lf 131957436268774) (lf 131957436268774)) (lf 92369915805726)) (node (node (lf 35737416622125) (lf 9150593950447406153752) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178579089) (lf 15033417824) (lf 132505178579089) (lf 132505178579089)) (node (lf 13872496543862660726840) (lf 6789194542823244169252) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 16644333688)))) (node (node (node (node (lf 4630618117) (lf 10939777082) (lf 4630618117) (lf 4630618117)) (node (lf 132503030833297) (lf 918828887084204062) (lf 132503030833297) (lf 132503030833297)) (node (lf 729111) (lf 9150539923744552026166) (lf 729111) (lf 729111)) (node (lf 17181868268) (lf 9002866882067200196644) (lf 17181868268) (lf 17181868268))) (node (node (lf 13825605775) (lf 756683906128085008) (lf 13825605775) (lf 13825605775)) (node (lf 67624059232307) (lf 1008898681950552104) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892581) (lf 9150666041026793046100) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 7674674294856513683506) (lf 3506497) (lf 3506497))) (node (node (lf 774711505958748292) (lf 954842294296150032) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412670170696942895236) (lf 94566456180780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899561) (lf 90163980304396) (lf 136904835899561) (lf 136904835899561)) (lf 3219847)) (node (node (lf 128654404575394) (lf 7379517368183718068248) (lf 128654404575394) (lf 128654404575394)) (node (lf 100949364644900102929465358) (lf 131953610063926) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363505) (lf 130853695766576) (lf 141303419363505) (lf 141303419363505)) (lf 1008898686447255592))) (node (node (node (lf 11208351879) (lf 954875284275494988) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407757334) (lf 13422362654) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288981) (lf 112158642372666) (lf 6510288981) (lf 6510288981)) (node (lf 1157561459784024256) (lf 7231979452087373643814) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 114910844559503) (lf 774698309201002512) (lf 114910844559503) (lf 114910844559503)) (node (lf 69823350956079) (lf 954855485616898088) (lf 69823350956079) (lf 69823350956079)) (node (lf 7315726437) (lf 78074452492296) (lf 7315726437) (lf 7315726437)) (node (lf 3440975) (lf 9003056044246666379320) (lf 3440975) (lf 3440975))) (node (node (lf 1384489) (lf 954846689523646488) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 12214255662) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 17180360716) (lf 16040943787) (lf 16040943787)) (lf 900827137522073616)) (node (node (lf 33538393350157) (lf 7379562404179991855128) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192783) (lf 123158187999296) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 114361960628286) (lf 16577880243) (lf 16577880243)) (lf 107213927465004))) (node (node (node (lf 110511187370119) (lf 1117024662070427760) (lf 110511187370119) (lf 110511187370119)) (node (lf 9076653868811560468630) (lf 113254932627486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272217) (lf 7822338327135587500096) (lf 15101272217) (lf 15101272217)) (node (lf 3473689) (lf 1044928579018129450) (lf 3473689) (lf 3473689))) (node (node (lf 12282175639) (lf 116557896908816) (lf 12282175639) (lf 12282175639)) (node (lf 12886466742) (lf 918826691416653864) (lf 12886466742) (lf 12886466742)) (node (lf 16443547813) (lf 6494001586253917896712) (lf 16443547813) (lf 16443547813)) (node (lf 3408225) (lf 8781695118660283990078) (lf 3408225) (lf 3408225))) (node (node (lf 57727112224777) (lf 94568200896536) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769540) (lf 109955995090990) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906480301) (lf 1153011674090078222) (lf 15906480301) (lf 15906480301)) (lf 900827138058944536)) (node (node (lf 26941189316623) (lf 8855355973274968883224) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858316945) (lf 13691240524) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523800679) (lf 17181818990) (lf 8523800679) (lf 8523800679)) (lf 13423370312))) (node (node (node (lf 2885804043) (lf 9150269686876188377104) (lf 2885804043) (lf 2885804043)) (node (lf 136902151184567) (lf 1080976068271767582) (lf 136902151184567) (lf 136902151184567)) (node (lf 1040479) (lf 954873080621727816) (lf 1040479) (lf 1040479)) (node (lf 3326247) (lf 1062946276330930224) (lf 3326247) (lf 3326247))) (node (node (lf 10551960982613777367054) (lf 79173293391888) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115624272048) (lf 11543199788) (lf 106115624272048) (lf 106115624272048)) (node (lf 66527500755017) (lf 8560172030501967134728) (lf 66527500755017) (lf 66527500755017)) (lf 3375473)) (node (node (lf 128104984289445) (lf 1008889885857529880) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947140) (lf 1008922871206674478) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974385) (lf 17181212708) (lf 1974385) (lf 1974385)) (lf 1597470)) (node (node (lf 62125695688745) (lf 1116976278928293912) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353681) (lf 864791188308705334) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303956283625) (lf 8707655926492527198244) (lf 141303956283625) (lf 141303956283625)) (lf 878307492667850806))))) (node (node (node (node (node (lf 90119) (lf 100066497904694) (lf 90119) (lf 90119)) (node (lf 35737416605713) (lf 927833887449874462) (lf 35737416605713) (lf 35737416605713)) (node (lf 696403) (lf 1008906378532044854) (lf 696403) (lf 696403)) (node (lf 9445854497302812360888) (lf 8560118002699601379364) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9887797121270329483268) (lf 9663922192) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 136902151184553) (lf 1080980466318344222) (lf 136902151184553) (lf 136902151184553)) (node (lf 12986944728738600517712) (lf 9150593979034708475980) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 8707718983484380266544) (lf 3359031) (lf 3359031))) (node (node (lf 1351843) (lf 8855337954478412857360) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 123156845821996) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 11408850956) (lf 66528037642281) (lf 66528037642281)) (lf 3195253)) (node (node (lf 128104984289417) (lf 10201022488) (lf 128104984289417) (lf 128104984289417)) (node (lf 129756332400836) (lf 123153758814254) (lf 129756332400836) (lf 129756332400836)) (node (lf 62129722695729) (lf 96768432144426) (lf 62129722695729) (lf 62129722695729)) (lf 109964249595934))) (node (node (node (lf 1613957) (lf 1008913531800387648) (lf 1613957) (lf 1613957)) (node (lf 1080969475564863656) (lf 376862) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 581655) (lf 1080963974583681078) (lf 581655) (lf 581655)) (node (lf 115457101795695841518534718) (lf 1153051257985663012) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 44531361898509) (lf 8855193839290336739344) (lf 44531361898509) (lf 44531361898509)) (node (lf 173726931304492) (lf 112161460944936) (lf 173726931304492) (lf 173726931304492)) (node (lf 1925351) (lf 1117015861346893920) (lf 1925351) (lf 1925351)) (node (lf 3342663) (lf 1062950674377441336) (lf 3342663) (lf 3342663))) (node (node (lf 30239724216359) (lf 1080943083862753296) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893181639) (lf 900814491930394668) (lf 13893181639) (lf 13893181639)) (node (lf 136904835670185) (lf 801734195516096524) (lf 136904835670185) (lf 136904835670185)) (lf 3441023)) (node (node (lf 26941055131661) (lf 9150404799263056248856) (lf 26941055131661) (lf 26941055131661)) (node (lf 114363102445710) (lf 13690830906) (lf 114363102445710) (lf 114363102445710)) (node (lf 141303419347121) (lf 107764488110136) (lf 141303419347121) (lf 141303419347121)) (lf 107213926809644))) (node (node (node (lf 1122313) (lf 112161125810252) (lf 1122313) (lf 1122313)) (node (lf 105015777091735) (lf 16107044894) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967257) (lf 1080980466318344250) (lf 8120967257) (lf 8120967257)) (node (lf 3227913) (lf 792726996932493354) (lf 3227913) (lf 3227913))) (node (node (lf 936845489248256136) (lf 918813493921431568) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 34638576082975) (lf 7600959370658021179432) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315693605) (lf 107761266884616) (lf 7315693605) (lf 7315693605)) (node (lf 3473749) (lf 140750239547452) (lf 3473749) (lf 3473749))) (node (node (lf 31339370061863) (lf 92369177608216) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527527676485861384) (lf 13825065006) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13429734148749317144620) (lf 93468018163726) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 1116999919636250640)) (node (node (lf 59926403915789) (lf 8855301930079440338968) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388905489) (lf 113263120072776) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712114419) (lf 114362363281476) (lf 16712114419) (lf 16712114419)) (lf 123158389325870))) (node (node (node (lf 110512261111941) (lf 6346364587667236257808) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339772715033) (lf 8456192030) (lf 31339772715033) (lf 31339772715033)) (node (lf 761931) (lf 8265069192104676802624) (lf 761931) (lf 761931)) (node (lf 3440927) (lf 1153025969620500522) (lf 3440927) (lf 3440927))) (node (node (lf 1261056277933662230) (lf 819734300911386640) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 35738356228145) (lf 8855446054063609479208) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047274535) (lf 8560081958509419560968) (lf 7047274535) (lf 7047274535)) (node (lf 3539297) (lf 1153049061109858372) (lf 3539297) (lf 3539297))) (node (node (lf 89464347826477860678582280) (lf 7600833261072361553944) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443753096) (lf 8456192046) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129856700463) (lf 8560054940210190172174) (lf 62129856700463) (lf 62129856700463)) (lf 1080953530968047640)) (node (node (lf 61026049810471) (lf 9150512885654113337368) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085573265) (lf 13825458254) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880247) (lf 1153012775078117412) (lf 16577880247) (lf 16577880247)) (lf 14228414548)))) (node (node (node (node (lf 1597575) (lf 116561319460922) (lf 1597575) (lf 1597575)) (node (lf 62125695639569) (lf 1116985074618007582) (lf 62125695639569) (lf 62125695639569)) (node (lf 12544308438262711230546) (lf 900819989488533558) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445854496202495295672) (lf 855774093315112996) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 43433863553039) (lf 918813493921300496) (lf 43433863553039) (lf 43433863553039)) (node (lf 1116998273120780456) (lf 123153758814238) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 140752589619408) (lf 1117004866230616140) (lf 140752589619408) (lf 140752589619408)) (node (lf 3277113) (lf 8560226095687728234544) (lf 3277113) (lf 3277113))) (node (node (lf 1351717) (lf 8855355968876922372112) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 7527091331768779194412) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751456828358694338600) (lf 12751192076) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408249)) (node (node (lf 8560118005452542083208) (lf 113259898847256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15839371460) (lf 12214288438) (lf 15839371460) (lf 15839371460)) (node (lf 13577312605488242360368) (lf 17181261866) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 123156241842206))) (node (node (node (lf 2617368583) (lf 927851487487967304) (lf 2617368583) (lf 2617368583)) (node (lf 12215279778) (lf 112155286683678) (lf 12215279778) (lf 12215279778)) (node (lf 2023641) (lf 954873077803057210) (lf 2023641) (lf 2023641)) (node (lf 17248952545) (lf 8560054953404329705510) (lf 17248952545) (lf 17248952545))) (node (node (lf 44533509398541) (lf 94567664025616) (lf 44533509398541) (lf 44533509398541)) (node (lf 35738356244527) (lf 131952670539816) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990891) (lf 12751364158) (lf 1990891) (lf 1990891)) (node (lf 3457353) (lf 8707718987882426777656) (lf 3457353) (lf 3457353))) (node (node (lf 88859811120685952352403462) (lf 83565970964504) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893165191) (lf 927836089694666796) (lf 13893165191) (lf 13893165191)) (node (lf 9150634525732254580904) (lf 96761050169356) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 878285499884830736)) (node (node (lf 59926403964965) (lf 918817891968040984) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523156041) (lf 16107044922) (lf 44535523156041) (lf 44535523156041)) (node (lf 132506789224625) (lf 17181376568) (lf 132506789224625) (lf 132506789224625)) (lf 94568939208748))) (node (node (node (lf 40134926082057) (lf 1080980471888609364) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015642841255) (lf 864791188308672542) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901657) (lf 1117015860944044090) (lf 8120901657) (lf 8120901657)) (node (lf 3293453) (lf 1153018273038991402) (lf 3293453) (lf 3293453))) (node (node (lf 1745029) (lf 79173293293584) (lf 1745029) (lf 1745029)) (node (lf 69823216672815) (lf 9150485872852442087464) (lf 69823216672815) (lf 69823216672815)) (node (lf 16443580645) (lf 17180983304) (lf 16443580645) (lf 16443580645)) (node (lf 3473751) (lf 140753326932028) (lf 3473751) (lf 3473751))) (node (node (lf 57728185999399) (lf 7600815246673852039192) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147913) (lf 16643981358) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307900154029) (lf 104463134605326) (lf 130307900154029) (lf 130307900154029)) (lf 107212584501272)) (node (node (lf 130303739125925) (lf 7600959361861928157208) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192777) (lf 136352864600136) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443547861) (lf 130855843250256) (lf 16443547861) (lf 16443547861)) (lf 12215148598))) (node (node (node (lf 110512261243017) (lf 684626312090026000) (lf 110512261243017) (lf 110512261243017)) (node (lf 66524816023593) (lf 1116998268757737502) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007691) (lf 9150593972437638709312) (lf 1007691) (lf 1007691)) (node (lf 3178789) (lf 1153051258388316202) (lf 3178789) (lf 3178789))) (node (node (lf 12416393367) (lf 819734305474789392) (lf 12416393367) (lf 12416393367)) (node (lf 1441187619047702584) (lf 1116985075021316136) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 140746615652360) (lf 15638257863) (lf 15638257863)) (node (lf 3178861) (lf 1153055660595642472) (lf 3178861) (lf 3178861))) (node (node (lf 97318121824393) (lf 774702707247513624) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921925) (lf 927851479636181038) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361574202983892762670) (lf 1153025967741452302) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 89620399243288)) (node (node (lf 91277957943850287122169870) (lf 9150539907251877609496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724066449) (lf 14228111444) (lf 114912724066449) (lf 114912724066449)) (node (lf 66528306077753) (lf 8560054952304818077732) (lf 66528306077753) (lf 66528306077753)) (lf 15033983072)))) (node (node (node (node (lf 2483101701) (lf 136347495383075) (lf 2483101701) (lf 2483101701)) (node (lf 132503030833321) (lf 819749693805658142) (lf 132503030833321) (lf 132503030833321)) (node (lf 134154915848388) (lf 9150512902146787754038) (lf 134154915848388) (lf 134154915848388)) (node (lf 2097396) (lf 8560145024297365651492) (lf 2097396) (lf 2097396))) (node (node (lf 9664848006) (lf 1116971880478392336) (lf 9664848006) (lf 9664848006)) (node (lf 34638710399027) (lf 9150359772062875484200) (lf 34638710399027) (lf 34638710399027)) (node (lf 140752589619408) (lf 1117005965742243918) (lf 140752589619408) (lf 140752589619408)) (node (lf 3350935) (lf 1153052358302613552) (lf 3350935) (lf 3350935))) (node (node (lf 10773348921001831055364) (lf 8265069165716397735952) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670172896167502018) (lf 900814488306401324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915945) (lf 765702099425329164) (lf 136904835915945) (lf 136904835915945)) (lf 3506553)) (node (node (lf 32438747504683) (lf 136349643374616) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556295) (lf 113261912113206) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107217) (lf 114361021104176) (lf 132507192107217) (lf 132507192107217)) (lf 13087260702))) (node (node (node (lf 11208302727) (lf 1117002671837872200) (lf 11208302727) (lf 11208302727)) (node (lf 34638441930791) (lf 12214255646) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 1008918473160097850) (lf 2023575) (lf 2023575)) (node (lf 141303956250817) (lf 828753594928267302) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 10035389090457605734408) (lf 7600833256674315042832) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35738356211743) (lf 819747499614322728) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990819) (lf 140753058463827) (lf 1990819) (lf 1990819)) (node (lf 3490125) (lf 8781587028970692018232) (lf 3490125) (lf 3490125))) (node (node (lf 1035927981128999074) (lf 864774695634059288) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259986953) (lf 9150666019036560490540) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960491) (lf 1044936275599491084) (lf 7449960491) (lf 7449960491)) (lf 10939924496)) (node (node (lf 33538393350181) (lf 1080947480969297944) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750412361) (lf 112163071557696) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679219) (lf 15838576700) (lf 7852679219) (lf 7852679219)) (lf 1008913530458210348))) (node (node (node (lf 92918464454791) (lf 1117015865977405536) (lf 92918464454791) (lf 92918464454791)) (node (lf 9076653869361651925142) (lf 105557411708958) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368537) (lf 136347898544186) (lf 14564368537) (lf 14564368537)) (node (lf 3522833) (lf 7674674290458467172394) (lf 3522833) (lf 3522833))) (node (node (lf 3691192343) (lf 109960827043856) (lf 3691192343) (lf 3691192343)) (node (lf 12886466742) (lf 8265060171711282511912) (lf 12886466742) (lf 12886466742)) (node (lf 15906676933) (lf 7010501413119470108680) (lf 15906676933) (lf 15906676933)) (node (lf 3490139) (lf 8560226103384309628990) (lf 3490139) (lf 3490139))) (node (node (lf 57727649128485) (lf 9150341748868272947224) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595131529) (lf 1116992771199516718) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057627309) (lf 130851414065166) (lf 132507057627309) (lf 132507057627309)) (lf 13087473688)) (node (node (lf 129754184655018) (lf 900803496814116888) (lf 129754184655018) (lf 129754184655018)) (node (lf 114912858317001) (lf 123158993305676) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523817079) (lf 17181769832) (lf 8523817079) (lf 8523817079)) (lf 12886237248))) (node (node (node (lf 7379454317793767399556) (lf 7600743184681767469072) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11511308769138242404376) (lf 1080973869248479262) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 6241820749) (lf 9150512912042392404040) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 8707691961886615994416) (lf 3162407) (lf 3162407))) (node (node (lf 1288081172555022350) (lf 1008885487811117072) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 141300197744825) (lf 1008900880973807660) (lf 141300197744825) (lf 141300197744825)) (node (lf 15503777959) (lf 8707718961494147710984) (lf 15503777959) (lf 15503777959)) (lf 3211631)) (node (node (lf 128104447402121) (lf 918817891967942680) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 1008918473160097838) (lf 59928820162573) (lf 59928820162573)) (node (lf 131957436268750) (lf 11006345252) (lf 131957436268750) (lf 131957436268750)) (lf 94568939094046)) (node (node (lf 26941189365777) (lf 1008889887871205400) (lf 26941189365777) (lf 26941189365777)) (node (lf 132506252353737) (lf 136355548954736) (lf 132506252353737) (lf 132506252353737)) (node (lf 13872496542763149099064) (lf 792723698397610020) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 16644595832)))) (node (node (node (node (lf 1122437) (lf 13087260730) (lf 1122437) (lf 1122437)) (node (lf 106114751733905) (lf 927836086473162782) (lf 106114751733905) (lf 106114751733905)) (node (lf 680007) (lf 954863185017077814) (lf 680007) (lf 680007)) (node (lf 14093884496544902529118) (lf 1153025969217847332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 13825597574) (lf 7379454313390888255504) (lf 13825597574) (lf 13825597574)) (node (lf 34638576115755) (lf 100066832859176) (lf 34638576115755) (lf 34638576115755)) (node (lf 1925349) (lf 1080980467258097748) (lf 1925349) (lf 1925349)) (node (lf 3522881) (lf 1153025970157371442) (lf 3522881) (lf 3522881))) (node (node (lf 1026915284316102818) (lf 8855446040869469945872) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8412670172895966150788) (lf 7527172396562072010796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474212521) (lf 1044925280483049484) (lf 128108474212521) (lf 128108474212521)) (lf 3416479)) (node (node (lf 15704875170) (lf 7527091320773662916632) (lf 15704875170) (lf 15704875170)) (node (lf 100949364644900102929432590) (lf 136351656640566) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191877809) (lf 17181311024) (lf 132507191877809) (lf 132507191877809)) (lf 1008913530189774888))) (node (node (node (lf 13355835527) (lf 1008918477656555596) (lf 13355835527) (lf 13355835527)) (node (lf 105015777091763) (lf 13690830878) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973385289) (lf 954876376337989690) (lf 5973385289) (lf 5973385289)) (node (lf 3252619) (lf 8560145025396877279270) (lf 3252619) (lf 3252619))) (node (node (lf 114910844559497) (lf 9664053264) (lf 114910844559497) (lf 114910844559497)) (node (lf 69823350956063) (lf 1080956277062320168) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852597349) (lf 6272532570977943535624) (lf 7852597349) (lf 7852597349)) (node (lf 3457359) (lf 1153049060304551992) (lf 3457359) (lf 3457359))) (node (node (lf 26940786663461) (lf 1008889885857398808) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 475182) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 140750239547404) (lf 1941613) (lf 1941613)) (lf 918841536031588368)) (node (node (lf 59927477755949) (lf 7527136356769936703512) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750412305) (lf 131954281152576) (lf 53331750412305) (lf 53331750412305)) (node (lf 135256306770098) (lf 127556100358206) (lf 135256306770098) (lf 135256306770098)) (lf 1335342))) (node (node (node (lf 110512261111943) (lf 131954482593904) (lf 110512261111943) (lf 110512261111943)) (node (lf 1515577) (lf 116553870163998) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 8265060184905422045248) (lf 16711885001) (lf 16711885001)) (node (lf 3490073) (lf 1062942977796046890) (lf 3490073) (lf 3490073))) (node (node (lf 12282159239) (lf 123154966773776) (lf 12282159239) (lf 12282159239)) (node (lf 1564854) (lf 9150512894450206359592) (lf 1564854) (lf 1564854)) (node (lf 15369543845) (lf 6789149491433807593480) (lf 15369543845) (lf 15369543845)) (node (lf 3440993) (lf 9003056047545201262654) (lf 3440993) (lf 3440993))) (node (node (lf 31339370061833) (lf 6715389545532692463640) (lf 31339370061833) (lf 31339370061833)) (node (lf 7969930299079227113608) (lf 116553870164014) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8855504637150434525356) (lf 6272640660667535507470) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 918823944382414872)) (node (node (lf 61026184060967) (lf 9150503878454858579992) (lf 61026184060967) (lf 61026184060967)) (node (lf 123709085573321) (lf 116562057658446) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800631) (lf 17181868148) (lf 8523800631) (lf 8523800631)) (lf 13691543628))) (node (node (node (lf 42334217707533) (lf 684626316653428752) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107875993) (lf 1117004865827602462) (lf 101717107875993) (lf 101717107875993)) (node (lf 778271) (lf 9150666034429723279432) (lf 778271) (lf 778271)) (node (lf 3424553) (lf 140749300006960) (lf 3424553) (lf 3424553))) (node (node (lf 303139) (lf 7527172381168909221904) (lf 303139) (lf 303139)) (node (lf 1153027620231119024) (lf 105564659515436) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66527500754985) (lf 1153029265873731592) (lf 66527500754985) (lf 66527500754985)) (lf 3408241)) (node (node (lf 101716168319113) (lf 1080947480969199640) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344237589254090412032012) (lf 1080980466318344238) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856946281) (lf 104464745218086) (lf 62129856946281) (lf 62129856946281)) (lf 100066497314846)) (node (node (lf 35737416622097) (lf 92362064068638) (lf 35737416622097) (lf 35737416622097)) (node (lf 8855446076609906966728) (lf 900819985864540214) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303956283577) (lf 1153018272636338212) (lf 141303956283577) (lf 141303956283577)) (lf 954870335600754742))))) (node (node (node (node (node (lf 1106053) (lf 107214598553654) (lf 1106053) (lf 1106053)) (node (lf 62126769446957) (lf 954855485616750622) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 1116992771199549494) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812229816) (lf 8707691955289546227748) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1171471) (lf 819734300642754576) (lf 1171471) (lf 1171471)) (node (lf 136902151184537) (lf 1117009263874179102) (lf 136902151184537) (lf 136902151184537)) (node (lf 1585320401457348696) (lf 1008918475173527628) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424567) (lf 8781505959779352690736) (lf 3424567) (lf 3424567))) (node (node (lf 1368227) (lf 9150485859658302554128) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 131952938975276) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 11811553292) (lf 62129453998121) (lf 62129453998121)) (lf 3342709)) (node (node (lf 128105521160329) (lf 105563317338136) (lf 128105521160329) (lf 128105521160329)) (node (lf 13960323268) (lf 1117024657037197358) (lf 13960323268) (lf 13960323268)) (node (lf 62129722499121) (lf 11408998442) (lf 62129722499121) (lf 62129722499121)) (lf 112161125400606))) (node (node (node (lf 13221798021) (lf 1080971125838446656) (lf 13221798021) (lf 13221798021)) (node (lf 1080969475564863632) (lf 100059182383134) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 974871) (lf 1116992771602710582) (lf 974871) (lf 974871)) (node (lf 17249018097) (lf 1153052357497307172) (lf 17249018097) (lf 17249018097))) (node (node (lf 26939175854089) (lf 9150341744470226436112) (lf 26939175854089) (lf 26939175854089)) (node (lf 173727132655660) (lf 113260972589096) (lf 173727132655660) (lf 173727132655660)) (node (lf 1990887) (lf 1117024657439916144) (lf 1990887) (lf 1990887)) (node (lf 3375433) (lf 1098979471933276216) (lf 3375433) (lf 3375433))) (node (node (lf 88858040197222780681601030) (lf 1116971880881782800) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503794375) (lf 8855355984270085161004) (lf 15503794375) (lf 15503794375)) (node (lf 9150666052579048063176) (lf 93462515236876) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473791)) (node (node (lf 59926672416811) (lf 819738703521300504) (lf 59926672416811) (lf 59926672416811)) (node (lf 130855844044942) (lf 13825065018) (lf 130855844044942) (lf 130855844044942)) (node (lf 132507057660081) (lf 127555697705016) (lf 132507057660081) (lf 132507057660081)) (lf 11544059948))) (node (node (node (lf 22541666230281) (lf 112163273293900) (lf 22541666230281) (lf 22541666230281)) (node (lf 135802505339063) (lf 16643981342) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288921) (lf 1117009263874179130) (lf 6510288921) (lf 6510288921)) (node (lf 3293449) (lf 8560081977201117233194) (lf 3293449) (lf 3293449))) (node (node (lf 114361021636744) (lf 954842291477266448) (lf 114361021636744) (lf 114361021636744)) (node (lf 69823216705583) (lf 7822320299542938452008) (lf 69823216705583) (lf 69823216705583)) (node (lf 7852564517) (lf 114358336749576) (lf 7852564517) (lf 7852564517)) (node (lf 3359063) (lf 140750642249788) (lf 3359063) (lf 3359063))) (node (node (lf 26940786663433) (lf 756688304174596120) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 14227767342) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429734148748914294828) (lf 96766553096206) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 89619862372368)) (node (node (lf 59927477723149) (lf 9150449835259330035736) (lf 59927477723149) (lf 59927477723149)) (node (lf 62128917192781) (lf 116561655005256) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662549) (lf 17181474884) (lf 16443662549) (lf 16443662549)) (lf 131954482479150))) (node (node (node (lf 92919001391241) (lf 684626311284719632) (lf 92919001391241) (lf 92919001391241)) (node (lf 66524279136297) (lf 927847081589604382) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007709) (lf 9150512907644345892928) (lf 1007709) (lf 1007709)) (node (lf 3473695) (lf 1153029268155433002) (lf 3473695) (lf 3473695))) (node (node (lf 10330573028832560988168) (lf 7527091316375616405520) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738222010417) (lf 9150593959243499175976) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449927719) (lf 1153018270757289992) (lf 7449927719) (lf 7449927719)) (node (lf 3195235) (lf 8781695128555888640080) (lf 3195235) (lf 3195235))) (node (node (lf 97318121824421) (lf 8264916047727113371672) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302231115) (lf 1008911876090232878) (lf 5302231115) (lf 5302231115)) (node (lf 69826438094895) (lf 792711603769704462) (lf 69826438094895) (lf 69826438094895)) (lf 1080971123154092056)) (node (node (lf 61026049810447) (lf 927825094578389016) (lf 61026049810447) (lf 61026049810447)) (node (lf 132505178595473) (lf 123159530176596) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577781943) (lf 6494019616045590200356) (lf 16577781943) (lf 16577781943)) (lf 14228676692)))) (node (node (node (node (lf 106663500628100) (lf 123156241842234) (lf 106663500628100) (lf 106663500628100)) (node (lf 62126769446929) (lf 92367432777758) (lf 62126769446929) (lf 62126769446929)) (node (lf 12544308436063486623812) (lf 8265060179407863906358) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523833459) (lf 1044925280483246116) (lf 8523833459) (lf 8523833459))) (node (node (lf 43433863667727) (lf 927820693310259216) (lf 43433863667727) (lf 43433863667727)) (node (lf 1116998273120780440) (lf 1117024657037197342) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101264080) (lf 8855392031758801862734) (lf 15101264080) (lf 15101264080)) (node (lf 3391803) (lf 8781695110963702595632) (lf 3391803) (lf 3391803))) (node (node (lf 10773096719422698307588) (lf 9150503874056812068880) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 97926681079912863791333380) (lf 7600878308063751618604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803303) (lf 13959299084) (lf 136905372803303) (lf 136905372803303)) (lf 3424633)) (node (node (lf 8560118009301034123400) (lf 116558433779736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 129756332400836) (lf 105565330604086) (lf 129756332400836) (lf 129756332400836)) (node (lf 13577312604388730732592) (lf 101166881374256) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 123158389325854))) (node (node (node (lf 4764852231) (lf 954873085252239432) (lf 4764852231) (lf 4764852231)) (node (lf 133053122240674) (lf 123151745138718) (lf 133053122240674) (lf 133053122240674)) (node (lf 1777815) (lf 1080973869248479290) (lf 1777815) (lf 1777815)) (node (lf 17248952513) (lf 6789194543922755797030) (lf 17248952513) (lf 17248952513))) (node (node (lf 82209907429028706310520840) (lf 6715389541134645952528) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 35738356244511) (lf 136350717116456) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925315) (lf 12751462462) (lf 1925315) (lf 1925315)) (node (lf 3490121) (lf 9002866893062316474424) (lf 3490121) (lf 3490121))) (node (node (lf 100616656707719) (lf 10200793112) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 8855392013067104190508) (lf 1646665) (lf 1646665)) (node (lf 9150666052579047833768) (lf 1062946276330831884) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 89619861585936)) (node (node (lf 33538124898317) (lf 927825091356999704) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412365) (lf 16643981370) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419117745) (lf 12751192124) (lf 141303419117745) (lf 141303419117745)) (lf 107213926907948))) (node (node (node (lf 79791760605864921497911300) (lf 1117009268907638868) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802505322663) (lf 1008906378532012062) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 123153758814266) (lf 15101272277) (lf 15101272277)) (node (lf 3293455) (lf 801734196187250730) (lf 3293455) (lf 3293455))) (node (node (lf 14228324484) (lf 100065222246416) (lf 14228324484) (lf 14228324484)) (node (lf 69823216672799) (lf 900812292907139112) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638241477) (lf 6125057697579801018376) (lf 15638241477) (lf 15638241477)) (node (lf 3490135) (lf 7674728344649111994430) (lf 3490135) (lf 3490135))) (node (node (lf 57727112241161) (lf 7822176175558769311768) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013061) (lf 1032238) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175177957) (lf 114358739402766) (lf 16175177957) (lf 16175177957)) (lf 774708756306296856)) (node (node (lf 130304007577765) (lf 7822320290746845429784) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750363153) (lf 13422805064) (lf 53331750363153) (lf 53331750363153)) (node (lf 1117027414004498644) (lf 17181573200) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 13087719478))) (node (node (node (lf 6198790635083801870468) (lf 7084234350616960499728) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 66524816023577) (lf 105561572507678) (lf 66524816023577) (lf 66524816023577)) (node (lf 12765696389844770111562) (lf 8265060189303468556360) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3227941) (lf 828759092486406192) (lf 3227941) (lf 3227941))) (node (node (lf 12416393353) (lf 900799095143612432) (lf 12416393353) (lf 12416393353)) (node (lf 1441187619047702576) (lf 11543101484) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257831) (lf 7231979435594699227144) (lf 15638257831) (lf 15638257831)) (node (lf 3195245) (lf 1153052362329145452) (lf 3195245) (lf 3195245))) (node (node (lf 128104984289447) (lf 10200924184) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710789) (lf 1080973869248479278) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192058063) (lf 1153049057485979662) (lf 132507192058063) (lf 132507192058063)) (lf 83571339976728)) (node (node (lf 1450033) (lf 954846692342661144) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 131956428636256) (lf 132506252353741) (lf 132506252353741)) (node (lf 13872496543863466164312) (lf 8707628904894762926116) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 16107462768)))) (node (node (node (node (lf 4630585349) (lf 136347495456826) (lf 4630585349) (lf 4630585349)) (node (lf 106114751766673) (lf 94561892663326) (lf 106114751766673) (lf 106114751766673)) (node (lf 729159) (lf 927841587252805686) (lf 729159) (lf 729159)) (node (lf 2097388) (lf 8707718976887310499876) (lf 2097388) (lf 2097388))) (node (node (lf 113259362508934) (lf 79173293162512) (lf 113259362508934) (lf 113259362508934)) (node (lf 34638710399019) (lf 11274666024) (lf 34638710399019) (lf 34638710399019)) (node (lf 876647) (lf 9150593983432754987092) (lf 876647) (lf 876647)) (node (lf 3375425) (lf 828760191998033970) (lf 3375425) (lf 3375425))) (node (node (lf 10773348923200854310916) (lf 9150512881256066826256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 1008900880973905964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608430249) (lf 792723697592205324) (lf 128108608430249) (lf 128108608430249)) (lf 3539321)) (node (node (lf 90068884478223274941366282) (lf 10201579544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465414) (lf 116560447045686) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419363561) (lf 127555160834096) (lf 141303419363561) (lf 141303419363561)) (lf 11275624488))) (node (node (node (lf 13355786375) (lf 109964250038344) (lf 13355786375) (lf 13355786375)) (node (lf 34638307680295) (lf 475166) (lf 34638307680295) (lf 34638307680295)) (node (lf 135254427353238) (lf 1080976068271767610) (lf 135254427353238) (lf 135254427353238)) (node (lf 141303956119745) (lf 8560118003799113007142) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 97316511015049) (lf 8855211853688846254096) (lf 97316511015049) (lf 97316511015049)) (node (lf 69823350956087) (lf 900812289283145768) (lf 69823350956087) (lf 69823350956087)) (node (lf 1597603) (lf 9126903816) (lf 1597603) (lf 1597603)) (node (lf 3359055) (lf 9002947957855609290808) (lf 3359055) (lf 3359055))) (node (node (lf 1035920284480454790) (lf 900803493189894168) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874309) (lf 1080958477025542188) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 127550328635404) (lf 16040960235) (lf 16040960235)) (lf 13087408144)) (node (node (lf 26941055082509) (lf 1116976278525132824) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434569) (lf 113262583201856) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577896691) (lf 2097212) (lf 16577896691) (lf 16577896691)) (lf 1116987276527599660))) (node (node (node (lf 110510650499207) (lf 123156242088032) (lf 110510650499207) (lf 110510650499207)) (node (lf 9076626847213796245654) (lf 109955995090974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 7527172407557188288576) (lf 15101272265) (lf 15101272265)) (node (lf 3375385) (lf 8560118005998136262698) (lf 3375385) (lf 3375385))) (node (node (lf 3691241495) (lf 112159850332176) (lf 3691241495) (lf 3691241495)) (node (lf 12886466742) (lf 8855355982071061905448) (lf 12886466742) (lf 12886466742)) (node (lf 15906676901) (lf 8560027915313891016712) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 8781587032269226901566) (lf 3318163) (lf 3318163))) (node (node (lf 31338833158153) (lf 756688308737998872) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668971721) (lf 100064014286894) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676909) (lf 17181032462) (lf 15906676909) (lf 15906676909)) (lf 864780748853870616)) (node (node (lf 129753983303844) (lf 7600977376260437671960) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709085573325) (lf 131955086458956) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 134156257230956) (lf 8121147495) (lf 8121147495)) (lf 13087801408))) (node (node (node (lf 1006739467) (lf 8264825971336519286800) (lf 1006739467) (lf 1006739467)) (node (lf 106115288719529) (lf 1117002666804314142) (lf 106115288719529) (lf 106115288719529)) (node (lf 794719) (lf 8265096218100487585864) (lf 794719) (lf 794719)) (node (lf 3227943) (lf 9002839867066505691184) (lf 3227943) (lf 3227943))) (node (node (lf 1288081174635470870) (lf 1080943082922786832) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 141300197744817) (lf 1116987273641312300) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266164902) (lf 8781505937789120135176) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3285391)) (node (node (lf 101716705222821) (lf 927825091356901400) (lf 101716705222821) (lf 101716705222821)) (node (lf 59929625468997) (lf 954876376337989678) (lf 59929625468997) (lf 59929625468997)) (node (lf 131957436235982) (lf 104464611000356) (lf 131957436235982) (lf 131957436235982)) (lf 107213926793246)) (node (node (lf 62125695688749) (lf 9150666008041444212760) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085524113) (lf 16107159664) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905775554745) (lf 7010555471708161441828) (lf 136905775554745) (lf 136905775554745)) (lf 1335422)))) (node (node (node (node (lf 11074084997) (lf 900827140743299136) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607913) (lf 1080958476085461022) (lf 132504104607913) (lf 132504104607913)) (node (lf 679959) (lf 9150593966940080570422) (lf 679959) (lf 679959)) (node (lf 14093884496544902398014) (lf 1153029267752779812) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1187857) (lf 7527028265980833103888) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909034) (lf 11274764328) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990885) (lf 1117009264277127252) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 1153049059901898802) (lf 3547567) (lf 3547567))) (node (node (lf 8412490009117514285188) (lf 9150593946049359642640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 7600959372857044434988) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 1062939679260966924) (lf 136905372803273) (lf 136905372803273)) (lf 3359103)) (node (node (lf 1417261) (lf 7822239225953552613400) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 12214845494) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419347177) (lf 17181327410) (lf 141303419347177) (lf 141303419347177)) (lf 1116999921246863400))) (node (node (node (lf 11208417415) (lf 1008918479804039244) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957911) (lf 13825064990) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901717) (lf 1080977167783411770) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 8781505954281794551846) (lf 3350935) (lf 3350935))) (node (node (lf 96766755192968) (lf 819734300642885648) (lf 96766755192968) (lf 96766755192968)) (node (lf 34638576148527) (lf 1116985074618155048) (lf 34638576148527) (lf 34638576148527)) (node (lf 7047258149) (lf 96766150443016) (lf 7047258149) (lf 7047258149)) (node (lf 3490127) (lf 1044939574134423612) (lf 3490127) (lf 3490127))) (node (node (lf 31338833174565) (lf 1080947480969068568) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877828) (lf 12885426222) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129722712141) (lf 140750642249740) (lf 62129722712141) (lf 62129722712141)) (lf 1008895936393117712)) (node (node (lf 59926672416781) (lf 7600923333064909127704) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843434513) (lf 136352327729216) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 129755123646526) (lf 2007157) (lf 2007157)) (lf 1597486))) (node (node (node (lf 92918464454789) (lf 136352529105016) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737953558569) (lf 123151745237022) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564270233) (lf 8855355995265201438784) (lf 14564270233) (lf 14564270233)) (node (lf 3522841) (lf 140748897353770) (lf 3522841) (lf 3522841))) (node (node (lf 1253401) (lf 131951059927056) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 8265096200508301541416) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 8560036922513145774088) (lf 1892455) (lf 1892455)) (node (lf 3473761) (lf 1153052359242137662) (lf 3473761) (lf 3473761))) (node (node (lf 57728186064937) (lf 774702702684110872) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560226109437932765320) (lf 123151745237038) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 6494019603950962294798) (lf 1957999) (lf 1957999)) (lf 918841536568459288)) (node (node (lf 61026184060943) (lf 918817895323631640) (lf 61026184060943) (lf 61026184060943)) (node (lf 132505178595529) (lf 123159127523406) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712130803) (lf 6494001601647080685604) (lf 16712130803) (lf 16712130803)) (lf 13691805772))) (node (node (node (lf 9887652990688889487364) (lf 756683904920043536) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 136901614297257) (lf 112158642372638) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843297) (lf 1080973870188331080) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7231979457584931782704) (lf 3162411) (lf 3162411))) (node (node (lf 319523) (lf 7600959357463881646096) (lf 319523) (lf 319523)) (node (lf 140750441922744) (lf 109962706092076) (lf 140750441922744) (lf 140750441922744)) (node (lf 66528037642341) (lf 1153049057083326472) (lf 66528037642341) (lf 66528037642341)) (lf 3457393)) (node (node (lf 128105521160357) (lf 1116976278525034520) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947084) (lf 116556688949294) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856946257) (lf 114360350015526) (lf 62129856946257) (lf 62129856946257)) (lf 107214597963806)) (node (node (lf 62126769446959) (lf 11274616862) (lf 62126769446959) (lf 62126769446959)) (node (lf 8855378520966094717072) (lf 918834384642457654) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905641238713) (lf 801730897652367396) (lf 136905641238713) (lf 136905641238713)) (lf 1008906383028650038))))))
set_option maxRecDepth 524288 in
private def p24210 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x153c2a45049889603a281bd03701d115262a484b8a08f18b424847218be61c2c38fc72108f61c7c30f50459f0e17ca821c61108f60b0c2ee861e9f6b3ed4820c41b08323c3a81fc5e30502182a81ec4450c220b247da503b84ce40e62ec85f288171014205500988fa4022330c47d05e21a5c34c87210e22198438780f7206f109c2f9503584da0bc2819c5050a122c82818c30d1dc940be1908342a05b1984390870b0be540ae2e58b02a02b0c3419f50118c4e40527dbc2bd0baa09b423e80d3089a40447db4fdd88fa3f72814c0d301c9409e02380e89df711f41678efaa04b058c66c50198be6158480c87128d3f14bc6ea46558d3e1952810c26b12b51ade39086b69eab11ec2ea902081d704247aa40e181d6106c07050238c5a1232807c2cd201d40862b1858d0c46407e7d586faa03b3f5c34c501b8836106411d50198b1a1bfe38086fe86270c4c20a501783f20aec17850158c3640543034f1d9c66058c78e50158a9e15247ea50138c4e3ea2808c7210d2e1c2c32b82f10be60584074500f824a08ea341c7010d05403615780d305da3e147cd500b8c220b24787c47b1e1d094e22682529f4311ec7d0425381ca3e042f8425184a210d41294f0f9e1e03da804c0f7200f3e14178500580d23c92801c6391fd94006317822306051a3e38e868e9fff101418684088d0b1c843424ffd9f561c2a363c7210d8e10a27fdcfb105e112361fa845709191a7634f869c9ff307f41784ff78e4e1af638086bc9feb15447f9c3f307153fc602480e89fdf11dc2ec86110586187c7d684869fdb0fec2494feb8c6212427f4c4491fcf140c2f94fbb88f60b447dd448388860f342414fe5803a014c0074fe38bc6181a7f0c04901c50e26202843b0906102c1d5830b07113f0634b869b0e421b8c33086e11f8203da7efc2bd08f6158c0ff82ef0d2e1c84330871f01ee109c3114fdd9f46034c37280f70cd71a7c3354fdb87e2123a343c7110d0d3f6636e8fd78e2219627eac5e10bbe12e27c8c7211f213f4e34b87211f6d3e0e7c1871e9fa303541608fae9f9f11dc24286d90e42034c1628fb69f733ee43304faf888e11dc7e380f68cd319a47d782ee9f9b0c4420a4fcb87b60e1a173cda305ce364a7e4c6e30dc13f1e78b80e49f8b034c7cd4075865210da039c073000e01d27e1c55f0b193f0620d84868dd313e412e860a8a1b1ba42864fbf80920d027dec1ff05e13eee2b186209f6b11ec7da4fb98e421b627c8c47b1f213ede33080f69f6b121c36c87211f23198438f8f909f673c041768fb18dc23ebe371869a9f27117428f860a8d873e4c361463788b218da7d6c6d91f571c8438f4fa98aa2185a7d3c47b0bba0adc30f4fa58db23c027d1c447090d3e8630f871f0e421a5c1764f9f841e364a7cec0c9001d3e6e23e82af01ed18de31b84909f330d14354c6c30e3a1aa27cbc405087610347cacf231e013e4e38e87229f2303dc213861e9f1311647c44f8f811602ca7c6c5c50b9212e27c5c6e30cd13e2631484909f0f1b8437187149f0b19847c1c7210d2d3dce137844d01d113d627a84f3086d1c1e0838707049610dc27a8f728e0f041c09a828d0bc21c1a118c4ad096208c27c0c7150cbb1b8c32e4f63899614a2337cf630cdd16e608585b89eff14d40f3807b032d3df6277816f1eb53dee01c84369ef313a42b94f7780f6078c0cb4f758bc6117429286089ee7010409b4f718cea19b208bc0fd022d3dbe24f855c9edb0c9c1b14f6b859228e27b3c57d1ecd3da6194800e845f042c1174f678a661512794c451086d1c1e27a84368c7f0094794460d8c7e1c1a302c605085a18327b2c4ad0ae53d8e38486908e0b1c1438d86e89de30414778465f81d2190e321865e8243041426881209ec3135c7afc10502410c76183831c9ebb13a42954f5b807604da7acc4db023b041408e46758e3219d233bc105004e137409045fb89d217ec294463d8c7a19da7abc0dd04b13d5629c819a824704140914f53860e009c26e83189ea30c1c01384dd06353d3e08284d1023919fe38c867e8c9b1b5c3264f4d8c961a8638486a08b7316e4118411b820a046a7a5c7090cdd3d26227848e9e8f040401681e302513d1639086609e8710a433287110d953d060858230952b2a542838b229e7f063c0c484d10a4d3cf629c819c9e7717542f982f115e31c3c388869894eb068c14c8af0941b28345018a770a0a29d279cc7131e6f1c043564f3588ae0fdc2474f339476291c2818a44941b3ccc506850314153cce2838509151d14c62d4852f8a62126c2974f318b5e08a2797c44f086d3cb60a4813d19ad3cae22c863309210d961eb83a486bf0d94215835e9e530c1c20984d906393c9e08284dd02453c9622f80f29e471b6c35fc71d0d85190632086be9e430c941ee83a49e3f0fa42464f1d99b6338c0a68ce48aef14ec0ce45758aee12942ba4f1b88fa1134069826f01f63c660748f178cc21c8432b4f1585023c4e23080f29e2311f430880f91e1f187c786c6690dc61ca2785c54b0aae12e2784c06d06c13c1e3fa87f309713c1622682690be13c0e15a8efa9e0311dc21d8471090d3bfe2398489078e0f244914efd932a2efc1308b9c9df7035c07b4ef988e60f241be4ef788ee0f4c223848a9deb11cc23b83c91de7111c2414ef18046048a089c0fd0225) (q (ReplayFast.packedGroup 6 0x393207ec0fd0cde0a9a8a7c471078e1c7e38f8484a29b260c7d78a34a29717542ec88eca29303540725147861a102a60ec5d50bb230727c3cf87090945162ea85d9134d450e2ea85d91841450622686cd1fae17cc21380e4a27f0f8c249513d88ce3c3a129c0d504a544ee2ec8b9ea2730fbc2494d0188ae124265dcd01197602a46a35137864a0f7c1b1513587a61222899c2b501ae1c04176513180da09f406d8f24a1a31544868471f8e3e1b62897cfb9222944b62a88384a2573f5c36e8f008a3f117428f835a9fc709ec7f151298ac6188a893c2010ac61632892c2010165448e1688aeea2431844163861ea04f09c4813511f9e02447685386d885fb09dc10f82fca2370aa417e51198dca1954059511785a2442288ac4710909444e7dc8f00a2233c34311510f84020224059510d8092140c84d50ad858e42b2885c2cb2213022407d51078582441636c8f4520e105961388505041a011c0b25103858a03e2880c2c90c223ed2191c499005e0c8a87fc5051525147628b851d0971419602390648e23011c38850fd8a42181287dc4d5063143e628184490baa11ec1b383210ac20e5c35d86bd21d21c9c235861ca1ef035c81b508b8116422a855c6bb0e4a42aa874c6cd0d561b2c2f9834301a2097487450f58d921c52863d0c70dc543ce26c8314a1e319ac38b50ef8e2a3f24243454f8aa2153c18c50ed8d9a17c2875c43106c543a602280f2a1cf036c07950e5864a0e8a1bfc46d06fd438e2a883f30b65438626c831aa1bf022c07c50dd86423dda86dc47108760f041869078a1b3024c00750d79f96435618d84d50715434e2f68da8a1a30f641c250cf810e0e92866c39d014e16327e1c087014e3f0c1d444dd89ba0c72865c43501e5432635e86dea18f10941cc50c5858241c2861c0d9001d43062b0839d084a1b8a85fc6bd0e4e188a7ccc30d08ea3e6420550bd81161b9a85dc2c920a9428e8518726a1730e5c7fb861ca16f034c04580e321333f5c84c50b58642022c84c86ab068542ce3558340a16304c42f384f68a37149428d831881eb022c07a50af8d7a199a03ac03900e942b62b18620a1570e5c854c46d0c39429e7a28efaa14b113c24a50a38d7a0e6a850c5d50c39427e04482d1213b03ec786861ea13742347c09038a133199407a509788a6172c20a80e3061642562128340a1271844848c5d50c3d40e61349038a11f0c941d2508d81aa09a4074508b86420e62844c0dd001d421e22c8633092942167a286d9090d420e11080c72103015402f800ea0ff3eb4243507d9fee0e5a83dc39d1fee188283cc40b0d7e1b6c24246a988ea0c34354840a88df11bc39446418c821c0a83bc447061d41d636587250c49419e22c848ea06f18441608f0ea01f0d9c1cc4fef897e044a791c4851e4610327e9c6630cca1afc365840b063e40da7e7c4cf06313d5e0978f569e4f009c7934fc19f0e0c3a7cbcf450db20c3a7bbc367072d3d9e21886089e5b1adc1cb4f11804a0c6277fc563059a188a38ec561072d1c6e26783148e33178c304471184ca419a387c037086d0e2623b838881eb11e407a470988ee3bfa380c4771fa51be623b8fc08def177480746f3888e3f3a377c4711f2d1bae2228fee8dcf0b24788448b89763d9a07fc0ff1eed103e0a38f2c81f311f407c412781fe049a187c477091504a607f8128825b03fc09641978202065a182c305061d0446202840e81fb03f4088439988f20e62206c405081910262028408891311dc244461f88f6187a371c47d01e903ee23e80fa8c4311ec310461d88f61872312c47b0c490e7e23c839e873b11e41ce439788f20e5a1cdc4790735045607e8114821f03f4087446f8dc611ba364c6e30d911abe37186ae8c8b1c24322468b8e121a2a24cc71b09311b5e38d86ee8d671c0435946538e02194a365c7110d9519f6388867c8d9b1c4438746b18e3a1b32352c71d0d611a5634a86a48dab1a5437c46d38d2a1baa327c6d70c9d191e36b86468d1b1bdc34646d18e321bca24cc6e7093111be36a846e8d9b1b4c23744298d9a10a2367c6d108511b2e36584288d931b3c21446a38d9210a2191c6a306451a963528322a0e71754805412b81fe04aa241c477090541c606b80f788fa03da837c447090b11dc2424fcd88a23f32311c47b0c453c162ec8f049e0711f4781503f88c240fa836c62d1fd93dfe0808f7e9eeb09fc7ba4f5b820e3d6a79ec1091e7915de0848576862b0c1c18a431b860e0c6a08fc105023d04e60838138833304240cc4137820e04da09ac107026904ce0838132862f0c1c18b4319860e0c620cec1090339066e084819a845b042c1164f1581b63c527d1c4571f453df60838f7c9e3f115c78f506b88a6172c3035069864a0f841b1506781aa3bce223847701d23f647795065888e3c0432fc65f0dc93ebe0698faea0c73ff42f85061894e14a2189c5cd0625417e1928436a06f0c2c1ae4fa387d2123a370c20d0b191ad637186b48d531aa419f465988ee3e8c37086dd0dc61c4438a8659206d1ab638084230d5a0d0a81bc44d04e201342849036890f11dc243505d84ce17642f8505b889a09c4026850920b303a47c085f2a0af0f5c1c2505588fa034c07b5053879a1632828cf8305e1413e20d8660a09b3e0c175504b8d2e0bba355c7110d5503867ec80e08a93) (ReplayFast.packedGroup 6 0x94c51d4fcd888e0f3c024830f1fb24232129c0d504a63f3451e86dd1de945362d983a10b6144f652385d914693f0688e89968f9b462c8a691791f8e00bc8a887cd231644745ed8fc7005e45443e6911d0fee1fe42ec844506ca0974187825307562f3c7e083cf17ee420c471511d81ae176422282cf227a44728c5c7cd01ae45442ec8fc7005e11141418997059e462c89e8486a2f31f347e3802f22a21114141847322f244744cb518b8db23eac8218984a23b447424351799f8e00bc2399151088a453424351618a4601ac89b514d8f9a035c8a8825d1fcd1f368a88fc7005e0d94141827704ba260c8b0914d172245e43e68b92a2f311cc5cf9101171945367e3802f050609dc4c19161229a4544222918b0cca1b7418783cf01ee233c1549178a3170a0c13b898304ba3f328a6cfc7005e454413b825d231646348a68b91231e3f028a6c277050646344c191611f8e00bc8a8836504ba1f348c88b928f9b1f343e7844501ca3f5c36e914d07560c3a8c8d161088a46428c7c5d5173d46368c582f905ea3f1c017915106ca09742ec918f1f82464c8c690c51746035c22282531f9a1b7477d848708e62f6a8c9c5d91f82035c2228d93059e2f3c1298bdb232311cc2438fe78dba3f367eb80e49f8311141e68fc11fcd094e7e685bf04a5463e8a8918b05f20bd47e3802f050609748c782cb12dd463e06b85d91b2603dc8c6c4450cca3d1436686d90be61624187518ba2a209dc8c5862f1735462e31785d917ee43dc5d651519f8e00bc1428283132a097413b8b9d088e30741658b4ca29b03342288311001e0174194835ca21b199c35e866508fa022c19086cb08d20e627e3c365195f113c7f54cad889a4432072c44d01c932a6236839684a71764129402f805e2d2234acf0b0c2d076e2f88ffd0c3905c62b38bf2805f00bc141899104ee2e641428bf1089a097446e80d514863f1c88541159fae0392017c277173200bc1658a42805f4544654821d0506264413b8b9901aa0a145f885d9089a1fac12e813b1b2632b46578a4303b608ec6be868902d205cc0b88f8b0d9235dc6de8cc301f600bc00a84bf022a138c19a808f0d2a19ca0edc1dd03b637046a680fb0742199c5ef86bd229a0d9c8c54cab8fd2003a654c2771732290c1658ca90506264413b8b9901aa0a145f885d9089a097407286571e8a1a1407d81db047532a610e828313220a145f882771732031c6ca8ca9195603542ec844d008a061c035908d1b2e2f2432b83310d8d45361d58bd507e60fb45f78bc90aca140c190839d229a1aea83ec56706420d9c83e8624a3170eac1cd83990aca0c845f783f9179146261cc86bd0851461e1658b48a30b01ac8c1c3ed018d46062be839aa2ff111c24340c580d60312889c6110e3d41c68899070a2fb0cb404983a4a2f728f41d78a3ea2f308741805177895a173a606c06b181945d63178fa8a2e73ee4837517187f2031a8b7c55b0c2d45b62ad838ca2d70e842005169875e459e1b3839aa2cb154c30b51638ac2188a8b0c0d501a628d238ec3c306ce0c8438e515b87ca124a8acc43f0892273a8a9c56516fd43d687a85f2a29b1b342f9514587e2124a895c04506b942de1868dc6a13f0c8461e50758c2e185426985cf206f12b42ae4fd19f161a2264ac611213d308e3188d00983b035c7e39070982f06645a84c1183a23cf40ec4c0d8a460fe41af4b558aa607625a8cb51181a2d5472281c11a4530360d081b7036a349a5aac1a9035634b25a8cb511bea345c0d78de696a32d4468a81bb1bd52d460d281a31a35268e01186eb89b6048a1b2c28304ee0a1412e91510dd618c47f58493060210ac21c84570422087410f80cf000e025430a86170b7e134c2e784ad0aba0d944d189a5934a2d545a882d1058e292a5a8ca2705922d425aacc2305860b3c51449a5973e308c5a749a3934a2d5460e89a516aa094c4d14c0b8a063d525aacb55182d26962138423181a2d5460885dd181626925aacc95180e309c1638b54992b308c5b182c11465308e16582bf059a2992375c283050a09dc12e86eb17e2308c5fc8baf05864562611cc07184e294416491528dd70a0c1428277206e09dc141825d0dd62e7c4cb8bb11fa22922375cc230dd62e3451a82c922991bae22286eb130a035489580e48dd711c43754c23931e2e5c5208fd1175113b622284ec83a7154c0e94c1b81a63f1c82a4c15804a0c72608c41913f632546408a91216e249a605cc151816301c6138c230c22158431083ab0e4a1c9c7eb86bd01ce0e5c024836711d60fc46084c17932a305c60a8c0b180e309c6118a51183611e419086110ac2034c2029074982f456c5fc8bcd17d6101423d8baf17ea2f8c3088561064241d24d1d1451346305c4d35145932e26244c985030be61c2c7d590430c4615844d74c259ffa17ca60ecb9f1736305e60b870b1f56187c31186110ac2300260bc5f30a062e42606c3ab0846176460e91450baa305c5298c25181a140c3548c1307e223b485bc049216d457e2338486a2bb188c7d68484a2b7035c06a894089db10fc22689e8881b11d4206434b86ae0d2c21b44eb89da13ac21b5159932a3ebc523515793da111c64b515589b6173a8a9ca511f5e269281bca4317e62eac5f88b991322034c2ea9036a2a309dc16e466f835203f2153c1a9036a))) (q (ReplayFast.packedGroup 6 0x12bc2548f06a3db0aa43f38d25888a11c43fc87d31007175488947cf8ae60e8a3cfc3ed070d1e6625084b3095208742948f4123ce1fc4254800d026e09443cc879f106a200c40c87c90a0e34923ccc4a9001a04dc12884a9001a04dc3e987bf0f321f3c2828d24a3d715cc1d451e982f2047a2f4c0f10bd11f1e8d4885d0ace1f1a8d4c5650ac21f2a706ce0d10a5336e1fc91d6881f336c8d4840f1bc6054c66f51e7860e0c2422f8360a3cb0b248f1c61f23c3109c07b51df842e0c0a779c0471de504360868d27038638e22f4c30904f203b42f484369e13117c18383090a463c228eec2c921bd44b61ec912ca3b70c1c3fa8ec10fcd20e61d5851f225a20b641c83af078220b241cc839076a20aa896c3072259475e183830900d2117c1ae51a999b633946fc81411c65147e18383090a3d05d623082870bc6475c06d903f1e2a16e412b81752351476623083090bc6036c21b51d784f6181a897d12f01ed35260458d48a3ab072c2ae4849824608447af47c58f8a1e3c184800d0e82025404483a91aaa159442451d390420c3441151d1908e20dc186885095e709bc07248b588260c6a455c8ab15e6022445a48ab811e22aa8e7cfad208522ae04588aaa17f111485f51cd88ce3f728e5c8fb058223b28e4c0070139471e5958567167147161628a22a3870bc47c18622a3831c0417851bf8212066c257800ea37b11cc88051bb857a0abc4dc51b98f3a1e6c7f2467189a2060400f811e8c8f191c33844a5894a15728dbc59f1ec5465630a91950c3140f6238903ca0b3034c82c51b5807604ca038c01d00e146ce01a8136a36300d409944ef806a13bc09b51af81a641ca87bc5dd21ed46b619783fca3570af415b82b11495469e8d38670a35304dc00684b8a34f193403f51a588e244028d1c2d904a9468624e819ca33f05b401a84f189e204da095c02b0255467604f809aa337138428551998c7a04a28cbc4e7025146562a9863aa32716642ba5115887644527a6c57b0ae93aee01d809c9c2b116c2484cf39c123aec0aa8e7699ab33540ac815719e5285e16382d1142d335670a816319a902060aa815b19c5006e00d83051e9a02028c8c5390396066a8c0c0190225454622d8fdaa17f022c1de8f9701f142b62b38620a0670c841da83989d83114c2e584149d0b110c1874e7b8c2242b272ec417084a12147dc80f69c9f0eec2b08e4f0c3a1064211848521920e5a727c7270e521af47e48397082e1212723c5610e3a177485f4df59a5a37d40e28e7a86ab0084267835506312b262828503159138f60ce81d09bff37fc7028de30296335a6ffcdff027e055c66f4dff99d2050471b4ded8dfe1b7a6f5c223060137a626a84d90c3534ee55685031545336e66d8155029205846674cdb9bd2056c0a18cda9a6334ec6988e7c9bd345446684d319bfa07046984d3b9bd2384c0db8d3a9bd306d40dd8d209a6734cc0d181b51bd934ce6fc81a91c8d349615f81251c792a565499033152a2cd268ccd191a66393c0e08d249a6706a40d58d329a3337a46ff81af1a3134ae6f58df11a56070472f4deb9bd606bc0d48d209bd746047094d279cba37ac69381ad1a3537ae0d98dea9cbb34e470881ab1cb938e671c81af038237ba71ccd290352347a716ce391bc606a47164e799d96385e73581a91c45383642a8503106137de6fb8e791c2e06f47064e79836a06e47604df79bee3a140e18e789e470a647324ebf9d7e3c8c41983c710553c8e1e683c110813afe4298831076e212272dc43b1e450a7675f829d052a396a75fcebf05323982897c43b225d463e239913ca31b0f5c24a51819a7606ac72f517b9a0a06a46814deb838a37aa148c02f05213f1e0ca8fc6a2f306546c64f879f0e17ca8b0cb49032a2eaa8a8c14f1bbd44f62228505208a121a81cc2bf024a35f27e3c1f11bcd3bc626b8ef09e67135c08e4f05889e12423e6c7cd07920f4c4ed47cd90f20f1c4394477888a121a017c283005e1f34497441187360dee232848484a7017c063402f8f9a09dc51a8f05060e3f1c01784470f9a0d94142827704ba0354523877904a6221420886dd0d9a40e41bd83111e660fcc841437b8f9a0a145238fc7005e111c78280d504ba09dc1b28253110a104436e86cd207213e436d86a50db21adc10e830b147a11cc23b8a3b22a201ac8348a3f22f60d9c1bd80c7017e0fe40439181148911de7e3802f0f9a28f41428a47088e3c1406a825d04ee0d94129888508221b7436690391fae1b6435b821d227a11dc19783c11e66039c02283350d8e11a406380bf07ce021c1cc8a3e8823087413b82850f9a44f43bc83071f8e00bc1b280cd082245841888a3b001e01548bc5161947a11cc24283c1078e45ec51d9161148944de29191369e0b3f1c01787cd06ca0a1413b825d1e0a094e523825314693c163e68f05110946262398484a277175489d4f0584ee0d943e68a3501aa08748c484150b7e03347e3802f088e0a1412e8a470bb23c1438a8fc90cba039c022877b0ef2003c8bc8a3b2306303451e8a45231711cc1e38484a3131f341428a4704ee1f3451a88850bb203541b28fc7005e111c3e6821d22a21dec3bc80cd001e015451b91790db23eac8218a48a2f311dc05f80c7010e024c1d58a3f090a0c842318465231145462288a3a9f9b029c6ab42539f9a) (q (ReplayFast.packedGroup 6 0x13e4757844d01a643c42f74eaf93ea482c4f147b38c3203344d18ea7001e04245a887b29d4f01540978188989f03342bd8e090c26313c63b8a7505ba3aba74fc1050212074273bc1a91609313e93f8c4e9c1315ec2f5830323be08749138f3323224a0475e8e0b1cb23aa428281a91525313e2f5861303224a047b08ea71d5e382417b8e77036a313c679c54b1c79313e9138cf31525064625b821d0322152c0ce81d1020a003c02a812f018e02fc0c780931f9e0ff4610c45108290646610926d082a135418c812300d606447e780c6984308c47b78f4094eb29d416482c1184129d662782cf180901d61808247048601d45648e9f1d963a447358e411dd6077453a407588a2015c03a921ca4ef325443b89f524ee26ca951cb1712ce46bc59952a1a4fe368a64ac0d317562fcc46e8b490baa325294fc543160933260238cc8a53b08047aa529b8a0a2b1a94ccffd1fd14a5e2bd928a9f9f0d447e7529595561414069928511ba0f2c813858f0dfe196a949c19d0f813f366668fcd1b394a4610c8302a4db10bc2168257243e49b2947c9ef12ae48844ea528d81160e628e5d1cb05920b3c472528b8a0a34ea944c9ef061a2752943c18f025e0b72942c8dd041a2aaa940d281132131de63b89909fcf0f0c7f350f1a1e203ea941c877040225ea7f3c3cb12053c5e1b5840311ba0f2c6e54c7784d22e6260ec43f089231da17ec2fd1e2e307272dc5bf1cb53f061d791889e2f3f0406b924f04d23f9a60ec99105fa09a42268c1d04d2035c62790c501cb3c5c072511b89ae048a60ec2cf18390bf692a927505fa265c8de898485fb111492786dd1fae40a4138825d0db23d1417e8a9d0c5e415410f911a85fb111492786dd1fae40a412e86d91f563d1480082fca4eb49d44c8527389b63d7a6f5c62f1bd5039e22680cd02362fcc2ea861121221c943668fd70be6039c27c804524e54a061388aaaa4ff49bc5d54efb8cca3bea726ce5f1c9a06d46f8527d8cca49ee7eb9026a4f30cb41d452778baa1b9c044897aa4eb034c5d5907317e549ce2078aaaa4e30c84371526f858a2d22936c12f001d49ae16e82fa85fb034c93585d52176494415488d1204e18bc17e8a9ea4d7238c069902720aa0aa4558862f05f949a6163871ea4c7498c47d52678592424a932c2d11181498e82a82c51199498643e9253130144260699108a4bf135460a52598baa496292ec3a707520c94201525b914a0124565525987821c7a92bc3c9231149565228bef08e62eb48808bf6a4a7022407c5251a39a187a927c47322fd493616491129fb33f648bf524b84de26224a4c9ab12920a841098960a49325cc5ad924781a6402a922c50321d147de2818505113946ae8d591f714c9490e04481ff05724906178923fa0b21a5a91ec1ff0baa158c15d91c2a47715948b3523988ae3c841ee83252432001c04a523781120ae4803d00701f548d615e922d08363cea827c2af209e1bf2371c36701161b8c919d0af073115067a28540a4630a8480646fd855e40221bfc6fb0dfa3eac352861f08ce0dfa917c0cd001d48b615e90088a830af482a44998a8214fc24c505185624144892522b8162194482ccf4501f11ad6226905887030f2c03e85430702163c35a8702a4030d9c1909200a453150c2c552279ec6132c2525225865a0ff2911c0d90085488618685091dc9487e085810704ad1ea606d87a901e548761948042a4370af48f3c2b1146d14b6034852d23cd47de15791f6a4330d8c1ae9217899e0c7290ac7ed0fd23e7248ac3cb078e0ec448a5213a08e0ffc2475211880a11d43584f2d8ac240642c684171e5a1bea907d1670c82163280cc5d5203148361e185031f31482e2ea92098ac2188c7fb9166a40f036c033920584fa03ca901c77d0efe003a8bbc49d22ed48062ea86110ac242e28ffc2a1040e0baa8fec45707ba123a062c3f9018947ee23a9146a3f314142818948a3ef0aac1588a52a3db154c30c5027889a409a84dc44d21353e6621e8f988d5310f435451d58a7247522fdc4cd0bf502060ac80809dff177477f4e5b88e2396a8abc4ed22ad442e06b910aa11b113484648b589b222d28acc44d22b141e621d847120f1476e22d8fea8627114418951258c220ac4848448389060f3436f86ff0b1d40ce02491249e0f0d9c8194e4f8c22393a3e0c21703a90b9e17382e105c6363a2f4c2c50f8112de0048175019e101c3bd875523b61f4c8d787f882eb032c25784b3096e12a425085e90b9e18ac17f817505b93496111863506051f9e10b81d88f5310b412b452d895212842968cdb0a511e6618383f3070d17a625787a9033e066c25984a90c2a18ac3e985e9095212cc257862b09423c1c31787f10c621fb4004819f02460c1c06587e7070e2d4405e82f70f311f9e3fc86110fce1dea3d4c7a923f612bc0ce80cb0012128410b81d11ebe0a0c03382fb018e02fc15483ab010e18c431591ed0fda20346928818a3db0aa4318862b0fda47e48fb842723da1b9c42f51fb895e067400484a10f52085c18181d105063d7a8fcc2a90fda47dc8f6912f109d47de3c58d250f2547d62298414a0af0c1c82b51f3889e10523e7c4af061212a41f287cea3e30c1c18484a90942115c1fb835b06ba01ac294514f860e0e323f3c4450ff21f9c3ef85d50592453a8f7c4a10966) (ReplayFast.packedGroup 6 0xc54081825d06ca01cc06987c5192a3334612804920e62ada3e2c5eb0af614bc22691f71dca1f14479851d061a23ba3e2cc2515ea2422081c57b1fd6115c3188493075617ac2c081030a5e4a2c6ea410385fe0aa40f7836b062a08440cc80d30f8a363446185d520e6240485b9249162a02240814901985a302c5ae48c3918642dc6198b25032a2dca461cc4916fe065459847c58f8a231c85b88b1118623bc2b18e7b203e48a2463c9011816231a479c90111e6253e281851c8f8b242445d88cd12361f1447d48ff8a0a406226ec02709b9203e337857b06d617ac40782170c6241d2407cf35089a19bc2bd836b0bd618c42c086a30602456c12e8365055214bc407840508ea1f0447f8505179e14745d148ff88fa2adc5628c4f159d203e2f5857b0a5e11344078c7b185a2b1c282851c901f140c7488cb5101e034c226847d0baa147484f90f4901f2b8c0fd8b7e8f83140c81846a3804a0c5a337c36b0bd619bc4078feb0c62115c18a88ff13d6274418686a3042225a44be81990f8226d247fc631129d203e337836b1fd618c422b8315101e23fc039894f165e325492d8ccc965f24644828b331149253e24985a70c2d23fe318836b0bd6088c10b9074901f0dac18a821f042206644078c2f164245e45b7480f9b8e36341868c4516fa065459747c5861a1f060ca8e668cdf0dac2f5866f0f8a3fac3188581060210e422b825d06ca0aa418a87c113d61a8c4e847c186d60c5489f807308fa227447f87c1129e26ac4e7880f1399253e284804b0a3a33f418689b08f8321b43e0887091ff21f494489d5009633f244ec47d129e251c4a68957101f101423a8c4e8f8b0dac2f590031e6a27ac4e886310b020c541b286a392a614bc910466f86d616041b2880f1fd618c422b830100e60c54154836504ba19bc351913f0f891a8e2ea844d08fa1a8c64a889d080a11d459988ef11fe313e308836708de424244ec8f30f822402351c0d3189e1a8c8058ccd00922ada351c40508fa2274450889b06ce0c8430892110d45313e069900b157519be24983ab0cde44fc6128c4f1666242464ac0471999313e069891b192249c463d4c2591522b3c0248ccc96670c340268cfc95eb14240268cfe922b01cc666480f8b020d9412e836b20063cd431883150cde1f162f5852f089a2ab43e2922117951f166228c790f83142428e466f8bd614bc5758c7f2442327218acde90629160631883028a3b175430882c90e4113fe0118f5e815f011405743598be21c2c17ecf4520a90a7e02386b485370d64297410380fa48aa080c06b031d039e0808103053d01d665780e700ea16fc17e829b0c360be417b8581042e0874940929f1b510a6e07382fd06d614f427f8cab0a3a039c1b580750b7e0bf427f829b101e03342bd85eb0cde084493f87ed001e0644844861504620bdc564852f1d5519be073836b05fa13fc14d80cd2546446c33782f72322382c72c81a91d5119be17e836b01ce13fc2c0c29b254113fe0668217223649fc0cc84ff05f20bcc70e8e651cee3b1227fc21d250217ac2bd8217244e0b7c70482f71d56394c7508e010a0a13fc337451d84ee313a0c8c5e70bca3c2a073c19101ce17ac14840e7832201d42df82fd06d6039c30c43138baa309484840e784ee03347b08cf304ee097493f831304862eac4c880d301cd0c4e2f5857b244e1f045498af50a0a07ec741419180ea16fc30c82fb05ba2ccc1b580750b7e0bf40c880cd1ec20c4c2a58557101e15ec2f587c5245e04bc28e818f0b0201742f68c951792100c94183c31d19147684489150a3a179411849159ea6149c20a84a71e8249b22c0c57b06d6063c02e8031006e100c1d289150aea39c475985811d692cce03a85bf16661862655cbab17e631de87b8b98989f4a544c84b33819a33cc18947c58af612a42b987c4901f1d8442b91af101d0c4e17e81912546150c2bd8b330246446c1898f169667305c951419186d601d42df80cd05f60bf42bd8b330c32155c2a5819d03a23d7c0c882dc9667033425b82fb1666041408d8123001e0154268928696670bec16e80750b7e12dc5998c4f0c3130962828c24989f1f045824b33819a3a9c6554075995e01d258bc32d086d259e281929c8f6704cc09a803f09e90dfe04983fc853707bc9408211254649fc64a854310ee27d44bd83cb00fa17542b1823d86fe48a2118c3291e5101d603a927683b7127c81b407585fa08c412e807505f20bcc93f8ec51dc216e474e8bab17e626445a4829b0baa076a03ac2310bd60a4411880cd05fa0dac13b807512ce046c5d5926f160a150c6fb82f51d263b340da8e2480eb09dc0668f6119e609dc066857b0bd6489c3d987ed00ea157418985cd15923bb203ac301047a091413b84b10a6e14e403a800e8f6703347b082f50c261ecc3e08b3305922c5a3e0c0cd1ec203ac5a847b39c363a247618edd036a43fa118c2fd06d6313c30b823118ee29d43d9821705ee4a7c75647b386d60bf4627861724d608c693f836b05fa313c06682312502259c3e082f71d5a150c3d98b1692cf1f9c93986188f834a0408d8bab0f66150c7528e75036a381a3d9cb3312ce2bd42ea861103b711342b181da846349fc1b582fd189e12dc066821d0f661f0494981090462003c8448055025e095c06380bf031e17441d580870126)))) (q (q (ReplayFast.packedGroup 6 0xc3420485ed067d313e1e28449189e27e44f585d5224a41cc828830d0dce1c9421280a72165313e1078503209d2cbe57983c501ca313c5974c9585b23b4a627c62d055e0f8c16c8ed896d7022c4bb49cf96d6273c57980e51312265c4c690230baa0af45c08992986702244b94b6b939e03944c2898910de265a4e7c0e515e60dac04f832f089e273c9094b2f932e26342ea90bc939f273c1e28993041e140c4cb82bd1eaa25ba4e7c62d07c642924ddc475087e2cbc35c86bf228d21be2ea86e7010e3c8218fc2c9063d0db603a927510de03941b689bb10d1272623e846e93773cd407289bb139227544e685d5057a0ec42b086230e4e1af47bb842520e626aa4e4c0e513760f0c4c689852402265a461c3c320290db61b68b6a8d5b0c344c7436d81ca26ec1f288c31e6a1ab4157836d13920b646dd46ad86d626ac4d8850307861ab24e4c3c324950db615780e513760f9479a88c322b20db44e489d5224a147439591f90d3a47fc4b0897305b2084c0ff8e8093933cd446191590a06271628e899686db0abc8ac847d06d60f0c4e789d5080a11d4892851d08de1cac282858906da1a7417589490d460b6473f49bba0da264a437c07524ea03941b5886f1e6a41b44dd89c50a060f0c4e489bf11860f9435689c0939341b44e289c91e6a26ec1e192011351309622b83dd09292e061e5808b24112dfe786909096e71754892900b0e4a106c8764b6f857a07f40449240966303ec8578b3096d703944344b3383fa098c06b92368d5b0c343564b3187660e62597c3c506ce422a57ac5d50dcd2bce0728986847f08fc21b4ac986123da2562c2b903e60bc2407c62d22c90cd619a86ca8e1b0ae45a746a984d22e3a2a1c4750a06451c35486bf08461c347f440e5901e03942a18ac51e6a09bc06988d1041e48b45d84ac58a8609bc5d885d5057a0bf45d18a9b8e163fa22a1ca9b04de034c2a14a9ba0da2eb2072c80f04de034c0728f9a92f302243299032920319bc34cc69905e117d62fa8f811ee50d66137844d0baa0af41ac46b5857a0ae45b2454391a2150c59e46ad9b8a1c6c6e4465b8d6a1ab432d48ef858a2daa461c3e51e9122760d08e12901f034c3f5cba120e62f023e0cba1058a2cfa3d4c5d904c617c238bc20b0a0a413a347c367242119be7eb8af28bcb17945c0820b153517960fc81ff15c90da61b4800e8b830af42ea870b0e2e3d147d5869d0c460bc40ef80f88a8707f491b45278436075227ec50307861632237c61108de4492251c3b1011e48ea1b4d089025e0154049832d00850c8e1d8808f01f642bc91d424d8c2e18542e38f0a845708ac15c82af16bd08ae61582c516cd02be844823080eb01d48ed80ae82631284254852681cf12a418484af23d502be03a80cb015e04c423e914314ea2fcc0b7825d05062eac555861121221c8c39287290d1e1b343438f8b01ce09341978be70fd62e64202843f2422035c11c905d0be60d9c1b486c901f608ac2e084fd064509368a18c1d0be614245e4416f85ba0bfa057c13100ea09e406d80cb02de02bc92a824d0bca3c92126c36b0bd60c542978be70f822f22057c075026205bc13c830303de032c06d847d200208645f38bf315562eac46e8b49160a11d42ea86110112448403e824d087e1c8c3938bc90d7e48443298f2508160db4057424d80960f142848f9882df0dac13c83030196087c10e913124aa100c18a8fe702de3b8a098c07502620a0c12e862f24aa2aac28280cb17e62eac28e843f17cd05b625184ab0a5104c603a80cb02da19bc09882f70c5e2aac53a824d0a86179602d9214849b495428280c90bd614bc2f28eab042e093408d8cd48cdf05b409882f700ea032c3179255043a29d42f2806d0a87150c79245e586d61a8c2018fe71d9e05be5f3830d179105b603a813105ee036c11e862f24aa032c0b680db047a05bc12a842d09e646cc079416f86d616e47a0861903b6085c93f866e82db0dac10e816d226205bc93f86a308063f9c7678ed519e20cec5e4424d80a64852098c5e5026201d417d82a90c5e495412680690cdf2fcc555928511ba2d2428283cb1ea9093603a85e5008a032c317824d24a9179617d82dd026201d4064836b0c5e49542f580db1e4a03cc564852f085a487c2f28175018e02fc1bf800e8bcb0dac2018fe7250a3a322a1c0d9242904c617d813105b909365f3920d179104c603a80c90c5e49542f5813100b24852098d13101b60bec1b580f3049a1ea49368131094205d43a08e0d0a4e100c1e58dc8849b3d0412684a71e7d0df6236837c870300c404a423d84b209442f28f40820701a48b8407580ea49d433781030c623fac22b857b0bd6203c11e91f90d3d08f6318849307563fac22b83650f8a160417f81ef05520e04438897313aa25842b185d50a8601f411e43818a0622744618475061a0e044ac8f5512d9230e4bc8f5513dd227643e8f5510cd203e1b586311fd6115c18a84390af617ac40791f90a5e4a3c44e825d0a3a26c43e089aa913b0dac3188feb08ae0c5440785eb0af614bc94791f909260f941d5858105fe07bc1548f55113a25e49108972901f0d9410e85808f8b0d941088302868b012c67d431f861a0f0c281843f0c22424439287270e521aac37f8f8b067e0d1418f84251f8603ea081c66f06d6203c7f5863108ae) (q (ReplayFast.packedGroup 6 0xf6c1c549e7840a0bba2fac26f009a14242fa49c980760252334c66901ed26ee1d690dc935f0af448dc5d501a624668e68f0e92270c442288ac900ae0d7247fc8ff18e2142456b48ff8a0a140c56148f383fe07f446f48c787ae123a344c32111b102be06680af245d08e62ec80d704721a247c58f028f531ea438588a39e8a3c0a386c555071519062c6864107391b1615e870c8bdb098c13789828adb09b41bec20905e10c7e1d7900e8167098c89940758166032c1b6831f00ea2ee21b6c31f01660db422d848f075615b445180cb06fa0f945f48bed178e43e45ee437d863e0df405985ed1146032c2b686c4914702cc06580b306da47f479a831f06fa17b42b68be917da2cc446d45ed84c6032c5cb446f855e0ad45c6437d8ada0c7c059836d08b6123c1d5846f019617b41be8bed17d22f1c90382bd0a06236c1078f55168d17b6059836d08b611bc065856d063e17b490386c597d22f1c2248503114623cc48d45ed81660db422d846f019615b418f848f0756385403a85eb0a622fa42f686c507ca231c4898ae3041623fa489c4490a3a43e461e48ffa09e3122463c5ed18e62b1c63d836704163cb2451c20f209e48d462446c58bda08a4362891b11460af410588c68d8b083c6cb45ed8a064a6a237c0b30ada0c7c1b6845b091e0eac79a91fd2262032c1be85ed0d8a228c489846f12311b162b6836d01663cd48fe913101960c7c1be85ed057a17545b78b7717022df22f6c0b306da0c7c22d848f07562b8c48d8c91193a0824282808b22a6483a1bec26d15510c7e1be80b306da116c24780750d8a15b42f68bbd17822e3c5d982cf1c8e2e845db83e5063e234a2f6c36d23fa3cd42f646c586fa02cc1b6845b091e01d406d88ff04ba03cc02286c507ee0fec4d746c581660db406d845b11fe0974079804506fa01d42b686c5135f2ecc9068bbc91ff0df4059836d08b6123c1d58075135e0fdc1fd88fe935f02cc1be836d08b6123c1d58e1500ea18b436288ff887e2ef42a18bb28d8b0db48fe85ed80ea02cc1b68e1506fa17b42ea862d177a234c5db8b3f05a22e022f6c37d00ea2f02237c36704161414796437d81660db422d848f075611bc13682630d8a23fc1be8b910bda0f941fd8b9521f22e6a2f6c46f04c609b4362837d172202cc1b6845b091e23fc70a836b0c5a233c1ff8b9b063e2e321bec0b306da116c247846f04da098c36288ff07560df41f2920707f62a9c55690f915450df6059836d08de097422d80db01e60114064848f04da098c36288ff07563854316837d241a1f643ed8aa300b2003a1bec2bd087e2f2c46f8f990bda0df247fc25d08b62ac45cf8bcf240e036c47180f3008a48345fb83e313762f92362c36d01663cd481191fd0d66175415e86c52262233c5cd8b8117291b16553889917022ab2359cab122622e7a237c43f01660db422d848f075611bc1f283fb0d661b142a180b306da116c247846f07ee0f943598475080a2f141b389c917451b1623a840517c20d9c4e48bac8d6702cc1b6845b091e11bc1fd88ff17ed11be359843f01660db422d848f0756385436289e70c5a2cbc579846f041e26bc5c849e78d8a02cc1b6845b208e279c5fb46c58d6611d4202836d204647f43628b2f166223641b389c911a12cc615e85d5041e2e0491680d717292cbe46f8b6f16951b165fb8be511c62e7c045820f056a035c80346b3887e02cc1b6845b091e0eac35983f707ca481c1fd86c5252e23fc2ea82bd0a3a17cc3858fab0c46273e2b08ba691ff116c24783f7087e273a362c43f17962fdc5f08aad061a17541908509067e3ce42f946b3887e02cc1b6845b091e0eac35986c511c623fc579c54311a923fe22d848f075644c48fe889911b2082c47f46c58d661b144f3846f247a2d024f3c43f01660db422d848f139f0eac2a18bce8d8b083c1b680b3226247f436285d5057a2e0491a8505154d1b169218b4e8d6715b446f80b306da15b4203836b0d662f2c5fb830d139e2ab413e8da501920c5a359d13123fa2ab45fb8be104120af4045923f206915b6059836d0c5a385229fcab70a0a30ba1e2c53f09321bd42b6437d878a175423a830d08121b04362837d1e8a416479b80a10682109407b437d8d821b147d586b306fa187a4e7c2090a1248d21b6cbf30baa0db45d586e701122d224d8c06d226d26be06b922c92ef022c1b38b3085d7080c17544a384ba098c80280db1731040e10d810286db0db425188dc90df09b415082032099128e059836b0196128c22f806901922fcc5f3840508ea1ab45ef836713922eaa356c32507c24862329d1251f0647fa251c0b3019630745f98be7179211d48a386c11f5644945d5441f95920d821b6c075177502ce03a927501660db21bbc08916d502ce4e78af301ca0ddc4c2841f016617543738089011625cc437897681670abc4fc89d5041e0f2c04f836b24c2260433380890d7a194c25180b313ce011491c441fa04627542ea8c330dcd0dde57980e506ee107c1e289b9136a0af410785031eaa25c2237c20f0a0648d220fc377078a273c072846f07c6107a237c62d065e0dac18a86ad1dc5107e4d889bb135d0dde1e28449139e2bcc072847d165e313c4cb912520e61c8c3928727083e109435f86ab0dfe32ac4f5820f0a06163c19f836f06ee11ba655c44908ea) (ReplayFast.packedGroup 6 0x98c062807509f6454409385eb0c7608ac57144fb97aa2e4c0b9c45b240d031623f81dd0192032c09380c508920cbc2f5863b09f6061c36c86db1f561afc0b9850112e62bcc5d88ba70d8a17548b14501974a44945ed417386d611cc8a3817322022ea227dcbad17ee13068d28be88917122c03a81f903ba049c06285eb098213ec8a8863b045636b46e1827d05ad13ee2818449174a14745ed44c180ea2fbc8a88bd6891707e40ee81270bd611fc31d8dad04fa25221b6cf0117d10cf61f88b30866f009445a41df825e010a0eec127018a11240ee826f130a264c4cb91bb191e44940c3872b00ea49d434e898b05c60fc4172895a83bb049c0628449066e264c281833d00ea077c4e289b9136648d41f882e503b90cf628191bb08921b5c0c38c8f13710cde0628449066a30345d842e38542081c17741df8892277c4d6894f13b507764da820712bd061e1e6830e824f07e4093825d03ba088483680c5030e032c1b68173057a0b6463c41dda0da07e4110812704de03142248991130a265c2ea8c8f0dce0c3c04383ab0185061e1f98b8082e72f6c86d8bec824f07e409380c502e60b5c237806719860cbc06580c9030e0cec19e8db91b760fcc18b41879b8636f42d48b8082e7049c0fc827d0d8a1302093c1270bd611bc16b828f1b45049e8369275024e1b140c381730981061e4d7869b05da26145b982a112b616fc8f64173818a13ec28081f9044215ec16c8dc31b2605cc6dd8e8507e616642d186d90dca37046df8f450d6e1a7429982ed030e122c37686d10ad615a40ef8f0701f6034c4ef41738442364c2bd813b065e0cdc19e83c11b72330c02f817d0a9e35dc6df81b90a8e1bc47a591811a19049e836927503f2049c6d68da70b52130415782bd103620748414127846607e411081271b2e05cc16c8dbc830f0a845d8417385c636ca093c1f9030e05cc09386c515c5049e0fc857b0276031422485a90b2e167c36286610dae0b646be8cc31b7636fc6e084e703ba00ac09383b50a6615a436a867a86db0db45ea45f58a06414a0fcc5f503f225342fa80c50e2e1c8474286d91f562a7c8928ab0929b2aac8a8807515491c861e68aac8e2f07e483685f5018a2ac455587171d0a1b647d59125153d1c5e1e08ff51572032c880847115a51bd603a8ad48beb031419785eb0bea14bc0fc80c50a1211242f58dd50c7611fc8a8807504da1bd491a851d041630da37ac26d18761c5c64545f5818a07e4362826d0a12112433084490a1209b40f782030be91b5e2ea85ab0be6119c87745f58bea2bec28e8b0a8beb47b42a981d9019249ca2d5c5d50e4115162ad8ac68a83008c08d442b8ab6032430c88b5071907e606281f90a8215144ab85d5065e41b44a991f90bd614bc23f807512963f6c1f8842b1b92251c1db86e7219e25322a2c5eb018a0cbc0fc906d0a5e09b42a245418b5607e483680c504de034c55885d50a8241cc3858fe9157916ae13780c5065e17ac0fc906d0a5e151628482931b4d0cd613780d3089211f42ea8541057a3c3c385865720aa11ac2f98f73066a19920fcc0c5065e17ac0fc863b0a5e3754281850915d62b944d7895283f303442f581f9052646ec260c2d91b4507e606285eb052607e455889af155507e66d680d30af611242848fb720b617d46d385d70b56165c2cf8d8f1b5636a410181f90a6613042b585450dae1bd24b9c3db21ad0346136826f1289031606280d11e6a454423f807517851ace6668d7b0282360a34dc4450d2e1a6c7d58fc916d5170603a8bd4894702fc063808707560e62172c55b0715034606282e500d2034403a84a317562f545f9918303de4142068c0c505ca17044b9825d04c609b480286b301a241ca4b9c5c1055e17ac4b982d71b86368c31d828d07f22e024b9c5c1019644c4157897308e2440437c8b4f156231260fc82f092e72fb45548b4703f241422e0c5c104ba098c80280db1719252616b846f1b8517062e089488d6b082c28292348b8317ac1fc85c105ae1ad46d18b8105191706222845f00d2036c898900505b21ad466187071afa2ec459e8a9f0baa17040a785f29293032c59e8ba9175a3c047d88c4e85cb03145d18bc901962f3c8d28bc6818b031479a82e512e6312431689d113aa0b644d591250e561a740ff82b91fbe364c81a894898933cd423f9145158b01d44e542e5818a3cd436282e48bcb1754831912485cb09bc23f807517860fc42f281ef0186031c04380451e3503160628991018a08ac624826f00ea2f542f28ff505c91796069900885cb07bc8c285e485c30b841728d90818b312456285eb130a0abc16c8c7b1b8603e431d8087018a0a4c6d1826d128931ee335872b18f5323e36c8fab18f744944cb40c58442031263cc2e71b5d2b16624826f088a2b14606c2af18352b164d7826f01a617ac562863b0d6a2b8a562c6b505b22d943808da3158a0bc41498b1b03de303403591ed230618fa639c02324e531c61888fca989f0ae47de4c49979226244d78bce9867155410d81d886830c841d6834097bb0edc320c321011e15943204b97875e023c8b34b9197220f341da8c8e972331e41dd8c728bdf1c9436685ee9703019c11080c696ef00f47bd45438786150a5b5d15f21212cc686a8386965f0fc47a447058b861c142854af3855e2b8e16c8dc2958f))) (q (q (ReplayFast.packedGroup 6 0x3686222907f2249349e63c8f9c99e30ac434d82e298f3036402d8f248e0f3e0c821464f8baa09bc7d046019d9a384c0d68e5e8a9f0fac19b437199e2315c36c42e7858e153a170cc7905ce0b846d0430586e20ce4182434b8b5a0d2c29745a184921c1a2aacbb124362e821c7c555071d0d5e2d08f62832f349c71c81c703623452048c60106ae14ba03dc07b1efe02443278680800b04a400281969d4b09848a44e9388963fc2748c0c700c2015c007491387da0334489922e9d1b027c02489149d0718e489f41f987e207e4012838683f32cbc0fc4cc58db23eac73d436b86d6101c18686a3198933b6316913e8a53023c15c80f91cba48ca275cced06763b1a20fc41f00d2032c1b28f251d1a0d9406c84b71f39107e064852d1d1a032c03482172306117c20f84eb09163da41b044eb9d1a01a422f87e715923a0a20fc41f09a2132c3f3441f80d2117c06582172306305420f832709d60d8220fc069042e460c22f80cb182a3a340818529083d3a3610b8e9e9d1311147c34e838cee3d7c26883609d033f2488a4e77824a2aaa69dd2971a7614245e5470d87b21c3273acc11004634e67b08f5f23420752569cd3915a50d0e20d8425068539961078f3a9c8f0a1c70dc3031c360bfa70ec0f30192430a275c4ab09523e7406c84ea9c37095c16e4e119c123eb48924e09888a0c3a2f8c6b71f5636aa28cc44d04de17c225cc5e10bbe12e47c685189c0f116424a460788c2181a6facdf31c0a05246f04d399c0e37d40da81b71a7137d67038d2f038237d2703c1c3038a06e46964ad39c0e2b4c68b81c71be92b4e0de8ad29c0f37ec68f81bb1c2117b616f85ed1df9380623983c9091137de37d87030d6e3f24244830f08ca105c1cb4dc5a512277a6dec2bb225136ce1e89032883b0b7c0ee429185663ef2147c291051d0e5620e83950d6136ae1ce839b084642a26d3c2792009369684e8da388d63d0c07d439f8c463fdc1cf4d7d8ace0aec0fe91c284af0a1c23080db1e2a178c81f8fe30b72061427782569aef0abc07c4d1b857a416267cc2af16d533c63089041061d33563138f928823199c20886bd082e0e7265ac2bd16d71c8436c8b6a92f325e43334cab9f2e4152237c46f23551b5621d86d4983b111460e45fb887a47ea2cbc5970bf5324622490e8991f0efc866438988e20e2263dc067237131861dc910c98bf0eb483e46038a26180a1bdc44306f5316e18880cd08a22b2489580e286f70f3c045837a98b3114c62c4c4985a2312262cc62b0b963f8a62bcfab1e8a18448f2481b81ae206a624cf4524a52dae04583bd16d60c3c232841701f242bc9464c0da14e279a1bdc32106f52f0e2aa838c971f0af47c84b73879e3a125b5c3bd09121c8436c4af38a42182a575cf451f5647843114ae584fe1822571c1d51ec20742569c1bf1a352b1e2f0860a93cf1b6424449c58012033a4d9c9a31de218624a7c8a700922b3236bc08f0dad0bf617e8656929b195c07446f784ca1bda3e0c0470f8125261688563239a188448cc729116b3e2c82a48a381a60b3c2ee89189037177478747eba22e2d2a3e0c26501d11ea60068309012a0e9228cc5190c091c867a290de8e2f034c07d46a98d52261a382c47117a51bc6137898a8ddb028467c46d7857203ea342c2b90be508e61628bfa805b00b411c45f384da31222c4c473210a0cf2271c263056a0bc2177c2a105dd118e069826f0df90bbe0f982ee81630814058433187a60c3a11dc55107d60e12059c55b0c3100b6131844501ae0ad438082f101661764627820b040e00b41878589205a3c0a016c5d901ae1b6436e8f450d0a1b3486280fb047617cc152802d09ca46643484239888a1ea413182b5047216d406b870105e2176423e86d7090e3c0418784631e06199436686870d9617cc11d8331097a138c0a487048daf228c36c46d588e21022368c2a113cd19ee1ec838a8cc308141048a928c8315547f9435b8a460d6a2cfc6b71e8a11b48634599811643020f6c20101120b442b181ec8ad71114281818722821b72218c43100850e66138913c86f7199c7a286bd0db20dec1cc456981f207b4341866689f70ef423984850db23d1435b83670116431a215c6d920dd10463338f450d7a1b64208433d8112440a0eec56b0b3215a419781dd067a031421580c915fa25cc27d8503177913ee5de8bb7167e0edc27d4569867a07748a880c5177611142cf81dd0ad20fb419e845f00d215ac06280c1010e2ee4238840508fa2e3c3e080d70bb23f4c07d459f867a15a40ee859900d244c41f6918305ca08922cccff503bb0cf4062847d0b32167c0ee84490c82317462d845b20da123c2028c6118be0eac1f285d518b20c842b09245215507762cc80c503ba3cd403a8c568b3f166419e80c50b3d19062cc80748b5307ec7aa459f88aa2eec5da906d1e6a3d245e08bbd17660eac1f290f9176d16662b5847f03ba03145da90db1771077606281dd0ad203145da856b067a01a422f80c90d5a11cc22280c517822edc2ea83af249a2e822b5c0cb067915a60628bb28a9f18442d54547885a432a299c505207514061e1871d0ac20d9c19086bb217211ac36544fb83ee1902245c4d506390cf6062898701a603143f5422b930e09c455041f99e6a0cf20eec07518b9049e6bd813d1b0503160fc81dd0916) (ReplayFast.packedGroup 6 0x3e240b988650c8625ac495895d1ede196c318862d15fa25a4458896c8cb711fc7c4896b00ea258c2ec83910892124c1eb896512be3184862464390ca0e441978f890896012432d8a21142a0354846909b0bb2190c7c3862d19da32cc65886cf1439196e43283911f1222cc24983ab1156196c5888b3515de25e488548ab99da026c4558d568cb721944598391065e3a347c4891909260eac782839100923e2432d8afd06ca36b41348aef1e5a2e6a459cf89072218c43168afd0cb62462432cf89072211fc45c888110ca22cc4578b21092618c43168afd066a2462590cf89117209a42ec839107de22dc7f4870b214e22ea32dca951736196c5884a9581a6429c1308b2092332ce458988bb12da32b459b4715856a0af4589417382e62c2a389c321076e158465490a08cbb012428183d11fd21c4c38a8f370cba3d8a298c13f1ce5128e1238436873f2cd403a8b2682e724640b942259e1a396a0b9caef073e128c8368f351f1225ac59a91db02e63854709856315fa08942988a9507ca07fc2ba8e8e89470e7c592862d1c2a128a592c39f15de128c8ed8e131f12089c1d588b9166a3e4c2b18a210112351a251cf8912d50e7e577839f15fa18c48ed892b0722124c16884a3075644e41f8896912ce21921cfc39f0c5a256c5778e1307560e445928b06873f2bbc70a839f20da0e44249896907562c921cfce1515de0aec16f886503fa0e7c4b482270ac63a542ba8c0b184a2582605c3d116490e7e70a85d520462584676913912ca258c046839e923324647c48b0907222bbc15d82df1afa07748368a1f0ac6302a6bec26f15de2c8c6be88ad16de07f450f862d1b3935f613785d505be2bbc0f782270d3233b44408d7d143924665778afd1f12285c6cd8a211632184448c8e7b0c422cd474191c69b37284c069907315f52bce2f1827f15e5308e2f1852104fe182a605c5d504de4a647704b258576302a591c26f24792a6e8538a9a8c733d547d2449188b618e42484b218cae3a4a58ec30d1f7d2bce22c863315e52c5662b904a96030efc58f48b1841e098c9164391962a22c479a88ad20462c1c58e8e1323fa3cd48118e15041e0b7c1c88b00963f0af459548b3916601d445c48b1962a22c458ed1db15f922c658a845b1162411c59048b194320b7c58a8e1307562c947c48b2308fe031403a82bd11622c741eb8b1f165736ac86f4b1596562c545924b2d8c5a44e258acc2315fa2cac4b08d9b16462c545958b2d1642308c57e906d116207f45774d9b96562cb47958b20962b09bc8288b14965b2cac4b08c2315fa3e24591826f1dba2c92595cb2b1f46258c23f8f8912d601d44954b2b9daa3e8c22b8c2308fe3cd468091fd091e3e2457e8d9b16563e6c5964d9b95fa3e84107857b07232bbc8c982270722366a7d0c8b3117201d44404f9b84de3b7276ad023160d308e6118afe894711fc4b1863700ea25aa1c8c3911daa159459b4341868201142514f9988963f82772c3211dc93e5e04580d321323a4a7c9c8b904022cd27c8c44b009242d27c3ca1f1442140c50c4f818bc610da1bdc08b06f603e2287c5e10a1e182a2f3c4a70bce3dee7a082548203087408041559c6e05547174e31809a41226b3ce311ace078c7224f77888e1f0606a87c09ee7172c30a46f781aa1bdc7e891169ee343641d34f6f92ba035c4954cfb861a33ea388c3c90e213d667998f590c351b3e19086ce9a8f351c6cd834d1b29375e29e81b29b6b067c2a04d11833e007c08d4d05833e268a0d9c1b31a1634140d88d109b0f007c8f44d75804243ea6b8cd751ae207046c34d75835e06ac6ba4d999bae434c6e841b38366362c0d78db48367071c0d98d86837736647b781bb034a361a7b7cd0b034634126cccd851a0e06bc6c841bd9b3206f46c581a31b6906f60de81a71b0d36666c28d99036236427b4c0671e41196e069844d04de140c1e880490cb63a4a7b1c3431d253d5615e8aea862f032c18b4dab8cd61cac33386bd011615846d54f479cb63c347dd4f438cc603e279fc5cb08a6404279dc26f20a13c3e78785fa9e7318bc8b24f2d989219448874f2188c23c82251c32106ce128a0b8cbdf02e22d22792c56720f53c8614480f288db11142ea846d08ca1c7a1cfc56706420d9c1cf46878d0e406a78cc1fd04c61a6c1784f1788e23682787c6c10d6e26ea781cff71eed3bb631884929cb702246aec2d101f132f615c92528d33034c137922c8a6b3f5c34c44ef8756396a24bc45d20bd0e8686180f2869b0e842ba4251886e0d34079410b8216041c12841e5827604fc0ac81571aba35942778cbc800b139c29a81e5000903fe33a867f1e8e125c07f4ee5857a034c4bb4ee18baa188a744c5d51d1135ce0d48d72870b0c441c242ef855a0bba370c5050dc13b7691e8aee80e328ec1868a40806b00d40384cbf9a0e028465f4ed98a0e241a6f3c50717992d660d98de696a72d6451582c116a53b562b1856716510a7e2828271053d3b363198e149d8f011c2208f1920a917be2ea85ef24cd04ae00a812b1ee2044a2d0c5a10f653b1626281c523013b0e2b3808d2146187275ac6b71f563ddc757c4230c393ab613d85e304a93a9e1e384889b4722d43948e7a8d6b09b435a4c5f88fa0c840478da318bd302e0ff8c0a9cbf010409b4e3988b21242709c45b091d)) (q (ReplayFast.packedGroup 6 0x1c8439c4483a312445441d435b801200341559202847701bc10380c50fae17a43f1835b04760eb4708874919f21e521adc2070fae01bc3f182ef075a38443b882070fae1f8c03783ad1c2209bc1ad43ad877a0eec3a1435b80de21743eb8207088a1f8c1dd830f0dca1a741d687ca85df1f8c3eb80c5040e1e7c1ad847f00de17a417743ad855a3ef2177c85d0fc612bc25485710c7646a46ed423b88be481c296406f840e03143eb87e300de0bbc11d80cb075a236c78b8748875b3c2422283bd061e384437287a30d3a15b4157879484771f8c3eb80c5040e01bc177823b0e5a0ef4708877084771f8c3eb80c5040e01bc177826f088a0c1c11d835b0e922f6c7e086e50d3a1f2c1568ff885df1e6466d835b0f3211141778bdb1f821b647a28fc50f290d6e70883af0fbd0bbe1778771075e3842037c0c500de081c06287d720463c2466d879d0e822164136820920a101be3f68f35060e0024184800d08ae0d6c1fa806e873b0aac83842078bd247ba062c7d70bd21f8c062839d0906081c42a883508860eb40c34207840e032c3eb80c5073a14a42cc456b8f1e01d441f45298fc617a4241844507760c3c3f185e909061b647d591250eaa09bc2b58836890720cc42d8853076a0fce708885c840f03143f8839d018a081c2f48ebf07fa1f8c18384af095215c431d8ee91dc615848e842078fae03141ce83f30bd204c43f184af0952081c417884d0a0615c431d852910a1081e3eb80c5073a0fcc3f18207106220cc1dd91150db23eac8928836840f0e743eb80c507e630743f1859908e20ed424286d91f56449442e8503229e14f42ad848303fe081a2ccc39d0bd203140988e0d095e12a442987e310b215c431d85298ac23baa103c2070f490fce2f487e310aa216c42783bb222a0eb636c8fab115e217a1cec47f018a1f5c2f487e3073a1e4442d885d224a01d439488411f1642ec3b3915123ba1d0a1cec7d70bd21f8c1d6883510be1e4c19083b7115e158439387290d7a3e2c1ce871d2176022c421876922a21d121d6c4af018a12a42b885e902621f5c3f183ad0f0a1e541db8503224a158490087250e4e3b9c3c486ab0d7a1bfc1f8865b0e610eb63eb84af018a12a42b885e902621f8c1d681dd0fc6003404b85031ba635442b0808b0e910eb623f8075106e20ac89287270e521af47c590bb0eb64544709873b07561662062c7d7018a1f6c836862d227217a41d68e1508fe1d7c3b480750e990eb62f487e307e609bc3dc83ad0a511ee639e8f970f1114a623f852900ea1cc2294c32111021dea1f9c32110861d143c983ad11010bbe3cc875e818b1f6c3f682ef0fc611cc1b383b50fae17a41f980c50f2614a43e440c588863f0436c8fab224a03143ca43f38fda0bbc3f187d70bd2110c7e086d90d6e3c1c1f98745011a1f221f9c4431f821b647d591250e92110c7e086d91f56449435b8f07011a1f2a177c7df0fda1f8c1da84430fae22dc1f985e9061e1b9434e82ef0f9238443e543f38fc60ed42f487b91c221eea1c7c3f3071d01be037835c8cb70efc22485030642196a45bc30717850d6e183830908ae0fd41ad488181a61b8a2f4c5e9060e002476080ce8f3f0c1c3cf486588ea220241ccdb71b1a0a646cf45e98fc622dc43285e910721fb439b8b6b0ef520e616082c30f2917a641c85e923b21fea2f4c865116e17a48ec82a90fc6002400688bb100117a63f188b710ca24044008739001200342f44901850e12cc06d85e31ef517a690185e916d522ee39c8b6b2405219641c88650fad22e61838ec10f1507960f28d60916f20e431b87d690733e2441c87ec916710f436548b18ac2370241cc8390ef522be15888aa90731fe415787e306e244041dd883908e20c1c760884c86f71f8c006809f077a022c1bd8097222a353c41783eb1099147e1fc851e915718442b086208ffb09ac9184197915643dc0cb87fc915721644289071100d22061838ec11095065e7808800821b04340cb4865850e05d2416c3ab23ae20b238ac0d31f211b3e2f1863a8d8f157c92e466fa1263eb477b465b991e40ba051c0a3196d10a630890911f5a11da1a0c321080a0c3436384290d4e1af41a046438ac2376a2d5c261052114d62b08eb482e705cc58245018e4e1af44dd44938a0616aa074c0d501d10e7e06b866f1df50e46178901d1d2503a6024844b04c214d4074426984d2035415b890082e705cc1c88f89073e41b432d8a21142a287c22485d90d9e286c51184930c62190c57e449388f60e4470a849312560f9406a850114391b3e8368a1f1f1228841c891450c622bf43218a228cb73e24367865b16211c2e3518dc68d9f11f4836839108fe11240ee863123b6456c78291450d9e035c2ec870b12d225944b1850112d91c2e2ec826920b636b41b28a928d9f01d458646438bb2098c7f4870b1f5636f4508439f82e6190c22d904723b62bf47c48391073e22e444088af1176452c45b826315350e7e22d848f0756411c8ed8afd1f1211fc1cf8a1517362c4c5888b1f00ea2c3c1eb8b0c873f116c82391db15fa0e441978f89073e28845118a1f1f0e112413182b71cc90e7e22d848f208e476c57e8f8907221c541cf865b967243dc58c439f81ae11f423f84490bb2196c1cf8b3707ae2ca4190808b1b49196e2ec8263041e3fa457884e28c87) (ReplayFast.packedGroup 6 0xf444b34607a20e0cc22e3cc570db20cc420d841920150c0631390e2815302a46c7421984320c021c7c38f0cee30ca2d9c3a900dd16461438d248af301cc6754399a04e109c1cc44d1998a3bda24dc2d10ac62baa13bc46b04ed11e61358390838b11e40e28e0f038e34720e2c1c3038a34da23ccd411c42070476444698286337213bc4692171088e16488aa828b04245a881d10f4d04f609e8145003e3d82093c3c11d09034606889950e3a2efa04ec09d20020a0c13b85530936088c317827908f2049a24dc2770aa602748008283044618bc7998d3088f346d48d880be854f446c375861a834739340d1889d1cf9068e15381a31bf90e8e18483a300dd027604e82dd1bd509de317861684a711d432342438b8e18520f8c3090c0e01ba0a4c79d24fe28bc1638a8c823b11e4347409d8292088c317830304ee09ec6f58243013a0aa40cf81990f4a0434111906d033e066405c811d03e228944b78b4f12362d320f8c1f11ace35cc6c2411d969245845d581f11f8e38a46af8e45028607a469985911c9502760a4819f013a06641118b5081732ac44a28aab13fe246c557409d844618bc3d2811d013a0f9c05c8253024502e626884d7229902768e481232236134408e85b30172063c097809c823b3ccc7a7811d0b62453424d849d0af11e9613b8f58829337ac111862f1e7240041218277024f2a4c6ce8d83024e05247a78dd4824f049c6ce460787ce0e9225cc4610a1e3e3425c86068f47158c731479da4fe297a0d6cdd71b1506860d081ac8ce3007c33886eb0c0914de79389a30829108629b85911ef106b621081ad038a2d620d6cd17035a348a3ccc2c9169d1e4639c82fa8e5b0b1439647698092280a3b3c3d322323bda3a2c3d30b1d1d0e92a8ad68e73085c10c8211155a226454b8739153d1cf62538f648e771cec45283c7113d1cee1e983c915ad1ce64ff8ab10e6318447a3472d811203e47dc8e0882bb496c4a9415382a6055c0ae8df882a739cc0a98e048e3f0234792465988e61962237c6d91c0110860d08dfb1c9206ac697423988de108411c82bf0596295211cc23914991a3678891f28cf3365466380a91a1d044e25f815b0225129624d84a48b7b17142de460b88a610da122c245086d13b68ab84ed087611044f945ad92de2a5c1328b3a898f036c6d342b3855a0acc5c6448b91e622f41078b4a837f285c8e28b1a83731a3433c417f898e045a090c17f024106de010848a834f12fc0a184e50a1506962d6860a834306840db81bf034a37ba0d0c1a71a3e068469441a7834e06e468a471d84d62aba388c49b093a15ca37cc00d0129191e21e8ffe89cf346c36c44cd899a0f2c1e38902899b23f41e98c6e821f13342e74051802a043c32380508257139c09546e38bc60b6a35dc3e3210d196e15e86f883cf0b146d1407b83ce01ea210c46f16a50e56210839486e30abc1b846438c4e3dca261c4730e210c1626183048be31e7c48945e988e62192073c0e700dd16ae3e7806e8b33415c037457fa25a01ba2b8c44b212d150e21f85428adb0ecc37145318f5201ba0c3c443030d08ae223902881a30344115415f8b1a37b488a4155804a033a0a3ce05029e37820a2c145028e3c740af815d19bd051e0a28cdd1c5e058471b4145828a05540a3814919d105560a28ce3029e39ca0a2c145029a052c672413d82aa04f46fa8145029a37e20aac53102aa05440ac8e328a6337846ef815f1bc504f609e81430a6114b63e6887713e20f2c4ec45299bb6373c2bf8dd889f7127c83044b38d761c9438944918ace0aec3114483877e2caa208c4470b563ec48c543ad8be2279a1bdc47318190d6e0af815919a10d067428f550db10bbe22e83608477023c2b382d1082203e2037c06f0fa5081e0478d5c80df01bc10341978582035c89740c58baa03120bac61105861c7a062c4450c2249a204bc0d31d8d01be04b80c500dd04c60ca8d44818b18bc79c84af0966066c7a08838812f025c3bd81310fc603141dd877b1c121b6462b87f8818b03143f641318ece034c839885c818b01bc318877b0bd234040988dd5012e1f8c25784a90ae2376c062885d0a0620da062c5d50ac2491c3b3409780de476c3fc806f012e05d406582790ef60b2493387291f92065a04bc23b01961dec03787e3095e12a400680970ae2476c062808b0f8e3552062c0c50e9108ee3bd806f0fc608ec177834104f205d43a4434186b61114065847910a2201c3a485d901ae1e6466d8223108e0d0441b435b89221fb2177c06f09221fb4006877b013e025c2bd80cb0fc6111427d82ef011612cc7a08d49052a352a177c7e3077a1c8436c911506f620ea11dc06f0922032c3bd87e3001a0b2411d8097018a42fc04582c90c22124406584af10960bbc41f88b703361ed42a88dd71aa50bbe045847906ce48447a1423b80de1244065877b0f32336c60e87ed105a499c7d68482818b1d0481e88da80df08ec10380c50fae1f8c037877b0fda022c6bb866b0e5644947d1807517b501be11d806f040e03142f487e3095e12a417783ad06b615c442c863b0c850eb603a83ad23e23e8c39e43ad8e821e7c41f435ba3e21cc2177c74323e2214a11dc06f040e1f5c3f18009001a111411d82ef075a0c3c36c86e50d3a14a41ad879124061cc4107826305e114a67a282af218a))))) (q (q (q (ReplayFast.packedGroup 6 0xb0e59b82c30b83290c2e08bf08587181c89d8b1905862a7457588ce8c0f291c5fa8bf90b8e2382161d13b088a2c643038a49058627fa303c2c10c0e237c46b88e3078e2ca2480c901149d23f647e889096730b0487b9071193d2cde58d8a3717622ebc88e8b8c9447311c62a843b08e2288a59ac2830ab62cae30c8c7303b12ca62399112964f26e447d8c3b01aa2a6a592c2c917b5292e52f8a4b09862962590c3970dd6240a565cc4711762b2a58dcc4d1636297a58fc0d30cbd269e06a865f1112228c47d4931934224c443589a70b8e2662062c4730189197e22380470cbe3bda58dc07518692c6692a8bd6962b14744714b139dee2bac36e842724f52c4692a8c36961f0fb4748494f929e3332586c8db121e241c3b38cfa959730c41b58c3882bb05741b58aca956726644728ab31806292c0699064960b0eac88a421985ba086229fc13b0a7d2bc67918e9c95d711142829045066113ee27d90428dd742ec069927c89f71bac392410f89f6043a030c061017e031c1f091c895cf22ec66649a9935227ea567c38303b11c7638e8ae28deb1bd45044ac581a62a6e2398a9a95873f641154ab1989211ba54dc3c91de52a5e53f84c3112d29de45f82d1110d295e92a89da942f285c6ea4a51910e01d447348ab9156225a073c6f901cd293669d8aaf1bce2fd229fc5090a7d1ac635886dc9447121c36c8a2318ae429c6034a2394c6280c5284a2196c6312462a4a1f946e28d45018a4885eb0bd475448c38936230201ec03d0c150ece2b1915c811b02341d9462f8c5e4a423b3d1f71db10e665fb8bf907322ac229ac047041a1d9a1d9c3bd0ace0eb219cc3b10a6902c61d980b080370ce400d46a9887a230a2f6c5ed0d51135e25d84d683bf03740ef48518ac2214212dcead04b520b6239882c8973189c25c486581be219209ec13b027904ae0a0812a942f0be46cb4533859a14ca50acdd71b7d159615e8564940741fc82149e7833e305a32dc2b11ed5159634b865b1e8a3eac23391e282bf0eec2b2815e8e37235c442807511c11816879871b0c0902c604587210ca201f405849d985ae3b4a374c14319c1029e7cb86e9014d19762ea865c93a72f6c524807517f100de01980371e5d0efe1df8f8e9353250c03a89de8d531aa477e497992f22efa4a6c07517a5140630885008927034c923804718ae10644a640a9998202a4684431393520b2449a42c38c220b0c18944498892124a421c843217522ce20288b28daf313c7c286d6937b264c52290bb1759091e52281dd17e9091612382448ca70ac432949bb810e1c5a28cd1251ffa14624d8c0db240925e651c8075176923ce479893492db375c66548bb9176011c02589d29177241c026887a913f22ec4304881929e2552125c881159d0926124824a803f007c7af44359ae2342a218c4350861100e19784028e1f00cc3874129800204a2388c5750e22423c7ae4085913e2b0c024894a8107318404587168007020c001808492d731cc30d404f8026013a4b4ce151a0201ca002c67f0009259e19783188227027c04a4015802a469c089495386a23d4a125c24b086d135e2be919a86e7135c0e78d86803702ac1b9801a926f067c88d4919909e291a485c90b126d244e4c88261173113ae2758eca92172b144e947698ed224dc02589288ed3011c3b446f58dea2b9a481cc8700ea3292480cc0f00ea307a47ec0751215097e53e825f150d1f063e08a5c91e726f403a89c6917721ec03a8872915701d448846b9a1ee2e6a1cbc9d9127a01d44f9422386ce15841d88396823b184408e872304451ac6024844b0d563f5c455439788f61ac435c87231d5e0e5a45bc19f13662b4a113c19f044d081e16882070ace444224fc49f0a55206e167881a915f41a42ba48aba12a3e62452c8a5169615845a248a58ac6159c5f04501858e140213bc5d50ac222941908276914b175423d850309660c8464842f585ea0bdc73747138d8a479c52445338baa44a47fe8532846308c49128436876f0edc2818712913b46345a245998c5a2fda227c44f060e01bc2cc84150c264632389c5610b1a1bec35b8fab0e25124624885671e052206024804b12ad16f616f80d0828b04140a242198c5e0862089c01502250c162ef85bc802f005c182425188be09421b5c32f06d521961978e8c90bb11ec6d24851877637da38ac2bb1e310ee63138e46814f0ee438a40a3997632fc05380a2909f09bc497484d95920d8a421cf0d044520b62b3882c9083083c3f145b3861216ca334c2af0cd120ee2f391b29073011c660483580de0f9c1d1482d875e20b48b442919dfe3e0c148425b8bc6114c12d82548a03159c28090ac9067314c5b285651885096e12d827f0b4120b6864848890572e3459e8125153d15362a68e3c900f0ac415e8a628fe3117c4d847e3857a2c523e7c4f504b10e9e04383a68f9b09ac80b47cb84fe43f23e4d0f718951f1e46790f71109036606c805301e51f0652b830d14b11eee0388a3c89eb10dc27a8e5e8f73473c780425f861a29da101c20304bd0ba61eb838a84bf097c17442379d2e38d411b8ea08f6b39dc5cc47a98a0e1632112c2d104491ab622f80690d5916a628285a88f4b036407945858b0a37223cec5d505a2317a38ec01f03a11bae7eb87c0844b0894894468f9b5e36dc17b8d908c8f) (q (ReplayFast.packedGroup 6 0xecc46b4285888a00bc3178925050a21f49318f450db2462c780891102ba236a142c02f119a23ec162862f124a111407380df01960a1446d890908e23c041e685030dba397435586a9067e2444185916c853f2e0c8ed8631195e34044bf87c510ca2dc213cd1af12f9081e017862f0112081c3738c3f189647f48ed8631195e30bc4da87c510c90996017862f0c6232bc680827b0f8a0c6210cceed0c620eac2d4827a82df315c461416d805e05b4318816e82db08640b68c1f194a43dc626421982da0994017862f04322e6c61385c7180d0866132816d0432429c87b86d91c02288c0ae8c38843309940b68c55167243140ae8f4508de32320b6c02f0c5e05b423f858123b618c4680807504221ce48b7852f11fe09e475e416d84ca05b410c85151202156c0ae8619071a306460285bf061610fc93386c302210866017862f02da2e6c13283d3088a0c3c36c821909362cea133c5d501a6409c92882a905850866132802f0c5e05b45cd8b19181105b6017862f02da4954261911d1916156c0ae8619071613bc64e416d84ca14240178515059e176431780e705ba0bec1618211053e086428282671d5614bc0b68d268a2b240c2ad815d0c320e2c1c68c9914ea16fc1858337087e04441ea86c10e42324a284c3d31c121b647a2910b223a2d3a132c02f0c5e142423f91db0c6232bc680916f04c91426017862f11be23842848515124243dc47a45158a1244744714509a29623a445f88ed088a158c53b86230e523f248c588e709f7156c0ae838b160a236a261c7c91945099644f826514a223aa249c27110710ece205830b071a0e1c29e83ab0b150e665a7858917b50dee4c089df13de26e421d858886d7312459e4339a4aa320a18cc5050d3d0a1643e87471a4d099613d82650f8a14bc01782851d7a241c8fb8904859b0f4c1d942c3805e1e42142c02f04f61f14132804d0af109ee0178739060509e613882671305094628a8ac680b301643d2424b9732461c5214243984a01ca10cc97b13e208344d041579c463af40ab8cfe841b099c0928eff059a14cc3438724832f0944297409198f229ca017c02f0122085c0cb86150c2e31cc67941978122065c3098c730fcd065e04882170c32155c27f8cf2818b14b443e887310da031443d41758b6e10da048cf390121025e239870481230864048827b050a18dc31582c3012e05d420384530b963b0412188b90c3637a4012831904961e343a587730e5e1e1c261877c82eb290c106819702ea221451a8447140613ec2388a06841b09e44444175926624e4296893f127624c4239843b0bba05d20cbca5312862a5c507409781220a14161862b0c6e09ec10c825d012e114c2e58ec10486186c1838de9004a0c6412581970f361d843ff88570e7e1bdc3e14197832e083419c85c705923ebc3b243398f421db440284c31089092e2a58f0b1faa180a106c24b04563f5c36e8ef515722ffc4d38c36832f472c7d78868812f08340cb8a7513222f9c04b8aaa832f0ce40cb85c717362f5c4c984c31559065e19c819701a60dac55a8a9b18250dae22390c50cca3d147eb86d91eee495c56d41978a5a27e44f7819712610ce6125833911462aca19ccac1164e3022125c52d133226b41bd89b8841b237410687c711c5083647b886d1136269c4724091805e02420aec55b071a104c30c409184320b0c0ae820d195e3fac776863108ae02444b48315141a092c173c76919fd092e43f8895111a236c910888a841b057410c825d041a297c5468a8b151224f45048505089a0b9c517420d84ba0b0c0ae820d0432092c5078a01141624a426889fc849709741258a9114c629f454789410e12184454d85350db2109c0438fab067218743638a808497092c1a2d25514f5092e1e98505162624e44a184731d110836448889710fe2254449888d0baa463a0aec2c3043209744318399195e3fac77686310872115c0488969041a0d140ae824b129e25520aecae102ba2b5a125c36b199a46bc125436b92ae47e428e4345862a09745738345078a1bac0238c7f19160dac64e43c593b627ac4e8804b0a1233ea1a2c5050a3a33246e2834513a9083612e820d1582251c55e8abf0cba2ada106c3c5159614fc10643c5936a311461b8c2f008e0daa106c20d142d0e6643182c30432229c1cc86f50432218c16188a7073209741e28ca5092627ca1e2c21910c60b0c4538b2107330b0c12e83c50e760e6457685c715d10e6612e83c50e8638242e386dd15b6255c7eb847307310f161e285d30b8e27dc5628c888ba727ec5628c8c878b0f1452b9255235e322a1e2c4450b8e0f4c106850515d60cc439684270bae174c36c86df0cbe3d1437f876f0ed6277c07a86e1078a1d12453c25d16362a7c4538c51163e26da453cb1115d6109c2ea865f1371218e10c825d149611fc6578feb1dda18c4161843908ae02444b4831511e2218c58688a700ea2432453c8630ece2c52431c8a910c646bc4534b0d924622ec5864b158a3a22aa478c8f900ea23c2525c21904ba0b0c47e88d1162a181c52588a9235e218a58ac927237a243a525c4450a0a2c5247ec8fd123d181e92a890c8587156c8b782f9165509e65008a4b1265086613c821904f2476c141828704ba181c17c916f05852c661e985c70e5a2d5a303d1db04f20a0c143825d166a) (ReplayFast.packedGroup 6 0x2b2484480cf07560f8479488a5049e064473a915d0202186423984f90b7e2e942f78a3c82cb024410b802f132e292417d814b05522f6c239816483d3024410b802f24d505b623f816c83271de43bd800e82bb3a7c73a9081018e30441fe811906d1052e74f81490ab605741c68f51029505b604882171d3e00bc181862b096e032c7ce841f1fca099c05f837f018d00f60fd87a8803f024410b802f05f6044474f801f05ba052c84085e3023202fc067800f211200f20b2c44705fa45fc06980e30db201147a289bb017d052e2a681d8803f007c05f80c718220f6c8e48d38803f1c740ce8539093a007c0ec41498f3e2c3a088c3071f9601ba062c9fb21ee26da048c0c501223e2452180c5144a00bc31780c5022224bc4428a451492134451b4111812200bc3158e1a81230314017862f029602440888bf10b023fac77686311a02084439c842d085e0d2c03988bb141a33fa088d1db151502460a58111018a00bc3178091151216047f58eed23b618c46578d0104221ce4216842f069645bc03986a309260f12048c14b022203140178091029216047f58eed0c6234041088739085a10bc1a580730a0a0b9a0a4c0c50296290a048d1db0122032c5468a2f0292099c3238a7914e60f2c89885a91411024601781650586476c54682a90f1a1e3c517864701223e720b2d1db149e2a341068a2e82970444062802f0c5e064c0a58a33151e059436c8fab1cf6298a0b2c3d31dee44544a080cb150d052e23f802f0c5e17540a58345146229842ad815d22420e2c542872907563a020a5c16d02ca0b0c154814b145219bc496414b8baa052c89487291f923bdc0f4815d127505962ea8165125a09c4575416587a616a40b282c7126505b61e985d5088a032c133809703da0b0c15482cd02d907b61e98445090a1b7c37f8505224e28920f4c5d5088a24b449c84730599059677b86df0dfe1b7433e83d30dc214d40f4816483270314524416f87aa0e120b6d1131451052e2b185d5088a0f4c2389115059a1b7c15486ff0dc20b0a088c14b02da0314088416d82960314017862f112a224c4418445111239ec3948fc9231613ec446414b818a225a088c02f0c5e22544488893110618c410c82a905fd031601780c50bd63e24315830304f60bfc088816d22de0b7412b823302de064c5a480891b5a355c4e483811b06052c6664193a2de00bc17f82a9060607bc13d819f05be025c3478dad22020a8c348868b04ea034c22382fd008e038a0b7c2a902de2d244fa8089008e355c1c08ccc82df025c7ee837a82db0314017862b05fe04447c4862f11b6238c46e847102da440447b416d82de3e92088cc5905b90316017862f018a04440b681ed053e064c650858123b618c4680821113ee219463e4193805e18bc062811102da07b404482d10402158c103819304ca160477686311a02084439c83ff04862b9a132c7311899064e16781930ad1081e2b1820105a2022423e91db0196313464b82671cf6184464287230e4e1ca41e5847524221afc37f8f8b0b1603ec1b7841b081507b60f68c51170e440455884711912057464d41ed87a6171c5108b630db22ac488a8c3902ba311a0b6c02f0c5e329c5c58c5502da32942c091db0c62340410889fb10ca32020b6c3d3067a3d1436c8e01222a32340ae8c9e82230314017862f1196249c49188f90ac639ec39387290dfe3f24088891f0b023bb43188d0103de084439c83ab0ece1632088c8f9005e18bc49188cb03ce21ec06588db04ce10ec8c5890e818b00bc31780e7018a04440b685d504f207b41038b61248e25f2103c1ed018a04440b685d5040d07b6017862f01ce0314088816d04f217540f6826512f6491c5af41ed805e18bc07380c5022205b413c85d505a244a410c87270d0607b40c982cf072e491c58d42cf8ab607540eb8619042231ca13cc075005e18bc8ed80cb24fe099c19c827916e9099e2ad8267050b18648bb819c84f3476c2ea8075005e191c89487270d0607b40c9826718de20f469342678192156c1c681d503ae186426c884882db031403a802f0c5e039c0b682670c6209948b78c8a84cf321c2ad815d02aa0e320b6c02f23b603240658c8710ae09e2088c0c500ea00bc3178267022224740b6890c84cf23240b688c48223031414282670baa0b4410c912911fa21dc391855b02ba0e3422686bf0c32236c18585bf02210a16017862f01ce476c06480cb11fa1cfc13cc55b071a18640078c7921c1099e49088ab02db18c48b740c5805e18bc062816d050a099c167827916c10b3e2ea808905a21b9c48d89b484cf11142e383310db21b747d58c491fae099c4b842858baa00bc31780cb050a0b3c5b091a516f90b3e0448c490dce1b647808c44850b11142e3833106d61b620b6c0c5005e18bc0b6847f24aa314c5c48c8b0e5a156c172416d818a2d3c22283310db23d1419e8bb0818b00bc31782850baa05b4062891b248e4992062c47f10ce031443c82d12252156c0ae87230e52236c35f8fc9071105b614285d5088a11fc0b6802f0c5e039c06588db08e20b3c30388f70ab64934172c3ab07150b3e23885d5088a0b3c460924d07560f1c17288c4859f11c42ea844508fe0b442b1912922ba1c8c39383ab079a1afc37f82cf06320b942664319a26231e43998f9c859f0f1c238844503f6))) (q (ReplayFast.packedGroup 6 0x39c088855d021901be3eb80e1027201bc3f6844f0ef601d43ef40e185be04e4004800d01c207740c940e18e6e1f4c09c80e10b7e066c13784450bca1fe20cdc06f01961d52070c06f01961d540378307184204e413787db16e60124070413982721fd2037c06f0342066c0da83e30a6106f61eb8e12836b0684073419b833604e40da87930f061e2c3c087951e2e1e3a0dac1a1027206d442f8859103a1d240de81d4836b066c0da88231016469441241b5834201bc18381bd036a434410681e7020206fc3a08811054221020dfc3710fa506d60da81c2837b0eac29841b5812e066c880880b101a06fc31c86d90abe084468d419b83420024006801f237e06d408fc01f095e128408f819b0ab9047e00f8009094206f40eb81e9023d068600484af094204440d0801f013a12dc2ae836503e10686088813900de00244e286ad034238540e1809703f6077440c910110bd07ee04b81390f261e0c3c087950f121e1460e8611056249620d0c139034216ac31d41a1895e20d40ce85930b36149c0d041e78272216c40983f310a5075639687be838704e42b58854833701bc18481fa8273066c09c84af095215ca0cdc19b03ce0e8c05d85b2833707540e181e70272044425784a10aba0c1c760819b033a074416c821705c1070e0f3813902220c1c760819b0386209c41288211016208c1e391150db23eac3df8e7b1051075610381d5095e067210bc4a109fe0a244e2419b8272079c08884af0942007c2ae8009033608740f8c11f03ad066e09c81e7022212bc250801f0aba066a0e1c1390b56079a09cc06f0d76086410b81c30272079c3df81f1010e044411588250f06208416885e9078245cc38b422b813a079a10cc13903ce027441442178272079c10b87630b22209210bc1c3027201bc0f387bf07ce0c1c088821723b2032c2c882db0ff620848e983c11d9e0b2c3c1421783ce04e404e8758838704e40f3851f013a207a09cc1e7106a157c28f813910621e1441b82170c721d6c065882e82730b7c0f387bf0a3e0c1c10c81390ee21e548ec811101960ae416d91d11b7104e610c82df03ce1efc15d8139045620d42af8111038508ae16f821903ce1efc15d8139088620d42af85e907820d048ae874d0bba47643bf41c38ebe1e24065863917a504e623d806f03ce1efc41a855f07ce0c1c254800d0ec61e3c8ec80cb022208ec40081c302720b6c425883f01ae1894202830d087a1ca471d8ecf0d9204941998c7b19dd08660f387bf03e2021c41a855f0896086415d822b0f1e1c5c335872b0c4208ee30888108457079c3df82bb106a157c10b81110f1217a424386d91f56188430887808433079c3df81f1010e21643ca811105721c5c4238f450bd20f042154217888e0af445a91cd0e5218842af83a30b660eac04384e7061d084604385b2841b156c8a74207801200348df81bc83f714c437c83a90b2a16740fd419b833607ee00f81a1820200242508123034107a610f80e683cf01bc25783090952003404a8531033a0ea42b9859d0b2a06f20ebc4af033605ca0dec1bd03aa04020e1c8010bba21620dfc097091106d603780e707b214c20b9c1d702970434080cb0b03d22c0c0da8a1302e6228c080814b03d22c0c62c8af88203052c0f4902b15fa06fc50981730aca0af4080814b038622b40f388a315f207a458191f51eea0c2c0fd8afe8387256c0dfc1e901962c0a0dac0cb12b5052e5098b0902e607a458180cb0369040650981e91606032c080814b02e6228c3d381bf245e037457c41bf82e604443d791bd0f61052e0f48b0312561d443a7922f01ba257487b895e820307a458180cb12b6284c0df8207020207a458180cd019605cc22388a301a63ebc48d91cd116a0bf4071825d0e520114310855f0b6648bc5848af908a614dc0e18afd20422a4c0978369029622920e1c1731a4a070a103c775041a081a080c1bf0201083616487ac837f448c0df8a108203021c0f48b03019a032c0b98207041a04043a8895921b2259411d882d076a258c2f88960820308340b981011f5d08360f48b03019a021c0b987771422436450e8567105a286c2f88a1906420ed479284670759040612e8173088e07a458180cd010e1c5c48d91cd116a3d1439486d90c420c3c2af83ab074643640808f3f1149081e0f48b03019605cc3a787751146246c17e822b0f561edc12e85e3243d05be2a8816e83f70f3c3588b7283db111440141e9942605cc238910115f5079e549866120420bc20e1cb0712922bba0dac95b2246246a0d8c0972201062678680f8811b0ef415d808d08ce119438f84231d8505b6300816d1c4a06c46f8416d8352070c736416599fe0504720415d97f21594523414b84420622017c0db107600ba080d1c715ed02466838d0b036a340a030cd7122f610d200fc091013a007a017c0db0479007e048802f02ca018400f8091042e052c2e04061812200bc31891de803f024410b802f00c2007c0ae8a46803f007c048802f0202059631591de820301840b68165175e2fd40f38b4c803f01840488217005e007c181862b1521007e030816d02020aa40b290551e8a1b649278bf9003e2f6a0b2c091042e00bc4ca815d8c560c0a080c091042e00bc17d406182da024410b802f03d2111423f81650baa0bec15484b702963a7c0ae80611d22) (q (ReplayFast.packedGroup 6 0x8663208100842f46540804215871e0402109d16f020108460cf8670841b151408042078e1a0402101cae3020107ee0cf89b28207040c08041f7901e04020fac19f1de103ae0cf80ea8297052c08041f196aa0402092c125020107ae2a58100839f073c0804119823204020e6c1cd020107260e481008397072c0804199833e06620f4c21b0201079e10a810083b3076408041e58ab204020edc557020107460e8810083af084c08040b3816604020eac55b0201074e5bf8e5a8343068408041c59bd217348f941c38b963b046f4868c837f09b482841b5840a0a843344197832e18220d4c2a10fc5068e00f8540800b19d40024009801209320d0c0090d29066e00484b8832f00247ea4195801215220c9c0091e7d064600483a082af002470e40af801202ba0a5c0090321052600490c2827300248444131801248ba092c0091e15003e004800e82473bc4793838c8237007c08086310c2a185c4d180eb00c104460ab811102b2056c6754111a04a382a087ca8300ea325a084c32f0a55025632d88ef14dd00362a981008017002c3ea800d0fa21fdc3bc910108e21f9404a80cb0ea5025604a87d10fee0ac400687790aca042412e910108e21f948d792470fe61744313906a8213042408282ed05e20a840f781d3020102563e8800d0fee020c3bc83712202171c1e383bb079a11c439a87dd0fc21f6463887e4801b002c3ea81450fd21fdc0f7800b0ef23e243f9807503ba1a643ee87350ea6116c70988c707de1f8458080828017007c080810f00161f443fb80830962042425587bd0ae6065416387a280171fdc00580f10ea60aa400686310c561fa43f9891b0ef10036005810f0106007c08084b10212041408384ab034607bc10e82f30f7a15cc3cb800d0ac6389c09f8e4280171ef439a87790112002c04a801f0202042409887d0821f1f443de809d0e6a007c0808109020a002c0ca81f50ef2025404482c51ac6357c6ac821f05e607943cb4083948a046c5f780831326044470a408397ee04440878125177a04e446f811b17de2fdc15e8e070756020c5e58c251e3e2f845eb808b06ce1c5c33386bd114a0e6a041c12302362fbc22c8125177a04e446f80d317ee0af4225814917ae46340418be0829304e446f804902362fbc70383ab0292198c33286bf0d563f5c2b88be904a616fc30a414981be26f45fb412382362fbc70383ab08b204e446f80d317ee174420c842302922f2c0538be1231a2f5c09180490d4e195c58e857117d105260928bbd0272237c069811b17de2fdc15e8c251e3e2f844bb8bd6827304945de811b17de10740888e3917e9049608d8bef024a264c5d68bf70c6e46bc5fa41258236476c5f7411182362fbc318811b17de049409c8f8902222fd44c981dd00ea116c46f8bd7118e2f840458af5175904e608d859917dd049608d8bef1c2a264c0888bf682473d143f5411b948a2fdc0048bad0c220b243f7811b177a2e3c88083710cae11cc238848107562f5c5f480cb1326034c4d788b518b62fd43948bcb1d8218841e783b5004a157c46f8f7117c1046e5d682c902362fd4849891b0e52264c7e480cb06d9046e5d686b9175a3164260411197de3e24087cbf5235e2eb2078c01f0202048c06482830236044404e8199024a04e406580f101de18548bb8db7021e134c70b855d0b9e29341f684b5109904e6091801f02020324141811b05f2305a092c01f0295048e00f8101022203240918149027204940c9821d116d064e00f81010192044409181490272049404e85410a5e29340e2416d8b72186209cc01f020202741538303043a14bc52681c5003e03ac09c41498012117c03483a08273007c88d809d020214bc5268e78824b0024092821d03de007c08080eb0192446c09180cb0222027407382f71fca3e742a390c318f2065c5268139094e12947a089731a320a740a44139a23614f409c822d1e8209640ed8f5b16620eac39e9279029205b45a58b4f168a21442c7416d832a398473481eb1ac905265d68ba3146e2cf45ee8ba68273095468c8135053a20ac7164125803e040407580c922362d42091c111013a039c3f781230fee1ef43f985d5088a1de4255801f02020b440fb856322521c9c39486ff1f9217d48c587d90fba117c034900507da460c1c5843306c608748db4123813a1fbc3f98109020a12ac00f8101060605b410e83570fa21e5c3de81950a0a39aa088c62b1c8d039e00480e70fd204442308123050e03647ce412381ce1fa408884610246036c9038281200a0b6400485e304aa179c2dc8f412022127c30441238012039c06487e90222118416b8fe521860e847b48aab17322eac5a485a12071047e1508707040504460738bf102222fbc04e81dd148504460738bf1023e2eec0888bc90b8200242638b9900d2117c00f81010fd2052410e8aab0f662d240cc91610496387409282f31c55047e20e8a42822304440738bf117e6007c080832f01ce032c064897313662f7c60b81ef076d04462e080e7a0da116c7c491db091e0f941d59151019604444e9824701ce158413b8bd91e1e2faa088cf35147607745e640e797a22f8c03a8a3e81c300247ce406f87f6384a006c01f0202382c17a81a91cb10026004800d00de007c8df80e10afe027408f40e189420024037801f024600348df8101095e) (ReplayFast.packedGroup 6 0x34c17e81dd017204045e641f193fe28f451d8659148d0746006896b03e106f679a80f5037a290c52489ff2436070c0f48215001a07c451e896b08e6189c6d08a46838709ac5248611054209b43278fb302ba190c52041bd9e6a002c7e28f450db206f410a85f10ffa2aac7808aa8837b3f147a286d905be06f40ee924f22fe2f643218096837b3f147a286971e6a2aac5f987cd01e104061358e3081eb0b7c51b81dd175e1b1416c86271b8503c6078896f019628945a380f504222d2207ac0f112de03d445e80e788fe039a078c0f11692040408d8b3e820303d445e8a25083a2d340788f89169103c607a88bd001603c422381f7168607445128f4503ba1b645a6830f1e022d1c2f8864316820f3404140f5967a040400f8b3f01ea2d2451282af03862d3a07ac47f01ea2d0c0de8247144906f65128101003e2cfc0de825f010506f6080801f167e06f45a28b01169d06f607a8b430202007c23f8b3f00ea2d3470a896f184a2d042258b3d1f8a198c35f8123168e11d418684090b7e065207ac101003e2cfc512809f165a122c0418b3d055e03d4127896f1c2606f48c98b45169e0b64458424f88c618a45a640f58202007c59f8a25013e2cb424580831c2a3c7c4b78b4101a6118c0248b4d01ea116444e410182022d0c12781f71691093e12a824e848f18a4123424f849e2cfc1028101168601f404f8d2d044e097e0238b4e84ab093c59f82a11679093e512847f02022d0c31b824780ea2d32080c199020201820fbc1f7144907460e88a24842f00340f385210c4e16c2108cf010db22cf462b8b4e83ef11cc5a79101167907460788b3f1f8a2cf2078ca2501e2074431a809d0c8622f45a383b912de034c59e8247225e0f247d48b4281e32d3c59e80f1169a43dc8808b3b08e231645a340f1967a020c5a785c7235e03c20e8c1d1169d03c645e80f112dd07465a68b3d220246bc238896f01962d1a0e2c2b501ae1c0427141c3996a2d142b285c722021b440418473040e2d0a0dfc2b9011e095407c41ab88e63a9a0d2c0d32459065e0058196832b18a430a411f8556047a0bec17d042103a65a881d0818b0d0c071409b803e085a042c5c5016101ce2b78264808f01cc316848d147601cc3168e15125e01cc02580470c5a12345968049010a026c782831503ee185c30a82050b7e031467e8e8b01d60dcc0d540c584be1f042ea85188163065430b409b88b2093c51a4085856e03a410281f680e701cc15e804b008e18b4246808519da026c0588459049e2ff413a8c008163026c676808500960af4316848d165a03141028699188202c461c40c5801a186c2df8359188230e47728c308137012c15e8c570d2e1b440fb408580e6011c316848d1c2a026c89f808481372cb423f890b15e6266a042c62d1e0a0214316848d1c2a2cb423f8315013625344f6409b965a18b470a804b216e27744eb85d5011606244ba408580e60af4023862d091a385416f8b2d08b2093c0e1899d062a267c18689d880e718b40398439092a0f8c025848d1c2a2cb4782841701ae0af4042809b087a2f4c4bb89e08137272c4bb89cc810b43dc54a8441185901ce02590f701ae18b42468e1500e6021435d809b152a2e8a04dc9ab06422632042c04b0c5a123470a8b2d08fe021404d8075166625d204dce150189021687b8a95073e30c2039c07308d6206a025c62d091a3fb446a862d008e012c2468fed165a021404d88db038a1a342df88e106b2221204dc62d1fda2cb404d830d11ad026e316848d165a101c38540858c5a011c025848d1fda2cb435d8459049e070c46d8885080a112c06988cf0d1201ce23d85dd0d963bea025c48d1fda385423d8b2d08fe227c43888610d76116412781c310ea21ac46d83210bba035c4598efa808f18b47f68e15008e21a4023862d1c2a2514023862d091a3854039804b131101ce3168e15091a3fb448a40478c5a3fb470a848d008e01cc3b4891480e73fb444240478c5a3fb40238899057a18b42468fed20aa09ac06986651fae38c446a4047857a33b4023808b0e2e3d1434b807304d60df2039c2bd19da011c316848d1fda3854596847f00e6116413a8aa280e7022c15e80851e362b347728ad8808f18b42468fed165a11fc023807304ee08241358279150206fc52d4047947e421c22c862d1fda026c246804703de236406982bd034a2db423c8a9884f30af40698699072231d213bca0515ba01d45684073922e223c7db88a0808f18b470a848d1fda01cc46c8047154d09d622580d3014e0c8404585d110b906960fe82bb05be02245b78d6d1ad2097437181a483b32b4c0ec427185b20b82136c2a105d5011e104804719cd062616885670312188a133c11903b102163b4808500ea2202132c32b0a2242c212cc0eb039905f60be8d1084af036c14085e308c21f3a0e0cdb11a1e07046bc40f5877e19447a280f484ab3d1436c86670d7a3f0420b831e82a30544672416182a605840ad8df284a711c4561416182c2054a127c6271845043e0878bd2849b039c4c8424b888e32aa123c2c50f31090e5fc8beb234a2eba0d5ce671a7e06ac70f423d9f2a1b5211dc1d505d108ae2ef85e1024b049430c421f88c2036606c80e0833f3c045e941238c523dca080c19f024500260048100843b3044080421b959e040200fc01f0201)))) (q (q (ReplayFast.packedGroup 6 0xa422d904701063e2423f89791f3e1c6a014c03508b6411c0418f891c26037c23f80eb0196002c06c81d5039e076c07080ef182a03240768029017210dc0a5828d05ae08e409d816b0306488c1a689d301e2158c7688cf700a23b6a075ce151c2603ac79840f592f2486c4e940eb806a032c0bb8f89050a05ca028ce190676014206cc45b208e089a01ac00b01c2116c005803501b2385470980591e6100d670a80350c26116c07081d900b231ca01ac0e11f12032422d8191008a036463c8059006a384c823829b0196020c037861903aa04f45578aa31552483455240b9865a2b241ff40b584fe1c62058c12308fe2cbc78289d3023602c47a483e524360b640169193114a3702058ca39005a020c0918bbf178217540ee88d3044a03c2053cd57014a344a04ece231bca053c66c4091829a058c667408d835e3632045c70f001d01c600f80eb003e06ec025801f00e2341430a4085830617fc1ab407d82c60d6a038c061003d012e00f807100960182039c0e108c20162038c2f905ee012c0d1807302ce05e40bd813b00e2007a039c023126e007a038cd05003e0b7c6eb8da9142a25b46c081ad1ba2366411a802b09ca078413981b90259011e00e800e805b00b400f8071008e00b400f81f500e200b40d9801e80e300b4025c199003d011e0868d7101221694695402d805a011c5da901300e1011e01680471776012c51c4047805a2cb45da80710c66011c35d8ecd147212345db89871766034c190856c80e300b40388bbb165a25e2038c02d177e28e40788047005a2f04168807c809703c4023802d15622f02023c04b008e00b4038906d177501c6016804b1782012c016807300e22ee2039c02d009628e402381dd0c862efa038c04b005a2e848d28a3880970274023c885005a234c023917511ad011e471804b008e2372025c02d11a62cb48ed902311ae21a446a80d3089618dc74180f111c21e7446c404788e601c2016c047009600b4042888511c6032c0394085805a012c434804711c622144d788e10c8601ce46d847100e34404468402d805a01c4023871316d62f940458bf9088a01cc042408b805a011c03886430c4e2fb47d4843b010b0e645d8402d80e200b402382bd196a03c45b78ab11892097436c8b731e0202e403e80a701162f8a03ecc490db211dc23381d280e3292402380f1011a28fc03880738aa219ea038ca49008e03c40468a3f0e2601c4102802d001628f41e48e0100fa1b9434e865505e202d412e8085148e178c03980b119aa1da2042c071040a011c51e83c900fa380437287130d3a0bc436d86a5149203c40468a3f0be611b442789ff1df2032c3f887ba80e3292402380f10e2607f40468a3f040e28f41e48e010dca1a74178825d00e2291c7088a3680e328f4389802d05be178c321862719aa01c43028c9480e7189c3e58073010902e600585e3032633545e340a780162f640c98bd281172f340b78bea805b02e45cf921b011602e45ce8b9f005a029c023869b0da22e3205cc02d014e0814023808b01720adc07a869b02b903d610282b705e21b441318bae81732fe40e28a48814f00b4023808b0096238c46788e1056e098c34d82f103e603c2016c0470116012c053802d119d029e0788047014e2e7c0468b95040e2e4c5588a34814f03c40458047014e023438a8a4717c62ac41038bd8814f2fe45998a48805b238401688848117189c16f80f105aa0acc6e140478096011c46e8a43014e022c5cc80d70171022e045800b01ea0a04058c4610c4e066c28784ad016103d6023804b11ba029c521899101a602e60da8baa814f022c313800d0c2d022e0238bf317e2175402588dd1486029c5ef808b031203c2053c047009623745f98a430b82081c10281a91755011e596804713a6012c0238a4911c63b3422c86bb210e18cc4cb8be507ea2f3c7cb80a704c2178c5cf406f9b6a279a025c04b044202e403780cb020203d4523824317e103d605c804b0442040403781032436032c07a841d1486290423881ed07562e02081ca49083a2fe2080c2df051209c205cc0b902022fcc1fd8b2d210e274a080c0f50172265c5248fc51e8a1b6416f81dd22fe2fe432181028173011c07a80b91322290c8d78bf10c8603d4308921b008e290c7e2866b0e5618842af804b21ee2e648d78bf104fe1484069900b0ba2088431382170602335469883150542047c5e440b981ea184490d804b017224bc2238101148211c47808a1f1b421b645238fab0bc609fc310855f0096148411080f50c4e085c1808cd51a620c541508a3b023f05f427541018c22190c52384290c9e11cc1508219147902e607a82df03ba440423981030c863fd45ec404b81ea0b7c05c804b020224bc4cb82af03ba18447da899508e2190c4c74101809603d416f800b019604040ee8243023e2fb41ce8127173d047e15780cb0c223ed4081cff5012d012e05c824d013e012c0378996820302e407a8a4913fe24bc023921b0196290c5208101042a040c51e90db14750406005811f146a040452381278502087a080c86f212502e606f80f5001606f405c82a120da04047e2900d0ffa3d1412e85bd15562a8c36c81931fea049c0cf4101949227fc521921b038502e605c821503d241b40e886270b8102e610a81e9037a037c07a82df08fe074431381f1055e) (q (ReplayFast.packedGroup 6 0x18409240398012018402e828f09ba3d4c082863f0c32052c057400d88fe26a453280e518a900260068953004e3d4c26e810500c219dc28d85230a2e002406c817c801b003431f8614801b18fc08284dd1ea611440f581b700ba008401c80710c320414030800d029605f41fb808303fa02a201cc021004e13747a9803908a20414426403989ba009c0828f53068e3ca40fd8039001d07ee0db8021014507ae03085cb045618220dbc061039e066202ec0cb09b9008602e8021062e016c005800e832f136430c4127805a07ca02ec05d033103f6120823e80bb35d41a48353004206dc0fd83550c7e03f4005806100ba052c09c8f2880bb002c086805d001d03f6101821b0106014403081db08a207ac0cb81fd080e03f4107821f045a049a10fc20f0796262c5ec8b9304d22f6a093c061001a076c7598ea31d6e3a6c73884bd0b6a47542e18e550c1a0a6434982a481fb018409381e107963acc7018ea31d6e12f428280fc8437015c105c00b0261080e005806102961144387813083f7008403084dd1ea606640e781cd040601740fd41978b96065a0fdc1050261066631f861880c306640fd806081ab035466140fb9e8a3eac310861f0abe109c1d380fa840f0f7400d41ad95aa17ec56f415388c2052458b800e82a3117c00d408182ea1bcc0d4407d810201f40a9815119ad02563898095040d0626177801a830f047c0c1824b02c1046e2298b77026104561b0801a817f0fac00d406f953a16b402881ad154a25142088aaa804701bc0118c731ec21862037c06f0439028e05f80a30105040e1fc801a81b33d2406c40d59a9a0284686408391a2238c04181890c22040c08d886911ba233c2238fa701aa098408a87248237040c47180830196236c10f820a82070144471810311c2046c110818700363dd42e588db04363c020c3c22111c6061c10dc6d91f56086a081c8d10442238c0c4810319e20142081c2210bd6238c041818902060892113c02d02f908966d0847311ad088604188dc843f43dc3dc88908417238c041888711ca4694474411b91c6020c0c488dd00a2234444c820b110a046c8d2826b11b6032c43440838106238a10cc1d503b1020e10c802d01060624468804b10d23f14335872b043739ec078421991c6012c434802d010606247c488e11646220a10bd1fd003508567fd90768427034c13591c084230c9400d420d892e006a0cdc457003503460cd90790371023e35b83af011e2e5c18f859f0729007e00f80d0812b007c04a4207803e1552102c01f062507f600f85ec83f3007c32d41f7803e23ca0fac01f234507ce00f86ce81cb007c07241f1803e08a20f4c01f0ead078600f8bb483bb007c62e41d3803e319a0e8c01f18c5071600f8bb68387007c4df41bd803e299a0ddc01f18c906e600f8c28836b007c4e041b3803e31a20d7c01f18d506b600f8aa08353007c4e341a3803e270a0d0c01f1741067e00f8bfa8337007c6154195803e20220c9c01f0525062600f88d28307007c4c3417d803e18ea0bdc01f05b105e600f8b6682eb007c536416f803e29aa0b5c01f14d1059e00f8a5482c7007c5154161803e28e20aec01f1269056600f8bc0829f007c636408d811a344a0a6c1070f6604e427a406980d2006a0a3c35f003501b6036801a827b439400d412d803e2da2094c2b92211006e00d8bce80530abc125401b9746007c09e8bc9025207e4014812d20da020c7c48147121609bc329801a828f04f45e48f89179904a6028801f027a2f247c4812d028e30c40148128828f04b446a820f003e04f45e48f89025a2f34014924b20a104f60a38051029a3bdc46a8051028e053483b83bb178a0eac780800b029e04f4538414fa2fa04c20a6cba30db23eac0288e7b1681051e0288a3b1312032c09e91a5174504f60968565057a15ec61682e322020dc42e38b9111b6083404b412d803e2eca094c9ab16462d6a093c01f177d035e06b82612381047e00f8bba82370af42b282f0821b007c1454103803e084c0ea838d01360e2c2a7863a820303240a440f5803e0b4a077c1991a5503b622e85131ed90296130829080f713947a5863d02523fba000cf7f0d02193403b8393014a01fc000807a81d70cbc19b4091812203aa040c161010103ae6ff80eb08d2334a075c15b028d00d6314827f0069039e3788bd880e310b4875404b8052007e03886170096007c0dd801f009622dc12c89e681b313747d18f50812337fc0ac8090810333a40408cd28173178c760845315ca19da058c1ff00a300b4041403588b209440ca85c50341006e00d821d004600d200dc0351e6a00a40038011019a008c00e80251f1207a40eb852f149a075c06882931a6a3ac400d8e5703960a1200dce05099233a40eb809f00f201fc00d864b0c923acc7a5867f017646046b58dff1efe13c475c4041808200fc7c087b2806b00a405880ce8053039c01a802903f6279a01ac029006a116c8238e1300a2036406480ed0016003c05c84a305ad03667d181d5071a18640ec84131ea101460148e1301b2014410d81d5071901460288f8908fe03d206cc0510016032c22d90471c26008c07580e10172036401180351ec209f411c40d988b600d406580ed1f1203bc30c405181b2032c075805081df05d48aa40eb9f4607547a8838c81b300a40ec81d500a3) (ReplayFast.packedGroup 6 0x46ce8005015a344a002c0010007051404180c30062011a000c06b005a000466680031a26030400991911b1a023403c8143039e01fc6bd864b0c9200543228dd509963df46c186b3000a00ac0278ddb09d20422001c04100d601446ec85831baa00046668db71a26004c0e383750716050c001864b1e961a8400b8dc7004a18fc2678ddd1ebe05fc6bd400180d600b40288db7008202dc68980010a5237642c181c71baa050c38840019a2602dc6ab807706e635ec0778019039601fc6c6864b0c9200047a58ddb02fe467c6ee8d8303c601ec07f8dd5027e13a40428dac80d7010468980a701563334018811280bf01ac0414041808236246d8805f052e003202fc17b1b75011601289668083014402081c1008a072c10e404580a201046bc8d0f1b9607640228cc700be353c0448ec500a201046bc81d9008a331c687805f1a9e02246e584c5038219b433a800d0aee37342be8dc91efa35fc015812b232e08cc15f82dd1b7502260a0815b1afe3df46e4405f810e0284060404580a201040ec8dcb1a1e35e400c81c10af6011406380b71a9e01dc8d38051008235e42628d0f0032070408b404580a201040ec8dcb030a37242be85771b99010603081c9039a36540228dcb00460604020404d805a031a022c679010501062c38584806b066c247401d842205940fd400d801a00d47c4801c806b0114047826b034100765d5801d011e00d40b38253037100d65d58a37011e0114135813b004607bc00e821315860ae42388b5c803b003400e8123175500760068453006a0074022813b0046002c098804100be02ec21883ab00a2033404780f9027241dc30586dd02421aac7eb804d0a0e031202fc035001a0074005906701822eac08d85e301f10076006800b08a6011409d80350112007401180bd0116419c2f180d71755015602f8055001d01160308a9f01a20464052800b027201140068a9f014a09fc2f1816d03e9011654f80d1008a2eac05a800d03aa00247608ba521b62ea2068c03500c22a7c0a1823503b102d601a80b503ca2eaa05ac00d015e041407180d10b7e02d405240e3806a01ac0308143001a02bc07c827f031e04bc1058ba881af08ac0cf40d1806a01ac0308143001600340578105047a0c2c08a82390242003a04bc3c700a1011601a8097001900d601a8a9f011e06841358209146e06945d8403581a206540478051006a2eac77b86dd1fae1b647a283d3001a029413f85e302ce034c7cc80f7015e01141548f57026103460478051006a2eac77b86d91e8a28dc09480f0814b02245c640358112003401a8b8c811300340d08f89014901160068105037211fc04790770dba3f5c22380d101c61bbc18580450b7e3d9c08a400d834208fc0068241102a205c5d5808f01ae014453188070906310410f8c3907962d8c624812901121a5c32886fb0cd636cc39581fe848308fc5d5800d011e035c028820f16461a6451440d780c22ebc06b81e500a2023c13785d5066a3fa452c86cd0a8612cc52e8a5b03ae3d22006c08f047e2eac62a8a6501a6037c006805104de087c62186d716c908fe047823f18aa299413786c51f5d08fe0478baf135e28da0ffc1ff0ac60aec31087cd0c1e2c8c6de858d0b16176c25d84990a1907960cd81e4811f2614047804b1755023e4c2823f1e021b647a281a1011e28dc65e80f0847f032c5d4423b8b5e031a07cc47f01f2068211cc267023208d679e80e8845711fc07cc0a51719025e795809700a202540bd85751b82273c419409788b2075c247408f946e002c047805301c1023e064800b0196003c04781d5043602cc1c6816909b207f2047c0cb00962eac04b81a1014a08ac6018bd31e2a311c22284870db21b6c3728f450d3a2d7415c808f0d0a03e461e8abb010e0cb40ef422b80962eac37785bf014a2e3478a809a814b02940658a3717562ea488f8bb0814b02944c2406780ce3c82110c43908960796054848e814b02945d540d784423d24247838b070e066c0f2802503f9029602880f103fe029406b8a488453006c90b81fa844b08441d2409f813e100a0f8c09f0801026604f8098818f027c0f84083818e020a060c0c10105030e061808282d305a4041416582ca020a081c103010501ae035808280af015c041406980d2020a110c3f10105075e1f28082817702ec04140bd817a020a02fc05f0105050e0eb808280ab015404140938126020a029c053010502de05b808280e70a24039408d811a36da06bc2b501ad039e07381e080f7050c03d409b80c2026a10cc061043100d60308034843f018411d421b83aa0e2a101c1d50c2d02ce03080b283ab01840ea41db80c2076a0fec32f0635006e1b1801a83f70d7400d41eb87be006a0dbc351003506461a9801a82ef0c4400d416987da006a0b2c3e10035055e1a3801a80d701ac00d406580ca006a0a5c34f0035015e02b801a80b7016c00d406380c6006a092c45100350486194801a820b117400d40c588960312076c00b02ad0366005819081730184115409d813a05940ad86e8815f149400d40a980360fdc0414035801600d2038c3f50035019e033808280bb0fa400d40399a7a1bb46b6400980420184082802709ba3d4c0048677024200e42e5822b017208b4182805d02d2048419384f701da190c091817708a222bc8b580a280bb))) (q (q (ReplayFast.packedGroup 6 0x74c10b85fb18ae1b0201dc0030012001400e802d08ea1014006861101d203940de821700de0274024803783ae0102016c1af01ca05aa00ec11f0006002404b80df000a13b48c486db0d7e11cc006809b220216fc206816a8013003400482c902c100267c48009023d004600180bf0376004436085fb003900467d5808f02f1002600180df1f12025c0c3400580060184002806b002200247604011805a0014008919d02f6025406a401180060014016800d00223c140308f49000e03fc3098207009205ec04a8cef19720de467a4011800601ac0088024805b001400580211d820034098802d004a02b40b0402d806e17449238160800b000c0058131000a015c037806c800b000c0058131001a05ec04a8027000a0eac008802503ca075c016816301ca04b2008c003012a037c239824b03da02040b140059e920044113800501163b7a013c0611d82114c2e580b9000e0302001c03f0076000c03e80271f1201fa013c003007601f4025805b04de009c0f2800d010a0144027c6110189000e01d8059009e012c0018f8900f5000e025806100ee01742ea8027014e003402f86e70286021c00180550145016601d800d009e0abc01380df04423e240738c1a807700ec03c80590107038c0784079817a020c0658078817b101c006805901ee00ea00ec1050039015605e8054818304c45bb80c081ff10548f980170249030e0b2813c808f005c023406d808202f40a2805580aa008a021c1510085011e00a800704220622021c06d1361009e01380430186016c02e800d0c2202a402340c38096013a021c0430019014615880c30109010e02c80ad0075009e013803500b2013c014800c804f3e24021401f804e014200bc017003e014200cc051002e006200ac051002e005207ec0170451008600b802081f3005c0d640f7802e06c2073c01701cd03d600b810e81df06ac02840eb802e274a074c22300a100f601e805081c7252402840dd802e170206bc0171351034600b8396819f210c02840cd82be0142063c01703ed031622480508187005c59240bf823a014205ac6a900a102ce24d8050800b001402840ad8b8e0142055cb0100a102a67a38050814f1ad402840a5989e0142050c32300a1027e27e8050813b483402840999c9e0142048c0171829023e73d8050811b44d4028408b9e9a0142044c56300a1021600b8a7e8107005c5e9407f802e29f203ec01714f101ee00b89dc80f3005c4c54077802e1d72038c3b100a101be1e1805080d70f2c02840638a0e014202fc0171295017600b89de80b7005c49c4059802e28f2027c01717a9011e00b89748087010c00b8bd880870144107804700a2005c0214047802e1a645ed404380862c8c5ed4045806a0102021c017145900fe00b81e0806b014400b83ab07a60f441e5803517a900ee00b8bda807305ec6b6403180be008a012c02502dd00b628081bd00ea074a012c01703ba01d40a7401f8af6027a00cc57b235900562bd81f080230cb404983a480130104003c007008a01740cc80091e7a03a4022800700ba01c410380a902ae0644063919d005a497a003c045000e05dc00c8198800f006430c801f0012006426c81730022005402281570a76005c0f8831d0752001c089401f801200640234011808a07ac05f857b0032007c00a81b70322002418e81d9000e00442ce81e70b5e026402c80251fde19cc36981a7006212fc28584e11ddd00c625d850b09ae137c09b8e42804b356c66c80a11a41006601883830032011401281eb002a06dc0c8814b0012497c01d80cb009e044c0638b77031a07cc2fc828e8063011401281eb070600540ab81910146497c063802d801604c40ef8030803300641c1925e8033006400a8045032202540bd8038803300b4022802503d6005406381cb032236dc0db81570296002401d818d02f6044c00c8b770b7603f4117403b8076041c098402d80120872012c045032200541c181f10b4e168c0db80091f9a026401d804e803f005402281b70322002409d8025002a01140db81570322052c004801f001201140c881b700fa04ec0ab814b00850096207823b0139007e09d80c70b5e010c0884015808a05940b48103036e055c0c8814b004a18fc016801f0286005200fc043007e439c38c801f1b5a07cc0a6403f826604d401f84f301b208c4067404384921eca016c009008a06440db804f028600940b48157029600b4048804324be032c005810d032603f409c824504b5010e0228169033100b602281690c7e18640048045032206dc02780bb028600940b481570396497c065800b001e010c06e822d134a2a74037810d01ea00b411b404f8316008a022c04f09aa0e0c02240599a8635bc0508cfe809f005c012819712cd011e0ce8172806303d44d280d4805b394c0068299052e3a62004c0170011006600c800c8057244c08f401980322bc2013c20101e1006614b82951ca1005e10d8019002e009c015802d02ee033a016c01701d602ca015c0b30032136c00b80270056054422a81fc8057002c00c80170cee012c05980eb01c202fc101802b00b100660ea838d0166104c01280cf0166086400c80eb0296080c0c8805d00c2079c005810101e600ae2fe817c803302cc0758169017e031a00bc1d50719005675d80a28027018c02d800e800b15840e240018082) (ReplayFast.packedGroup 5 0x3d1401f8027000a00340208009172a00640084027804e00b423080230dca1a74037825d00161b64059800d001205ec03980ed005e2e7a013c0010046002c01086df0dfe1b647a2800502ca01a4070855f004d00b600080230db23d14016800502c900b6065805917d5005601c802d24fe00f40238171011605ec76f822700ae00d400a8ed680af018423080211d0e050c12b87b30f6a38fa023c03d170a2de40658b7b00fe003201ec0f117e60034044800101960eac049808f02ca1c8c39386bf0dfe002c064803d00ba052407c806701e900b6030803901a225ec016800d008e278c000800713ea05ec76089e9012601840448001000e0eac010816500be015c4a881431cfd011e01c897b005a011c0358425084e01ec4fa405f80c600f437d87031f561abc311842300f900e623f804b00be079410b80790c520ddc8ce806d0071017e7c4847f00be012c06b897f010a0034049c61101510216025800d010a024c4f2407980be035c03c89e48127075c0004005997a0012048c215000900a60148004810f3cec0024003800606fc00240858a02000a040c919000901fe05f800280fb02d4001407b800a124400140798156001203bcfc5000901d6752800480e33844002406f814a0012036d1bb000901ae050800280d3027c001405f80ea000a02ec5fb0005016e37e800480b3436c0014057861a000a02ac47300050146137800480930984002404780e2000a021c06f000500fe04b800280630ab4002402d85720012010c0b10009006e17880048003008400d8001008a108406140018042011406180450002006c01680610c32050c2cb401b80420844018801b028e05440928154806300b402280b7044900860108002805b000c02280210061009e0499278804b005c0578046804703bc0014005800a0562010c06f0081004606d80c902a201a407980430016032c00780230242092407e80bb2445002600182c1220a03ba002c0050306032c001800d001201ac0088021222a1b647d5808f015a058a010c04b023d0046025800d036602b40b5400980060034004804b019603240058149001e014c0fc8011036611cc04b81ed007606bc0e88f1302a617dc05c40118012012c01080250012012c065800b0192003c029802102de0034016809100210086001800d012e445407886d91f56023a004c003001a184400281e9040a057400481a308e6025c0f681a90076070c01081b5222a436c36c816501f500867608021004d00ee001847306ce0262004c47f001100b60ed85c90c31007600b820d002900267c480c6800b000c0028009003a00340168611080a11d4074803b02ea)) (q (ReplayFast.packedGroup 4 0x1400681e51f12010c00380e5006e2fe40678be2800f000c000800503ca00340038051149207e4027400780023e24523400582f6001404a8dc2800b000c0008629001a007c00380d3000a016a003c001000e18a4075800100060034314801f010e291a002c003000a01440408bf9012603c2003c47f0003001c00680091486000463b400997e6001e0018023088e1b747eb8075000600fc0038001134a3ebc0488021144d001e0018005000201240158a3501062e7a000c00d00160024000800317be033c5f9400180c2000c007800d001601dc33186bf001200040088007002601740048be680273b0406e400b94860026001800b007e0034014800f00b20044004400b8026000c01f800d0052002c0308003007e00340148ec1000e00040044013800600fc00680291481003e0308045002e007c0bd80951b86364c1138127009a007413f80250066042c032800e800b037c001c003125e000c002401182ca0002002c04b000a290a005ca4900e2291a004ca49007628fa002c00d000a012c01f8041002e054402a808d0dca1a7400f80c90016004c07880d90062097400d4005807e032c00580c901c2014c07880211482016483c8151024203f4185811502ca13e40668a3e800703c400a803900461b6400180b3132d000e01180030db2) (ReplayFast.packedGroup 0 0x10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24210 : (runProg 6 (evenMask 217) (s24210,get4 s24210 0) p24210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h64 h70 h78 h80 h87 h90 h94 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u77 := (R (R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 Z2321 77) 109)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u79 := (R u109 (R u78 (R u77 Z648 77) 78) 109)
  have u69 := (R u109 (R u78 (R u77 Z653 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have good : Claims4 f s24210 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4496,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1211,(R (R Z5197 u79 79) u93 93),Z1211,Z1211⟩,⟨Z2099,(R Z5656 u93 93),Z2099,Z2099⟩,⟨Z3098,Z7445,Z3098,Z3098⟩⟩,⟨⟨(R Z269 u14 14),(R Z4769 u79 79),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1449,(R Z5295 u79 79),Z1449,Z1449⟩,⟨Z2446,(R Z5815 u127 127),Z2446,Z2446⟩,⟨Z3524,Z7661,Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4870,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R Z5436 u26 26) u90 90),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2642,(R (R (R Z6885 u16 16) u70 70) u80 80),Z2642,Z2642⟩,Z3830⟩,⟨⟨Z1031,(R (R Z4978 u87 87) u127 127),Z1031,Z1031⟩,⟨Z1969,(R Z5577 u87 87),Z1969,Z1969⟩,⟨Z2847,(R (R Z7316 u16 16) u80 80),Z2847,Z2847⟩,(R (R Z4212 u79 79) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4560,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1246,(R Z5219 u79 79),Z1246,Z1246⟩,⟨(R u43 Z2219 43),(R Z5701 u127 127),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R Z3235 u64 64),Z7479,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z354,Z4792,Z354,Z354⟩,⟨Z1521,(R (R Z5342 u26 26) u90 90),Z1521,Z1521⟩,⟨(R u113 Z2509 113),Z5863,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3635,(R Z7733 u94 94),Z3635,Z3635⟩⟩,⟨⟨(R Z933 u90 90),(R Z4897 u127 127),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u43 Z1789 43),Z5477,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2672,(R (R Z6945 u64 64) u70 70),Z2672,Z2672⟩,Z3881⟩,⟨⟨Z1096,Z4997,Z1096,Z1096⟩,⟨Z2032,(R (R (R Z5598 u26 26) u90 90) u93 93),Z2032,Z2032⟩,⟨Z2879,(R (R (R Z7353 u16 16) u80 80) u94 94),Z2879,Z2879⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4636,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,(R (R (R Z5241 u26 26) u79 79) u90 90),Z1390,Z1390⟩,⟨(R u43 Z2246 43),(R Z5735 u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3337,(R Z7560 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4815 u87 87) u93 93),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1584,(R (R Z5372 u93 93) u127 127),Z1584,Z1584⟩,⟨(R u49 Z2527 49),(R (R Z6769 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3707,(R Z7772 u94 94),Z3707,Z3707⟩⟩,⟨⟨Z992,(R Z4934 u79 79),Z992,Z992⟩,⟨Z1859,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1859,Z1859⟩,⟨Z2746,(R Z7027 u70 70),Z2746,Z2746⟩,Z4032⟩,⟨⟨Z1112,Z5015,Z1112,Z1112⟩,⟨Z2060,(R (R (R Z5616 u26 26) u90 90) u127 127),Z2060,Z2060⟩,⟨Z2960,(R (R Z7374 u16 16) u80 80),Z2960,Z2960⟩,(R Z4376 u87 87)⟩⟩,⟨⟨⟨Z180,(R Z4734 u79 79),Z180,Z180⟩,⟨Z1419,(R (R Z5264 u79 79) u93 93),Z1419,Z1419⟩,⟨(R u107 Z2278 107),(R Z5767 u127 127),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3460,Z7607,Z3460,Z3460⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R (R Z4835 u26 26) u90 90),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1626,Z5404,Z1626,Z1626⟩,⟨(R u49 Z2576 49),(R Z6805 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3762,(R Z7817 u64 64),Z3762,Z3762⟩⟩,⟨⟨Z1008,Z4957,Z1008,Z1008⟩,⟨Z1887,(R (R Z5538 u87 87) u93 93),Z1887,Z1887⟩,⟨Z2795,Z7097,Z2795,Z2795⟩,Z4102⟩,⟨⟨Z1159,Z5036,Z1159,Z1159⟩,⟨Z2082,(R (R Z5634 u26 26) u90 90),Z2082,Z2082⟩,⟨(R u107 Z3033 107),Z7401,(R u107 Z3033 107),(R u107 Z3033 107)⟩,(R (R Z4442 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4514 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1218,(R Z5203 u79 79),Z1218,Z1218⟩,⟨Z2176,(R (R Z5662 u93 93) u127 127),Z2176,Z2176⟩,⟨Z3102,Z7451,Z3102,Z3102⟩⟩,⟨⟨Z308,(R (R Z4773 u79 79) u93 93),Z308,Z308⟩,⟨Z1459,(R Z5303 u79 79),Z1459,Z1459⟩,⟨(R (R Z2459 u16 16) u64 64),Z5832,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3578,Z7665,Z3578,Z3578⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4875 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5440 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2648,(R (R (R Z6922 u16 16) u70 70) u80 80),Z2648,Z2648⟩,Z3854⟩,⟨⟨Z1036,(R (R Z4982 u26 26) u90 90),Z1036,Z1036⟩,⟨(R (R Z1992 u70 70) u101 101),(R (R Z5583 u87 87) u127 127),(R (R Z1992 u70 70) u101 101),(R (R Z1992 u70 70) u101 101)⟩,⟨Z2859,(R (R Z7326 u16 16) u80 80),Z2859,Z2859⟩,(R Z4224 u79 79)⟩⟩,⟨⟨⟨Z88,(R Z4588 u127 127),Z88,Z88⟩,⟨(R Z1252 u87 87),(R (R (R Z5224 u79 79) u87 87) u93 93),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2225 43),(R Z5711 u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z3302 126),Z7489,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z365,(R Z4798 u127 127),Z365,Z365⟩,⟨Z1572,(R (R Z5346 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u113 Z2513 113),(R (R Z6245 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3653,(R (R Z7740 u64 64) u94 94),Z3653,Z3653⟩⟩,⟨⟨Z959,(R Z4921 u79 79),Z959,Z959⟩,⟨(R u107 Z1819 107),Z5490,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2676,(R Z6967 u70 70),Z2676,Z2676⟩,Z3885⟩,⟨⟨Z1100,(R Z5002 u93 93),Z1100,Z1100⟩,⟨(R (R Z2048 u101 101) u111 111),(R (R (R Z5602 u26 26) u90 90) u93 93),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨Z2883,(R (R Z7358 u16 16) u80 80),Z2883,Z2883⟩,(R (R Z4320 u26 26) u90 90)⟩⟩,⟨⟨⟨Z159,Z4656,Z159,Z159⟩,⟨Z1394,(R (R (R (R Z5246 u26 26) u79 79) u90 90) u127 127),Z1394,Z1394⟩,⟨(R u43 Z2250 43),(R (R Z5742 u93 93) u127 127),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3372,Z7574,Z3372,Z3372⟩⟩,⟨⟨(R u78 (R u74 Z496 74) 78),(R Z4821 u87 87),(R u78 (R u74 Z496 74) 78),(R u78 (R u74 Z496 74) 78)⟩,⟨Z1588,Z5385,Z1588,Z1588⟩,⟨(R u49 Z2532 49),(R (R Z6774 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3718,(R Z7787 u94 94),Z3718,Z3718⟩⟩,⟨⟨Z996,Z4943,Z996,Z996⟩,⟨Z1867,(R (R (R Z5516 u26 26) u87 87) u90 90),Z1867,Z1867⟩,⟨(R u126 Z2762 126),(R (R Z7057 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩,(R Z4048 u127 127)⟩,⟨⟨Z1122,(R Z5020 u127 127),Z1122,Z1122⟩,⟨Z2064,(R (R Z5620 u26 26) u90 90),Z2064,Z2064⟩,⟨(R u126 Z2983 126),(R (R Z7383 u16 16) u80 80),(R u126 Z2983 126),(R u126 Z2983 126)⟩,(R Z4412 u87 87)⟩⟩,⟨⟨⟨Z185,(R (R Z4738 u26 26) u90 90),Z185,Z185⟩,⟨Z1423,(R Z5271 u79 79),Z1423,Z1423⟩,⟨(R u45 Z2306 45),Z5774,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3465,Z7624,Z3465,Z3465⟩⟩,⟨⟨(R Z590 u16 16),Z4844,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1646 u16 16),Z5412,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2602 113),Z6843,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3794,(R Z7841 u64 64),Z3794,Z3794⟩⟩,⟨⟨Z1017,Z4962,Z1017,Z1017⟩,⟨(R u45 Z1898 45),(R Z5548 u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2808,(R Z7117 u64 64),Z2808,Z2808⟩,Z4112⟩,⟨⟨Z1167,Z5042,Z1167,Z1167⟩,⟨Z2086,(R (R Z5639 u26 26) u90 90),Z2086,Z2086⟩,⟨(R Z3047 u127 127),Z7412,(R Z3047 u127 127),(R Z3047 u127 127)⟩,(R (R Z4450 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4536 u93 93),Z35,Z35⟩,⟨Z1238,(R (R Z5208 u79 79) u87 87),Z1238,Z1238⟩,⟨(R u74 Z2196 74),Z5684,(R u74 Z2196 74),(R u74 Z2196 74)⟩,⟨(R u45 Z3121 45),(R Z7457 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z323,(R Z4779 u79 79),Z323,Z323⟩,⟨(R Z1463 u90 90),(R (R Z5311 u79 79) u127 127),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),(R Z5842 u127 127),(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩,⟨Z3601,(R Z7681 u64 64),Z3601,Z3601⟩⟩,⟨⟨(R Z905 u26 26),(R Z4882 u127 127),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1768,Z5451,Z1768,Z1768⟩,⟨Z2661,(R (R (R Z6928 u16 16) u70 70) u80 80),Z2661,Z2661⟩,Z3861⟩,⟨⟨Z1041,(R (R Z4986 u26 26) u90 90),Z1041,Z1041⟩,⟨Z1996,(R (R Z5589 u26 26) u90 90),Z1996,Z1996⟩,⟨Z2867,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2867,Z2867⟩,(R Z4240 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4604,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R Z5231 u79 79) u87 87),(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93)⟩,⟨(R u107 Z2238 107),(R Z5722 u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3306 126),(R Z7503 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z377 u16 16),Z4804,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1576,(R (R (R Z5351 u26 26) u90 90) u127 127),Z1576,Z1576⟩,⟨(R u113 Z2517 113),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3672,Z7749,Z3672,Z3672⟩⟩,⟨⟨Z971,(R Z4925 u79 79),Z971,Z971⟩,⟨Z1843,(R Z5498 u127 127),Z1843,Z1843⟩,⟨Z2680,(R (R Z6981 u64 64) u70 70),Z2680,Z2680⟩,(R Z3984 u79 79)⟩,⟨⟨Z1104,(R Z5006 u93 93),Z1104,Z1104⟩,⟨Z2052,(R (R (R (R Z5607 u26 26) u90 90) u93 93) u127 127),Z2052,Z2052⟩,⟨Z2888,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2888,Z2888⟩,Z4340⟩⟩,⟨⟨⟨Z165,(R Z4692 u127 127),Z165,Z165⟩,⟨Z1407,(R Z5255 u79 79),Z1407,Z1407⟩,⟨(R u107 Z2270 107),(R Z5747 u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3392,(R Z7587 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z512,(R (R (R Z4827 u26 26) u90 90) u93 93),Z512,Z512⟩,⟨Z1592,Z5390,Z1592,Z1592⟩,⟨(R u113 Z2552 113),Z6781,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3724,Z7800,Z3724,Z3724⟩⟩,⟨⟨Z1000,Z4947,Z1000,Z1000⟩,⟨Z1875,(R (R Z5521 u87 87) u93 93),Z1875,Z1875⟩,⟨(R u126 Z2774 126),(R (R Z7063 u16 16) u80 80),(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z4064⟩,⟨⟨(R (R Z1142 u70 70) u94 94),Z5025,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2068,(R (R Z5625 u26 26) u90 90),Z2068,Z2068⟩,⟨Z2999,(R (R Z7388 u16 16) u80 80),Z2999,Z2999⟩,(R (R (R Z4426 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨Z190,Z4742,Z190,Z190⟩,⟨Z1433,(R Z5279 u79 79),Z1433,Z1433⟩,⟨(R u45 Z2330 45),Z5792,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3495,Z7646,Z3495,Z3495⟩⟩,⟨⟨(R u74 Z607 74),(R Z4851 u93 93),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5420 u87 87) u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),Z6857,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3813⟩,⟨⟨Z1023,(R (R Z4968 u87 87) u93 93),Z1023,Z1023⟩,⟨Z1955,(R Z5556 u87 87),Z1955,Z1955⟩,⟨(R Z2834 u127 127),(R (R Z7294 u16 16) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩,(R Z4120 u127 127)⟩,⟨⟨Z1202,Z5047,Z1202,Z1202⟩,⟨Z2090,(R (R Z5644 u26 26) u90 90),Z2090,Z2090⟩,⟨(R Z3075 u64 64),(R Z7422 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (R Z4456 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4544 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1242,(R Z5213 u79 79),Z1242,Z1242⟩,⟨(R u43 Z2213 43),Z5693,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z7465,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R Z349 u69 69) u87 87),(R (R Z4786 u26 26) u90 90),(R (R Z349 u69 69) u87 87),(R (R Z349 u69 69) u87 87)⟩,⟨Z1471,(R Z5333 u87 87),Z1471,Z1471⟩,⟨(R u49 Z2505 49),(R Z5856 u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3616,Z7689,Z3616,Z3616⟩⟩,⟨⟨Z921,Z4890,Z921,Z921⟩,⟨Z1780,(R Z5461 u93 93),Z1780,Z1780⟩,⟨Z2665,(R Z6935 u70 70),Z2665,Z2665⟩,Z3866⟩,⟨⟨(R (R (R Z1089 u69 69) u87 87) u93 93),(R Z4991 u93 93),(R (R (R Z1089 u69 69) u87 87) u93 93),(R (R (R Z1089 u69 69) u87 87) u93 93)⟩,⟨Z2018,(R (R Z5593 u26 26) u90 90),Z2018,Z2018⟩,⟨Z2874,(R (R Z7339 u16 16) u80 80),Z2874,Z2874⟩,(R (R Z4264 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4624,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1383,(R (R (R Z5237 u26 26) u79 79) u90 90),Z1383,Z1383⟩,⟨Z2242,(R Z5729 u93 93),Z2242,Z2242⟩,⟨Z3310,(R Z7534 u94 94),Z3310,Z3310⟩⟩,⟨⟨Z386,Z4810,Z386,Z386⟩,⟨Z1580,(R Z5365 u93 93),Z1580,Z1580⟩,⟨(R u113 Z2521 113),(R Z6723 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3682,Z7760,Z3682,Z3682⟩⟩,⟨⟨(R Z988 u87 87),(R Z4929 u79 79),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1850,(R Z5507 u127 127),Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R (R Z7005 u70 70) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4004⟩,⟨⟨Z1108,(R (R Z5011 u93 93) u127 127),Z1108,Z1108⟩,⟨Z2056,(R (R Z5611 u26 26) u90 90),Z2056,Z2056⟩,⟨(R u113 Z2928 113),(R (R Z7370 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4360⟩⟩,⟨⟨⟨Z175,(R Z4708 u127 127),Z175,Z175⟩,⟨Z1411,(R (R Z5260 u79 79) u93 93),Z1411,Z1411⟩,⟨(R u107 Z2274 107),Z5761,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3434,(R Z7596 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4831 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127),Z5394,(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2556 113),(R Z6792 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3758,(R Z7807 u64 64),Z3758,Z3758⟩⟩,⟨⟨Z1004,(R Z4952 u87 87),Z1004,Z1004⟩,⟨Z1882,(R (R Z5532 u87 87) u93 93),Z1882,Z1882⟩,⟨Z2779,Z7069,Z2779,Z2779⟩,Z4084⟩,⟨⟨(R (R Z1147 u70 70) u94 94),Z5031,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2078,(R (R Z5629 u26 26) u90 90),Z2078,Z2078⟩,⟨(R u43 Z3009 43),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R (R Z4434 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4747,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1445,(R Z5287 u79 79),Z1445,Z1445⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5803,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3503,(R Z7652 u94 94),Z3503,Z3503⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4856 u93 93),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1669,(R (R Z5431 u26 26) u90 90),Z1669,Z1669⟩,⟨Z2628,(R Z6862 u64 64),Z2628,Z2628⟩,Z3825⟩,⟨⟨Z1027,(R Z4973 u87 87),Z1027,Z1027⟩,⟨Z1962,(R Z5567 u87 87),Z1962,Z1962⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7301 u16 16) u80 80),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩,(R (R (R Z4202 u26 26) u79 79) u90 90)⟩,⟨⟨Z1206,(R Z5053 u127 127),Z1206,Z1206⟩,⟨Z2094,(R (R (R Z5651 u26 26) u90 90) u127 127),Z2094,Z2094⟩,⟨Z3085,Z7429,Z3085,Z3085⟩,(R (R (R Z4468 u26 26) u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4504,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1212,(R Z5199 u79 79),Z1212,Z1212⟩,⟨Z2101,(R Z5657 u93 93),Z2101,Z2101⟩,⟨Z3099,Z7447,Z3099,Z3099⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4770 u79 79) u87 87),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1456,(R Z5298 u79 79),Z1456,Z1456⟩,⟨(R Z2456 u64 64),Z5828,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3540,Z7662,Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4871,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R Z5437 u26 26) u90 90),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2645,(R (R (R Z6917 u16 16) u70 70) u80 80),Z2645,Z2645⟩,Z3831⟩,⟨⟨Z1033,(R (R Z4979 u26 26) u90 90),Z1033,Z1033⟩,⟨Z1981,(R Z5578 u87 87),Z1981,Z1981⟩,⟨Z2852,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2852,Z2852⟩,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4568,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1247,(R (R Z5221 u79 79) u127 127),Z1247,Z1247⟩,⟨(R u43 Z2222 43),Z5702,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3236 u64 64),(R Z7482 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z356,Z4793,Z356,Z356⟩,⟨(R (R Z1543 u14 14) u62 62),(R (R Z5343 u26 26) u90 90),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u113 Z2510 113),(R Z5865 u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3644,(R Z7735 u94 94),Z3644,Z3644⟩⟩,⟨⟨(R Z934 u90 90),Z4898,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1807,Z5478,Z1807,Z1807⟩,⟨Z2673,(R Z6959 u70 70),Z2673,Z2673⟩,Z3882⟩,⟨⟨Z1097,Z4998,Z1097,Z1097⟩,⟨(R (R Z2043 u101 101) u111 111),(R (R (R Z5599 u26 26) u90 90) u93 93),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨Z2880,(R (R Z7354 u16 16) u80 80),Z2880,Z2880⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨Z139,Z4640,Z139,Z139⟩,⟨Z1391,(R (R (R Z5242 u26 26) u79 79) u90 90),Z1391,Z1391⟩,⟨(R u43 Z2247 43),(R (R Z5737 u93 93) u127 127),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3339,(R Z7565 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4817 u87 87),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1585,Z5382,Z1585,Z1585⟩,⟨(R u49 Z2528 49),(R (R Z6771 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3708,(R Z7774 u94 94),Z3708,Z3708⟩⟩,⟨⟨Z993,(R (R Z4936 u79 79) u127 127),Z993,Z993⟩,⟨Z1862,(R (R (R Z5513 u26 26) u87 87) u90 90),Z1862,Z1862⟩,⟨Z2750,(R (R Z7030 u64 64) u70 70),Z2750,Z2750⟩,Z4036⟩,⟨⟨Z1113,Z5016,Z1113,Z1113⟩,⟨Z2061,(R (R Z5617 u26 26) u90 90),Z2061,Z2061⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R (R Z7376 u16 16) u64 64) u80 80),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩,(R Z4402 u87 87)⟩⟩,⟨⟨⟨Z182,Z4735,Z182,Z182⟩,⟨Z1420,(R (R Z5265 u79 79) u93 93),Z1420,Z1420⟩,⟨(R u45 Z2298 45),Z5768,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3462,Z7609,Z3462,Z3462⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R (R Z4837 u26 26) u90 90) u127 127),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨Z1627,(R Z5407 u127 127),Z1627,Z1627⟩,⟨(R u49 Z2578 49),Z6819,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3763,(R Z7822 u64 64),Z3763,Z3763⟩⟩,⟨⟨Z1009,Z4958,Z1009,Z1009⟩,⟨Z1888,(R (R Z5539 u87 87) u93 93),Z1888,Z1888⟩,⟨Z2796,Z7099,Z2796,Z2796⟩,Z4104⟩,⟨⟨Z1160,Z5037,Z1160,Z1160⟩,⟨Z2083,(R (R Z5635 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u107 Z3035 107),Z7406,(R u107 Z3035 107),(R u107 Z3035 107)⟩,(R (R Z4444 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4516 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1219,(R Z5204 u79 79),Z1219,Z1219⟩,⟨(R Z2177 u10 10),Z5677,(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨Z3103,(R Z7452 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z309,(R Z4775 u79 79),Z309,Z309⟩,⟨(R Z1460 u90 90),(R Z5304 u79 79),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5834 u127 127),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3583,(R Z7672 u64 64),Z3583,Z3583⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4878,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1731,(R (R (R Z5442 u26 26) u90 90) u127 127),Z1731,Z1731⟩,⟨Z2651,(R (R (R (R Z6923 u16 16) u70 70) u80 80) u94 94),Z2651,Z2651⟩,Z3858⟩,⟨⟨Z1038,(R (R Z4983 u26 26) u90 90),Z1038,Z1038⟩,⟨(R (R (R Z1993 u70 70) u101 101) u110 110),(R (R Z5585 u87 87) u127 127),(R (R (R Z1993 u70 70) u101 101) u110 110),(R (R (R Z1993 u70 70) u101 101) u110 110)⟩,⟨(R Z2864 u64 64),(R (R Z7328 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R Z4232 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4592,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1267,(R (R Z5225 u79 79) u87 87),Z1267,Z1267⟩,⟨(R u107 Z2228 107),(R Z5712 u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3303 126),Z7493,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z366,(R Z4799 u87 87),Z366,Z366⟩,⟨Z1573,(R (R Z5347 u26 26) u90 90),Z1573,Z1573⟩,⟨(R u113 Z2514 113),(R (R Z6247 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3654,Z7743,Z3654,Z3654⟩⟩,⟨⟨Z960,(R Z4922 u79 79),Z960,Z960⟩,⟨(R u107 Z1827 107),Z5491,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2677,(R (R Z6970 u64 64) u70 70),Z2677,Z2677⟩,Z3886⟩,⟨⟨Z1101,(R Z5003 u93 93),Z1101,Z1101⟩,⟨Z2049,(R (R (R Z5603 u26 26) u90 90) u93 93),Z2049,Z2049⟩,⟨Z2884,(R (R Z7359 u16 16) u80 80),Z2884,Z2884⟩,Z4322⟩⟩,⟨⟨⟨Z160,Z4676,Z160,Z160⟩,⟨Z1395,(R (R Z5247 u79 79) u93 93),Z1395,Z1395⟩,⟨(R u43 Z2251 43),(R Z5743 u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3375,Z7575,Z3375,Z3375⟩⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(R Z4823 u87 87),(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨Z1589,Z5386,Z1589,Z1589⟩,⟨(R u113 Z2549 113),(R (R Z6775 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3719,(R (R Z7790 u64 64) u94 94),Z3719,Z3719⟩⟩,⟨⟨Z997,Z4944,Z997,Z997⟩,⟨Z1869,(R (R (R Z5517 u26 26) u87 87) u90 90),Z1869,Z1869⟩,⟨(R u126 Z2769 126),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩,(R Z4054 u79 79)⟩,⟨⟨Z1125,Z5021,Z1125,Z1125⟩,⟨Z2065,(R (R Z5621 u26 26) u90 90),Z2065,Z2065⟩,⟨(R u126 Z2984 126),(R (R Z7384 u16 16) u80 80),(R u126 Z2984 126),(R u126 Z2984 126)⟩,(R (R Z4420 u87 87) u127 127)⟩⟩,⟨⟨⟨Z186,Z4739,Z186,Z186⟩,⟨Z1430,(R Z5272 u79 79),Z1430,Z1430⟩,⟨(R u45 Z2307 45),Z5776,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3467,(R Z7626 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z4846,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R Z1647 u64 64),(R Z5414 u127 127),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2603 113),(R Z6847 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3800,(R Z7847 u64 64),Z3800,Z3800⟩⟩,⟨⟨Z1020,Z4963,Z1020,Z1020⟩,⟨Z1943,(R (R Z5550 u87 87) u127 127),Z1943,Z1943⟩,⟨Z2809,Z7132,Z2809,Z2809⟩,(R Z4117 u127 127)⟩,⟨⟨Z1168,Z5043,Z1168,Z1168⟩,⟨Z2087,(R (R Z5640 u26 26) u90 90),Z2087,Z2087⟩,⟨Z3052,(R Z7414 u94 94),Z3052,Z3052⟩,(R (R Z4451 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4540 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1239,(R (R (R Z5209 u26 26) u79 79) u90 90),Z1239,Z1239⟩,⟨(R u74 Z2201 74),(R Z5686 u127 127),(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨(R u126 Z3195 126),(R (R Z7460 u64 64) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z333,(R Z4780 u79 79),Z333,Z333⟩,⟨(R Z1465 u90 90),(R (R Z5314 u26 26) u90 90),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),(R Z5846 u127 127),(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩,⟨Z3604,(R Z7684 u64 64),Z3604,Z3604⟩⟩,⟨⟨Z906,Z4883,Z906,Z906⟩,⟨Z1771,(R Z5453 u127 127),Z1771,Z1771⟩,⟨Z2662,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z2662,Z2662⟩,Z3862⟩,⟨⟨Z1042,(R (R Z4987 u26 26) u90 90),Z1042,Z1042⟩,⟨Z2006,(R (R Z5590 u26 26) u90 90),Z2006,Z2006⟩,⟨Z2868,(R (R Z7335 u16 16) u80 80),Z2868,Z2868⟩,(R Z4244 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4608,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1360,(R (R Z5232 u79 79) u87 87),Z1360,Z1360⟩,⟨(R u107 Z2239 107),(R (R Z5724 u93 93) u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3307,Z7507,Z3307,Z3307⟩⟩,⟨⟨(R Z378 u16 16),Z4805,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1577,(R Z5352 u93 93),Z1577,Z1577⟩,⟨(R u113 Z2518 113),(R (R (R Z6291 u16 16) u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3675,Z7754,Z3675,Z3675⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4926 u79 79) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1844,(R Z5502 u127 127),Z1844,Z1844⟩,⟨(R u49 Z2682 49),(R (R Z6983 u70 70) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3986⟩,⟨⟨Z1105,(R Z5007 u93 93),Z1105,Z1105⟩,⟨Z2053,(R (R Z5608 u26 26) u90 90),Z2053,Z2053⟩,⟨Z2892,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2892,Z2892⟩,Z4350⟩⟩,⟨⟨⟨Z172,Z4696,Z172,Z172⟩,⟨Z1408,(R (R Z5257 u79 79) u127 127),Z1408,Z1408⟩,⟨(R u107 Z2271 107),(R (R Z5749 u93 93) u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3395,Z7589,Z3395,Z3395⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4828 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),Z5391,(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2553 113),Z6783,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3735,(R Z7802 u64 64),Z3735,Z3735⟩⟩,⟨⟨Z1001,Z4948,Z1001,Z1001⟩,⟨Z1876,(R Z5522 u87 87),Z1876,Z1876⟩,⟨(R u126 Z2775 126),(R (R Z7064 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩,(R (R Z4070 u26 26) u90 90)⟩,⟨⟨(R Z1143 u94 94),Z5026,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2069,(R (R Z5626 u26 26) u90 90),Z2069,Z2069⟩,⟨(R u43 Z3002 43),(R (R Z7389 u16 16) u80 80),(R u43 Z3002 43),(R u43 Z3002 43)⟩,(R (R (R Z4428 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨Z192,Z4743,Z192,Z192⟩,⟨(R Z1435 u26 26),(R Z5280 u79 79),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2331 45),Z5796,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3496,Z7647,Z3496,Z3496⟩⟩,⟨⟨(R Z616 u80 80),(R Z4853 u93 93),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1656,(R Z5424 u87 87),Z1656,Z1656⟩,⟨(R u113 Z2616 113),Z6858,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3818⟩,⟨⟨Z1024,(R Z4970 u87 87),Z1024,Z1024⟩,⟨Z1956,(R (R Z5558 u87 87) u127 127),Z1956,Z1956⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7295 u16 16) u80 80),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩,(R Z4190 u79 79)⟩,⟨⟨Z1203,Z5048,Z1203,Z1203⟩,⟨Z2091,(R (R (R Z5646 u26 26) u90 90) u127 127),Z2091,Z2091⟩,⟨(R Z3077 u64 64),Z7424,(R Z3077 u64 64),(R Z3077 u64 64)⟩,(R (R Z4458 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4550 u93 93) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1243,(R Z5214 u79 79),Z1243,Z1243⟩,⟨(R u43 Z2214 43),Z5695,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7466,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),(R Z4788 u93 93),(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,⟨Z1473,(R Z5335 u87 87),Z1473,Z1473⟩,⟨(R u113 Z2506 113),Z5857,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3618,Z7691,Z3618,Z3618⟩⟩,⟨⟨(R Z930 u90 90),(R Z4893 u127 127),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1781,(R (R Z5463 u93 93) u127 127),Z1781,Z1781⟩,⟨Z2669,(R (R Z6937 u70 70) u94 94),Z2669,Z2669⟩,Z3868⟩,⟨⟨(R (R Z1091 u69 69) u87 87),Z4993,(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,⟨Z2020,(R (R Z5594 u26 26) u90 90),Z2020,Z2020⟩,⟨Z2875,(R (R Z7340 u16 16) u80 80),Z2875,Z2875⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4628,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1385,(R (R (R Z5238 u26 26) u79 79) u90 90),Z1385,Z1385⟩,⟨(R u43 Z2243 43),(R (R Z5731 u93 93) u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3315 u127 127),Z7539,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z389,(R Z4812 u127 127),Z389,Z389⟩,⟨Z1581,(R Z5367 u93 93),Z1581,Z1581⟩,⟨(R u49 Z2523 49),(R (R Z6732 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3683,Z7761,Z3683,Z3683⟩⟩,⟨⟨Z989,(R Z4931 u79 79),Z989,Z989⟩,⟨Z1853,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4016⟩,⟨⟨Z1109,Z5012,Z1109,Z1109⟩,⟨Z2057,(R (R Z5612 u26 26) u90 90),Z2057,Z2057⟩,⟨(R u113 Z2934 113),(R (R Z7371 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨Z176,Z4712,Z176,Z176⟩,⟨Z1412,(R (R Z5261 u79 79) u93 93),Z1412,Z1412⟩,⟨(R u107 Z2275 107),Z5762,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3436,(R Z7600 u94 94),Z3436,Z3436⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4832 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R Z5396 u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u113 Z2557 113),Z6794,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3759,Z7809,Z3759,Z3759⟩⟩,⟨⟨Z1005,(R (R Z4953 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1884,(R (R Z5533 u87 87) u93 93),Z1884,Z1884⟩,⟨(R u126 Z2780 126),(R Z7081 u64 64),(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z4088⟩,⟨⟨Z1154,Z5032,Z1154,Z1154⟩,⟨Z2079,(R (R (R Z5631 u26 26) u90 90) u127 127),Z2079,Z2079⟩,⟨(R u43 Z3016 43),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩,(R (R Z4436 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4748,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1446,(R Z5288 u79 79),Z1446,Z1446⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5806 u127 127),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3506,(R Z7656 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4858 u93 93) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R (R Z5432 u26 26) u90 90) u93 93),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2636,Z6864,Z2636,Z2636⟩,Z3826⟩,⟨⟨Z1028,(R Z4974 u87 87),Z1028,Z1028⟩,⟨Z1964,(R Z5572 u87 87),Z1964,Z1964⟩,⟨Z2840,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2840,Z2840⟩,(R (R (R Z4204 u26 26) u79 79) u90 90)⟩,⟨⟨Z1208,(R Z5055 u127 127),Z1208,Z1208⟩,⟨Z2095,(R Z5653 u93 93),Z2095,Z2095⟩,⟨Z3089,Z7430,Z3089,Z3089⟩,Z4476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4510 u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1215,(R Z5201 u79 79),Z1215,Z1215⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5658 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3100,Z7448,Z3100,Z3100⟩⟩,⟨⟨(R Z273 u14 14),(R (R (R Z4771 u26 26) u79 79) u90 90),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1457,(R Z5299 u79 79),Z1457,Z1457⟩,⟨(R Z2457 u16 16),Z5829,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3572,Z7663,Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4872,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5438 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2646,(R (R (R Z6919 u16 16) u70 70) u80 80),Z2646,Z2646⟩,Z3843⟩,⟨⟨Z1034,(R (R (R Z4980 u26 26) u90 90) u93 93),Z1034,Z1034⟩,⟨(R (R Z1990 u101 101) u110 110),(R (R Z5580 u87 87) u127 127),(R (R Z1990 u101 101) u110 110),(R (R Z1990 u101 101) u110 110)⟩,⟨Z2853,(R (R Z7320 u16 16) u80 80),Z2853,Z2853⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4572,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1249 u87 87),(R (R (R (R Z5222 u26 26) u79 79) u87 87) u90 90),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2223 43),(R Z5704 u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3237,(R Z7485 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z357,Z4795,Z357,Z357⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R Z5344 u26 26) u90 90),(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u113 Z2511 113),(R Z5867 u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3651,(R Z7737 u94 94),Z3651,Z3651⟩⟩,⟨⟨Z941,(R Z4900 u127 127),Z941,Z941⟩,⟨(R u107 Z1815 107),(R Z5480 u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2674,(R Z6960 u70 70),Z2674,Z2674⟩,Z3883⟩,⟨⟨Z1098,Z4999,Z1098,Z1098⟩,⟨(R (R Z2044 u101 101) u111 111),(R (R (R Z5600 u26 26) u90 90) u93 93),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨Z2881,(R (R Z7355 u16 16) u80 80),Z2881,Z2881⟩,(R Z4316 u87 87)⟩⟩,⟨⟨⟨Z141,(R Z4646 u127 127),Z141,Z141⟩,⟨Z1392,(R (R (R Z5243 u26 26) u79 79) u90 90),Z1392,Z1392⟩,⟨(R u43 Z2248 43),(R Z5739 u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3353,(R Z7569 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R Z404 u80 80),(R Z4818 u87 87),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1586,Z5383,Z1586,Z1586⟩,⟨(R u49 Z2529 49),(R (R Z6772 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3712,(R (R Z7775 u64 64) u94 94),Z3712,Z3712⟩⟩,⟨⟨Z994,(R (R Z4939 u26 26) u90 90),Z994,Z994⟩,⟨Z1863,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1863,Z1863⟩,⟨(R Z2756 u62 62),(R (R Z7055 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z4040⟩,⟨⟨Z1114,Z5017,Z1114,Z1114⟩,⟨Z2062,(R (R Z5618 u26 26) u90 90),Z2062,Z2062⟩,⟨(R u126 Z2973 126),(R (R Z7377 u16 16) u80 80),(R u126 Z2973 126),(R u126 Z2973 126)⟩,(R Z4404 u87 87)⟩⟩,⟨⟨⟨Z183,Z4736,Z183,Z183⟩,⟨Z1421,(R (R (R Z5267 u79 79) u93 93) u127 127),Z1421,Z1421⟩,⟨(R u45 Z2299 45),Z5769,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3463,(R Z7611 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R Z4838 u93 93),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1630,Z5408,Z1630,Z1630⟩,⟨(R u49 Z2579 49),Z6824,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3764,(R Z7826 u64 64),Z3764,Z3764⟩⟩,⟨⟨Z1014,Z4959,Z1014,Z1014⟩,⟨Z1889,(R (R (R Z5541 u87 87) u93 93) u127 127),Z1889,Z1889⟩,⟨Z2797,Z7102,Z2797,Z2797⟩,Z4106⟩,⟨⟨Z1161,Z5039,Z1161,Z1161⟩,⟨Z2084,(R (R (R Z5637 u26 26) u90 90) u127 127),Z2084,Z2084⟩,⟨(R u107 Z3041 107),(R Z7410 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩,(R (R Z4446 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4532 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1220,(R Z5205 u79 79),Z1220,Z1220⟩,⟨(R Z2178 u10 10),(R Z5679 u127 127),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨Z3104,(R Z7453 u94 94),Z3104,Z3104⟩⟩,⟨⟨Z310,(R Z4776 u79 79),Z310,Z310⟩,⟨(R Z1461 u90 90),(R (R Z5306 u79 79) u127 127),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R (R Z2482 u110 110) u111 111),(R Z5836 u127 127),(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,⟨Z3585,Z7673,Z3585,Z3585⟩⟩,⟨⟨Z883,Z4879,Z883,Z883⟩,⟨Z1742,Z5446,Z1742,Z1742⟩,⟨Z2652,(R (R (R Z6924 u16 16) u70 70) u80 80),Z2652,Z2652⟩,Z3859⟩,⟨⟨Z1039,(R (R Z4984 u26 26) u90 90),Z1039,Z1039⟩,⟨(R (R (R Z1994 u70 70) u101 101) u110 110),(R (R (R Z5587 u26 26) u90 90) u93 93),(R (R (R Z1994 u70 70) u101 101) u110 110),(R (R (R Z1994 u70 70) u101 101) u110 110)⟩,⟨(R Z2865 u64 64),(R (R (R Z7331 u16 16) u64 64) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R Z4234 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4596,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1301 u73 73) u90 90) u93 93),(R (R Z5227 u79 79) u87 87),(R (R (R Z1301 u73 73) u90 90) u93 93),(R (R (R Z1301 u73 73) u90 90) u93 93)⟩,⟨(R u107 Z2229 107),(R Z5719 u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3304 126),Z7496,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z369,(R (R Z4800 u26 26) u90 90),Z369,Z369⟩,⟨Z1574,(R (R Z5348 u26 26) u90 90),Z1574,Z1574⟩,⟨(R u113 Z2515 113),(R (R Z6261 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3656,Z7744,Z3656,Z3656⟩⟩,⟨⟨Z962,(R (R Z4923 u79 79) u87 87),Z962,Z962⟩,⟨(R u107 Z1828 107),(R Z5493 u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2678,(R (R Z6973 u70 70) u94 94),Z2678,Z2678⟩,Z3976⟩,⟨⟨Z1102,(R Z5004 u93 93),Z1102,Z1102⟩,⟨Z2050,(R (R (R Z5604 u26 26) u90 90) u93 93),Z2050,Z2050⟩,⟨Z2885,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2885,Z2885⟩,(R Z4326 u93 93)⟩⟩,⟨⟨⟨Z161,Z4680,Z161,Z161⟩,⟨Z1397,(R Z5248 u79 79),Z1397,Z1397⟩,⟨(R u43 Z2252 43),(R Z5744 u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3378,(R Z7577 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u78 (R u74 Z503 74) 78),(R (R Z4825 u87 87) u127 127),(R u78 (R u74 Z503 74) 78),(R u78 (R u74 Z503 74) 78)⟩,⟨Z1590,Z5387,Z1590,Z1590⟩,⟨(R u113 Z2550 113),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3721,(R (R Z7793 u64 64) u94 94),Z3721,Z3721⟩⟩,⟨⟨Z998,Z4945,Z998,Z998⟩,⟨Z1873,(R (R (R Z5518 u26 26) u87 87) u90 90),Z1873,Z1873⟩,⟨Z2770,(R (R Z7060 u16 16) u80 80),Z2770,Z2770⟩,(R Z4056 u79 79)⟩,⟨⟨Z1128,Z5022,Z1128,Z1128⟩,⟨Z2066,(R (R Z5622 u26 26) u90 90),Z2066,Z2066⟩,⟨(R u126 Z2989 126),(R (R Z7385 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩,(R (R Z4422 u26 26) u90 90)⟩⟩,⟨⟨⟨Z187,(R Z4740 u93 93),Z187,Z187⟩,⟨Z1431,(R Z5274 u79 79),Z1431,Z1431⟩,⟨(R u45 Z2309 45),Z5780,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3488,(R Z7629 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u74 Z594 74),(R Z4848 u127 127),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5416 u127 127),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3810,(R Z7848 u64 64),Z3810,Z3810⟩⟩,⟨⟨Z1021,(R Z4965 u127 127),Z1021,Z1021⟩,⟨Z1944,(R Z5552 u87 87),Z1944,Z1944⟩,⟨Z2813,(R Z7151 u64 64),Z2813,Z2813⟩,(R Z4118 u127 127)⟩,⟨⟨Z1172,Z5044,Z1172,Z1172⟩,⟨Z2088,(R (R (R Z5642 u26 26) u90 90) u127 127),Z2088,Z2088⟩,⟨Z3067,Z7418,Z3067,Z3067⟩,(R (R Z4452 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4541 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1240,(R Z5210 u79 79),Z1240,Z1240⟩,⟨(R (R Z2202 u105 105) u110 110),Z5690,(R (R Z2202 u105 105) u110 110),(R (R Z2202 u105 105) u110 110)⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z7463,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),(R Z4781 u79 79),(R (R (R Z347 u69 69) u79 79) u87 87),(R (R (R Z347 u69 69) u79 79) u87 87)⟩,⟨Z1467,Z5324,Z1467,Z1467⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z5851 u127 127),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3613,(R Z7686 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R Z907 u26 26),Z4884,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1778,(R Z5455 u93 93),Z1778,Z1778⟩,⟨Z2663,(R Z6933 u70 70),Z2663,Z2663⟩,Z3863⟩,⟨⟨Z1044,(R (R Z4988 u26 26) u90 90),Z1044,Z1044⟩,⟨Z2008,(R (R Z5591 u26 26) u90 90),Z2008,Z2008⟩,⟨Z2869,(R (R Z7337 u16 16) u80 80),Z2869,Z2869⟩,(R (R Z4252 u79 79) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4612,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1365,(R (R (R Z5235 u26 26) u79 79) u90 90),Z1365,Z1365⟩,⟨(R u107 Z2240 107),(R Z5727 u93 93),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3308,(R Z7522 u94 94),Z3308,Z3308⟩⟩,⟨⟨(R Z379 u16 16),Z4806,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1578,(R Z5362 u127 127),Z1578,Z1578⟩,⟨(R u113 Z2519 113),(R Z6685 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3677,Z7756,Z3677,Z3677⟩⟩,⟨⟨(R Z984 u87 87),(R Z4927 u79 79),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1847,Z5503,Z1847,Z1847⟩,⟨(R u49 Z2694 49),(R Z6996 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R (R Z3998 u26 26) u90 90)⟩,⟨⟨Z1106,(R Z5008 u93 93),Z1106,Z1106⟩,⟨Z2054,(R (R Z5609 u26 26) u90 90),Z2054,Z2054⟩,⟨(R u49 Z2902 49),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4352⟩⟩,⟨⟨⟨Z173,Z4700,Z173,Z173⟩,⟨Z1409,(R (R Z5258 u79 79) u93 93),Z1409,Z1409⟩,⟨(R u107 Z2272 107),(R (R Z5751 u93 93) u127 127),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3399,Z7591,Z3399,Z3399⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4829 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u127 127),Z5392,(R (R (R Z1620 u87 87) u93 93) u127 127),(R (R (R Z1620 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2554 113),Z6785,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3739,Z7803,Z3739,Z3739⟩⟩,⟨⟨Z1002,Z4949,Z1002,Z1002⟩,⟨Z1879,(R Z5529 u87 87),Z1879,Z1879⟩,⟨Z2776,(R (R Z7065 u16 16) u80 80),Z2776,Z2776⟩,(R (R Z4072 u26 26) u90 90)⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R Z5028 u127 127),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2076,(R (R Z5627 u26 26) u90 90),Z2076,Z2076⟩,⟨(R u43 Z3005 43),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R (R Z4430 u26 26) u90 90)⟩⟩,⟨⟨⟨Z193,Z4744,Z193,Z193⟩,⟨(R Z1436 u26 26),(R Z5281 u79 79),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u45 Z2334 45),Z5799,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3498,Z7648,Z3498,Z3498⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4854 u93 93),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1658,(R Z5426 u87 87),Z1658,Z1658⟩,⟨(R u113 Z2617 113),Z6859,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3820⟩,⟨⟨Z1025,(R Z4971 u87 87),Z1025,Z1025⟩,⟨Z1959,(R Z5561 u87 87),Z1959,Z1959⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R (R Z7298 u16 16) u80 80) u94 94),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩,(R Z4194 u79 79)⟩,⟨⟨Z1204,(R Z5050 u127 127),Z1204,Z1204⟩,⟨Z2092,(R (R Z5647 u26 26) u90 90),Z2092,Z2092⟩,⟨(R Z3078 u64 64),(R Z7425 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R (R Z4460 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4552 u93 93) u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1244,(R Z5215 u79 79),Z1244,Z1244⟩,⟨(R u43 Z2216 43),(R Z5697 u127 127),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3232 u64 64),(R Z7467 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),Z4790,(R (R (R Z352 u69 69) u79 79) u87 87),(R (R (R Z352 u69 69) u79 79) u87 87)⟩,⟨Z1477,(R (R Z5340 u26 26) u90 90),Z1477,Z1477⟩,⟨(R u113 Z2507 113),(R Z5859 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3619,(R Z7711 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R Z931 u90 90),Z4894,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1782,Z5473,Z1782,Z1782⟩,⟨Z2670,(R Z6941 u70 70),Z2670,Z2670⟩,Z3875⟩,⟨⟨(R (R (R Z1094 u69 69) u87 87) u93 93),Z4994,(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R (R Z1094 u69 69) u87 87) u93 93)⟩,⟨Z2021,(R (R Z5595 u26 26) u90 90),Z2021,Z2021⟩,⟨Z2876,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2876,Z2876⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4630,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1387,(R (R (R Z5239 u26 26) u79 79) u90 90),Z1387,Z1387⟩,⟨(R u43 Z2244 43),(R Z5732 u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3322,Z7541,Z3322,Z3322⟩⟩,⟨⟨Z398,(R (R (R Z4813 u26 26) u87 87) u90 90),Z398,Z398⟩,⟨Z1582,(R Z5369 u93 93),Z1582,Z1582⟩,⟨(R u49 Z2524 49),Z6735,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3684,(R Z7762 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z990,(R Z4932 u79 79),Z990,Z990⟩,⟨Z1856,(R (R (R (R Z5510 u26 26) u87 87) u90 90) u93 93),Z1856,Z1856⟩,⟨Z2734,(R (R Z7015 u64 64) u70 70),Z2734,Z2734⟩,Z4020⟩,⟨⟨Z1110,Z5013,Z1110,Z1110⟩,⟨Z2058,(R (R Z5613 u26 26) u90 90),Z2058,Z2058⟩,⟨(R (R Z2942 u105 105) u125 125),(R (R Z7372 u16 16) u80 80),(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩,(R (R (R Z4370 u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨Z177,(R Z4720 u127 127),Z177,Z177⟩,⟨Z1413,(R (R Z5262 u79 79) u93 93),Z1413,Z1413⟩,⟨(R u107 Z2276 107),Z5763,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3437,(R Z7601 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4833 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127),Z5400,(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2558 113),Z6796,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3760,Z7810,Z3760,Z3760⟩⟩,⟨⟨Z1006,Z4954,Z1006,Z1006⟩,⟨Z1885,(R (R Z5536 u87 87) u93 93),Z1885,Z1885⟩,⟨Z2783,Z7082,Z2783,Z2783⟩,Z4090⟩,⟨⟨Z1155,Z5033,Z1155,Z1155⟩,⟨Z2080,(R (R Z5632 u26 26) u90 90),Z2080,Z2080⟩,⟨(R u43 Z3018 43),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R (R Z4438 u26 26) u90 90)⟩⟩,⟨⟨⟨Z263,(R Z4750 u127 127),Z263,Z263⟩,⟨Z1447,(R Z5289 u79 79),Z1447,Z1447⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5811,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3510,(R (R Z7659 u64 64) u94 94),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4868,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1673 u94 94),(R (R Z5433 u26 26) u90 90),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2637,(R Z6868 u64 64),Z2637,Z2637⟩,Z3827⟩,⟨⟨Z1029,(R Z4975 u87 87),Z1029,Z1029⟩,⟨Z1965,(R Z5573 u87 87),Z1965,Z1965⟩,⟨Z2841,(R (R Z7312 u16 16) u80 80),Z2841,Z2841⟩,(R Z4206 u79 79)⟩,⟨⟨Z1209,(R (R Z5194 u79 79) u87 87),Z1209,Z1209⟩,⟨Z2096,(R Z5654 u93 93),Z2096,Z2096⟩,⟨Z3091,(R Z7433 u64 64),Z3091,Z3091⟩,Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4512 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1216,(R Z5202 u79 79),Z1216,Z1216⟩,⟨Z2155,(R Z5660 u93 93),Z2155,Z2155⟩,⟨Z3101,Z7449,Z3101,Z3101⟩⟩,⟨⟨Z300,(R Z4772 u79 79),Z300,Z300⟩,⟨Z1458,(R Z5300 u79 79),Z1458,Z1458⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5831 u127 127),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3575,Z7664,Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4873,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5439 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2647,(R (R (R Z6920 u16 16) u70 70) u80 80),Z2647,Z2647⟩,Z3849⟩,⟨⟨Z1035,(R (R Z4981 u26 26) u90 90),Z1035,Z1035⟩,⟨(R (R (R Z1991 u70 70) u101 101) u110 110),(R Z5581 u87 87),(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R (R Z1991 u70 70) u101 101) u110 110)⟩,⟨Z2856,(R (R (R Z7323 u16 16) u80 80) u94 94),Z2856,Z2856⟩,(R Z4222 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4576,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1251 u87 87),(R (R Z5223 u79 79) u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2224 43),(R Z5706 u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z3301 126),(R Z7487 u64 64),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z359,Z4796,Z359,Z359⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R Z5345 u26 26) u90 90),(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u113 Z2512 113),(R Z5870 u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3652,(R Z7739 u94 94),Z3652,Z3652⟩⟩,⟨⟨Z957,(R Z4902 u127 127),Z957,Z957⟩,⟨(R u107 Z1818 107),Z5484,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2675,(R (R Z6962 u70 70) u94 94),Z2675,Z2675⟩,Z3884⟩,⟨⟨Z1099,(R Z5001 u127 127),Z1099,Z1099⟩,⟨(R (R Z2046 u101 101) u111 111),(R (R (R Z5601 u26 26) u90 90) u93 93),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨Z2882,(R (R Z7357 u16 16) u80 80),Z2882,Z2882⟩,(R (R Z4318 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R Z4648 u127 127),Z158,Z158⟩,⟨Z1393,(R (R (R Z5244 u26 26) u79 79) u90 90),Z1393,Z1393⟩,⟨(R u43 Z2249 43),(R Z5740 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3357,Z7573,Z3357,Z3357⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4820 u87 87),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1587,Z5384,Z1587,Z1587⟩,⟨(R u49 Z2531 49),(R (R Z6773 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3716,(R (R Z7781 u64 64) u94 94),Z3716,Z3716⟩⟩,⟨⟨Z995,(R Z4941 u93 93),Z995,Z995⟩,⟨Z1864,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1864,Z1864⟩,⟨(R Z2760 u62 62),(R (R Z7056 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩,(R Z4046 u127 127)⟩,⟨⟨Z1115,Z5018,Z1115,Z1115⟩,⟨Z2063,(R (R Z5619 u26 26) u90 90),Z2063,Z2063⟩,⟨(R u126 Z2978 126),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩,(R Z4408 u87 87)⟩⟩,⟨⟨⟨Z184,(R Z4737 u87 87),Z184,Z184⟩,⟨Z1422,(R Z5270 u79 79),Z1422,Z1422⟩,⟨(R u45 Z2300 45),Z5771,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3464,(R Z7617 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R Z589 u10 10),Z4841,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1636,Z5409,Z1636,Z1636⟩,⟨(R u49 Z2588 49),(R Z6828 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3767,Z7834,Z3767,Z3767⟩⟩,⟨⟨Z1016,Z4961,Z1016,Z1016⟩,⟨(R u45 Z1892 45),(R Z5546 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2807,(R Z7109 u94 94),Z2807,Z2807⟩,Z4108⟩,⟨⟨Z1164,(R Z5041 u127 127),Z1164,Z1164⟩,⟨Z2085,(R (R Z5638 u26 26) u90 90),Z2085,Z2085⟩,⟨(R u107 Z3045 107),Z7411,(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R (R Z4448 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),(R Z4534 u93 93),(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨Z1221,(R (R Z5207 u79 79) u127 127),Z1221,Z1221⟩,⟨(R Z2179 u10 10),Z5682,(R Z2179 u10 10),(R Z2179 u10 10)⟩,⟨(R u45 Z3117 45),(R Z7456 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z320,(R Z4777 u79 79),Z320,Z320⟩,⟨(R Z1462 u90 90),(R Z5307 u79 79),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),Z5839,(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,⟨Z3591,Z7679,Z3591,Z3591⟩⟩,⟨⟨(R Z904 u26 26),Z4880,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1754,Z5447,Z1754,Z1754⟩,⟨Z2659,(R (R (R Z6926 u16 16) u70 70) u80 80),Z2659,Z2659⟩,Z3860⟩,⟨⟨Z1040,(R (R Z4985 u26 26) u90 90),Z1040,Z1040⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R Z5588 u26 26) u90 90),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R Z2866 u64 64),(R (R Z7333 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4236 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4600,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1304 u73 73) u90 90),(R (R Z5230 u79 79) u87 87),(R (R Z1304 u73 73) u90 90),(R (R Z1304 u73 73) u90 90)⟩,⟨(R u107 Z2230 107),(R Z5721 u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3305 126),Z7502,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z376,Z4801,Z376,Z376⟩,⟨Z1575,(R (R Z5349 u26 26) u90 90),Z1575,Z1575⟩,⟨(R u113 Z2516 113),(R (R Z6263 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3658,Z7746,Z3658,Z3658⟩⟩,⟨⟨Z970,(R (R (R Z4924 u26 26) u79 79) u90 90),Z970,Z970⟩,⟨Z1837,Z5495,Z1837,Z1837⟩,⟨Z2679,(R Z6978 u70 70),Z2679,Z2679⟩,(R Z3982 u79 79)⟩,⟨⟨Z1103,(R Z5005 u93 93),Z1103,Z1103⟩,⟨Z2051,(R (R (R Z5605 u26 26) u90 90) u93 93),Z2051,Z2051⟩,⟨Z2886,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2886,Z2886⟩,(R Z4328 u93 93)⟩⟩,⟨⟨⟨Z164,Z4684,Z164,Z164⟩,⟨Z1404,(R Z5253 u79 79),Z1404,Z1404⟩,⟨(R u107 Z2269 107),(R (R Z5746 u93 93) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3388,(R Z7579 u94 94),Z3388,Z3388⟩⟩,⟨⟨(R (R u74 (R Z509 u73 73) 74) u90 90),(R (R Z4826 u26 26) u90 90),(R (R u74 (R Z509 u73 73) 74) u90 90),(R (R u74 (R Z509 u73 73) 74) u90 90)⟩,⟨Z1591,(R Z5389 u127 127),Z1591,Z1591⟩,⟨(R u113 Z2551 113),Z6779,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3722,Z7797,Z3722,Z3722⟩⟩,⟨⟨Z999,Z4946,Z999,Z999⟩,⟨Z1874,(R (R (R (R Z5520 u26 26) u87 87) u90 90) u127 127),Z1874,Z1874⟩,⟨(R u126 Z2771 126),(R (R Z7062 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z4062⟩,⟨⟨Z1134,Z5023,Z1134,Z1134⟩,⟨Z2067,(R (R (R Z5624 u26 26) u90 90) u127 127),Z2067,Z2067⟩,⟨(R Z2996 u90 90),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z2996 u90 90),(R Z2996 u90 90)⟩,(R (R Z4424 u26 26) u90 90)⟩⟩,⟨⟨⟨Z188,Z4741,Z188,Z188⟩,⟨Z1432,(R (R Z5276 u79 79) u127 127),Z1432,Z1432⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5791,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3491,(R Z7643 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u74 Z605 74),(R Z4850 u93 93),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z5418 u26 26) u87 87) u90 90),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),Z6856,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3811,(R Z7850 u64 64),Z3811,Z3811⟩⟩,⟨⟨Z1022,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1022,Z1022⟩,⟨Z1949,(R Z5555 u87 87),Z1949,Z1949⟩,⟨Z2819,(R Z7166 u64 64),Z2819,Z2819⟩,(R Z4119 u127 127)⟩,⟨⟨Z1201,(R Z5046 u127 127),Z1201,Z1201⟩,⟨Z2089,(R (R Z5643 u26 26) u90 90),Z2089,Z2089⟩,⟨(R Z3073 u64 64),Z7419,(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R (R Z4454 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4543 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1241,(R (R Z5211 u79 79) u93 93),Z1241,Z1241⟩,⟨(R u43 Z2212 43),(R Z5692 u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z7464,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R (R Z4783 u79 79) u127 127),(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,⟨Z1468,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1468,Z1468⟩,⟨(R u49 Z2495 49),Z5854,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3614,(R Z7688 u94 94),Z3614,Z3614⟩⟩,⟨⟨(R Z908 u26 26),Z4886,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1779,(R Z5459 u93 93),Z1779,Z1779⟩,⟨Z2664,(R Z6934 u70 70),Z2664,Z2664⟩,Z3864⟩,⟨⟨Z1065,(R (R (R Z4990 u26 26) u90 90) u127 127),Z1065,Z1065⟩,⟨Z2017,(R (R Z5592 u26 26) u90 90),Z2017,Z2017⟩,⟨Z2871,(R (R Z7338 u16 16) u80 80),Z2871,Z2871⟩,(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4620 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1371,(R (R (R (R Z5236 u26 26) u79 79) u90 90) u93 93),Z1371,Z1371⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z5728 u93 93),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3309,Z7526,Z3309,Z3309⟩⟩,⟨⟨Z385,Z4809,Z385,Z385⟩,⟨Z1579,(R Z5364 u93 93),Z1579,Z1579⟩,⟨(R u113 Z2520 113),(R (R (R Z6715 u16 16) u70 70) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3680,Z7757,Z3680,Z3680⟩⟩,⟨⟨(R Z985 u87 87),(R Z4928 u79 79),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1849,(R Z5505 u127 127),Z1849,Z1849⟩,⟨(R u113 Z2708 113),(R (R Z7004 u70 70) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4000 u26 26) u90 90)⟩,⟨⟨Z1107,(R Z5009 u93 93),Z1107,Z1107⟩,⟨Z2055,(R (R Z5610 u26 26) u90 90),Z2055,Z2055⟩,⟨(R u113 Z2921 113),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4358⟩⟩,⟨⟨⟨Z174,(R Z4706 u127 127),Z174,Z174⟩,⟨Z1410,(R (R Z5259 u79 79) u93 93),Z1410,Z1410⟩,⟨(R u107 Z2273 107),Z5753,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3432,Z7592,Z3432,Z3432⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4830 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1621 u79 79) u93 93) u127 127),Z5393,(R (R (R Z1621 u79 79) u93 93) u127 127),(R (R (R Z1621 u79 79) u93 93) u127 127)⟩,⟨(R u113 Z2555 113),Z6788,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3756,Z7805,Z3756,Z3756⟩⟩,⟨⟨Z1003,(R Z4951 u127 127),Z1003,Z1003⟩,⟨Z1880,(R (R Z5531 u87 87) u127 127),Z1880,Z1880⟩,⟨(R u126 Z2778 126),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z4082⟩,⟨⟨(R (R Z1146 u70 70) u94 94),Z5029,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2077,(R (R Z5628 u26 26) u90 90),Z2077,Z2077⟩,⟨(R u43 Z3007 43),(R (R Z7393 u16 16) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩,(R (R Z4432 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4746,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1444,(R Z5282 u79 79),Z1444,Z1444⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5802,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3501,Z7650,Z3501,Z3501⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4855 u93 93),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1660,(R Z5428 u87 87),Z1660,Z1660⟩,⟨Z2626,Z6860,Z2626,Z2626⟩,Z3823⟩,⟨⟨Z1026,(R Z4972 u87 87),Z1026,Z1026⟩,⟨Z1960,(R Z5566 u87 87),Z1960,Z1960⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7299 u16 16) u80 80),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩,(R Z4196 u79 79)⟩,⟨⟨Z1205,Z5051,Z1205,Z1205⟩,⟨Z2093,(R (R (R Z5649 u26 26) u90 90) u127 127),Z2093,Z2093⟩,⟨Z3082,Z7426,Z3082,Z3082⟩,(R (R (R Z4466 u26 26) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4556,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1245,(R Z5218 u79 79),Z1245,Z1245⟩,⟨(R u43 Z2218 43),Z5699,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3234 u64 64),(R Z7473 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z353,Z4791,Z353,Z353⟩,⟨(R Z1492 u13 13),(R (R (R Z5341 u26 26) u90 90) u93 93),(R Z1492 u13 13),(R Z1492 u13 13)⟩,⟨(R u113 Z2508 113),(R Z5861 u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3620,(R Z7726 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z932,Z4895,Z932,Z932⟩,⟨Z1784,Z5474,Z1784,Z1784⟩,⟨Z2671,(R Z6942 u70 70),Z2671,Z2671⟩,Z3880⟩,⟨⟨Z1095,Z4996,Z1095,Z1095⟩,⟨Z2022,(R (R (R Z5597 u26 26) u90 90) u127 127),Z2022,Z2022⟩,⟨Z2877,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2877,Z2877⟩,Z4304⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4632,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1389,(R (R (R Z5240 u26 26) u79 79) u90 90),Z1389,Z1389⟩,⟨(R u43 Z2245 43),(R Z5734 u93 93),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3328,Z7543,Z3328,Z3328⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z4814 u87 87),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1583,(R Z5370 u93 93),Z1583,Z1583⟩,⟨(R u49 Z2526 49),(R (R Z6767 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3686,(R Z7771 u94 94),Z3686,Z3686⟩⟩,⟨⟨Z991,(R Z4933 u79 79),Z991,Z991⟩,⟨Z1858,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1858,Z1858⟩,⟨Z2737,(R (R Z7021 u64 64) u70 70),Z2737,Z2737⟩,Z4030⟩,⟨⟨Z1111,Z5014,Z1111,Z1111⟩,⟨Z2059,(R (R Z5614 u26 26) u90 90),Z2059,Z2059⟩,⟨Z2946,(R (R Z7373 u16 16) u80 80),Z2946,Z2946⟩,(R (R (R Z4372 u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨Z179,(R Z4728 u127 127),Z179,Z179⟩,⟨Z1418,(R (R Z5263 u79 79) u93 93),Z1418,Z1418⟩,⟨(R u107 Z2277 107),Z5764,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3439,(R (R Z7604 u64 64) u94 94),Z3439,Z3439⟩⟩,⟨⟨Z565,(R (R Z4834 u26 26) u90 90),Z565,Z565⟩,⟨Z1625,Z5403,Z1625,Z1625⟩,⟨Z2575,Z6801,Z2575,Z2575⟩,⟨Z3761,(R Z7816 u64 64),Z3761,Z3761⟩⟩,⟨⟨Z1007,(R Z4955 u93 93),Z1007,Z1007⟩,⟨Z1886,(R (R Z5537 u87 87) u93 93),Z1886,Z1886⟩,⟨Z2787,Z7095,Z2787,Z2787⟩,Z4092⟩,⟨⟨Z1158,(R Z5035 u127 127),Z1158,Z1158⟩,⟨Z2081,(R (R Z5633 u26 26) u90 90),Z2081,Z2081⟩,⟨(R u107 Z3028 107),Z7399,(R u107 Z3028 107),(R u107 Z3028 107)⟩,(R (R Z4440 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4768 u79 79),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1448,(R (R Z5291 u79 79) u127 127),Z1448,Z1448⟩,⟨Z2435,(R Z5813 u127 127),Z2435,Z2435⟩,⟨Z3517,Z7660,Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4869,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R Z5434 u26 26) u90 90),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2639,(R Z6877 u64 64),Z2639,Z2639⟩,Z3829⟩,⟨⟨Z1030,(R Z4976 u87 87),Z1030,Z1030⟩,⟨Z1967,(R (R Z5576 u87 87) u127 127),Z1967,Z1967⟩,⟨Z2843,(R (R Z7314 u16 16) u80 80),Z2843,Z2843⟩,(R Z4208 u79 79)⟩,⟨⟨Z1210,(R (R (R Z5195 u26 26) u79 79) u90 90),Z1210,Z1210⟩,⟨Z2098,(R Z5655 u93 93),Z2098,Z2098⟩,⟨Z3093,(R Z7435 u94 94),Z3093,Z3093⟩,Z4494⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24210 ok24210)
