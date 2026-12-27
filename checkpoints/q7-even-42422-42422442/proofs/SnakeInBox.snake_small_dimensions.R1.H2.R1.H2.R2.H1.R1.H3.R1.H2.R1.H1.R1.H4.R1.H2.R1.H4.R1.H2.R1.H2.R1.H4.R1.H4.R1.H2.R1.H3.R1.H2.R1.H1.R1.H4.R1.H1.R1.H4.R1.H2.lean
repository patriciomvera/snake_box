import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s21571 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 864783495485456424) (lf 57727112241189) (lf 57727112241189)) (node (lf 4899528711) (lf 1044938478381236284) (lf 4899528711) (lf 4899528711)) (lf 16040911047)) (node (node (lf 7379454317793767399558) (lf 954870336271843392) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040468647) (lf 1144019866925072448) (lf 16040468647) (lf 16040468647)) (node (lf 131405666967755) (lf 8560136023695180660784) (lf 131405666967755) (lf 131405666967755)) (lf 1990771)) (node (node (lf 114910844559501) (lf 8265060158517142978576) (lf 114910844559501) (lf 114910844559501)) (node (lf 1499191) (lf 7674593206973476683784) (lf 1499191) (lf 1499191)) (lf 974919) (lf 1040481)) (node (node (lf 12550660251) (lf 100063611633692) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244511) (lf 8781532962685419290638) (lf 35738356244511) (lf 35738356244511)) (lf 6241755165) (lf 3522869))) (node (node (node (lf 872488965) (lf 107212584484888) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 8265006136212335362102) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035271) (lf 8560081973902582349860) (lf 128107132035271) (lf 128107132035271)) (lf 1925227)) (node (node (lf 42333143965709) (lf 954876383787122766) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176731369614) (lf 1144027563506466894) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412305) (lf 7231970451485188653106) (lf 53331750412305) (lf 53331750412305)) (lf 8121147447)) (node (node (lf 1220629) (lf 7822131139562495524888) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 8707709954294892953608) (lf 35737953558553) (lf 35737953558553)) (lf 2023575) (lf 3547567)) (node (node (lf 86441664369572064459407374) (lf 954873077803057180) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 7674584206371291693076) (lf 17114341567) (lf 17114341567)) (lf 12986944728738600517712) (lf 3227973))) (node (node (node (lf 13221798021) (lf 13087211548) (lf 13221798021) (lf 13221798021)) (node (lf 10994736881380117200906) (lf 8265006138411358617658) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5167996939) (lf 7674692301558441803812) (lf 5167996939) (lf 5167996939)) (lf 1941739)) (node (node (lf 10671497359) (lf 711647907975233552) (lf 10671497359) (lf 10671497359)) (node (lf 3959873587) (lf 1004407182454145074) (lf 3959873587) (lf 3959873587)) (node (lf 114912858284177) (lf 1062963868517138488) (lf 114912858284177) (lf 114912858284177)) (lf 2089211)) (node (node (lf 2080579607) (lf 7379562404179991855128) (lf 2080579607) (lf 2080579607)) (node (lf 33539064487979) (lf 6567779557548658819084) (lf 33539064487979) (lf 33539064487979)) (lf 15101272265) (lf 3424537)) (node (node (lf 123708011454609) (lf 6863008537417445982238) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362575929) (lf 1062930883168108564) (lf 4362575929) (lf 4362575929)) (lf 1925351) (lf 3457359))) (node (node (node (lf 79791760605864921497911300) (lf 107214598504502) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906250917) (lf 900825486644019264) (lf 15906250917) (lf 15906250917)) (node (lf 114912724082829) (lf 801734195918815274) (lf 114912724082829) (lf 114912724082829)) (lf 909421)) (node (node (lf 44533509398541) (lf 819734305072136208) (lf 44533509398541) (lf 44533509398541)) (node (lf 3422855189) (lf 6567707497755597504520) (lf 3422855189) (lf 3422855189)) (node (lf 1744981) (lf 9003056050843736145988) (lf 1744981) (lf 1744981)) (lf 137455329837244)) (node (node (lf 10330573028832560988168) (lf 756691601501437980) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7010609527555859234970) (lf 8560136003903971360780) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1827019) (lf 3178789)) (node (node (lf 11342749829) (lf 900806794946347038) (lf 11342749829) (lf 11342749829)) (node (lf 1613893) (lf 1044926383753330726) (lf 1613893) (lf 1613893)) (lf 6778560549) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 9371900844932887904296) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503843527) (lf 1071964474192019524) (lf 15503843527) (lf 15503843527)) (lf 1908841)) (node (node (lf 2885787659) (lf 1008913531800387648) (lf 2885787659) (lf 2885787659)) (node (lf 12819194023) (lf 7822347338732888768584) (lf 12819194023) (lf 12819194023)) (node (lf 8191291231262545068174) (lf 8560172052492199690288) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577880243)) (node (node (lf 114910844690577) (lf 9371900831738748370960) (lf 114910844690577) (lf 114910844690577)) (node (lf 93696104730989123407855654) (lf 792708304966385672) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1777875) (lf 991297)) (node (node (lf 33537051025421) (lf 927843783054671900) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823350956063) (lf 792721505279934484) (lf 69823350956063) (lf 69823350956063)) (lf 14832804045) (lf 3506487))) (node (node (node (lf 4630618117) (lf 927848735823216664) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 918834387595395126) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 7231925407792333471780) (lf 128107668906181) (lf 128107668906181)) (lf 16846266603)) (node (node (lf 9731940491) (lf 116561319755860) (lf 9731940491) (lf 9731940491)) (node (lf 4362477585) (lf 1144037459111116896) (lf 4362477585) (lf 4362477585)) (node (lf 44535388905489) (lf 8560172053591711318066) (lf 44535388905489) (lf 44535388905489)) (lf 17114783975)) (node (node (lf 5704458261) (lf 7822176175558769311768) (lf 5704458261) (lf 5704458261)) (node (lf 4362543145) (lf 8560226073697495678984) (lf 4362543145) (lf 4362543145)) (lf 5973385289) (lf 3178765)) (node (node (lf 8191210140627843104918) (lf 112158239719452) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551866551) (lf 6567833605142233874452) (lf 140200551866551) (lf 140200551866551)) (lf 1013431976714764448) (lf 3424585))) (node (node (node (lf 9597689991) (lf 864780749256523806) (lf 9597689991) (lf 9597689991)) (node (lf 15772115115) (lf 900822188109135930) (lf 15772115115) (lf 15772115115)) (node (lf 8634004080183119200394) (lf 9002947946860493013028) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1957999)) (node (node (lf 10671480967) (lf 900799095143366672) (lf 10671480967) (lf 10671480967)) (node (lf 837769598262853778) (lf 1044951125986181200) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085524113) (lf 7674728343549600366652) (lf 123709085524113) (lf 123709085524113)) (lf 17114816755)) (node (node (lf 10671562903) (lf 8265006119719660945432) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550665770) (lf 6936768482219049484300) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1007709) (lf 3375389)) (node (node (lf 1008911880453079184) (lf 9371765731446508404766) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691421857) (lf 8560172037099036901396) (lf 106115691421857) (lf 106115691421857)) (lf 1990891) (lf 3424597))) (node (node (node (lf 110512261111943) (lf 954870335869190202) (lf 110512261111943) (lf 110512261111943)) (node (lf 12684927117) (lf 8265060184905422045248) (lf 12684927117) (lf 12684927117)) (node (lf 130306155323533) (lf 8707709972986590625834) (lf 130306155323533) (lf 130306155323533)) (lf 909393)) (node (node (lf 10035389090457605750792) (lf 9371783738148436525072) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4094107669) (lf 87970057486344) (lf 4094107669) (lf 4094107669)) (lf 102762974726248130400632852) (lf 2089087)) (node (node (lf 88520954929289) (lf 954849988058529820) (lf 88520954929289) (lf 88520954929289)) (node (lf 1548349) (lf 8781695091172493295628) (lf 1548349) (lf 1548349)) (lf 2056403) (lf 3211559)) (node (node (lf 10847144904496058220550) (lf 954849990474891294) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681115941660810297348) (lf 1044931881311469616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638241445) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 7084387493895012302902) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 6936723459416915230756) (lf 57729796874309) (lf 57729796874309)) (lf 128108608430249)) (node (node (lf 11476770955) (lf 107215269593152) (lf 11476770955) (lf 11476770955)) (node (lf 16040419471) (lf 954875279242330188) (lf 16040419471) (lf 16040419471)) (node (lf 1712209) (lf 9003056039848619868208) (lf 1712209) (lf 1712209)) (lf 66528306159701)) (node (node (lf 3422724115) (lf 756688302966538264) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 6936777487219280986120) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1777815) (lf 3195139)) (node (node (lf 10478164998020038606868) (lf 1144016568389681180) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 69823216672799) (lf 1044923084413141012) (lf 69823216672799) (lf 69823216672799)) (lf 778319) (lf 3178813))) (node (node (node (lf 10000343173) (lf 102265520603164) (lf 10000343173) (lf 10000343173)) (node (lf 1044931881915957412) (lf 954863184614424630) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107668906121) (lf 8781451909986754379812) (lf 128107668906121) (lf 128107668906121)) (lf 16040943819)) (node (node (lf 918813498284261508) (lf 1144037463741677664) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450129) (lf 1044909887320645640) (lf 1450129) (lf 1450129)) (node (lf 6510223433) (lf 9003083062545895768114) (lf 6510223433) (lf 6510223433)) (lf 8121131113)) (node (node (lf 117108257235077) (lf 8264961083723387158552) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120639529) (lf 720654015100207116) (lf 8120639529) (lf 8120639529)) (lf 8120967257) (lf 3375377)) (node (node (lf 88521357598865) (lf 1008922871206674460) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819292319) (lf 6936777493816350752788) (lf 12819292319) (lf 12819292319)) (lf 876645) (lf 3391821))) (node (node (node (lf 7305658333200028598407) (lf 107212987891742) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12685025451) (lf 954865383637680186) (lf 12685025451) (lf 12685025451)) (node (lf 59928820162573) (lf 9002812839971183280166) (lf 59928820162573) (lf 59928820162573)) (lf 17114718443)) (node (node (lf 9346855575561) (lf 79172890492944) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 7674476113383164837896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1008921229322158224) (lf 8707908141265799938108) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16846332141)) (node (node (lf 10671546503) (lf 900803496411463704) (lf 10671546503) (lf 10671546503)) (node (lf 103916399648939) (lf 8560090967907697573900) (lf 103916399648939) (lf 103916399648939)) (lf 1007691) (lf 3490077)) (node (node (lf 319523) (lf 9371783745845017919518) (lf 319523) (lf 319523)) (node (lf 106115624304800) (lf 801730904363253796) (lf 106115624304800) (lf 106115624304800)) (lf 1990819) (lf 3359063))) (node (node (node (lf 92919001391241) (lf 1144021520219095098) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062952877965000868) (lf 8265069192104676802624) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8707854109071898132620) (lf 9002812845468741419056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7315726385)) (node (node (lf 114908697059469) (lf 8265006115321614434320) (lf 114908697059469) (lf 114908697059469)) (node (lf 7852204053) (lf 6493992579054663139336) (lf 7852204053) (lf 7852204053)) (lf 9003002018649834406084) (lf 1148555360443678942)) (node (node (lf 972861642219094152) (lf 837761893560287260) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575901) (lf 6936723447322287325198) (lf 4362575901) (lf 4362575901)) (lf 2056347) (lf 3195179)) (node (node (lf 127005875314855) (lf 7084369471799921393704) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 1098976176351641650) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443547845) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 1008895936393117712) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 7379562420672666271798) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754491495030974873608) (lf 9002776810074652622884) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 1049465172316979368)) (node (node (lf 13624500363) (lf 1144021520621748288) (lf 13624500363) (lf 13624500363)) (node (lf 16040583311) (lf 8265096221399022469198) (lf 16040583311) (lf 16040583311)) (node (lf 44535523155985) (lf 936846584397103154) (lf 44535523155985) (lf 44535523155985)) (lf 16443547861)) (node (node (lf 12013707411) (lf 900803493189877784) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 936823494652919816) (lf 4362543159) (lf 4362543159)) (lf 2023647) (lf 3293443)) (node (node (lf 10551960965571011592206) (lf 954868679756480540) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 6493992585651732906004) (lf 12953575607) (lf 12953575607)) (lf 1827023) (lf 3440961))) (node (node (node (lf 11074117765) (lf 112161125400604) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 7379562422871689527354) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 936838887815708708) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1941613)) (node (node (lf 17043571204103) (lf 7084234350616960499728) (lf 17043571204103) (lf 17043571204103)) (node (lf 12953460905) (lf 1004407181514620964) (lf 12953460905) (lf 12953460905)) (node (lf 114912858317001) (lf 1071960072789655608) (lf 114912858317001) (lf 114912858317001)) (lf 113643491687329514818043960)) (node (node (lf 954846693886673028) (lf 7527109335172172431384) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 666609714423037964) (lf 1531963) (lf 1531963)) (lf 8120901657) (lf 3522833)) (node (node (lf 123705863954577) (lf 1144037459110920220) (lf 123705863954577) (lf 123705863954577)) (node (lf 9371810785588751548574) (lf 855765297222058004) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1925349) (lf 3539277))) (node (node (node (lf 40133852274697) (lf 864791194952532022) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684976269) (lf 1144016568390189114) (lf 12684976269) (lf 12684976269)) (node (lf 100344827885064449117683724) (lf 8560136018197622521894) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040911055)) (node (node (lf 44531361898505) (lf 7084306408210998558736) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852204083) (lf 720654014831771656) (lf 7852204083) (lf 7852204083)) (node (lf 1745107) (lf 8707800059272789360708) (lf 1745107) (lf 1745107)) (lf 16443482301)) (node (node (lf 10330428896601853558792) (lf 954846691940007960) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015911211163) (lf 1044912086343680012) (lf 105015911211163) (lf 105015911211163)) (lf 1810643) (lf 3440927)) (node (node (lf 1400995) (lf 7822284265248361283614) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 1044925284241702948) (lf 565315) (lf 565315)) (lf 7852630117) (lf 3359067))) (node (node (node (lf 6198790635083801870468) (lf 918841539252813888) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819243179) (lf 954868682172563520) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929465414) (lf 1062946276330897456) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 860241)) (node (node (lf 88520417976457) (lf 7600959357463881646096) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852040213) (lf 7674584199774221926408) (lf 7852040213) (lf 7852040213)) (lf 729159) (lf 9408965512754617893054)) (node (node (lf 3959660571) (lf 92367030124572) (lf 3959660571) (lf 3959660571)) (node (lf 1548475) (lf 7674692289463813898254) (lf 1548475) (lf 1548475)) (lf 6510321741) (lf 3244337)) (node (node (lf 1384489) (lf 7527136365566029725736) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 127554087092280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040927463) (lf 3408249))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 31339370061863) (lf 9371810772940340330536) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893181639) (lf 1062952876890751036) (lf 13893181639) (lf 13893181639)) (lf 16040911015)) (node (node (lf 7379454317793767399556) (lf 1008911876090232867) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819243151) (lf 7600977402648716738632) (lf 12819243151) (lf 12819243151)) (node (lf 131405666967695) (lf 8707709976285125509168) (lf 131405666967695) (lf 131405666967695)) (lf 16577896691)) (node (node (lf 97317584773257) (lf 927820696129224720) (lf 97317584773257) (lf 97317584773257)) (node (lf 31339772796967) (lf 8560036922513145774088) (lf 31339772796967) (lf 31339772796967)) (lf 581655) (lf 1040449)) (node (node (lf 12550627475) (lf 1144014369366392860) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956091) (lf 8781587005880947834894) (lf 69823350956091) (lf 69823350956091)) (lf 15101305045) (lf 3359031))) (node (node (node (lf 4630585349) (lf 878304192119652376) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 864791192066850870) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 9002803831672416895012) (lf 128106595147913) (lf 128106595147913)) (lf 7315742763)) (node (node (lf 42333143932933) (lf 1008919579315667022) (lf 42333143932933) (lf 42333143932933)) (node (lf 1450033) (lf 1008922872817385556) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 8707709977384637136946) (lf 5436465169) (lf 5436465169)) (lf 8523800631)) (node (node (lf 46731190509587) (lf 711652312061558808) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524816023607) (lf 8781496930589865377800) (lf 66524816023607) (lf 66524816023607)) (lf 9076798002143725928598) (lf 3178761)) (node (node (lf 88521357615247) (lf 109959216431132) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200686117023) (lf 8707601874500905631764) (lf 140200686117023) (lf 140200686117023)) (lf 123709890896033) (lf 3342661))) (node (node (node (lf 1006706695) (lf 139648916504604) (lf 1006706695) (lf 1006706695)) (node (lf 1532075) (lf 864793391090106426) (lf 1532075) (lf 1532075)) (node (lf 13893214411) (lf 8560136017098110894116) (lf 13893214411) (lf 13893214411)) (lf 15906676941)) (node (node (lf 113810124972175) (lf 756683904920027152) (lf 113810124972175) (lf 113810124972175)) (node (lf 3959840787) (lf 116011093688376) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573265) (lf 1098992666072973368) (lf 123709085573265) (lf 123709085573265)) (lf 2056435)) (node (node (lf 3691192343) (lf 7527136356769936703512) (lf 3691192343) (lf 3691192343)) (node (lf 34638576115755) (lf 6936714439023520940044) (lf 34638576115755) (lf 34638576115755)) (lf 15101272217) (lf 3473689)) (node (node (lf 864779649745617040) (lf 7084369466302363254814) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4362575921) (lf 1098959680723943444) (lf 4362575921) (lf 4362575921)) (lf 1990887) (lf 3539279))) (node (node (node (lf 79791760605869319544422404) (lf 864793393975787578) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12685025421) (lf 9371846814931498893376) (lf 12685025421) (lf 12685025421)) (node (lf 130305886871749) (lf 9002812842170206535722) (lf 130305886871749) (lf 130305886871749)) (lf 7449976913)) (node (node (lf 44533509398537) (lf 7084387473004291375120) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852154917) (lf 666607515399782408) (lf 7852154917) (lf 7852154917)) (node (lf 64327135043605) (lf 8781713136357328388164) (lf 64327135043605) (lf 64327135043605)) (lf 137454792966332)) (node (node (lf 10330573028832560971784) (lf 837756396002066460) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9224227824150620029098) (lf 8781496932788888633356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 2056415) (lf 3227941)) (node (node (lf 15369314469) (lf 918821193455861790) (lf 15369314469) (lf 15369314469)) (node (lf 46734412161093) (lf 801737501433020464) (lf 46734412161093) (lf 46734412161093)) (lf 15906709733) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 1008898683561574440) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503777927) (lf 1071984265401319528) (lf 15503777927) (lf 15503777927)) (lf 8121032777)) (node (node (lf 2885804043) (lf 105561169854499) (lf 2885804043) (lf 2885804043)) (node (lf 16040419495) (lf 954873080219074632) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297806) (lf 8781532981377116962864) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16846315699)) (node (node (lf 6493974569610265067656) (lf 1008885489422041104) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 93696104730989123407855638) (lf 6936768480020026228744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827033) (lf 8120967233)) (node (node (lf 33537050976269) (lf 954865381221548060) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576148511) (lf 801728704534691860) (lf 34638576148511) (lf 34638576148511)) (lf 1810645) (lf 3359035))) (node (node (node (lf 2483200005) (lf 107212585238552) (lf 2483200005) (lf 2483200005)) (node (lf 128104447385737) (lf 7822347328837284118582) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 7674647265562168016932) (lf 128106595131529) (lf 128106595131529)) (lf 15906726091)) (node (node (lf 13758472331) (lf 1144030866671910996) (lf 13758472331) (lf 13758472331)) (node (lf 1369129474381381648) (lf 630578720192692232) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 6510223437) (lf 9002947954557074407474) (lf 6510223437) (lf 6510223437)) (lf 17114783927)) (node (node (lf 46731190509573) (lf 756688308335345688) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362543129) (lf 8707800026287440527368) (lf 4362543129) (lf 4362543129)) (lf 8120901717) (lf 3244301)) (node (node (lf 8191210140627843104910) (lf 954876376337989660) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 792714902036152340) (lf 12819325087) (lf 12819325087)) (lf 1013431976714698912) (lf 3457353))) (node (node (node (lf 10134560903) (lf 878307491057238046) (lf 10134560903) (lf 10134560903)) (node (lf 12550758539) (lf 918836586618650682) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 792724797640802342) (lf 1679437) (lf 1679437)) (lf 8523735119)) (node (node (lf 13892837519) (lf 927820693310242832) (lf 13892837519) (lf 13892837519)) (node (lf 1089973376620322978) (lf 6493884492663606050824) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1008921229322191048) (lf 8560226102284798001212) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114816747)) (node (node (lf 10268893319) (lf 864774699392434200) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 7674638245168773726220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 761883) (lf 3391773)) (node (node (lf 8265006124671624741008) (lf 7084387480700872769566) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691323553) (lf 9002947938064399990804) (lf 106115691323553) (lf 106115691323553)) (lf 1925315) (lf 3473749))) (node (node (node (lf 84122371432581) (lf 1008913531397734458) (lf 84122371432581) (lf 84122371432581)) (node (lf 15906349221) (lf 918839885153534016) (lf 15906349221) (lf 15906349221)) (node (lf 130306960629957) (lf 8781496949281563050026) (lf 130306960629957) (lf 130306960629957)) (lf 909361)) (node (node (lf 10035389090457605734408) (lf 7379562399781945344016) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7852236857) (lf 846764700003172360) (lf 7852236857) (lf 7852236857)) (lf 134704738771141) (lf 8523800639)) (node (node (lf 88520954912905) (lf 1008893184392282140) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362575931) (lf 846764700405825550) (lf 4362575931) (lf 4362575931)) (lf 1728667) (lf 3227943)) (node (node (lf 12282306727) (lf 9371900839435329765406) (lf 12282306727) (lf 12282306727)) (node (lf 97926681115943859833552900) (lf 97867272749106) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443613413) (lf 3178861)))) (node (node (node (node (lf 1204363) (lf 107212047613968) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 8264979114614571089974) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 8560036937906308562980) (lf 57729259970569) (lf 57729259970569)) (lf 128108474212521)) (node (node (lf 13624254603) (lf 1144019866924613667) (lf 13624254603) (lf 13624254603)) (node (lf 12819161231) (lf 9371900864724097204300) (lf 12819161231) (lf 12819161231)) (node (lf 44535523156041) (lf 8781713125362212110384) (lf 44535523156041) (lf 44535523156041)) (lf 66528306045013)) (node (node (lf 82814444134824463330082835) (lf 819738698689249304) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107989974220161174) (lf 7674647250169005228040) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1728711) (lf 3219847)) (node (node (lf 10478164998020038606860) (lf 900825483422728220) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575611) (lf 1062937482922655764) (lf 12953575611) (lf 12953575611)) (lf 1040479) (lf 3350935))) (node (node (node (lf 11074084997) (lf 107214866432028) (lf 11074084997) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 9371900852629469298742) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 9002812838871671652388) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040943787)) (node (node (lf 1171471) (lf 139648916504696) (lf 1171471) (lf 1171471)) (node (lf 12953460905) (lf 76971384438796) (lf 12953460905) (lf 12953460905)) (node (lf 53331750363153) (lf 882808885621522488) (lf 53331750363153) (lf 53331750363153)) (lf 8121131065)) (node (node (lf 83572884127876) (lf 819738703118647320) (lf 83572884127876) (lf 83572884127876)) (node (lf 8120639513) (lf 6936615359831718608908) (lf 8120639513) (lf 8120639513)) (lf 6510288921) (lf 3408145)) (node (node (lf 106113677910169) (lf 116556286296092) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325175) (lf 8707664924895688933396) (lf 17114325175) (lf 17114325175)) (lf 876647) (lf 3440973))) (node (node (node (lf 1122313) (lf 1144021518340046878) (lf 1122313) (lf 1122313)) (node (lf 12684976293) (lf 9371900854828492554298) (lf 12684976293) (lf 12684976293)) (node (lf 59928551661581) (lf 846767993437749286) (lf 59928551661581) (lf 59928551661581)) (lf 16040943823)) (node (node (lf 26939175854093) (lf 7084261372214724771856) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094107699) (lf 8559919828922833928200) (lf 4094107699) (lf 4094107699)) (node (lf 1008921229187940496) (lf 8781695117560772362300) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16846332093)) (node (node (lf 12282224791) (lf 918817894920978456) (lf 12282224791) (lf 12282224791)) (node (lf 103916399648923) (lf 9002812825677532119052) (lf 103916399648923) (lf 103916399648923)) (lf 614427) (lf 3522845)) (node (node (lf 352291) (lf 7379562407478526738462) (lf 352291) (lf 352291)) (node (lf 869299194305052832) (lf 90170691354660) (lf 869299194305052832) (lf 869299194305052832)) (lf 1597603) (lf 3408215))) (node (node (node (lf 110511187435657) (lf 900825489529700416) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062946280492531852) (lf 927847084408291392) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707854107422429315212) (lf 846773490995888176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 893009)) (node (node (lf 97316511015049) (lf 864770301345923088) (lf 97316511015049) (lf 97316511015049)) (node (lf 4093943829) (lf 6567779555349635563528) (lf 4093943829) (lf 4093943829)) (lf 8117540287063797563540) (lf 1148555360443547838)) (node (node (lf 972865490711134344) (lf 864783491727163420) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1423172670715281436) (lf 6936768483318561112078) (lf 1423172670715281436) (lf 1423172670715281436)) (lf 9224371956932425629850) (lf 3244331)) (node (node (lf 15503646887) (lf 819747499211669544) (lf 15503646887) (lf 15503646887)) (node (lf 7822338331541218279556) (lf 103364830920760) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443547813) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 89619862323216) (lf 1597587) (lf 1597587)) (node (lf 31339370061833) (lf 7527136373262611120182) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485877768) (lf 6567833613938326896676) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1049465172316979368)) (node (node (lf 1155085) (lf 109964249989192) (lf 1155085) (lf 1155085)) (node (lf 855780697633505422) (lf 954876378753957966) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 5436465225) (lf 1044932977064607794) (lf 5436465225) (lf 5436465225)) (lf 134706416615636)) (node (node (lf 12013723795) (lf 954846689523630104) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 1044909887320424456) (lf 3825655849) (lf 3825655849)) (lf 1826967) (lf 3318163)) (node (node (lf 10551960982613777399830) (lf 1008911876090232860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691372703) (lf 6567779561946705330196) (lf 106115691372703) (lf 106115691372703)) (lf 2089183) (lf 3506497))) (node (node (node (lf 13221601413) (lf 112163272884252) (lf 13221601413) (lf 13221601413)) (node (lf 1342104577679573002) (lf 7527136375461634375738) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1663051) (lf 1044925280483213348) (lf 1663051) (lf 1663051)) (lf 7315742797)) (node (node (lf 43432789811215) (lf 7822104113566684741648) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879653521) (lf 950362886608748582) (lf 11879653521) (lf 11879653521)) (node (lf 123709085573325) (lf 1098981670956531768) (lf 123709085573325) (lf 123709085573325)) (lf 2056315)) (node (node (lf 116558232961156) (lf 7822257240352062128152) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638710399027) (lf 6936642381429482881036) (lf 34638710399027) (lf 34638710399027)) (lf 15101272277) (lf 3522835)) (node (node (lf 123708011454623) (lf 139646433427484) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 882786895388934164) (lf 1581121) (lf 1581121)) (lf 1990885) (lf 3359055))) (node (node (node (lf 40134926016521) (lf 878307492667850806) (lf 40134926016521) (lf 40134926016521)) (node (lf 15906201741) (lf 7527172407557188288576) (lf 15906201741) (lf 15906201741)) (node (lf 100344827939109294114947084) (lf 8707709970787567370278) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114718415)) (node (node (lf 44533509398543) (lf 7822176171160722800656) (lf 44533509398543) (lf 44533509398543)) (node (lf 4094058533) (lf 6936615357632695353352) (lf 4094058533) (lf 4094058533)) (node (lf 1728707) (lf 8781587035567761784900) (lf 1728707) (lf 1728707)) (lf 15906611389)) (node (node (lf 10330573011789929414664) (lf 9371900836136794882072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528610987) (lf 1062926485121597452) (lf 138001528610987) (lf 138001528610987)) (lf 1810635) (lf 3473695)) (node (node (lf 1466531) (lf 8265006123018195828766) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 1098968479770247204) (lf 1614019) (lf 1614019)) (lf 7315693637) (lf 3391835))) (node (node (node (lf 7379382255801213173892) (lf 927847087293972544) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879669903) (lf 9371900858127027437632) (lf 11879669903) (lf 11879669903)) (node (lf 100948774286038799349235726) (lf 1098975073886732336) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 860209)) (node (node (lf 114908697043081) (lf 7822320286348798918672) (lf 114908697043081) (lf 114908697043081)) (node (lf 11363716799950966112292) (lf 8560027915313891016712) (lf 11363716799950966112292) (lf 11363716799950966112292)) (lf 974937) (lf 1040505)) (node (node (lf 3959676955) (lf 837769590141796380) (lf 3959676955) (lf 3959676955)) (node (lf 1581245) (lf 8560136005003482988558) (lf 1581245) (lf 1581245)) (lf 6510321693) (lf 3391797)) (node (node (lf 26940786663461) (lf 7600923341861002149928) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 129753110380600) (lf 1630279) (lf 1630279)) (lf 16577798375) (lf 3449251))))) (node (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 7822320299542938452008) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503794375) (lf 1071960076145508412) (lf 15503794375) (lf 15503794375)) (lf 16577781927)) (node (node (lf 1138699) (lf 1008911880586788928) (lf 1138699) (lf 1138699)) (node (lf 16040583345) (lf 8265060189303468556360) (lf 16040583345) (lf 16040583345)) (node (lf 131405532717199) (lf 8781496952580097933360) (lf 131405532717199) (lf 131405532717199)) (lf 16846332147)) (node (node (lf 114909770817673) (lf 8265096187314162008080) (lf 114909770817673) (lf 114909770817673)) (node (lf 34638441930791) (lf 6936741458422261956616) (lf 34638441930791) (lf 34638441930791)) (lf 974871) (lf 8523620417)) (node (node (lf 12550627467) (lf 864793387331960860) (lf 12550627467) (lf 12550627467)) (node (lf 35738356211743) (lf 8781695092272004923406) (lf 35738356211743) (lf 35738356211743)) (lf 15101305037) (lf 3408183))) (node (node (node (lf 1409392645) (lf 864780748853870616) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 9371810780636921724982) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 801730897383931940) (lf 128107132035269) (lf 128107132035269)) (lf 7449960491)) (node (node (lf 9887797105876965343236) (lf 113262784872526) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4362477609) (lf 9371954912317672259668) (lf 4362477609) (lf 4362477609)) (node (lf 53331750395977) (lf 8781496953679609561138) (lf 53331750395977) (lf 53331750395977)) (lf 17114783987)) (node (node (lf 1946361877) (lf 9371657641756916432920) (lf 1946361877) (lf 1946361877)) (node (lf 31339772715033) (lf 7674701293364533772296) (lf 31339772715033) (lf 31339772715033)) (lf 1777753) (lf 3211529)) (node (node (lf 105014166282395) (lf 927853678659469340) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325111) (lf 9002749779680795328532) (lf 12819325111) (lf 12819325111)) (lf 1013431976714764496) (lf 3375433))) (node (node (node (lf 2617319431) (lf 139651063988252) (lf 2617319431) (lf 2617319431)) (node (lf 1925291) (lf 9371810782835944980538) (lf 1925291) (lf 1925291)) (node (lf 15772262603) (lf 8781496945983028166692) (lf 15772262603) (lf 15772262603)) (lf 1941733)) (node (node (lf 13892722831) (lf 837748699420655632) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 122608297689144) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085556937) (lf 1062977062656868408) (lf 123709085556937) (lf 123709085556937)) (lf 2056427)) (node (node (lf 3691241495) (lf 7600923333064909127704) (lf 3691241495) (lf 3691241495)) (node (lf 67624193450035) (lf 9002749775282748817420) (lf 67624193450035) (lf 67624193450035)) (lf 14564270233) (lf 3490073)) (node (node (lf 1008894837821472912) (lf 7822239229252087496734) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4362543153) (lf 8781496937186935144468) (lf 4362543153) (lf 4362543153)) (lf 1892547) (lf 3375445))) (node (node (node (lf 84122371432583) (lf 878307492936286266) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906349233) (lf 7600977398250670227520) (lf 15906349233) (lf 15906349233)) (node (lf 114912724033677) (lf 1098971775351849002) (lf 114912724033677) (lf 114912724033677)) (lf 7449976881)) (node (node (lf 10035389073414974177288) (lf 7822257235954015617040) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7852154901) (lf 6936642379230459625480) (lf 7852154901) (lf 7852154901)) (node (lf 102762974726248130400632900) (lf 8781713156148537688168) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1126034063100707004)) (node (node (lf 88520954929301) (lf 864777994168942620) (lf 88520954929301) (lf 88520954929301)) (node (lf 9224227824150619963546) (lf 8781532961585907662860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1826971) (lf 3326245)) (node (node (lf 1026913085091496068) (lf 927828392710619166) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926090784102505085681668) (lf 96767761121328) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16443580645) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 9371954888128416448552) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 6494001601647080685604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121032745)) (node (node (lf 9597722763) (lf 105564055994432) (lf 9597722763) (lf 9597722763)) (node (lf 12819193999) (lf 9371900862525073948744) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125265038) (lf 8707908134668730171440) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9224480056519836713138)) (node (node (lf 7674638247921714299016) (lf 9371954874934276915216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93696104730988573316399126) (lf 7674638242969750470664) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1777863) (lf 794689)) (node (node (lf 10478020865789331144716) (lf 1008908577555300380) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823216705591) (lf 87970862792724) (lf 69823216705591) (lf 69823216705591)) (lf 1810637) (lf 3391803))) (node (node (node (lf 4630814725) (lf 1144021517937393688) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289417) (lf 927841586850152502) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668971721) (lf 8560090981101837107236) (lf 128107668971721) (lf 128107668971721)) (lf 15906726059)) (node (node (lf 9731940485) (lf 123156242038880) (lf 9731940485) (lf 9731940485)) (node (lf 1450153) (lf 950373879711924232) (lf 1450153) (lf 1450153)) (node (lf 53331750395921) (lf 9003056040948131495986) (lf 53331750395921) (lf 53331750395921)) (lf 16577781943)) (node (node (lf 5704491029) (lf 7084369463003828371480) (lf 5704491029) (lf 5704491029)) (node (lf 8120705081) (lf 8781587002582412951560) (lf 8120705081) (lf 8120705081)) (lf 5973385241) (lf 3293453)) (node (node (lf 8191210140627843072142) (lf 1008919572671741980) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 6936768486617095995412) (lf 17114325179) (lf 17114325179)) (lf 1013431976446263456) (lf 3539273))) (node (node (node (lf 11208302727) (lf 927848736225869854) (lf 11208302727) (lf 11208302727)) (node (lf 15772115115) (lf 7822347331036307374138) (lf 15772115115) (lf 15772115115)) (node (lf 44535388921925) (lf 6936768496512700645414) (lf 44535388921925) (lf 44535388921925)) (lf 13503584176538450182222)) (node (node (lf 7600770206283894702214) (lf 954842291477118992) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089971177395601554) (lf 630578718380752904) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 941365585509941392) (lf 8707800054874742849596) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114816699)) (node (node (lf 12282175639) (lf 9371810764144247308312) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 8560081960708442816524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 680011) (lf 3440925)) (node (node (lf 1008911880453030032) (lf 7822257243650597011486) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 869299194305052832) (lf 747687708834709540) (lf 869299194305052832) (lf 869299194305052832)) (lf 1925283) (lf 3490133))) (node (node (node (lf 92918464454789) (lf 102265521111098) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906152589) (lf 9371864829330008408128) (lf 15906152589) (lf 15906152589)) (node (lf 8707854109071898132676) (lf 801737494453698608) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 893033)) (node (node (lf 79724190736521) (lf 7600923328666862616592) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825508373) (lf 1071944681372106760) (lf 3825508373) (lf 3825508373)) (lf 134705007206549) (lf 115457101795695841518534718)) (node (node (lf 119307817394313) (lf 86869471903772) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738222026781) (lf 6567779558648170446862) (lf 35738222026781) (lf 35738222026781)) (lf 2056395) (lf 3326247)) (node (node (lf 11342766215) (lf 1008893186003435550) (lf 11342766215) (lf 11342766215)) (node (lf 117111747322053) (lf 846774597218435122) (lf 117111747322053) (lf 117111747322053)) (lf 15906676933) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 864780748316999696) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 837769594302578742) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877828) (lf 6567806592340562624548) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 128108541542600)) (node (node (lf 13624270987) (lf 1144019869408149568) (lf 13624270987) (lf 13624270987)) (node (lf 16040583335) (lf 9371954907919625748556) (lf 16040583335) (lf 16040583335)) (node (lf 53331750412365) (lf 846774590507515954) (lf 53331750412365) (lf 53331750412365)) (lf 8121131093)) (node (node (lf 10134659219) (lf 837753097467166744) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 9002812823478508863496) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 2023635) (lf 3227907)) (node (node (lf 10478164998020038557708) (lf 918839882200645660) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 106115691405471) (lf 1071944682177413140) (lf 106115691405471) (lf 106115691405471)) (lf 778271) (lf 3375425))) (node (node (node (lf 13221568645) (lf 105564055535644) (lf 13221568645) (lf 13221568645)) (node (lf 1044931881915957384) (lf 1008906380142968886) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7969930299079227113608) (lf 846766893926121508) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15772246187)) (node (node (lf 17043571204107) (lf 139651063988344) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879653521) (lf 1004400584444756004) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 936852081955274808) (lf 5436416017) (lf 5436416017)) (lf 8121032761)) (node (node (lf 954846693886673028) (lf 9371765728147973521432) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524816023577) (lf 6051198665889813790732) (lf 66524816023577) (lf 66524816023577)) (lf 8120901705) (lf 3440913)) (node (node (lf 123705863954585) (lf 1144030862041055260) (lf 123705863954585) (lf 123705863954585)) (node (lf 140200551833759) (lf 9002812830075578630164) (lf 140200551833759) (lf 140200551833759)) (lf 106994141370981130044981282) (lf 3457357))) (node (node (node (lf 40133315338245) (lf 864783498371137576) (lf 40133315338245) (lf 40133315338245)) (node (lf 11476967565) (lf 1008908579166224442) (lf 11476967565) (lf 11476967565)) (node (lf 100344827939109294114947140) (lf 1044926379994841126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140203773452495)) (node (node (lf 44531361898509) (lf 7822131135164449013776) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825623077) (lf 8707493781512778776584) (lf 3825623077) (lf 3825623077)) (node (lf 696403) (lf 8781713131959281877052) (lf 696403) (lf 696403)) (lf 16846266557)) (node (node (lf 12282159239) (lf 927825094175735832) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 846753699786588172) (lf 138001394393267) (lf 138001394393267)) (lf 1007643) (lf 3359007)) (node (node (lf 1351843) (lf 7527136360068471586846) (lf 1351843) (lf 1351843)) (node (lf 106115624206496) (lf 846766900637040676) (lf 106115624206496) (lf 106115624206496)) (lf 8929278100447367282850) (lf 3424599))) (node (node (node (lf 110512261177481) (lf 900827140743299136) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062952877965000844) (lf 9371873836529263165504) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8707854109071898083468) (lf 936845484885475376) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 892977)) (node (node (lf 114908697059465) (lf 9371810759746200797200) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852236837) (lf 738665109437841416) (lf 7852236837) (lf 7852236837)) (lf 9003002018649834406036) (lf 1148555359906676926)) (node (node (lf 1269787) (lf 900812289282998300) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 9002812826777043746830) (lf 12953559227) (lf 12953559227)) (lf 1810525) (lf 3178801)) (node (node (lf 127005875298439) (lf 7084387486198430908456) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 107762877497400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15369543845) (lf 3252619)))) (node (node (node (node (lf 7158066364012550996100) (lf 107212048367632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728186064937) (lf 7600923349557583544374) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485861384) (lf 792723698129174564) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 128108541313192)) (node (node (lf 42333143932939) (lf 1144024269602144328) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071961176731369638) (lf 9371900865823608832078) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523123217) (lf 1062947375842525234) (lf 44535523123217) (lf 44535523123217)) (lf 2023543)) (node (node (lf 12013756563) (lf 83570937004056) (lf 12013756563) (lf 12013756563)) (node (lf 3825655833) (lf 7674692286165279014920) (lf 3825655833) (lf 3825655833)) (lf 2023623) (lf 3482023)) (node (node (lf 10551960982613777399822) (lf 105561169854492) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117047) (lf 738671706507608084) (lf 140200686117047) (lf 140200686117047)) (lf 1826975) (lf 3547567))) (node (node (node (lf 11074183301) (lf 113262784528412) (lf 11074183301) (lf 11074183301)) (node (lf 1342130966965346338) (lf 7600923351756606799930) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 5302231115) (lf 1062939679261130788) (lf 5302231115) (lf 5302231115)) (lf 1639370194860933196)) (node (node (lf 9961593097067773902854) (lf 684626316250775568) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12953460881) (lf 950362887279837232) (lf 12953460881) (lf 12953460881)) (node (lf 114912858316945) (lf 1098982770468175928) (lf 114912858316945) (lf 114912858316945)) (lf 8523833403)) (node (node (lf 116558434312324) (lf 837753101628162072) (lf 116558434312324) (lf 116558434312324)) (node (lf 34638710399019) (lf 9002677717688710758412) (lf 34638710399019) (lf 34638710399019)) (lf 14564368585) (lf 3375385)) (node (node (lf 123705863905425) (lf 7084306415907579953182) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362592305) (lf 936830091722686484) (lf 4362592305) (lf 4362592305)) (lf 1876163) (lf 3408207))) (node (node (node (lf 40134926082057) (lf 927848737836482614) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685025445) (lf 7822320312737077985344) (lf 12685025445) (lf 12685025445)) (node (lf 100344827939109294114897932) (lf 8781496947082539794470) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1144045712696983758)) (node (node (lf 26939175837705) (lf 7084369458605781860368) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094058517) (lf 8781289765007005958152) (lf 4094058517) (lf 4094058517)) (node (lf 1990867) (lf 9002947964452679057476) (lf 1990867) (lf 1990867)) (lf 137455329968348)) (node (node (lf 10330573028832560988180) (lf 1008889887468552216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 102816351084699) (lf 1098955282677432332) (lf 102816351084699) (lf 102816351084699)) (lf 2056413) (lf 3490079)) (node (node (lf 1351717) (lf 864777997927317534) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 91270202982438) (lf 1630403) (lf 1630403)) (lf 7315693605) (lf 3539291))) (node (node (node (lf 7379454313395251101828) (lf 927848738507571264) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819243175) (lf 1008911877701107776) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465358) (lf 7231970450385677025328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7047094321)) (node (node (lf 97317584773261) (lf 8265042144118633463824) (lf 97317584773261) (lf 97317584773261)) (node (lf 11363716799950966112276) (lf 6494001586253917896712) (lf 11363716799950966112276) (lf 11363716799950966112276)) (lf 729111) (lf 8523817057)) (node (node (lf 10671579283) (lf 864791188308672540) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 8707709957593427836942) (lf 1564735) (lf 1564735)) (lf 6241820749) (lf 3424565)) (node (node (lf 31338833174565) (lf 7822284270745919422504) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302198343) (lf 134151156957240) (lf 5302198343) (lf 5302198343)) (lf 15638257863) (lf 3473785))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 7822347321140702724136) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490512007) (lf 1062957274937262148) (lf 13490512007) (lf 13490512007)) (lf 15503777959)) (node (node (lf 1006739467) (lf 1008911876090257472) (lf 1006739467) (lf 1006739467)) (node (lf 16040468623) (lf 918844283200045128) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125297862) (lf 8707718983484380266544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16443662515)) (node (node (lf 114910844559497) (lf 954842293893496848) (lf 114910844559497) (lf 114910844559497)) (node (lf 93694038668630720082395158) (lf 7674611221371986198536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 103367511432038938879508502) (lf 991329)) (node (node (lf 837756402512576650) (lf 918836583665713180) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956087) (lf 738678309751390228) (lf 69823350956087) (lf 69823350956087)) (lf 1843421) (lf 3424567))) (node (node (node (lf 2483134469) (lf 878307490654584856) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289447) (lf 900819989085880374) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455598217) (lf 6936777502612443775012) (lf 114912455598217) (lf 114912455598217)) (lf 16040960235)) (node (node (lf 9887797112474035109892) (lf 1144027568137027662) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3288670225) (lf 1144030862041350228) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 9002857882564526833714) (lf 5436448841) (lf 5436448841)) (lf 16577880247)) (node (node (lf 46731190542357) (lf 7084306412609045069848) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 7674728314962298044424) (lf 66524279136281) (lf 66524279136281)) (lf 6510288981) (lf 3227913)) (node (node (lf 8191075032088930599054) (lf 954875276826345500) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911309471) (lf 6936741465019331723284) (lf 105015911309471) (lf 105015911309471)) (lf 8302034753247350751392) (lf 3408201))) (node (node (node (lf 2617368583) (lf 878304192522305566) (lf 2617368583) (lf 2617368583)) (node (lf 12550758539) (lf 7822320309438543102010) (lf 12550758539) (lf 12550758539)) (node (lf 15772278987) (lf 9002857874867945439268) (lf 15772278987) (lf 15772278987)) (lf 1941709)) (node (node (lf 10671480971) (lf 864770297587531792) (lf 10671480971) (lf 10671480971)) (node (lf 133603213631667) (lf 1044949469739245648) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085556881) (lf 1099005860212703288) (lf 123709085556881) (lf 123709085556881)) (lf 2056379)) (node (node (lf 10268893331) (lf 7822284261949826400280) (lf 10268893331) (lf 10268893331)) (node (lf 94902964506261946789871642) (lf 6936723446222775697420) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 761931) (lf 3522841)) (node (node (lf 1008911880453079192) (lf 819742001653530654) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11806208975238779568176) (lf 9002857866071852417044) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1892515) (lf 3391829))) (node (node (node (lf 92919001325703) (lf 927848738104918074) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906250893) (lf 7822338327135587500096) (lf 15906250893) (lf 15906250893)) (node (lf 121510062301325) (lf 7674692304856976687146) (lf 121510062301325) (lf 121510062301325)) (lf 909417)) (node (node (lf 10035389090457605750796) (lf 837748703581650960) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4094107685) (lf 7674512142180183867400) (lf 4094107685) (lf 4094107685)) (lf 102762089264516544363790356) (lf 134156258083004)) (node (node (lf 84122774184073) (lf 900806791724777500) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227823600260169882) (lf 8707908114877520871436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1728715) (lf 3162407)) (node (node (lf 10847144912192706764834) (lf 8265096195010743402526) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 97926681079912863791333380) (lf 846773497706807344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241477) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 31339370061861) (lf 1144006672785539112) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 747687701855387684) (lf 1646665) (lf 1646665)) (lf 66527500509225)) (node (node (lf 10403029131) (lf 105561169879104) (lf 10403029131) (lf 10403029131)) (node (lf 16040583339) (lf 1144024264971583560) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092016033906830) (lf 8781695110963702595632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007157)) (node (node (lf 7674638256168252850316) (lf 1143993478646005776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 855784546461073558) (lf 8560081958509419560968) (lf 855784546461073558) (lf 855784546461073558)) (lf 2023641) (lf 3187075)) (node (node (lf 10478164980977407000588) (lf 102262634922012) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216705567) (lf 846764700808478740) (lf 69823216705567) (lf 69823216705567)) (lf 794719) (lf 3506491))) (node (node (node (lf 9463472261) (lf 92369915805724) (lf 9463472261) (lf 9463472261)) (node (lf 792726454291169416) (lf 8265096208204882935862) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107132035209) (lf 8707664933691781955620) (lf 128107132035209) (lf 128107132035209)) (lf 16846282987)) (node (node (lf 13758505101) (lf 123158389522528) (lf 13758505101) (lf 13758505101)) (node (lf 1581233) (lf 1004417075240370184) (lf 1581233) (lf 1581233)) (node (lf 5436448785) (lf 9003074055346641010738) (lf 5436448785) (lf 5436448785)) (lf 1144050111280365750)) (node (node (lf 117108257235091) (lf 7822239225953552613400) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825541145) (lf 9002947931467330224136) (lf 3825541145) (lf 3825541145)) (lf 6510288969) (lf 3211535)) (node (node (lf 8191210140077751713934) (lf 113257751363612) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 801722101290909716) (lf 140200551866527) (lf 140200551866527)) (lf 843877) (lf 3375437))) (node (node (node (lf 13356032135) (lf 89620801847326) (lf 13356032135) (lf 13356032135)) (node (lf 11879669925) (lf 8265096210403906191418) (lf 11879669925) (lf 11879669925)) (node (lf 59928551710789) (lf 8560081975002093977638) (lf 59928551710789) (lf 59928551710789)) (lf 140203773485263)) (node (node (lf 1187857) (lf 1008885487810871312) (lf 1187857) (lf 1187857)) (node (lf 1089973376418857106) (lf 6936606350433440595976) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1008921229322190992) (lf 8781587031169715273788) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16846315707)) (node (node (lf 10671546515) (lf 7822320290746845429784) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559987) (lf 801717703244398604) (lf 105016045559987) (lf 105016045559987)) (lf 679963) (lf 3473693)) (node (node (lf 303139) (lf 837756400163045406) (lf 303139) (lf 303139)) (node (lf 106115624304816) (lf 792723705108496420) (lf 106115624304816) (lf 106115624304816)) (lf 1990851) (lf 3539285))) (node (node (node (lf 110512261111941) (lf 107214866939962) (lf 110512261111941) (lf 110512261111941)) (node (lf 846773498378748044) (lf 7822347334334842257472) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8117504253868195217548) (lf 6936777509209513541680) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7315726417)) (node (node (lf 88520417992845) (lf 7822284257551779889168) (lf 88520417992845) (lf 88520417992845)) (node (lf 7852204069) (lf 6125057697579801018376) (lf 7852204069) (lf 7852204069)) (lf 134704470204565) (lf 140204310388927)) (node (node (lf 972865490711134356) (lf 1144001175226662940) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4094124061) (lf 6936714440123032567822) (lf 4094124061) (lf 4094124061)) (lf 1663131) (lf 3162411)) (node (node (lf 15503532199) (lf 1144001175227400222) (lf 15503532199) (lf 15503532199)) (node (lf 125907571875973) (lf 936846589766008882) (lf 125907571875973) (lf 125907571875973)) (lf 15906676901) (lf 3309933)))) (node (node (node (node (lf 1597579) (lf 878307490117713936) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 9371783759039157452854) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135164195684672269221896) (lf 765702100364902436) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 128108541542568)) (node (node (lf 11476885643) (lf 1144019866924638272) (lf 11476885643) (lf 11476885643)) (node (lf 16040386703) (lf 1144026463994839116) (lf 16040386703) (lf 16040386703)) (node (lf 5436465229) (lf 855781789896474674) (lf 5436465229) (lf 5436465229)) (lf 16443662549)) (node (node (lf 10403094675) (lf 864774695634042904) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220062870) (lf 846751500763332616) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1827015) (lf 3252619)) (node (node (lf 1302559) (lf 927847081589604380) (lf 1302559) (lf 1302559)) (node (lf 140200686117051) (lf 1098966279941685268) (lf 140200686117051) (lf 140200686117051)) (lf 1843423) (lf 3408193))) (node (node (node (lf 10000375941) (lf 107215269134364) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881915941000) (lf 1144014369366933558) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560262138234951729288) (lf 855774093315080228) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9224444023324234301610)) (node (node (lf 43431850270731) (lf 684626310076760080) (lf 43431850270731) (lf 43431850270731)) (node (lf 12953460881) (lf 950362886474530852) (lf 12953460881) (lf 12953460881)) (node (lf 6510223377) (lf 1044938474622779448) (lf 6510223377) (lf 6510223377)) (lf 8120901689)) (node (node (lf 116558434312338) (lf 7084387477402337886232) (lf 116558434312338) (lf 116558434312338)) (node (lf 66524279021593) (lf 6567707499954620760076) (lf 66524279021593) (lf 66524279021593)) (lf 5973286937) (lf 3457297)) (node (node (lf 106113677910161) (lf 123153356161052) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114325151) (lf 846758097833099284) (lf 17114325151) (lf 17114325151)) (lf 1892581) (lf 3490125))) (node (node (node (lf 22541666230281) (lf 878304194132918326) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906201765) (lf 9371954898024021098554) (lf 15906201765) (lf 15906201765)) (node (lf 100344237589254090412032012) (lf 7674692302657953431590) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17114718439)) (node (node (lf 26939175854089) (lf 711647914015047696) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825623061) (lf 8781280757807751200776) (lf 3825623061) (lf 3825623061)) (node (lf 679955) (lf 8560226106682844512324) (lf 679955) (lf 679955)) (lf 16443613373)) (node (node (lf 1253401) (lf 8265096191712208519192) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 855760899175546892) (lf 105015911276715) (lf 105015911276715)) (lf 104576584825608356753915930) (lf 3408159)) (node (node (lf 1368227) (lf 7600923336363444011038) (lf 1368227) (lf 1368227)) (node (lf 106115489988768) (lf 936838893184614436) (lf 106115489988768) (lf 106115489988768)) (lf 7047258149) (lf 3473751))) (node (node (node (lf 110512261243017) (lf 918839888039215168) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877964951692) (lf 8265096213702441074752) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1695823) (lf 1044931877552980016) (lf 1695823) (lf 1695823)) (lf 7315529777)) (node (node (lf 114909770817679) (lf 7527172381168909221904) (lf 114909770817679) (lf 114909770817679)) (node (lf 7852236821) (lf 6936714436824497684488) (lf 7852236821) (lf 7852236821)) (lf 9003002017000365523092) (lf 1148553160883421374)) (node (node (lf 2080612379) (lf 1008898681950502940) (lf 2080612379) (lf 2080612379)) (node (lf 12953559227) (lf 846754799298215950) (lf 12953559227) (lf 12953559227)) (lf 6510321749) (lf 3211569)) (node (node (lf 8486322021408760414342) (lf 7379562412976084877352) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670170696942895236) (lf 114359947362360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449927719) (lf 3375481)))) (node (node (node (node (lf 1089541) (lf 1144021517400522768) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 7822284278442500816950) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147973) (lf 6936768495413189017636) (lf 128106595147973) (lf 128106595147973)) (lf 128108407095464)) (node (node (lf 15944059559941) (lf 112163273244748) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071953479747289230) (lf 1008919574282502222) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 6510223439) (lf 1098976173398360114) (lf 6510223439) (lf 6510223439)) (lf 8523817079)) (node (node (lf 7748434236364146507923) (lf 7084261376612771282968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 8560136001704948105224) (lf 8120639543) (lf 8120639543)) (lf 1630359) (lf 3514795)) (node (node (lf 10551960982613777367054) (lf 1144019866924613660) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 6936714443421567451156) (lf 12953575583) (lf 12953575583)) (lf 1843297) (lf 3178821))) (node (node (node (lf 13221666949) (lf 10939727900) (lf 13221666949) (lf 13221666949)) (node (lf 1342130965958639626) (lf 7822284280641524072506) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 7181279307) (lf 1098968476816965668) (lf 7181279307) (lf 7181279307)) (lf 15906726093)) (node (node (lf 87420906365067) (lf 9371630615761105649680) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 1004406082808283184) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 1044949469739221048) (lf 123709085573321) (lf 123709085573321)) (lf 8255266875)) (node (node (lf 1237015) (lf 9371783742546483036184) (lf 1237015) (lf 1237015)) (node (lf 67624193466427) (lf 87970325921804) (lf 67624193466427) (lf 67624193466427)) (lf 14564368537) (lf 3408153)) (node (node (lf 123708011454617) (lf 7822176178857304195102) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222010417) (lf 1044916484390191124) (lf 35738222010417) (lf 35738222010417)) (lf 1876131) (lf 3440975))) (node (node (node (lf 79790579942186610048679940) (lf 100066497855542) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879620749) (lf 8265042170506912530496) (lf 11879620749) (lf 11879620749)) (node (lf 130306155323595) (lf 6936768498711723900970) (lf 130306155323595) (lf 130306155323595)) (lf 7449976937)) (node (node (lf 44531361882121) (lf 7822239221555506102288) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852236851) (lf 6051198663690790535176) (lf 7852236851) (lf 7852236851)) (node (lf 1728659) (lf 8707908145663846449220) (lf 1728659) (lf 1728659)) (lf 137455329968316)) (node (node (lf 84628054252196339615170568) (lf 1143997876692516888) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001260109995) (lf 7674692288364302270476) (lf 138001260109995) (lf 138001260109995)) (lf 1810587) (lf 3522847)) (node (node (lf 10773348921001831055364) (lf 9371810767442782191646) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663171) (lf 846768000148668454) (lf 1663171) (lf 1663171)) (lf 7852564517) (lf 3318163))) (node (node (node (lf 7379454317793297612932) (lf 954868685058244672) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879637135) (lf 9371954901322555981888) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929432590) (lf 7674692308155511570480) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 663601)) (node (node (lf 114909770817677) (lf 7600977371862391160848) (lf 114909770817677) (lf 114909770817677)) (node (lf 11363716799950965997588) (lf 6936723444023752441864) (lf 11363716799950965997588) (lf 11363716799950965997588)) (lf 680007) (lf 8523817025)) (node (node (lf 10671579275) (lf 1008906378532012060) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244535) (lf 7674701296663068655630) (lf 35738356244535) (lf 35738356244535)) (lf 6241820701) (lf 3506485)) (node (node (lf 22542605918217) (lf 8265006128515753967656) (lf 22542605918217) (lf 22542605918217)) (node (lf 6912811079) (lf 936852087324147772) (lf 6912811079) (lf 6912811079)) (lf 15638257831) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p21571 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16741cd8153035105fe3f38751032102fe0bf80bf034d1c8619587208c5714b426a862a8e531f9c3cd472189aa14b40a0812902ba1cf439f880b100e1d543e3819b0a9613a238bc80b10111c4e068818e87530e9c0a98cf4847b0ea411e47118b2a0e040bd819a87ab0adc1ea470f8f8e1b9e40387a68dbf04b40c8463d8ff61f22315c4e902ba181e3e388070e7d18163e388070ead177e27487c90ff61d340c845d78bf21bc22e6c0bb01d116c63f3875c8b5f201c3a544ed8b0e16a223ac17719f211ae0c883c38eaa202c3a4435f829233d20efc02d03bd0d562c483ed09e50d4630386050a4508f636680a78d561bca04fc5c90b9a0474167402b8bca185a00fc01f09da2c4a00fc23d1632027c57c801f06a22c1a00fc46b06720d541a9802b161a027c57c8b19041e073c17682ef15ce2cbc00f835f03be1d84401876f014e11d21afc09f15f22ab455785e10bba2c9c595803f078634a21a8c35106bd08f658c809f15f20bb41778ae706e62cba015c46b04a22c1c1318ad10112027c57c802704ca2cac31185dd1632073c015827d160207f411e81de805711ac128802b160d0dce0ed837288d72c6404f8af906bf0b9c58e433d8c4a0c12015c09f15f2073c1328263165600ac5684305811608fa11ec35f0ec108ee2c184f483cf093c3b0402b8c4602241af81e6803f027c57c801f005a00ac5938ae709de046409d41e78112027c57c8027164a073c3b081e7047e08ec2d88623067a33a45958b1d04ca18aa0f3c23d16021dc438987690ec2027c57c8027164a027c57c81cf08d633a42d781e7060a2c62235c09f15f207f458c423d8ec2027c57c802703ae11ac59485ff09da2c4c2eb8ce90bbe2c9c11e8b2b03f218a2315cb0d041e2c62314c5e30c2d08f61ec809f15f21d840138ce903f21fac3cf862308a608f41f38b2f081e179430c45df813e2be42ef8b2f16320bb45738119007e13bc09d45df813e2be41778b188baf027c57c85dd0bbe17845958b2f164e1a1c1ed8cf689db027c57c82d5163111ae3b0809f15f2009c2eb8ce9042e2c62231c03f1a5106160c28183003905563b9815519890fe63ba82aa87cb1c4400043c388d6118c2b943bf8e421d1a135c6df0aba1b9a123c3db07f1013e027852283eb17e430c41e38bf2185a04fcb1903c62c4c123809f067207540fa8b2b04d62c7417482eb15ce2cbc1b9c1191a610d7e387876f047d0d764018766848f074c5838257048d027e04f81d5048e17bc0f2826b007a2c741e18ae686af075402085f503c908f62ec84530c79027e04f8b1303c72c641698b1d04d6091a0aac7170ed5029e311823c813f2c640aa8b0703c61e8457381f9014e2c34394876f0e1e1dd43c8879f048e09ac1368b1d15a20bac1df8b2f013e0aaa124c6290c5615ca04fc0a7161a1eac27084ef06e62c9c050809f07b219ec33583e516522cb420788f8848f2cac0fac0a70e5905563d08ae7023207541298b1d02aa34c40fa415584a62c740f1835706be0d74123824902aa1a1c0fa4155963a05540facb2f05d62c620aac1d519d6046401e8aad155e05541ef857309da04ea0aac5d5003a07d42ea801d0d5a055418b43c385d22c621b9c3c306e51e863d08b188e531ca411e8ad10c4609b459547a1814e0ba458e826b16561cb633a8b0c8e53022411d471b8ed2176e402877088eb1b5c595425f87b601042fa83f484bb0f6c02085f507ed093e401876e8483163423a40a783aa098412e825f049e2cac58e8ad1160e029c1208b270bea0ab40f243eb8e5a1c6c3f7863c86831fd43d0424184be2b4401482611656114c2ed83d904ba2c741278b07014e022431181d303aa0ab40f285bb0be62cbc31e87eb0fda1c3c38b876f0f4209041f583390682138c5898d2f15cd029e044862303a60754003801f008200f45938ae707b2176c229818b014e1ca4395870f0e2e1dbc3d0824107d60ce41a084e316262cbc698c687059d1d8e3fa87629a5f04641674cc583a6011c0f44a838e6223fe405875491f317e467f47ff8bce18523fec5ed0db91eae343869a8e8b1bec531449b8e8a12d4253849a8e8b1d1424d849711f11d1625784a31505126e47f849b11ed1c7e11a822f0bd2185238ec0990ae5057e3fe87ff0e3a1c7c3d587450836140c0af4c798fe61eaa30fc5970a8213242d3461d8c3e16dc30e4afb8b2e136429d85228cfb081c0fd8afa8853165c25d84430911107e214841f0a4519be337867d0cee3312337cc770cde31e2696cd270cb934ae68081af02fe0072694c3db09de17c41fc4d278c6218bc2b94d258a8a05c2691c54502e5348640387c69a3f15fc2738d1d831e346e3e48d198ff61d3268bc57b031e16843a588070fc5345621e84569a2715042cb84bf1a1a156c2d24d118b32100c22184b90911343e363824306f20d92686c4030b2e12fc2444d0b8d9a1bd2684c597098a16142d24d0782c234163aa880b0e79203e3ae87e7101d340e0bc836f06950d8e31a857286c30d8c2b883609a03053c0be81ae99ff179430a4cfd8c7e190c2ea4cfb855212bc05080e699f316540bb8cee99ef190432285d499eb06040d44cf386320dfc678c2c1061533be1c2809299db33b4195831d144533b64a583191265024e0a2819a811f023c049857299d704641664ce9839e077a673c0370161) (ReplayFast.packedGroup 6 0x11ea6dfc03507e536f60a08177033136ee3f088ff033136e61f184e708aa36de3da87ca9b1315f41f18d8909cd36d629d8b2e9b67105437384549b630ff46a44daf829e00726d6c56f091d36ae2f883f49b53110c2434da78b0e16aa6cdc55308f5364e38784169b1f18e413547f18d821bd238cc581024e33ac1f187f08b6b1c642da4d8d9a42355a6b4c5410b49354629c8d509a57179c1fa465f8cbe11e2303c60702b5347e2c1853b0b49345e1be8d3e90171b043784807887a11e2402c57b1b191fee01f83f48feb162c27847f381820e9a3f8c60709cd1fa62c285a48e4b192c23c43e587ca1c923f3c031006a13ca3eec5911b351f6e29f8d8e8fb312746b4476f8afe1dba235c59508d51dae2bf876a82bf14dc0af47d78b3a34aa3cec4d51a3d163e2c78d168e431654390467d85ee364a259c58f0965077e2f081de860b0744182423f840a19f20cec595033907a60e881e883a7074c11f43e787b20f9a1f4c3d907d111ee2c8847a89d3135427444e589aa13920d0c595034106662ca8198833f16540cf46ed8b261bb223fc59108fd11e62c8847888fb164423e41138f3a044a3c0c79d0f011d463f3875080031fd400047278fea1c9a1f2c80507c91ed63f987b48e6f1fcc39b473b8ff61cea3bec7fb0ef91f4e40387d28f63201c3d8477b900e1dea3eac80b0fa91e2e405878a8f271e4c3f847a38f261e8a2dac7e90b69155e3ee85568fab1f642ab47d38fb6155a283c7d70a0d1cee3ea85068e2b1f4c28341138e76044a000c715000136960a2819b8b2a066a6c6c5330b43163c2d04cef8b2a33ba2ebc59b0bad200e0ed880289db166c276433d83a60cf23d5c5f30f5534c60ed8d309a17166c68541e583aa07921f8c3db07e10fde1ed83f68d1b1374346411f89be047a0fbc1d703ed16ae2cb85aa8b53165c2d445a78b2e169a2d2c5970b4913de26c84f689e71364279444987be11221f9c3db07e50fd61ed83f48913166424445ad8b2e16b2206c3dd0819122e2cc848a890f1664243448d8b321232247c599091d1be62cd86f88de3166c37846f58b361bd2167c1db059d0b460ed82d0859b076c16642c983b60b22165c1db059506b62ce81ac834f16740d341a98b3a06a20d5c59d03551bce2cd86f28def166c37b4d4b8a8236321d3c3a71a952ab63528aac9a1315046844d018b3a34026d1c0c5085136860a983b1035f16740d74d9f86fa1fba6cec4050a45366e0cc855308f53666221847095c70be45714d97820a02022ebc6a90bad365636080a6965304a45944d9385e20be461a4d918f1a1d5a6c7c16f02e604bc03240bf8b3a02fa6c6c5970b0a13142d347b78fce1eda373c6e70f61362e0a681709ae3166c3668d709b131c3c20a406b80d61ae26c3c149164936163f581589b07110c6c0c585097611b26bfc1b507510d7e2cb81b506bd1fbe2ca814103351ea62bf81270fdd1b1636286c30ba91b962af85710dc91d763fd87a88e531d7439483c69afb35ac1e347538f3a1d4a6bdc57f024e05643e487ee9af31d3457381588e971d2c3f14d778d7a0e34593474b900e1d2c6a34d6980b635a26bac6390dc5029e2ce83b5014d139e26a84e69ae702840c947ed824a160429b87ec9ae30eb43794d6f8afe353a6b6c05b01d535ae2d787969ad3183c07487a90ff61cd26b3c369032135961fe841a9ac7058c3984d438b02350a2efc57f0bbd1f7e1f184148e3300043ef87189ac305040ae44f589b2162c27a4d5f80ae0582049c5950722024a11ec59b047935760a68d228f9b1f9c3e647398f3a1ce23ddcae70e69058e40587ba82b3058c27e81589ab7161c699c597036a34ca6accae70f31355e26a852b025a1a542bf84e89aab028424c80e686ab13641aa460f8c1e14d402d83fd093a106a6a9c58d0db93546092815c99eb0e9c0a98cf49a9f04943154cf58302167467a81af1a9b03040e64ceb8a5a33aa68cc7c902b91d060ad858101421d0468c818e9a9716740a98181035d3526305841a9a8f05e41b781250321351628f851d0625350e050818e9a8304bc00e4311825a15fc34a85de861f0c3c29083109a7f1aac3b34d3d829a14fc0b743a98b3a0ea269dc5971a6501ae69087f880cb01ac032801c873b166c36086ab073a1bca69cc30b069634de3c2878d900e1e3269ac4d507c613923c1c80b0f0534ce2a185a89a5f19446884d2987fa1f4640587d10a0d344635286a90ba913d629f84f48f831fcc3e04cf180b20582566c0a100b22b32675c12702b92cbe2cb84ec965b1a8418f8cf0965715fc0938b298d2a18aa593c2c11a052c962ce83af19e92c660618d10955f0ddc5574b13856e0f3a586c05902b52c1e2ce8b06896714bc25985a0960f0e5467a423b89b208ea3afc79d0ebd2c062b886e08f0f1fec3c34af98fca2b9e3fd8740955f1b1c37047558a0e1cf440587d08e5b166c1d181a90ae21bca365c72d0ea91b2636586c90ba92ab626e86c90d19202626c84f489e31364278480382320b223f7c17906da06423f6c15d0fd706443e4c5af0e7d11ae0bb814108d6066a3e3cd0502b9020e0a087108103020400180828f431b043cfc5870dc11e462f186188ee3194432b85d48edf04b42ef476b824e177e26a85de8ed30b043ae8d030fce1e3a3b3c59b0d821bca3a3c31d06151cb640587e08737)) (q (ReplayFast.packedGroup 6 0xbcc6124eeb85ba0b6c5ce4d37863a34da774c5211dcf1bc414a86f29d6f1a1c1664c3d805e03b475b416785da0b5c60d407f80fe0bb416b8c2e80ff30f41708c9c8097012c0b3807e9ba316346e84ee58856179c01a83f69d8f13a468d8d42971f14a45c746cb89f2140c2d086cb0335330601a85e708560fd263accc118ea19c465f4b5181422d4257ec37b1db12bc62f685f104d52bbe5788213040e087c5774af195e208641008afc95e33b1c5784ee38e0e25fa1f3c40f07cd3b862c686430dc501fe018807e9a5f1d9c3608d2e9dbf08041038c1e9dbb11a42674edb82d601e276cc2af079d380e2938e029daf06cc0d4413d8a4e04f276ac36f0edd3b4e05080ea9da30dec1e74ecf89761692766c1bf165d1e0634a87809d97394430b4e559caa1d5a764c2c1169d1ff62c586990ffa13c23c0cd57025a1f3c3c082fe9d8f08346064ec5931e0b044c04e919d22271a746c1430eff14cc746417f85fa05fc3bf4ec3802604ea760c66d1935284e3838a12995b32b47608c3305e22e6a760c2ef05da2ed2656cc9f175e0be461246b18d6232b43598c9a8d631ad43588c9e96a32d3c35a8b50862314ac1884ebf8032006c6884ebd8d2a01aa2a5c03702750656004800b1a2106360c6854b03293aee2fd86ae9d7300ec75bc08d01613ad601e804109e53ace1be86491a153ac62a684789d5f1d6c3e087590b2a02ec1fe873b0a9a11ea756c65b1a153aae3ab8dfb814216046fd4ea98a720572750c4f11d422022753ccf70dc53a96165868b0d121bca751c80909e20464750c03f02653a7e2ae855f06c93a762b781ae86ab14f41aa4e9b806e00ec2794e998d8a1b8a283c7c10a0d08ce2f182329d2f344437b4af995f233aa364c6c91d2b1bcc697cd2f0de911b62b6846c9d2706040d54bed8e4601822e4c5c90d352cb65f68b2d05c20b745ea4bed97162fb41798bd09b2336441a54e918582273a3c4c38b028a1f340bd87890b6206821cac39503553a3e2c68d8f8c8e1b8a2c7c5270afe12b405085a10b1e1f8c2a987b11a42116c6c784e89d1b04942bd8d199a32351a745c483099d3a2601780b09d0f10f423e4e858dfa28ca741c6fb121939b63e68e6d1bfd36e612183609b5f060c1664d77828635da0a8c1511b5d1c96253843d07fa1c9232fc4a7087a197c6dc4e738b0a39ca3e3c1270a5a05dc3e34e81898616aa73fc52b0a6a253a73ec39f1bd703040d6472d9bd616a428785110e5937ae2af855d074637ac73dc3a30de534a60a185911a5139e63ae86b1082939de2a084c90b59372e2c883fd1b9501ae295806b09d1353e2bf81431a9d39d60bb87ee9ce7131c2d54e718a7201646e147cd828a1f32737c4490ae539b62d887889c5f393c0d04b8f8afa0f8c7174b2d971e0b6c5c347cd87162cb23e3c1450f8e36920adc3fd02b51d8e27487cd05f91cae3b1872a9cd714442d44a578df6295a731c5311cc539a60a087c70fdd24d637d89349ccf1bec4ad415b80b2056a732c1450286248a731c52b0a72255a730c42d0842148a2fec5fd0bf6148a72fc9590a662a8a72ec1410f8d396e2be845b1b6e13a2728c5e51ca139660a1815c9caf0f8c2734d778282271a650c24306c91f363e6877e89c72ec42718ca09a6f050c160838d0d4635dc69b830a8eef176c3bb4d5d80ee3572725c1251c9539562d78192827b1b2c7234137827a001c09b4d9f9b3e0f3a389c399079d181e0a081770a5a049c2bf860709d21f143e788ff0ea61c4c0cc4d8f8d1e363a729c5291b7118160cd860509d139462f1826a9c9f374c23f4e4d8ab61692725c31d02b9357e19b8d5e9c930f7c2b94e478aee1682722c521035d390e0f582308c23184430985d49c830acc1e74dfd817637f423e4df3817606623d1c17b1be51d963d187649c7f195432785d49c7b202427886dd026238ee2f683f49c731a8418f86b89c6f37ec3de4e3587c604b43ce4e33895e10f405d81990eae1d6c3d887c108b6198423e4e2d8de21bcc324837d1c5a11fa049c177012538c60bb819a881b10342914e2f89ca36dc22e4e2d8f861d7c0ce4e2b8e9223fc0b18e019c020662714cd550cca116a713c8ff033938962f883f09c471b3437c4e21824205c270fc5fd19fd387620184869c3705dc0c84e19887a1f5270bc52102dd385601d85f107ed384e05d819c9c230ff440340c987ee17b423840c7835e031c064801c9c1f1b2c2d04e0d8d7618e436e4e0b858e1a32704c0cf039117d62fa82469c0f12b42d04e039c0613a2702c4e71c0734843f185a09c03140c23d4d759aea116a6ffc38b02f636926fec553033137ee2d7818e95f32be44024df98d8237de35583b30de537d60a1832719d50ed61da81a89be70e3c3f74df180760fd26f7c7e7046d056e0a080bb02b637b657387dc9bd714840d44de987fa02ec6f487dc8c0f181c2744de98eba106a6f3c5410b5137961f0812109e5378e2b684729bc3116c6efc7b50e9d377636083b70de5376e092833302b137661d78dd49baf01ec00681329bab1b343794dd38f821d6a315c1290c55374636285729b9f02cc0724dcd8aa6115a125c24b06c9372e2838c79083537260c081ae9b8f004c099441d883a1c3e38784e48fbb1d643df87dc882f140c20b44859a4e12142244dc582860c740b04dc382860c9c0b04dc187fa) (q (ReplayFast.packedGroup 6 0x58c47f80bb033e06742818d9a9f570ccc18f892c9f1713047c54fa989820432724c4db1c913e9e0b58234897b12c425b88ea891716f42e7869a858b137434d411f858a047a062c0c5097a110c2454fa583da0142220c4410b6937f605d8dfd0a0611fa7d1c443097238727d0c3ad1d293e7e1cc8e409c0f15e47034e01887a02ec7004b2986662ca27cec6c11ed9203e20485228497203c0d04185830a092c00e44e9824e13a2595c14106662caa7cdca3f0716287a404c009003204ca27bc80909ee14f412f4a5b896212ac52d4f9986660cc44934f9793fe1bf450149318bae3d9467f86dc86470c8c19a89309b730de46dc4f958bae33fa1a4c03f06911c8634a8720861f07ac1874f9389e636ac4044f918562090c14d4a178712285a7c7c3ad1f1b13b428787669c171a5c7054f8b880612327c4c1db03b20d827c3c3ad1a153e163e1875f03313e0e3248e109a0f050468381989f0335ac0c940c9819211ba541ca830339384e0bd8e1289cb0f8c2728e109eff3a6c0584e11892638426efc43d1bbe115a713ce270f2938ae05d843d1c56064a6f0c0a11bc235ca77dc3911df53d7e306860b13ed13967af84e49efb10f47be44e58a5615f42724f3d9e7a15ca6cec6ad1b3917b63f3817087e317b41f84f778bae18523efc4a70fbd3dae2a08f6a87eb097c7bb83f49e7b1b3479e83650c6b18d42244f7d893211ea7bdc5150de108ee29d823a9ef3150420184bf08693dde2f682709eeb1cc40744f738e62039a7b8c53b1d363d2a7b0c6c51ec13dbe0f5822e95072a0c0734f6d8d561bc27b5c4bf0b493da63058a389ecf01d47b2c5e30c291f4e21e87d29ec707ac15a829a9ec31b8c370869719ed3d7e3e087ca89ff10f40b187d509fe201a7aec05d02c13d6e01c8f489eb332ec1798c3e9dd73bac61a8c9505c22eda7abc35103ed3d562e285cf0d5e02b2494c5bd0b8a1852187c317061e1a9c16745f59252016c45d42b985720f5a020c0410be93d4e57883f09ea3175c7654f4f807a07927a6c119059d3d2e29d823b1b561552695c4270fce0fd222ec1d503b209ba22cc4590a8e11725e0c4251a552ece50482a71211091e2f8803b048d2e8e0a08df280ff01fc5e08ba305aa2eca7a4c5f303c93d1e36086e29e8b0e5c6854dcf80a6373a7a1c0b3091d3d0605d8e2c9e7f122c247840309a53cf62cd86cd0e3a0d922e4c5b90b9131d615b83cc942f0e141c08a169383270463a89d0965315f45944f3b8d5a102457d4e178d421a7c51240ad87ba136c29140a9815202b400e4407850209f437c411f828e047a0a5c50f1c2d01460a5805082df101c0b74f3983b6075c18a4c75870231d279bc049005e01f23e9c4d50afa1f4a387c70f08293a4e1d58e929e6b2cbc2878ddc9cd706ac0d6855f1cd53cce36086f31d2a143c3fe45a782a60ec40d6448d818a196c246456f8986169c2868511091215bc0d34e578afa395a63ac37f07062722337c66f18e935ce2c08d729c97050c7254d5f8a72357a6c4c5291b113b6e29c8f32871b0e1c1c64e5f80623b6a584c2171611380e2bb8e02998f0bc46634e1b9cc6397a6e1c5391b85135e2bd8e1a8227135c08943498be20d2276bc5f90c513b3e2c28ece9cff052476b4e7d8a7239fa1dac1b71cf9077e0a983b4839f073c0ef4e058a4e15dc70241b3829206ca2aac53b0aa93b362a18ecc8e5b06ec3964485837e36d20d9c1b3160d02562b9809509093cce35083270d713cc60c0859d0d8e16342b94f2f80ea132a6c0c3db07be3602796c53b0b0613c2587c3df07ba130c062848896070f6c1ee85c50b7a15042648433086a01d430b4aef995a2f0c16a8ba4847f2bbc587823f182608445814713855e1c4a15ec37b057a0f5a1acc3590ae53cae2548b8e8c0b15fc3024f258d563c92794c6c70ae5384e1c78e129e4f0f6c090812509e614fc4134b0f95de2c3c61081ff189d3c8e0bd813c9e3b3c7438685d51e323c8c4484f25829a148a791cf170e0222d2790c36f02f2064278fc3a315f91d2e3a5880489c70b64271413d827a066a302c12d02ee181278ec5d51e3222ba78dc371025a15fc23a43d187260f4278cc7090e0e1bec45888891e2f0e8457e465f87fa160429b83e3024e139c6c487c502c6197a2aac58309e50fde0f583a5062d0d2627783f6868f0d242aa83468ed714b43b54f158bf218bc2ea4f138a8613b276ec5990b2e3b72780ca4514821bf452147278ac61b8a285c295046905be0f6805080bf165c28d859d0a163c040b740438086017c39387729e231c145054f0f82f61fba786c071038d32862b2856319413c2e2b186e09e130a6c301865c9e0f013430181f681eb16642cb842f01ea1342782c42f00f93c0e4cd899d0dfa267a780c1c91dff03e40b84efd809a012414f4ef38b3616747798efd071a3bbe77789de9dfb3bcc2cd859d1386289477dc38f14213be631181d29def1d746b24ef5901e1bb2297c52f14b93bce2ce8ef313830e241c3838313813bce2cd859d1de6285c1c089c89de7166c2ce837f070a2742778c38f14050e361c8838d139507a602281e89ddf0e2c5224eed8116074a0f4c5f703d1391e2938e468eef1ddc1554cc785d20bb46234309987e331c1098c7a860f0c2428283069613084c10c8b0899d3009c67447778eee074a775ceeb175e) (ReplayFast.packedGroup 6 0x5046f486b51bd93abe2c38fda9b2715fc29b8d931db1393e1fe864b0176393c6f9454f9d5e1cec2a78df29fe70cac0948d60961b14dc5864ded817612741fe81411bda33c238cc1410e313f062c28fd69663028459845ad898616b272ac53700b237a21e0c581014205dc72a8cee86a33f041e08fbe809f013c1a8470f8a520f8c24983fd0e1d3fc60bb876a9c0700244048f4a861704b470142e982ee135c1e1819a85bb0b74174830a97c310bc2694bcd97c2085c5e64fef8ef61cfa3c2c77b0f093a3618e8e8c9fdb170c35682cf0625375e0188dd69d830c9c6a74c9d9d8232727f5c3211fd539e673c87be9fd7050c7f4c7a90f9233aa7f3c0710391356609984f298ab35646784c4b98aa084c6254fe5920a2bfa7f1c5cf1e393f060bb852d1f8139ee2998e4a82c3050c0b045b18b6237fa0d5c1ad035614842b88e7a9fc3005c00d81871c913f7e34787a09d7b04b475e4fdd80ae361275ec57f1d79389e71383c69eeb0704740416f817605bc7ba4fc380ae341e0bd8d069f7f15fc7df4cc58b023312318c52d0c613d660bb8e689ea314d47574d3989f634e24a7c537129d3c462c083cc88cb11945e04d2d8ae61b046964df18bce37c2726c2f117b51c8e29f84f080c71c8c0314285850a202a70ec59b0c35169e0dc85a687ef05341fb4d599ab20f1a318c38102f618c23b2c541097e393470e45e19e22283a1f4c5e107d21d940e74eb99d72395a0efc1df0ae2029a2d3c0c10b4d1f1e1c283210f8d3d3e2bf812707020db4235415182a2148a792c3fd093a11fa1afc3ab06bd3bb62c6864714fd3b6609384e69d731f140b18e109d6f06042b944e98afe13a26bccd7903193a4e093852d1d8d2c1e0dd8b070a2238ba2c7c0a1031a0da42c74e2f83762cba715c58b0ae5367e47f8e308b5b06f42d64d6386c20d940c1c1831d6d35360da8f12998b05dc05084991c552e160de8f128c630cac0948e688b6718c4224451f81823a4a28bc1771b3d0d762f98f4e860b0d741278cc50b660c12289c5170a1a147c28985fd045a108c30c4b81887a358c23d4add970a2e042098adc8df30edc06586f90ada15c4247851f035d346634b836f05820c741658c9499d30e141c08a14995f0b546574ca783b607641b34c4789ba0b3a0d0c6a1028a0e2c29a80bb02f63abc0d04c2791220c7c42d4bb58b363c92484c5870b49107e2fd841f0c39241e296814102ee04b41e68e6905d61812482c21504123042477cc5703fa3102472c6c11ea119f67e1867d1eb10bd617a8c2485bf0b7c64f48df91be0b641778c2691bf30d41718c94883b0f8c20e48d587fa127405d8e2e8dbf15fc36f48cd894605ba2eec5dd19d10e560dd83948eff2ed4477877f119a24241cbc39715f9233637d890691770e8476c477f8efe241c5da88ef073a1bec484477f976a23bc3bf88bb11aa241c4668ecd120923365da88ef1e3e1bf448448bb91be22ec472477f91be23943bf88d5117739b4483477f91be22ec47288cd02860c745da88ef0efe34dc482872d12112e6e0c08b9a976b1c244834b9b8756343a09cc143064e057208ac165022a04e253fc6c706f21b8a4a7c12506563462394c3190e5236923f3c7e71f2523ee2c187e71e95236e0a981a9835235340d7415582aa0c122fac5f511b6017402b88fa8beb17d44a749a78c463bb22d6c5430b59186e4d387090e0e1bec53f42f78856186a179cbe703f62f7a172c2e505e6329c17a82db17690b965cd82f7188e0b9461342f785ba0bdc6194b9b97362e7c16f8ba4994f0bcc5d882e3178d0bce17c82f305c2329a61eceb9187a10d272cc3211cb1186e2f3861a9ad313246b44fdb837a34ea678c53719e1069e0be81a69fb32e344018bea9ee702ec0b78f729faf06fc69d4e0182c623fc0bb8e009bbf160411d8f2d02420f846ef818c8adf130c2b74d9b880a10da554c447091d269e4d387030e1a2aa24d3cd9b14f9045e08b818686eb0e4c1ba45778aee15e42bd89a697d32fa45058701141d2fa638386fb1419187e0dc861e881b10345f44fd580663f4e2f481e49fa3137c26c813a9f9f1a1c1654f3d9aae04b43e78753031939161d781810d9a166c79e4095812a391265dc4fd0a06106a64fccbb1866329c1738c9e99773f3c62382d519753f3e16982db187d3f360508ec89f97307461d8207181d2fa65e78bd3043a2f625cecb9d05ca30fa206c40d0426083c5fc440d97d2085c5f2435186a210327e4c3bb065a33b21e6c12508d50dd615783750799358e6b18d549f8f162c36086dc9c53045c099456f818615bc0dc855b0abe122428f81a688fb10f424c80bb0b0202840bb819908fa1d5c3ad87b10e6e38a27e2c0cf097a12d452f4fc3976e2f0c17a8b9c9dab05e476a4fc1824e39a27dfc12708d53ef60bd838103393eee3808a7a9f731c0451246f78d56196c1d986f6942f0c641e3416f82c623fc6fe406980d205ba4e0ca17138115be0dc856e823f060c08f4e578a52395a79bc0ed1e6d3b1e2bf8ec69c7b162c71e4eaf893a3aba20ec52908391c6629687189c6b14a471a465f892e197a00fcf9f0102007a7dbc5010dd93ed622286369f671c344794fb18e1a1c0447a4f858e1a29ca23ec0bb1f0a11f246dc8db00b228127d7c1ef04693eb626f84dd0599366e3808a8082c3015c1928160833f)))) (q (q (ReplayFast.packedGroup 6 0x14840d44395872a212c209c70900210e8e76688a0872b061c4238011072e1bec42943758b2e0f7c26d85871e5106fe0bb819c836f0e443518ef5012501e60398d24802301e400883db07be227445784c70b0a02bc23740799d5601e4757801080f31214008818710de20ac03c88af036e227c24a8841100a1f8c2d7851f10a205dc2bc812503220dc41ba8890836f20ac44f8485030e21bc0088079115e125442088050fc223fc0df81b710a20adc1bb8516837f227c242818710de004403c88af092a071c0c08891105622bc42087f301820eac43081af02860c842888af9156222a203cc8411056227c581889b0cbe22844544011830e21bc242800b002e20740df882b10820e5444884a300f2004444f80b11702028442883a910c20c8459f401180f212140c3886f037e0e8c40e882b0016005c0088d4b113601ec02c841310a2033456c441387be136c7984079872a061c43781bf07be136c0e18f31037e0e540e1881d112212140c3886f07460aa425188410016005c44f80b10142104c2a080790b4620a203cc3db00160f740088b4b086a10cc11680788827210440e889f0142002c00b80b1090a06fc251882b0022226c03d84cd10790e561d18011002e0e540668187160e21ba1cac485030e21bc40e83a3094206fc4158841072a21440a0817703321d6c3e0841308fa22d444f8d091e8a226c3248f2488271ba44208177037e20ac0a0881d074612142e585c50cba128c23e864b1c9e2e0c209889e894302cc05d8851072b06041ca43a3874621440c38b9b10dd0e8e40e81bf105622bc24284a10176050442081771b7620120dfceab090a0e8c4288011002e03340df8c3f10822074005801715a2227a0dfc485030e21bc0df86490c963e1c45a41bf874621444208177037e224440e8543090a02ec0088017019a061c43785cb09b60f742e284c50cba128c5c08bb5075a227c4308145070a23542098b7e898b210440e80bb07b60aa42518b81119a2e0c44f8731098a03a444d892900a62b72209c4c511350e8e0c3886f113a0d7c45741a58d9a0ebc0c085cf0036090c6fb82cd06cd061e2e585cf0ba617142de8f1d090a0e8c0d2818710a23c7c45a864b0b96171432e8ecd1c5e06ec2a08929113636d445483db001600446048c0b07c6104c44f8aed1ce601ea0c3c3a31082172c2e785d30b8a16f478e80170036065c19c8187034a0e8c242800b07be136c2e285971d9a22842c3884d105622a409a8d2d116a049c32587a3172a11fc0e0881c95b302ec56c4ad181622cc2559c1c11b6922762cf8eaa874706942428f191d9a0ce437d83a3109a21121d1c8a10df60ce4005801b026a161c426882d1156049c1d18de7125222743058b908747049c29c8339109a161c2cb81bb03820e8c40f8607173a1acc72e484d8b0e165c426483d80b22b421dac51107690e8e41e885287370e6c1d18e7e87370e6c5594b578dfe22c243ec1b1029221f2558c3db0016006c2c58d5890fb0edc6f541a59d560694558900b0e12165c19c83db0016006c420882b0b0e1b047f080a710c20c840a18fe910fa22a2559c1491ea92ac60d28ab10e0622d2558c70903491f560dc8e72867716046f043378a720cdc7e141a591220ce42e585cf0ba617142de81a51e3a1bec2cb889905a3161c41e41a5834a205c44885cb0b9e174c2e285bd01820b4478e81b91cd50b461db8ba2834b224419c84850016004406784a3195a166c804900b104e14e42c386c11fc2029c42d86a102860694684892910ea01ec02c860b1562372a0d2c891104e1b042cd83390b0e3f84053885b064e006c2e782d1106e0f7c26d857302ea033c2c8800b002e21e4058843d01422d3c559833b167e06945ab433b8b020d1419d87d4a0170ce42cd85870d82356c7f050099e322242656c89117471bec44c447f81761af4251847e973b05ec5d141ab874606dc06081aa95df2bbc65682d905c62e721eac1b7073e0f5217acc9f200e0bd446f5007993e0bac46f4e0f9c1e38c27dbc2ed17d539262b886dc966302ec598447f8ebe20443ad87c10c960e3c7db847e987f161469d48a786423fa2452c2c106fe325a450c3db0016006c43ec1330aa9219e0bb87eb1ac120a63638828890b121443e8709114921760da84ec89e714fc27948298b3a06047244485914a12141cb88a7114222942428397114e2174433882890bb22942428397114e055c42e88a386ee1b1c1ed800b0b9e006c2de86e10266155434d48a18b0e2172433cecd10bb1bf4451484d8e5a20f63608fe0890b219c1ed800b003620f4450884d090a228a426c85d114a162c736884d1e3e229c37e88a30a7606ec2d4483d907a219a577ccad15de0b5c1708c3e907b138424588a50d2a002c00d883d027604b41b7837b178d217642e839d0e02229a7eac22b1fa912162aa848502653aae2e785d30b7a172c2e28f1c80ab05dc7558e3080030154000500593de2a5c6628aa09aab1cc46aa474b8af61d2a72ac1411ca9324663b86b319211f563ea87491ae51e760bc853707c60284093879ca0072bdc1028c10a003349c6884fff81422e3a7fec3ad1e6524c636089309ff71a3c36e4ff983fa31da3a3c14305821d1a5e0c03f17812e0605d82a908fa140c5c04ff78f5e116a7fac14108f937b60928d430f922c326f4c0590a6a) (q (ReplayFast.packedGroup 6 0x3c5c5f14c0b8f162c9a5f7c3991da12f8e3838701154d256e2c6837b0c8e3d1a490c9591e3e39b4490489d8b3e256c44e8e8d1d092f5e710819097631c345d84bc397ae2f0a5eec48f00212f6611e861a92b71c044ad4bd78e0a3eea5e6c4b70b421f945738e7a97871c3453d4bb18e0e29e2592cf1714a5060e12183931d3e0d8436386e10306343a0d9c1b316492a4e3668bb8952312746f44a679522299c37d8a9294cf2ec478b8a66977306042ce83af1bb202546854bb18e122a425d4c3710e5128360bb832b024a14dc734435981320d6227bceb51bdd0d7675a835d1e9213da166c59d059a0b247d6868b1d6d21a601c8fd290af21a442b89169257145c19583291255178650685e0974f3e5c5004a0d8e161bfc50646af8d061aba5d2c333165204a4282806a97470c143ba448787ba0f7c2438010973f03fc1eb49c5938a3a344e64b99851e0f3a38dc57d0e352e562c586c30d2e1b823e9c5910fa52e2626c8e2a9707049419a4b7f801a000c09d4b57825a049449d4459894e0f8c22c45dd8b5e1f8c25b8e4683cf02240f385dc96971c044db4b3f8d7a05ec1c78d910f452cf6383870114b1059e0b38b3d17560b846364b3d85da0b545d44167983a059c5cc4005800a3b0a59cc9b30dfa26c2598ccbd17720be461b44a587c612947024b0f8df626e2581c8651c5239ba57ccaf9179a2f7257ccaf917f207f45ec4af98402082c5e942d185a22cba110cbf315d6088460045718ae2157c6c74aed97ae2fdc16a8bee8e8f1a8c3ac87870e8d2b762db85c11d2d1ede3db8215043630823dbcc77042230ea1e1c3c30125163e69084e88497121c24486490166092c37644ad895a391c09687e30b5e163a3a8c0a10ea21edc6e68d7295b33e041e34ad186e20dac4c74a8599d2271c1bf89ce914b0c6445249299fb22f4c1718bfc920f05dc18841738a42143c084810702e5025628a809491f723ec4838c7105aa308a483c2ef05b2306a47dcc7b183a0b8c63647fb9e5a1fec11d48df8dbe235668d8e56916302240ff835a88e3163423845898b123662455c6e30b1a02c2364c0110d921972454ce1b1cc6149c296895c914714ec75045598ab2187244eca311d1a2a8a44dc74909fa367a444c125065e3f72438cc6f0cd63292437c7490dbd208e4118afe90d707c418b4869825a04944a34865800a371a42dc2c11441207609280591af10c7618e881c90af04a44cc4853866604a434a8bc289e3179c2f284f08b630e2c2d88b2690a305e42c084ff0e92351a426c5471a8d211e1998ea880fb001c03e44b38af612ca422c0d115fd20f655181b513d1208e4118c58906717f411a4343824a2ec41a18ba6905b35a40e142338bde08ca3c7ce4b09f61d1a2d8c5b10f1d20ae585820d1901208e10c8c1089bf137c623481f809e0c5a40ec2c11929031e1d580c6884f109c6df41e783ce3be23f9c5691ef51f8608380fb04e515662f3843487e700dc7e840c98ace13642ac80c907e50d7612f835d09e11d561778cae85eb0bd4536471b8a5234d233ec67d095e12ac47e467d91ee12dc54242f58e122a5a173c67d05ce331c5cf82ef178d0b7e16f88df193d0bae0c381c885bf0b7c17a42e78cfa331c17382eb17490d6e31281e90e36074a1acc35b06b11cb63968c8f0cda324a396c6610cce3232395c6cd1f411c3e2bf8906827314e409c43e98afa1c3a0adc53702b5019e0338fa4805b00b41f446f98a5a3b62367c53b11f513a629684e88af31b3c2bc4635961e004204cc0990c691a9e6c0801089ff164427f46078a7e38f22d1c57d1ca515e63538e0a8a2f0cb47cc44db8b063dc2262c3891df50f0e1e18d72892b15ec707448583e60c5a174c14505d1009e013872b0bb9009e013845101aa02921a9c353023a34c2107c20f090a3f2c101820b1841083e24a8c4b041e085c6274495981e303410e8c12890b07ec1008ff888272ce459e82d9166d0f361708fb6872b0b8417c82ed18da3f3c63d43759712200c5f141af8cb605241db80cb0df206bc28e8dac866b0dbc160838b02f6051418e83cd1eb2152469c41a5872631d20adc49d02b5061e2c385ab1212150c0e14011872a069400885cb0b8a0cd432e8413030e1bec42241878b0e061c2428d3b0b0e002c00d88a1026a228c44c88271102192c0938b94866b06947c7818685a3143c40541a588260cd41688187034a00442428889174620dc1ba81750b2208f442d86a1028a125440b8eaf160622844138875110239f41fe84a189aa1d546fa44959be611f443c8d091ea221d219ac70700210b460088707030e0e5c1bb86c7034a0b4445885871d9a070442286e1114220b440f868f0c0e22aa168c6fb0021061e0d281970022061c19a8865113a21ac2cb86ff05a221c21cacf1900210cd60088f19030e004442684a0834b00440c38395113a069424a886b066a128637d8870866b20cc411872d10ca0cd42ce83df09b6161c45086c1014e21a42b988570afe049c0ba8df51a9e1cfc34785af1ace1e8224acb9b07290e6e0508b3c836714846ec41a5872a16740a4839b034a06cc2a18d7f1ea906ce0d28395073606cc44e801116ae22220d2c395034a0e6e1ca889d030e21ac2a181b509da061c438801107361bfc432439b8b3a150c0da839b0abe3f5a237c58b105110ce1d781811ae2) (ReplayFast.packedGroup 6 0x1cce1388f5b04e918de3398c7e809f3984027461382ee1b7c44d876e8ab3196c00887708a3f05e41bf848d8dbe35ac50b44898cda105223ec6471aa5111e26387e8873b016424e80e8872f007c1cb806994f2123400f839700d20e74223859f107a3c4a223ca79088e28c41c281770a862cbc0de877f05522ea2223c48914f10e7600f839700de29e21cbc709072d064e0bc836d03250e5e00f844700d2007c1ce8f13036a06f43bf89d91bf2287c0a28397182628fa223c6fb14f50e5e1d681771a16192432d8a6f08fa02ec6f98a670eb634243e08f2514b90e4e4168de680d301a42ac851f072e01a422383930e062a9c79a81b90efe0aa43098b9b14a1184e190836d06fe0f1c3ca87990f062b9c3c7439380d2147c22389e902ee33bc3ad87c1072e161c00f861314a21c0c5538f8f075a35c40e18d0b0a1e35a41c9864912122a2c54d84c71c22299a309c17719de1d643c38ae7070a1e3a2fac1810d8e0eac653858710522ee439586430db9156638489588a3f01a42238489146112363818aa689131c0c6fc8aa6888f1c2403443ef81963a74686439780d2007c037cbb10e122a8a034c01f128e29e41cb8a1f073a161c37d8a7b00de299c0348a9313b205dc223877f03860fbc6f38a5c888f161c0a18d6914ba111c3ac87bf1c620df41c98d0b1f0629ba223c53907a32b9c725406980de299c00f8a790df629ec1ce8397143e251c29c8a3f02f20f443bf84af07de297403489fd00ae058415387430e6e3b4a1f7c60b1ce21cfc1df85af100235cc76d83691fbd0f4651f8c13034706e479a406f803e29e437d8a7b073a161c1cb89471a1224c47768a791a12297430586c10b0e165c50f8539147e01bc3bf8e7100b212d439e874311fe31e46ff83770836276453783fb0976110c21485ab1592068c2b9406f947e287c73981b9182501a62a0801f0896161c2cb888110fe13b40e186c11bba0edc74a85210a3a1bd43098095034601a43eb806f07de10da1dac64905a10e7600f8a790e0e29da1cbc01f14f21bec6fc8a7a87270eb4261865b091a147471143918372147a062c0c509110dde29c80591b610b760fd8c40836f111c31b405587221a8c02a87590f0e0b7200fc3770e02007c76681b686ef007c78b8ecd17c62a9219bc757049716bc1b78d72803f007c4d986fb1841031605988ff1b79007e12580c5160e007c1cb824a834b02842c0843d1c023fda00fc24b06ee03141c98e41003e343c0ba8a67034a1dfc2578337073a26fa19bc01f14ce1dfc257824b06ee03141c98e410b0e343c0ba80a10b02050471983b51ed617d419b8ded14090ed62578a07073b015c19bc2a71da604946fd8732834b0ddc0e081a48497031412581bb0b0e379c6d3801f066e24bc2664337876a38ba125c3d1018a161c00f8a671236092c49d89cd149a0e740a08f6b0efe291c29b805916ae1d02125c24b1236031400f839d1e2e161c3dd8f6b0ab20cda3ddca99153515662ac8a8d0df62a2a2acca670efe05042ac8aa7071e049402a45598efe016453384af01421bec1bd8559146622746828dc28ab305043bf85591f3e357c3dd8bb2873b161c0e08e771eea2a2454d860b15320e744988a2b064e2fe248dc91b14a21bec592491b84960f4400f8a6712ae1dfc78b89210d7a0dbc48d4957818a0af60e082bc925f06ec1cf80cb1cd524867fa89ea923735cc3a48581087a126427f8661067522a624c84fe913b27ac6ff8a3287a305dc0bc89cc818b03145cd80c506ee22740e283d0913b0ddc37ec3931625125679f84ce866b156c2b686e0818b0cd40628a4f14a21bf4592433596723082062c8a9003e299c0628335113a3c7c57e837d092a24844974495938a05042558494866b03144ab8a2f024a34dc19a8aa51e3e279a062cbef073a2f8a00fcc0d003e3f045f7401f9dda308c684801f1ce61dfc2c285ab0976092c24880c51235092e78b824a923726cc4d086fb0c1626d478f891a818b308c2c2801f0b5612ec24885a90a4a39cc3bf8d09018a3c5c19b8a530df62a2c54d80590c962824059839f1cd5294e5468aa7153a01643058d6508ff1eb41df8dda818b007c6118e730efe16142d584bb1a12294c78b80c514a22a6c553847f1739294e5238a531511308e6068bef95461bec78b8aa4803f3bb400f4397872e092a062ca911531007e0628d09003e2a2c37d8f171519294e5ce847f12b62a3200fc37b018a06ec0e08d09184612ec2218ecf0a1a149421480b31e2e092c00f833797de27a2125ce6712b1007e3bf805902820cdc00f824b0df62942125c17b0d7a0e3c125401f8efe016434f86a3146212d400f433794a62a9c6838337064e15645194c3b88fe384a611c0c503821dfc0dd8c3b12b227a454d84b50a6e016405d8c231ca930ee06281c10efe06ec78b8e6715322a445f7c6fb13d52a6637d8a9c936302ec1fe849d1c59031660680c513ce303478f8aa5036f1bec55140c5981a26c45278197038a3c5c55286bd18762a645f780c5145e19240db4c3b8d7a192c0db8a2f17df0adc5f74c238cce282625a83fd1e4a1efc3e1875d0e72106c33d80e89357049458645599f3e282221cc5590871246e48d8969134239544d54c219e2e26d260dc2451f6930366068bb0982727647368a7897671dfc5048bb31ad9303e1578bee981b))) (q (ReplayFast.packedGroup 6 0x3b3c6ca84910f360d7c1fb84f18e062b4452c895f151e05e4195812500b214dc1fe81591b0a1cf43a1854702c631e423c86671ac90fde5cd834487df13c430a434580ce1fa42c1853b09b2165c1dd85a51b6a111c6848ecf092222b40e18177029a0fdc19d879b0c8e3bb4568834506fa02ec0df875b0f82067c3a4873102ee1c0c1548a8f01d23704029854717ad0d1605d87030552296454783811f7a389c3ad83290f82283c3098f248677053435583b3103d05fe4af8a8f0282049429b815c80cf019c5cd87e900ce36540c985831a66169c1f788bd06be05fc3cd41938e062a5a0bfc43d014216043f4853b0b0616942488ddf0d1e1c0c52c895f055205e40c9833b065604943a486610c3e05fc1a288a88f371c0c55043ef8b0634cc29d8ab10762054c06583ef1e76340470188a31a621a6434b85d50ca63514554435f8e06243a033c3710f3608f43f487ed077636d40e183f7115a05dc2c18703116a2a5c4599005055235cc7b5874f151e1cdc033835e8f371e6c45ec70311791e6e6fc87e90fda0eec6da81c307ee22b40bb814d0a76160c2d284910e06296454b900505520e042c080a11ae63cec7b58ad90e9e0ca439b8a0f1da607ac02982ad0e3d0fde3818df9121d019e1fb851d0d8e047c15480a1095e0e9429d873719f603ac059805300ce362c098837903091d463cb879b0b5e1d446f2818c823f04bc08f47ed8fd2160c6b48fdb06e21fb245ec36d1bf229623f6c703115a05dc45e823d12be2a5c1958a8f02821fb245ec8ad1bf2257c52c8a9707023c42456c7031bf227ba43fc12512a921be28e8cef1f7a217c47080b3017634445548a2c901f1664356880e8e53235c43781770e5121be470838511ad20b64f283fd13c11fa61dd87e90c3520a61ee83df17b91fa6456882910de21fc1c08265072e1c341b681790fd23aac79983b3105a1ca40a28cf90cfe19ac3ab87590eb61e343c387c1164e33cc2a8869d0a0211e4405865b153d22be2c59000915b1c341d68265072e22bc4568f32861f3404187486f8e1a22b44578265072e226c3e3c3b71e651ea61c287288e23374c7084489997a30dc1718c9687570d3c401436586c236bc1b240c783020eac65380c6870f0c641bf8a170c3e1e542a48c0a813f027c6934351955a1562132c703117a09941c38543121212441a88d5b113a235452c89ef121e0db41c08489152e12ec550819f10dd12261b68491117a09940508cc51ae62a843a4874d0e9e12fc47f875d0f6a2a3c388852907c611642818488870f0d443e3870306a20e1c0a983b111aa099445e857f09aa0eec52c895f121e05e41b687a90ed61d24347891b151e01641958d7a9237161c2a083ef1a12242455082f5092210f446d8e0d0675235645e85871fb60d4445e83870b4e1f1e381826514b2257c7a789ee870f1c0c1328a5911aa257a1a8c70306a10d7e3e38a0e86a3099445e835106be27bc0bb85430776161c4848fdb0922243c77682f501422e0471a8aa1097e2a3a1a8c26512be09941a88b9b13dd0e0e1c383831429236e2c88e1891ab3fac51b48bd84ca226a453c55f160122760bb8179139d226e1dd861a86270a2418948819fce362a3b2c0a10ec91f1e254805b1da51d9646a818c8e83332c620820118ad187e1b68d7d1e41184e33082ad190d17d625d8da88a3f3bdc39a448d8762236a1a8c1770a5a0dc41a8446799d223840cf8a2c84cb37e423382650a862424248851f15a212340bb86df0e9e1ed43a6875d0e9223fc78d861f0d8233a447086130336067c3478503145a11f42fa8a28891b187c13284671ab6235c1548df90a3e273c0bc8ad1150a12344e3451f86e2187c13284670a3e0eec11e818709221d040bb8f1b0dbe23843a488ff02c60eb468586490cb637f4516474188ce08f42c38371025a187c132851f109e235c4e382a91dda278c050818d0b5e1e5c50b837d14fe1d9c68586450d4a156230fc265170a119e38684670d8227b478d8df71469119e38686c1014e0dc451a861f12162e6c52a846702f20aa4246461f90fa09922fac0a10cb61d9451384590a520f8c244451f836a361a233ca3506fe2952219c8e106fe239a1a8cff30f921b7a132cdf904c9077e0dc81de84cb09940968fc909c204dc1a889331e36248c1b8857f0c3e22f41548bab0e82147c49e42659f920d441328d77086635bc34783790f41099627081371f92049c5c6852d0d820d440dc846711c20dc41548587176e2eac3a08a151daa09947fd446789c204dc7e48127171a0d440dc852d0d82050c6a78e591fd21a3c39f85af0bea2b4423388e70142161c36e86471495187e2c381b90ade187c73987c709da16ac4aa895112a61ef43df852509220ff421e83e30f621d7420a866d08a91f1e2c381b90ade187c73982d112aa25447c18952886735dc54287c71f7e10ca3e3c36906da28541908fdf1a9d1e3e2c284bb1b311d063c782870ee110ce4e388a7139d0d4621987410f8e0df41a8887e8f8f34fc219882d0e821f1c43fc70d13d920f60e681de8867365441e83bb086520f6414882d1fd61d02416c70d146920a63868a548fd31c3445647bb90161904688478f875e342a233c57f08cd1dc66ec83af0a4237223a0c70d12b90d9e1d7818106cd119e0c68193024e24f20d2c4990349118623084670ae5) (q (ReplayFast.packedGroup 6 0x17e44728e5119fe3c7421786a507763ba4117486b83fe2c2a285c66d19010f7e1ef8b488447088c285485f81b22dca3f6c7ed105905b603b81c482d305b40b485228fdb39443a885f904d6219467f885f0b0e3dac3f6485f9ca21d442fc826b10ca217c78b865b0ca2156400886c90d0e19d439583b319463b1438387091335217e3a885f904d600ac30d83cf07ae0a3c14c827104ea08ac33a8b2116fa035c42780ff10bd18be31786c31e391c16781886b0e161c144dd486b936e1bfc4dc486583aa0764138486192f225cc385897690b7216c058485f91a21c1c467485b805e08ba109c21303f6081c62142139822084c62c484f8cea19fc66641e38bd2078a416c6750cf633420a8c59d02a1142e28583ce81c7038c58e80db15b51cbe229845118fa1cbc63f45f58bea143476740618042018240fc80b0c35206e02084251a3d2026472861a8fdb004474c40dd81ba2b3c0698ada81bb035c06e8b328fd30374591479b843e081462c479784062c5a3bdc21b18a508461088af7043e310a108c21304222c7a3b0d003042207ec57f40e381c6035c5bc40ef81de0f5a3a8c7511906198464247518cea19ac66a47338d8a22aa398c2950d911cbe212825e8df310bc37c4729805e03ec78246ef896e1bba0e7c3050ec2073a377c4ab0ddd1be608384d28ddf12c447b46e59186244402c89748bb729a453b83e314bd074e312872f0bb6074a367c5871e8d187e25389008c2729a4308c4af11e1169e45c894100b6249a2a4c85b1481151e32589ae87130e244c2838f133d13fe46380bb132d0e261c48381132113c60338a6b14c2197c539441780b214dc3ae8ae7082d139603388d301422752163c2b104860e947c88f6303e60b1a074c4d901d1136e6628a7280bb136c46c805d11d5136e02c805713ed1266539864b09fd12161be8432882f105c5864475824e1d92239cfcf1d45119e1cf81bb07a5119605089f888ab1ab424244338d5a21aa163c3a506f2090c6dc8d0f058e33dc39986e4883314fc4408d3c87ef0de44538d0e87e3306c688424d849a06da1efcb0b01a22dca1eec311072d030e71d8276815b16741ee83df002202b4061848f0dde06b21e0c4e51cf238421ddce610c29019e3848066870f15fc2c08a6686e3190467b86111b350db671283f10db90d9e0dc81b286cb1ff4395435f9bae1b3a1a5c53b0b063a6c058886509b5021e1dd892a804f021c013434589323802132c6cd06cd064e2bf86f882ab007c4cc403b80761192074c08f1efd019e1328067072d031e2fb815480cf0d7c15480e906be1fa46da8193036a031c44e8ad1068a0d2c0338a851a3e12442c1853b0b4e1ea44f14345868a0fda1a5c0e90d8211f434783190fd214ec7678d09018e03a41af8db5032606d444e8ad106ca019c5428d1f09220aa41e387950f2e1e6447f87830f16058c3bd875d19f23a444f0882d13ca0bec183834706960e1c2a4855102422b6423c85551162199c1f0841886cb273c1a2c2a90f51064e1b8835f01d2031c3f48d1f0922160c29d806707762b44676836503260d14154854686cb019c1dd80c706be033c3f48db5038603a41b283b71d4a0db21b2c35f019e0eec3f48db5038614ec55880c706c90e46381895e86e31fa429d8ecf1a120d7c0638d1f09220dc4278879a86e3019c1dd87e90a760d7c0678db503862ac407480c70d8211f47e7836506db0edc452436590da1f1a1afc0e9018e1fa468f84911b6a019c1b281bd036a0d7c473843311ae2b44394814519f219ac3ab87590eb61e343c387c1164e33cc2a8869d0a02202c23c865b12050d963f48db50a762ac41b2836d03720d7c40d87c686db031c56887e91a3e0eec6da81c3098603a473285830726031c0338a85092233b41b683710b020e4467c84750eae23fc090887f0f621e542aa843d078e0f8433a84548723248c4a789e086e3278c4a98a0d150d0db649e8a4b1e22273a1b2c7e90a762ac46da8d1f0776131c1af881b072103a606387e91b6a14ec03383bb10c228541b2836d02f21b043fe837111c20aa40748a291ae61d2447f8467036a271c1e0865b10de202a233c86110be0e446da40e980ce0dc447087e90a761b043fe80c7142a05e4430885f1a3e12446da8583077634247678a27145a11f434b8613036a2a144e38467136202ec39885210d52344454180e919ee111404d805308e613bc0b8461390c2217c1c8c7c703850dc60638067142a0db43f48db51a3e160c0dc84c71fb62a144e38a291e2224ca0bfc3b71a5d031e3f48db5018e05fc1c881b506e1169e18c8546878328a44e38cc514590dc6033836507ee3bb40c983710781151e05085810ea20f1a1c8c17f0fd20eec0678db51736070a0bfc7e9018e36d40bf81bd06bd05fe3f48d1f018e0d7c03383bb19da1fa41c884c906ca0fdc67c875915ce1c0c0bf43f78e0627ba1b2c703146d031e03380c706d21b341d681959ae2090c3528364818f0fdc36687e90a76019c1d68d711a16148432d865100221ff47998ebf032a217c65380c7055205d43d4884e87ef1fa46da83ad1a16196c00883f7037a206c7fe43f7875a342c32d80110ca235c43668d1f0a761ff479981951036202426384c91e950e0e02c849d01d50d161bf838314b1019e132839700ce1fa42c1853b068a169c2d28d331a12) (ReplayFast.packedGroup 6 0x8861098046842f011c0e98213042e19ac10ec7e916c5085e02380cd0412084c0fc8c4d18be32145858b4901120d6a109c26d002d082606688e501da2fa2103c10507ad080e3cd8afe83f703340fd40ed84121dea06ec203040d03360238261002d02360b480dc808f0234066826f008e0a7c076822e83ff3d9428e850f187907ee1d0829c83a707ec0e9408d802e191c04640f581ea05a6334867f190903d663f80dd8cd6333a046c047019a09bc14f808d10b503361568047808e033406e40f397fe19a460240dd9e2e2fa2066c0dd04de02f4079804701ba09bc05e80e31dfa1ca406640dd81ba1cbc081855c81bb082c39780170aba07fc04580dd0cd21fb206ec5e30a26065c21780f501ba1e442fd816883ff2aec55b81fd158507ee3808707121d074e741890a81e703e41798bd4819b0a7c14e839f1dfa023479b80cd0862108c7d18c3c808f208c023826f017a3bf407180bd0e5203cc33f81fb189903ce63f82dd18ad038e1098c4d1dbe320205ec86b0ec23132055c6450f75011e0558823008e03cc14187f11046005c32380bd10da1fb205ec0170c8e124424380bd0e1a1c0c2578a948157208c02380f31046082c41180170c8e02ac3f686f9099e032c3d540ab8922121c05584b70c25011e411804716e22dbc0fe8b76808f011c10540bd8c8a02f2023c0e3008d065e2f185130455038e033870d0e0623944dc40bd8e1a1c0c40c87bb1219011e023820a815719140714047808e022e62e8c4503fa32e2023c017042e033c2f18669008e144c11587ec808f005c1338221008e07fc0688b42808f005c1338221008e02ac0678b050116074c10e8477017a065c3d5421d819e0872115c6f9085e117c4304221908a2d1a10ec647099d085e00b88290bc60ac4071c81511e21eec7d840dd885e365a00bc0170c6e038c3a8850b044a21a406e40e3802e18dc07187508423084460f8b0b04323202100c295079d054614983ce81c70a2c13840dd851609d206cc0e3105a2c2a055c0d9040100e62ff8eca802f18dc00b8c5b0cea313200bc637002e09d41108039079d02461cf81c480c703741ef4039851e1d4200bc6370a1600e400b82210c6e219410b822b04e2024401783d701f20f3c13588ab12b615a42b1868500c63e7c1cf82771d7607142178e1f02d1018e1ed842b1dca091c2758e1f0bf605a40a84039802e088431b82170a1608ac13883d7012203e47444017802e088431b8b9f0439005e31b8217046a088431b801700ce219410b81f9105600e42f483d7079e095410e803b00c602ac3a885f90e3e12e4008873280c702c4269808d081e0e7c0e2815700c619d46348b2116fa035c18283f880c72c2c0228c5f18fa2dcc011830500c509de2c6846d0dc5087631b821c848f0fb43ff4221844218dc30d86c104ee09ac2f9827510ca1d4428586330bf21a0a110c6370442091c07d821c848f18dc10b82350442033c31b80170c361b04371858b0b1a09ac1238067042e07e42eb8e5119fe103c4278255043a03c442f8675055631a45d18b7c90bf2c2c62f8c7d16e60114011830517d9213e43282710ea218cc341cf1d0d060a3c37942218c6e142c31b861b0d821b8c2c6858b0ea209ac728869b0d061bcc1db865b0392133c110482d90be31fa415c2170c6e08ba3cbc6c11d1d18de156821681b303645af80d116f1036606f80d91665087642786371905085e10b821d0a1720b42858c82843b085c3a885f91d9505460a881c4840f316410e8c528407081c1018cb683f707ec60f42059056081c1028b1e8ef731343bd8afe84130824102879684132c2c1048c7283f707f40fd8c7290d71d844358c1e80c30114030486d8e5e1be41054217855e085a430c48f09a115765ea8bdf03fa2fca2adc55d1bc508865ff86731805085e30d88090d821b8c2ad858d042e218408381090442208a430c4cf0cb63cfc14187f0841b202410688228c6b1fc430d420d841a040c31a40f381e61cba13cc2790fe120ee2b684709047218403389ff0e0e28023d5c1c90f550f9e1f384d08fdb23bc65a47ab97be2bac0ff8bd48cfb12d433e472f8e5e3f94629472f8e5e07fc4828c348e5f2bdc0fe8b16842f085c666866d1995085e339867919a1082e10b820b196e07f46214201963a2b3c06a8ada83c7078c39780d516f608045b7472f968608045b0463597aa2f7c1008c008417082c10b462f8a2e021c197894a8417082c1008c348bc317845d3420d841a208a2e4cf9d04fa2b740fb420d8b9208041068af68b93310c58f81ff18b1085e62c8c11042e314a0f1cb4701aa2dc200bc75110ca1fb464181e30b0e1b8c00b86a70c5d005e3a887ed03c6161c37186c304d6320c43286350be6142c78a8017107617243978b488c6b1d443f681e30b0e1b8c641886504e209dc04885c90c5f142c3618e511e29172600586350161122e1478d2e86bb14ec1ae4303990231cc1e7820b052a31320f1c7ed190621943a8886d04d617cc245866d190217e40f1862f044a3e7c3718c73189a17242c583030f5631ba2e4cee31301122e436826b0be61fb464188650c3619b43608c810dc623942c582250f5631cc6268c6f0606122c2e48d110de60ecc4be886f8e122602436c75104e22e64135875104e218cc3f68abd19062afc432861b0cda19cc3608c8118fe))))) (q (q (q (ReplayFast.packedGroup 6 0x36e0bb89ca81b326ec4c7838f12d9034e4de8ef113e902160428eef144902162628084819326ec4d489a3135e151c75c40b7929a277c046c14102ee15fc09387eb19d502161c689c280c7019c15282a911850186251819e8073050c1bf82c119e60c1c1a384fb0a0237140b08f7d100e02dc1ad40338c160b0464d401d872e055200bc8f314c212a45354003803a000c13f8003003a0a5c1498635003a0544001c017003a000c140827d0c69005e1578003800600cc00e80170c3602142f7864100c60232019c01d03de075c00b80030c3600cc414880b0d4a33da019c61b03ae189c03180610b7633da001c01d00060f3c14a80ee8007000c00b801d0bfe18a2001c003003a075c00b8033105202ac30d40338006007400b85e301a5000e00e822703d60f3c14a828907420e7c00e8227044a09bc4148229002e178c2ff800303ae074c7b280d908d23b74212842d092a0dc42b383350d0e1abc1dd83d7038a0594438816905ae3baa001c00300660074140810101fa03ca019c0170066000c1368039010b166c00e8f170d823ba404287f31f3a202c41188090a1e08440268f56810b1b0478b801d002e189c14a80630de6394441186ab1e0e084201cc033003a021401c80ee810b005c001803304da007414a8ed70c362fa41e980f90421000e064801d0006021413e87f0810b186c15b8003802e007406480850c360f3c00e828904de0e6406480030bfe03ba001c0170bde00cc00e81f700060792064c0c905020072064c01d002e0324145826f0bde034e31380630c350326100801c80670ad4019404795ee2b941708b108067005c00e8033008e02160eb88290155018e30181d70cb61cc2023c047006501862de8fe2808f007430180170c4e075c32d82950c8a1b22019c61b0066011c15c80ff01e9011e00e8295008d00ce00e803304de0a24023c3cf0c3500ce00e8033044a03ba019c2250446186a00ec01d01da005c019826d1012208c13380e28067018c00e80ed008e005c019826100c2208c32d88e5050e191c267804503c61d02030c01701da00740198261041900ce00e80ed101200cc411401d855a018c0238657003a191c00b404b8cb600440ec848a803b005c00e826d0462011c031865b00c2005c07686c1003a09b4025825b010a0a640ff86f2810b07e414d83b7010a011406c807703962ffc0648be6810b37c424d8c57199231045bc81cf18cd01860238017003a09b40a7405180ce1c2438689b68097005c00e846900c6011c025865b099d012e00b801d04da03ec117401d81da018c02380170cb6195c00e80450c8e133c070804b05320372022c0450e0e3eca022c8f10e12242a00ec04700c6196c32b80ed002e189c00e804501ba09bc0ec86c91ca2034a022c3b70532043c786810c803b011c03186570cb6005c313801d04de076414786c90c863cbc119401d808e018c32d80110cae03b42cd80170c4e07542f780dd0e5615640bf8d1106fa0a641d984dd172a004432384cb00ea08d403a810b081e191c02081e10bde075424880cf03f20eec21080cd01b61a3c00e402592920c9c510401d819a045409f81c700a2051c00e8085004a011403087090d6e266c53b860513b5018653e8067136d01163868707148627747918a78804b314c5db8b17196632545aa81d1008a0184012811107b20f920a7c231045e17e47b340ed9e2e018a070c26f0522012a06ec62703aa17bc36440cd82360b22048c80305cd018e03180e101ba186a031c61b01c2018c1eb8091019a041406940cd829e186c07080cd00c60f3c1cf83d7002e074c025864701d9053e109809101c208c4066409180c6038430d80cd002e011c2fc8f65079e0f5c03b80750121018e07080cd008e005c11a86270bf219747b2822f04da018c7d481d281c3186c15980cc81bb037402340d381a619fc33c8c80806700cc00b40db8d8a1a3467b40d398fe19ec665403381c617bc01940cd802e011c76b8be9019a036c30d40cd97d23b5c130820a8097012c06980e08067038c066803303c9037614c83ce81b7037418140bd829e069a025c0db1665011e02580470fe20a3402580bd002e011c414862d03b2202c6888e5101dd03865b980d518fd02f602382790097012c05e80ee81b72d2406d8b5e8193036c5b540bd817a005c12b8046817b186c159804b04162fa2045cfb111e21c0c486404b808e005c12b808a806b10ac01a86190192012c20f408b802e191c05e861b0116038410380f481c302f40b6808b8c360adc0238017017a08b413d819717d21fb4334808a81a703840698b7882db2f8407a4169978a19ac5d640bd82d202f41178be882d3186c159872f17d103b60b684d2819b08140768c4c811b202c35486a50bde07543208f1c808f0334077808d1faa011a046c0cd011a03be0778c850cce3202077c66b0cf6334a076c2050405023604681fb008e03340b4808d01da075400b88230d82175c38f81e909820044055408d82d2033430d829f01de0f5c07b808c81df033430d8169053e03bc6268c5f190a2c2c5a4808901da0d6a0b4c221042e1ba4023820903f2033400b85ef03aa1b0440585d70d4a05a43358f1d18d62d8c65c821d0c4202241e2877683d3075424380aa82d3313462f8c85161617dc0f4862502d23c743b68c7f0c7e1e4c26784770c99) (ReplayFast.packedGroup 6 0x5e46b9874d0eba2b9c0c3860b00b232ec0928846839f28e4199881c8383347c24881a7014216042c3840f1ed61bec5228a75024a0ccc6a381791bbe1d343a788890d1e1df43da82ff005a34520d3c0a11e79067e03080d282cb019c0ad400789b2161c2cb88a304761b740038641160504fe37d899e81a71bec17a40cb80ce1c240ad40618b0a032c7ed8fc101a6018403388f300c2019c06980cb0a863b3c7e08a731dda04fc030806701a6161406585430b4a12447678d331f8234242cb8a43113a29844ee80bb034e288c6ff838b0eae1d6c3c687c11b821544593413f80c2019c06980cb0b0a3f047ed88f300c2019c06980cb0a863b3c7e08a7301963f042c28d3301a60184776806714862a0461d89dc80c3034c0658fc1133a034c06585851fb6234406980cb0a863b3c4d7813f0382067c06983690552263c1c080610f2a37e40b2413f81a616140658fdb11a2034c06585431d9e26bc0e0823d033e034c2c280cb0a8616942488369027e0aa43ca816582ca26020e0c0d301963f044ce80d302b5067e06980cb0b0a34cc4b640d38196150c76780110b0a3f047ed836903a2019c06981d302ee1b040cf881506221dfc3fe81cf08f9067e06981d103a6019c06585431d9e3f041b48eed033e28f47368df91439067e68485851f82150c76785a509223bb403381770d82004405d81e31362070435586a510b20c441cb87fd033d078e05d817700ce28e43c48311143229740a686ab1e820fec57d41e19bf223720e9c0d303a2019c06585431d9e00442c28d331f820da442486c11dda272c23e8179062227643fe81cf8d2e067e32386c10ab20fc440540d383a2019c2c280cb0a8616942488ecf1a663f047ed8d090b2e0da40e781770df6061c47a8a750a6a182c05d8311038229ec51284d9029a3bb432380d30f4a183c6b28a0300a60ab40f588330e3d034e37d818701760704512814d0c16067c466837d0cd619843ec80d3055a10cc1f78c8c83a3161406585430b4a12447678d331f823f6c6848709118e25944c9899709fe1bec4cf86c1038225f4355823d136207160bd898483830ff429a8595028a1a842a787dc834f1aac19d8569136104fe0cf8eb31199032e0658e73038204fc0d3891d00ce252a0d3c13f019639cc0dc81c1098e347c1b481a700ce0e5c483891e834f04fc0658e7303821c2448b413f8196111c29285110a1e39cc0dc81c1098e347c1b4813f038a069c033857f024e2774433846b19da0cbc1be831703d628020d3c4470a1e39cc0dc81c1133a25b4318898f0e0635c44dd413f819639cc0dc81c1098e347c1b481a700ce0e5c0e8813f0c8e02bc41d847d0d1e3fc43b58179139504fe73981b903820da411e813e83a315fc0338fab011a270c34a81430c5504fe09f81cf80ce1bec4ef41a78196111c2878e730372131c68f8d091dda191c05782411076097423e85f103a2073c00e84d5034d073e37f81ce83a302bc323880b0562012c13941cf932226d4318896e827f04fc7f841cb9bf225f20d3ce73037207044b281410b2a34244c98985088e14941c4899f1e1e1a7c35e87590ebe1cec40883fd0dda069c4cb41c5872e26ca0d3c6490be9065e3598ff0830f298c37d8a6082df0ecc6974165870a285a042c9c1010905862c881430d46392c39e81631d621f420a7cfef05f904fe359808c81970dec06540ed8a0a1ae2065c58501da12ec76785ab05d61434065842881db342409f806701da061c0e18491165e143c0a788b9129625044a2891f034e0ff40bb86c11e81053e09f806701da070c6da801d1a12049c0a7813f00ce03b40e18db5003a34241b481611f1a0df47df88d313ae05944e9416182c205bc0cb40ed827e019c2c28d0901da252c4a0860b034e36543608931125a03847768937058211f47e78c9a834f019c0acc6fb129903b609f8067002234240ac881501da23cc0cb81a700ce365446e86a1028623b41fe85910a6e12820cbc06702d31bec47a4159827e019c0088169111a29cc0ac8d950d82069c0338a2301c2065a0acc0671a12298402c85371502192c0e280671a1229841fe8059096a04940ac873d0e7e058c2d78eed08f2213452141c599da28240a9832f016628041d383b1061d05a609f8067002205a46ca86c1038a072c00e81cf10f61f1a0e7c4b500ce0ddc3d683bf1ce221643e341cb80ce059450e8327032d07160b486c11b2a04fc03380111a1221cc50c8327032e069e3e3801c832f353c347847c82d304fc0338d0902c205a425a805908fe0dda0b7c06702ca05a637d8a7482cb12d41bb8d8d0f4d05860338744827f34240b089971326245c463899d027e12741bb80590df61eb44cf83bf1b2a370c4be416182d205846848165030e12440e18709134626bc4b6805905521c0c0b783b5137505860b4816506d205847768709131e0aa438189bb1b2a26040b6c32102860dfc62a41619a1205820b4c7091239059638488d082c31c244d1415b8e0626ea0a8c3fd00b212746c9414f91e62984539815b13b904fe4c98917118e26744cb8a9112c904560bd87a882231af41a6410f9e120a82086c4a30b99040643b8067107103f64ec806712d103ee033896281eb238c03388c481e7234c03388c081df274c033896681db23ac03388c881c714d46a440e19f5633b206ec33313b9)) (q (ReplayFast.packedGroup 6 0x39c66280f391ba39b407a40e7947a39b450e40e5800e150c01c85970b0e3f6c00086c100c20da46ad8909006603a43fe806713ba2124272884b01ca275c25f89310c0e03bc36b86970c16016a072c03900ce001c6ad89dd06d2018400086c10b0e3f6c2a18909006637e44e1831f09ca02542cb80e90922377c0728fcf1d92272a072c0071ab600e4033884b0b0e3f6c424854300021b04030836906ca00ca04ac36900c2000401c86c1000e356c2c38fdb0a8600cc6fc87fd00ce21e40808a6b14362754736872b1475016e5b38e3f0cc22da2019c397006605dc188808c8067019c4ee84e501f9001e2c3803900021b04033806106d2001c6b4893100b636d429d87fd03721fec3478df901c20de47e781290b0200cc51189dd12962e0c521403380ce025429c812510ce272c07780331385025649b892d1cda247a02dc5871ad21b040338397026e044404a80e51cfa039c02d83e301e603841b68bba81e7044411e869500ce177c76a80da80b7019c02d89d4812b161c6b489310b2e06e41b381df0ade13b416880e10a1214445df80bf022a16cc2b9817d059a2ebc1608f691485001e01c800100c20da400381c31b6a0e5c079890701c9001e01c83790b0e0004360806700c2165c1b480a701c2025429d87fd01d2001c498835f0ff61a3c7e786d7025204ac09c80a101ea23cc01988ea82732d6c3368b588257019c4968a19159a2372003c53b0b2e161c36080e915621ff4053806701c23dac003868f1f9e04a4095813911e63f3452141398b02019c09f814f014203d445c8d470f9204e20a7c067031a2d3c3a682c115ce04e449b413f9a3e019c09081250aaa24dc45c842505822d42095c06710b205fa094c067128629ac50d8a3b0a72049472582c1029d045650c860b1445025601c8397026e01841c3800106f20da41db81110d82029c03380e10b0e165c3b387f11d4a02545d7817503221d3431e8d5714460b0452140b581721332046c17700ce29ac47980b51ae61d2447f80b90dee290c6ff8a2280b7019c4a1808d1f7e0c9c02d40f381e6019c4ea81c3123e11d4077854109d9039603389dd12961c3c046837d1a7e33b205ac06709b623ca02dcd17143500e60008f170072161c6b48fdb00021b04030893106f2016c4ca899d122e264c4c28333094e182c6fc897d197e0b042618c9b1d4a0eac7e78bbf000e215a02dc379000200e42c38d691fb601841b48df910de02d402d81150e1224744c7817b0c621ea44d9866b1a3e130c07240b58b0e3f6c05a86c10b2e06e42b78b2f05a2142428880bf0b6615cc0be82cd0e123b145f541158e1226a201cc37b02522344030800102520de41b48039025626744b6898f05520452095c001025237e44c0403991a204ac4d4899d1ab6161c18c898f123a12bc154837f078e05b43ca879913461e0c3c5816315ce3dac01c89ae825736544c0412986f60de400080610e1226544c2812912ca39b40e541299b2a25f46ad8917028620d441b8b290f8e0552091c3e30a520ff41e040e5923a263c4d789a30e22020a069c51d0a1e10e205cc3ad1d59016e4b6870912c9015e02b86e500b6246205bc3251eb902d619583191225015e0ab80570dc900061bd80b7016a019c000806106d223cc5358a810b0e3f6c6b4894b14c202e453c8d1f1b6a130c0dc8a7313ba1c943e1875f0f46048a05cc0671ad229847ed894b14d6049c05c8e8109e102e603381b911be05dc4ee40b786f6161c05a806700c20da40728fdb1ad202dc1cb8db50372034c2c086fb030e25344ef8535017102de2c380e51ad23f6c05a806700c20da406986fb14c6253432f8a750ade277c0cb80b682231384033885681cf019c4a08b2b01dd039605a8067000205a205cc1250666219a05ac00100c202d405c40c98722252a05cc8d11376161c7ed8d69123a02e45598f75136604a406440b98e06267205ac37b0e1204fa00bc539024a0ccc7ac400186f601841b480170a8603940738a6b1122222c447888d150226740508d5b121227742488cc502ee29cc6b983c3097e1d243a68a2314c223fc3c587170eba38d453c812b016a02e40ac8a430d7a0e3c0888d031c620b0c27e85030a0a1bb4333833d083600043b94159829a3cec2a18909097e018436385790ffa181c2ea86d70ca60932095c06114d626746ad89dd02ee0da46b9874911fe06fc1c7812386f2290a073c16501cb005c2a180cf00c2165c1b487090df629b44cf8893112e02842c38d5b165e24244ef8491198a05dc53a8d73097e1d343a78a630eba18f439b87b50c16048c53d815906f229147368a25029a3cec1f780e501ce09a407482630da632447b782a71405039e569805b01ae280c1568b4c81cb298c07280e700b60a8c50181eb0e3d048e3058535014216041f187650fbe1c6c22c84570256048c1ff84010d261a4431d844082b305ac3f340fd9e7a03f2065c1770785005e065815915020de452186bd0b26252c0308a6b019e0da44ce8581014205e46b987490e9a1d3c3a9863d0e6e067c00b8a610f3a016400e835f0696049455584170aae0f842278f2d0dae2b520cfc99d0b02164c4a5819f003a347c24884bf0931067e050858109aa064c2ab88db07c211345398d131b9e3de20acc0cb02b2067c065837906d204fc05081a7003a347c24881c1039e) (q (ReplayFast.packedGroup 6 0x3284291414f826202d4054853f029a170c1bc800d9e9a003427a41318d5a05340f983148257053422a410586de290205ac2ad00bd02a602f82b70b1614fc26c8fdb0c361ab45da8601101502664de806712c1017e0f98099000214fc0a686ad0b8602b418b8315069e3d3427a81711a7a1b5c1e480a90b3a158402f81c90a7e162c0398105016902a604c86ad029a0c5c2e18315069e3d3469e83c90a7e000426c85230c02207a04cc0990b161c9c05440d992e60dac4b840c386de27d2054c53f029a13642fe86ad0a46180404c872d0cf619ac33a8ce48133007c29f84d9029a1ab42e180ad0b16191c04c81c103e20c540618d9d0bfa3e4c7d38f4d1b6a2f6204cc647015a053429f858b09b2026412d80a90e4603641fa40a98132191c35685c70b8a02b40a6853f0b16136436880c3011e36742918f93081604bc0548ce68187007c07240998c8e007c056858b04de030c368809901cb165c70e40c38c8e053429f858b09b213d439180c301b33c2c6ce40998a7e13640a6880f01321ab42e385c51b3a148c2b98f930816025c6a040ad829a162c056406180c22e3205bc2e317a502d62388f92815b14fc09885ec812314dc05b401f803e0dec056800301223c5c37e80b481230244056c2bd003d02461bd88bb01c9022e0b286ef0c3e23f200fc2af02563c5c00f809106f60f3c1be819707ae06ec0568713113a022c4e389cf1a6e27ba045ce750eae1d642d78ae7024a03646a1808b039e2e0c5138d09145103660cf890f1a6e2382056c12b1e2e007c048837b079e0df40cb83d703763b344af8923127a02b43898932815b1af43b48092803f065c1bd83d703760f3c1be8091003e3c5c09587131d9a0dec7e780d9015a1bec4e881a7139103667668017126a1bec0d9409182563c5c1bd819707ae06ec766871301b101062c58f60803f0dec15781970b0e2abc37086c30e260b2c0a7826b0c8e074409f8ecd012209b406c8155003e04dc020816d025a0dbc5db84e3178d05b609b819f16ae061420980a1149505562c386e10d8609ac32386450a76347c4508f2d039605541ab816d1f5d061600f813703a503660c68185123a03644c04185830a06420e9c12d10a61a541cd8938832f0dec0018f170256039405ac0b506de065a0e8c015001202c422e41cf9492342452541cb8d8a3a9a0e0c53f06ae3ad47a48722837f15fc6ab812d1a3906ce736893e835714ac34a812d1d8d069e1b7831c8123024416f419f91d21bec473419794ae29520c8c6fb130503664b680d913761d1c6ff41858df606120c6c98f0df626420c2ce6d12dd030e01f80c282d3101420484cc822334446ea40f5941600cc4bc40f3893e12dc46540e581ca2d2c4dd40e58e0e2c3a056c6fb1249029e7c48184801b0dcc698800d02e1022e0a089aa80fb2f4416b8bd2801b003403e406185de2e1a022c51d101500ce022819700c21674033808b0066029c0c083af0d9a02b426c853f0fe237643fe846f115d02b61cb80f5032e029c0338eed095a0392053c045032e019c0794045808a065c03380e6808b01140458197022205e4033836f014e03946b985af0fc6381c29888910f8d029e03381970116044436080a703220b041b7857b08fa1a3c056835502423c843a6877d05fa309c3e340ad808a167c0cb857b00ce3f1405684b30b4214c453040ad832e022c088858b0af61f8c2d78f2102d21f1a022c08b0b3e065c08880610a7e052402281b1017e02b43ed411181ea0444360819700ce0e5c2938ed5095a1a3c23e80e4822303d40bc819717860dbc2ee86de81eb1c1c045806110fa065c03388f28117167c0cb861a80c3167c0308197039a022c0cf80f5032e044207ac1b3031a12dc07a419f8116167c0308197107903d603380f51d1a2372045c19f0a66167c0308067032e15ec0d3808b179a3ee20d3c19f0b3e01840cb81cd0752022c0338701096e1d2c522419f80ce03f40cbcf1f1736167c1bd8003016b0dbc59e406180c202d40608770816b067c03086c1014e065c0c6806703223a3405a419f832e04460338110832f06ac030418d8a66019c402874b0fca0f44508406187aa019c2cf818d0a661c0403088050e961f945228ae719ea065a030c701095601820cbc0671c9628920c6c3d5031906463838a228187097c061418d80ce03f20c1c57d0839048e2498122804b0c8c012417d83f218ba0b7c5290fbd04e62be813882570dec095416d9a56109a0b4c0671e4d03867e480e082cb033c33e41598b060d720aac81b04bd053e0008466827f00043d041398d2a2e92095cc0f0305027e26f809e825312d41bb4115829a3ce2088c707129503f6380894c81e71c1c52140b5816a12c451c40e78e0e2232072c70714d5018653684b1093e018453140b5893e12ac51e8b1914750256510806712fd02364ed806712d5018658c8a7480b7149c297403982ee04f2019c1db03b20994431400782de1bdc0084001800e3c5c00040078b0e00e400086c100ce01842cb8369000e150c6ad8fdb121200cc3fe80e91bf20254072808d01ce24c426686070dae1a5c05a8fe101e605dc03380a11ae61d2447f805b1cda3694431837d1e65016e42c811500b502d603080070002161c7ed8543121202d4073c36900c2000401c8587000e3f6c072808d012a37e40338f6b06f2) (ReplayFast.packedGroup 6 0x1b0407440df80021b3a06bc0d701aa3c5c45f40d79172019c45b40d5803e1c0c37d88f281a313641624015984a2ad400a40a5814a03cc25189ac814b03cc467409181663682044ce571b6e1162043c5b902690126140804880c72bf4411405d8286024202bc1db0d0e0402024c1d70319011e1cb898a8083033c020806700ad010e53080671345010602e85a6807700cc4b94035933a00cc53e4029865a0c7c011ca21006625f2010c8f10066231a00cc17d010d00560138c33200e00045778013185e1764010804704c6096447d80190cee19943388015186230b401d8c2900522bcc01180350ef21dd41a0824f134e2db40788e8b0906112c1f340358ce230b401d8c2915e6008c10d86651862007c5e880ff039a055c01a829716da269c06b8042806b007c1178063008225ca014c01f0fc20122010c027004230b480380130cda30ba010d0070026026c08382730032009c617800115de079c01a866118620354044801f004230a401480a5019e0a1c5b680d103ed01260f98bd08043179c21281f5057608b42688af3090600845b680d1014900d60139007002630bc0f381070032022404d827315de005402480d5014a00840148af3185208b42f3803481ab009c8038013185e079c08380190c4630cc2ec83ea8093033c06f80d515e62f445b6822d0092397a0fec6c108f9079e577844b08a6079a0fbcbd103e62bca0f3c45118522f0400a4107a00e094447d8027002619d46174027a00e0bbc16a80130eaa07fc0138c6304a207da013c047200e004c3aa82d505de0004577823904e6080458a81e716ea080c0838cab004e198c0fe8cb105023142101c01f03e62fc20f3c2d505de079c0fe827f18a108060098755042a079a0ffd00700261d5413181f78cea23ea023c04703ed07ee55c8ac105aa2b12081c06706d23b5406d876e81f3040c07c827282a7054c06641f796820b645a241f382d607320e5c59d039507c600081c900f907be0e7897283d30c240d98ae315e906ce3db81b30432307205bcbfd016e2faa009c6470025047608e8ba118920bc461c411d823a2f2c1778bbc823b0bb417c8cc28027003c00986d703aa19141a880aa8027047400941b3843e1eda08ec001003e1b546fb861a80270de426f81e9001e007c16482cb0026047434586db03660ee40f741b38b3602ac32d81b283df0004752861a83d7326461c82e3198507a6007864503cb05fc0ea41e3895618420efc4a714bd0756000801f0c350396255849f01ca07520ecc1d914e2128c47841d9896e127c47641d58956127c532409f813e04020e9c121125107463448284839f000402840bd9482019c4c64065817a019209ac5c1088a04d20e5c1531b3906ee0008af10d323cb20dac43b0ada35d20d9c573049211220cfc289047d065e4c682c112fd06465f28bcf072a0b541ba40198032305460c82d9182d010600f806713fe0aac0198e088017002c0204111801604420c6c00b0b91061600582c682ff002c0bf416d80161f1a055c00b015505960058d2e82ab002c395414f80163cca09ac00b1ba104ce0058e3e8263002c362406580160192097c00b1a2104ae00587d6823f002c67e4115801633da080c00b0ba903b610c8bd2807f04cc09b803f0fe9039e107882281b30c6c1988a2281730724030c06101720bb472640b997fa0be45e9407d81720f3403e40b997162e3416a8b8680c301845cb40878a2e021c500407b897a3f144784047808e2d741718b4e808f0b541778b528033006463282d518c5006617782e318c100566158c4905b230e2008c0010f3d003e00780098012007c07340098012003e0338709107d002605c801f110a0044004800f10920054431801901b2216200cce6d1119005600083ad1f11002600f800103aa006400481db02662cb400781c28023007c4428015003e221400081d903b60044023807b06fa0d844314011837a004203dc01f106a0dbc0ec80190012076c41281330686011e00f8825106a005c44640159092003e00f8019001200440da8133106a00040ea800903b6003c0dc81b5102a209409280151a1221cc03d8059008e2b7c16d8ae0802b0754004801503b6040405880a1166a2cdc16d8b3a817303b400f80b90df62232076c703017100466da800103aa006400481db0276004417240b9803e22540338842802317442df869a8017172c2e785d30b8a16f478e800b023e0452005ceab023e002c29d8583002216645588d3301da1b0405c8fe0823f0e8c00541159082019c448401b8b0e3daa005c00b0b96173c2e985c50b7a3c7400f801b0c8e1a9a076c6fb0e12226200dc89f0e1221e2005c5bd0b8a174c2e785cb1e3a00442c38f6b0c2a000400f811f00ce224443a86fb0c16129c44c800b072e1b0409f85ad0dc61a3c07686391ffd002e1ed800b003604d408a8397024e0f8c5e4411f90821c2441b4115904e019c41040ed9026019c40b40d98d560452056c6ab029a3ce405640c381b2019c06140e580ce269205ac33113fd02b6360853f0ffa001a054c4fd01d9029e5218067131d017e42a8067105d003600683a50255003602f814d001a029c09783991fd9029e0a68d3d07961152006c4d90a7e053400680e51b39003629f814d0b8602a405a8131001a053c056814d0a7e136408f83a50d8e1ab42e280a70816)))) (q (q (ReplayFast.packedGroup 6 0x2a40338587150200441cb8db51a3e035c0448107098e35a40dc84c314d6061c4ee8a730b021c940bb8e368113186c054805300ce2a0402a80c900220e5c68f808914e612ec065408980aa02a430d805300ce2a040648011072e36d406781c301ae347c2488093011229ac68481870a6e016450480e3816602a4033861b1a12061c1fe805300aa032429b8db50386347c24880011502058451185711b41035e02980550192049405440cb80aa02a430d805300ce2a040648011072e36d406781c31a3e06ec04985870002165c7b581870ff601641a5835f159e2b5c56a836f09021b445218181171102262c0843d08b61ebc3d987b902c62b9c3a98e8708f2350c059850309f205d40ae8da101c100462c38067024e14b404480431ed634246b48a7301ae29ac06a843d1cb6038c347817900221b1c5214089824e15fc033808914d602ec34784e90f961f3c63c8737077e1d4c06580d5096a016458680eb0cf632ea065c0670faa27740bb818e81770004323826a8127014c02a80c90c3602a40338587150219243258a731ed617d40c38a6b012600741f184591b6e064a049c0a900ce186c2c380531502192c5398f6b030e19242fa86670cd601540648d1f098603541a5835f00b22b2c56982ad0c39015630d80a900ce161c0298a810a86356c7ed890913ba035424880bb14d6024c5398f6b00aa061a049c0a10c96069433a8f7280ab02a402980671502186c2c38fdb01aa02ec53580a10a8624242488d5b13ba2234000810d148629fc36386390c8a00443478b8f072e002c0068a230196024c0a28054821b02a402980671502186c2c38fdb01aa02ec5358d5b13ba05dc1c7810d0cce198419b80a100ce356c4ee8177111a0004049819b1446140c087839703760034005410f88b21b9c0b7410d80a602a40338a810d7a186c6ad89dd071e161c7ed80d5017629ac0bb810d03361414376824b1019043602980a900ce2a0430d8d5b13ba161c7ed80d5017629ac0bb8336817702a4033861b0a86014c54085871fb603546ad89dd1a123b3c0c38a730c9602ec79287c30ebe3bb47098a428153014c0ad899d00a71bec384899f0df6186c38480530c16298c68482f50b0e3dac53a843d1ad223d435a86790cce19b40d285810142277c22d8d5b0f5e1ecc4a6816315ce11e42818d5080a7186c2c387090df6267c02982f501523dac6b48a7511ea04344a68d3313be069405d83450cea3552086c6fb0e12186c2c380a91ad2379c0ab81c3133e2e6c5228541021a0e5c0dd88950002002c26c81cb144a11cc0d3410d8df6014c09c82f481c7049c26a85811a863a4c3a4868f11b61aec00840a98df6014c17a8709133e186c0008587030e129c08680a914f63d4c1f180e300221b1c522810f023e041c7ed81b9098625344ef8cdd0d661c6208fc6fb0e12186c4cf805305ea02a453d80e300221b1c52281790355043e2d58d3b098625343ce88f481c71c2437d80a914f6043402982f5030e129c30d85870d1e060c07185ab1a76130c098894c81c71c2437d80a914f6061c02982f50d1e1c6c69087f90f8a23fc1f1861b00023d4c08684a7133e161c07181071fb606e4261894d13be169466b8edb1cea144430e8cff090a2892071c6fb00a60bd43848187015229ec347871b0f961ed425383e3133e160405084570aa638d2054c10d0e12061c29a86fb00a60bd4253899f0b02186c00088950b0e06ec68f800b0ff6130c0b4868f11ea0284054894d1a6600344ef8a2502ee051471c87f70ff223fc3d88659033206d47a140a980b20494199815f0152038a086c709030e14d437d899f00a60bd42c0861b000222542c38a75021a0e5c6da81bb1a3e002c26685c11fb604240dc80f7129a277c0928333002e219c1be836f021e090c522410d87fa10f429a84a707c6024609186611b65014e37d8709133e186c00088950b0e3bb432385711a122914135818702f2014c04d80af11ea043453a8091129a34cc4ef81a1144a047c0df8a7a821b34246c184bb1a3e3852048c4b50c361c2437d81290f4a1eb40a787390cd60e0a029c7090c3634240c385350002191c135868f0df63bb452285711d1e267c2c3878f0ab620ec53a83e10692124426383fd082a1e943d387ad1a420efc39c80531b6a34ec53d84e91299014e37d870911ea186c2c3814f0cd602444a68d3313be06840868a2500a605f2048c8f502ae39c41ce81c3012228920a7c16307fa14d479288cd08f202cc4ef854d1b42356c70b8a251a522532071c539081e016467887fb0e860efc3478c791002038c28086b88263016447a40d791e6128c539402191ba04c43bf802111a623cc73688e3118e041c3608815029e005c06b853f0ffa05520c6cd0b0de6189c097414f902a041c1be814e8263008446988f311ba39b44718145118e05dc08386c10d2a14ac188860506d20df40ca4021820e063401088c711e6356c098418d804214ec06a88f5031a217406b418d831a365446e418d8042055c0c683af102a053a0c6c30101ae000446388e31a3204fa098c0d70efe2cac469802101ae04fc3478ec103c1047e2c181bb172a0034098811f0dc505f62a18d8a81b30364194832d063227ca06cc0d914020c7c4f84135839200ee01d89fe820f035447a40f381e62a144ee838b144503ce5428a4281e3) (q (ReplayFast.packedGroup 6 0x1f600f8369013207bc0e7817714020c444fe4063804e18cc009800f011e3f1a01dc2530019009e36086f50512094c006825304a2007c000820f0075001e003807904a6094400083b70fe20a2c0068062800f001c09b802700f3007c00840278026003c3608fc70d32091404d400780f2009c000801f038e094c1288007081a37e41298251003e000472185e0804f0de41298fcf004d01e6000801f038e094c03e4065892212ac24f8a6b0b1229ca031c20f0462018a01fc05100de015201dc2311045009e1bc801f004e00ec01f8aef059616ec34486c3012e004201fc80300f100ee00f800100762bbc16585bb0d121b0c04b861a8077004c00f813700533f1c0084027801a094400f823701b200a401d802703a60182014c01f04a2003411b825900260004014809f104500a600f80d90052200c7528085166100a600f80d9001a004c00080c911f612247e383bd00520c24411403b84b209440078065003e0944006823701b2000401d8803059607a43448ddd0bc100ee00f800d046e0364000803b00ce00cc01a80890d6100ee00f800f00021c143608ddd035e05fc23e84cf01a6022a013c01f04a2003411b80d9002600040e381cd004e03dc337402784a2003411b801f0002009c11f805301ea1c2c01d40278486004c00f800101260a240d48d010a2200fc013405580aa266a052cd950021027e0cf82728127157c724408f8d2e1a64080402d97a600b45fa403d807a09ca044c0010a9101fe58d8b0915e901960a480c1036202fc032810a80df04b41cb402b8956077a014c0f30d2a3e6c4ec400d86f2001c090801f00020da40ea86c1001a073c53e899d1bee0162006c013001a075436086dd0aea3f1c1bc80070242007c00083690c1200ac6ca802900fe019c037870b0d2a14ac0cb876280ff007c0008d950052008c350804e80f305ac00a404f8002021c75e8396808b00041b483dd010d00ae1bc801f039e00ac01bc03702f2036a01bc1c512c900ae00f81d5001a004c7e3802b00020da418881cf010d00ae000806f0039003600f80010c36001c00683f3006e098c36986d906f20dcc2f28013003e166c2eb808f00f2045c2b98cff005602dc03f8075015e08bc2318ee9008a03fc260804f1a461aac07081910cea2fea022c0b7001e10d40b28295008901fe00080b10392110c23080a515d9003636986d90bca0de40038013001e00342b5856500fe024c0f2811680ff007c000861b0da601fa006c6d3001a075403fc5d7055a00aa03cc5e5001e05fa006c00706f20dcc009801f04e6003428d851900f2166c2ce8ef3077207ea006c00d03a901e61898314801b1b4c36c85e5001e025c28a8363025d001e0008051000e004c0ea8fc7003a007c0038379004e004c0ea86c11aa6000403f899d006a227453580b9019601e4006407f803e000403f80878e0e266a03fc379003e00041b4812d1aae1f3c3a9807f017a00cc26b89ca80ff1a542958ed4801b04b41b4831111be010a003c001003e186c1bc80071f9e1b4c2eb800d0bca007c30b8cff057608b40f880d502923492003c00f0bca001a006c5e50026003c03f86870db21b4c53f82cb001a166c2eb809f1ed9003600f807f06a6179400986d914fe1a1c165869b09be0b3c08d800d057e00041b48087038e226c3828f01011204945c680dd06662cfc540408981fa2522043c01300fe179436c8a7f0d0e0b2c00f800106a61a6c26f82cf02361234006c6d9001e0004006808909e614fc0b88cc105ee021c2ce841880ff059c009867500fd035600081cd00f903364be89851cda259205cc0010171024e047809304e502de2a2853d026d009e57780cd02a605340654015816e00540138bda819700040e3806080d301a44d9408b8002134c04581ea81930ee40428488818b119446c40bb94d6019c4d440a5814a019c0ec401585de0b6400a40a98bd6059204dc12f012f012c3784093812e1c72044c6990d2e003408040598066019c4ee8a2301e60ba202ac7071339014e4ff806712ed0046029861b000202a40338a810b0e015406480110c7209ac371868f0d8e290c02c810701260224539409380ce15bc26189dd1a3e1e8c00e858f0ead0166054805300ce186c2c380110ce619b433a80550192024c04d8a731ed6061c02c80eb0e6a1d745738cbb01ae2c3204dc09300a6015406480a900ce186c2c38001002218e437186c714861aec339866d0cc219d404d80431a122144535409b8a6e016428f83828127014c02a80c90152033c30d80670b0e000400886390dc6198404d80a114d634243c7855b030e29cc1f0853700b2054405d401180a6015406480a900ce2a0430d80010022026c04980d5014229ac74786471a12156c3c7818707c229cc29b805902a2192c05dca0901c60e5a049c05300aa032430d80a900ce161c6b48187011229cc2b784c313ba347c2d2801d0a1a049c0498a6b094e395c2d187c508760312049c587098616942868da28113014c02a80c90152019c30d85871ad2061c29b8a810b260ff404484470faa14ec4ee801d028205dc26a80bb0d1e13a43e288ff0fa21bac3f7408988ee014c02a80c90152019c30d85871ad2061c29b8a81111a29ac2788725072e1efc3e18db51a3e035c573875f037203dc4ee8d610f4603840c28a428023014c02a80c90c36) (ReplayFast.packedGroup 6 0xde00f8a6903c6125c7c58a70805700ac383801f006e014402a8397005615dc02d800314d629840038a5b0b42129400287e3031618e43d88458806f01e4360858b004600ac0288707000f007c003402b803e014403c8885009a00ac01b858b006602ac32a81148057007c0288a7d14be182c29a8a69005601e4360802f14ee176c024804f0c7219d4002868f0e361f2c6908c790ff2105428086b900a6134c7ca8cd680a7007c53e86c100a623e464482bb0169014e00f86f11eda336c64581730049013e00f804900a2176c53b802f009a29a402a858114fa297c305802b110a01e4001804f0a06140420083ff00a6062c0c480a3013a168c21f80570156338a02bc01f14fa297c29a84e70f9e182c4438883110a000c327865500b21a3c67f806b19be0b4c3228057195101660028f65022a33843408aad0d2616d415f811280a7007c534802b0cb6336c6048b6501fe134a024c01f00a229dc534802b14be221403c86490cc201245c7868f009702ac0024049803e01e436086490de2147433080510bb629dc017805514d200ac52f88850006062c05085a3015623c421d80490096301a027cd890316043a026c01f00a229a402a858114fa297c3058535005629c421e83fd009a29dc2ed8090809b007c0288a5f14e20ff42c884cb00aa29f4305853514d200ac4428079000613642c5803312620dbc56380bd015608f401886491442276c70886a1028a141a025c4cb01ee123a024ccd90cc2336a022c01f0d82162c003802280171b340c640018002002a01fc0011ac500f60008334807700043cb403780022e52019c0011e8d00c60008e44805f00047a9402d80022bc2014c0011ca1009e000826e804700043704019800232da00ac9f500ce25c2009c88d00ce20fa006c5a501fe16a2003c0010d1e29f430d86c1000e3b8434c8a6b14f212ac185899c800f0004446803513ba001c2e0800d001629e2006c03513ba001c00a8013001900564ee899d02ee186c328861b0d56288c0a2851d14fa1fc41be813d092212ac24f8a6b1b523e12003c61b111a04bc009800d000e29e2009c61b0d8205146fb8a22801b29f4293861b0d821bcc1be868f0c0a2672003c88d0d8204bc04786570de1000e0008002800b09ac000c079003e0014134801300020da40288379002a00342c58fc70be61a5c0038019014e00d453e889d14e62774032857b0e96252c05681c1144603cc01181f9058237fc2d881450d961a743ab87590eb6154435f878d0f0e1f041a3830d08f6031c23c4019802600140068fc70be6003c0bf8001002600347e3868f00a20de400281dd06d237e400c831f0e0e022452089db05f61e143e6401980021c1c04a400d8002014400a839700260de43608019004e003429586951daa040c6ca8a12804f00540008369006a29f444e89dd0a4e135c3b785af0d1e1f8c6a98e47095629aa006c00503ba0da418f8780800f1b04003800f001a04cc097880a80471b0400786f10046195c328808e804700040288037003201140134019800200fa00ac00100a9003632781b6800b007c008800505620064011800d0d82166c00a8013003e001c000827307e63f1c09b8b7f007a051c4118063041d008e1bc801f0022008c15880048047006400f802301960014009800704e6014c3b3880b001a005400f8001052a039a011c01915de007c00780230b7605fc0084023803e02941654005800a006400f81fd0021001600c801f0022001457780b91b2a0de41db8ea4800b000400f8011002a00640098007001a208c1bc8fc7000a2dfc67382731bf2012c024802303922be200ac00d012e0064009801f000e000400a80f903e6073403b801100a21b0403d8d5309a6047200ac0190026007c030801500620464014813a8033004c00f80070002003400c801100a200bc0fc82bb007609cc3f080f900da01d403880af1b5602142708093005a2fe45fa841117ed00be00f800110460064008800d0026001c1588df901b200bc3f0866e805f06cc03f4019805e01340ea80190d1e007c00081c900a20de40198fcf03e204840138707017a0254736808c804f00041b48a7d00b2009a019c00100a200dc6ae80ad008a29f401380a700d2016c76a402f809a075400c800d02921b0401740239b2a00040288023006a0c7c043803301123272017c013000e003c15683b704e608c411b86f5005e0a5c0f6812a809b075400f800f0002022c0268d9501b205b46ee80510d3a00d4306804e809b0754045801f00020724006840d15f2007c04c80d900fa013402440998d821aac203408b803e00044114019803e000430d8019001a022c04bc2ad046d022e00f8013001a00040e68051010a138400c81f9011613bc6eb840f005a024e6fc80e08117007c1bc80d51bf23f3a042c13710ae2e443368b9280c73b9c28786ab1ead006600f8019001a018a03ecbf901da2ba2031c013003e00040e68bf90cda2fea029c50f0a423bfc0a5404b9d4a0744165403d800e152c01e813a80770aec11b4027839e2672003c07904a60944000803b010a012c118820f01ea007c0258253010a094401d8007004e052403182310362000410781350e16014a031c291051e06b2025c085009616dc031803b04a60944045820f00f9022e042803b04a6094411840858516009a025c04b004d))) (q (ReplayFast.packedGroup 5 0x288c1be83b713ba051471887570b5e35cc00c401b803e00144ce801106de029a00ac01f000a01e400a83b31446000c0d189dd133a004405385871fb62e0c4a54015803e004c0018079001704fc05480de800b007c033801b123a01e40018011014e004c2c3813f1bf2037c34785eb130205fc0a1832112da0e4c041800b002a1d5c3ac85371a422b9c0ae8cf100ba04844688005056a008c00cc03b0031008e00f800b0b0e112c38d80690a7613dc7c9401b803e019c03c80030022029c6a6896d0b0e37e40bd8fdb130223441548ad10f51006600f80ba8023007c008801f0026001c00140158d8200a47bb400d827e037c2f5817e8017007c0218709003e004400f80030b0e21cc0038df9027e00cc0218a39143217ac0bf8e6d01dd001e1d680df027e17ac00540058006007c00286e90021001600f8007002a00140338a0314023d7c30e801b0046056429d858309b2165c02f86c101be1ff448484ed1fb6003428b84c302120064320802701860d640884023803e27dc4fc84a713fa0f8c09f802f0d1e335c1f484c313f5006e00f800500ce00544fb800713f2280c06288d9003627f409f80df0d1e18e4795401b803e001c0028067018a280c00a861d14023d7c2cb85830a76006c36080ad01d203645ac401b803e14ec2c1800500ce236400380c51406005430e8a011ebe165c020808101e22b4a00ac0150a8213244844015803e0014033800713f2160450180c511b212bc2c3813f01be006c2f5863913f6034421e81a508b626f43dc8d5b00621d4c4938d470029001e00f800500ce00ec501400592f2007c38489728007007c30d803b00a2007c0018a7d003e004400186c1000a37dc32d8055006a001c4ee8a2301ca01140bb8145072e04f41be83f701e5001600f800300221b043f88f6d06fa01545358035144612ac02289dd028a00e41cb40038e0e007c00280870022000c6fc81050d820eb4121803e800b007c04380110d82008c2c583970e0e00ac00289db003e05dc4a481270a5637e451080251cd20df41c583f70179001600f80110e0e0014442802c8057007c383802b011a007c4428011000a00b6322817e8057007c008803d005600dc01684030cb6123a016c01f00561c1c002863914d2021c53881a511e201cc0bb85950a8a004436080230b1622141cb852b09aa37e451086a1028a01243ab87151b4a0fec1be8165005a00a421b40498d82008c2c58d8d072d00de00f808702ee000c0158011000a1b04011858b0e0e00dc5348885072e02cc0248a710096192474387bd0f861f4c3af819d06fa0cfc322800b0179012600f8707110a0044002865b0155) (q (ReplayFast.packedGroup 4 0x401a8df9001d000601a800f001200340018035001e00140048001000e002a000c3390002007a007c01b0003000c008800f00f2000406f8657015500461cb800300f200146ab87cf0ea6003c00380110015003600680028017000c03c800b0046004c32b800183760002009c00b0b06008c019400b8026055c0238015000a008c005837d003a00643908016803b008479a401580460034011800b0026055c016801900560df41d98e7500521d645738db50039004e0018025002600d400a80230b0e196c0194025804a000c01c8019006e009c01a8015005e037c31c81a5005700c40154039804a000c01a8d4d002900de01a803b002900d63748078805f000c002802f0a8613b437d8014805b033c016402183720082013c02700ce261a012c02500ce245200cc0fb0031005600a80671321008e0118067106100ce0558032803b019c0028df50039005e0158017004900be0de8020805300a4033897a804300c40178df9004200c63848004803f007c0664021803e0082017c01f020d00b600f81c28057007c4c24029803e2842013c01f1475009600f89368047007c431401b803e267a00cc01f1395005600f8a448027007c4c48067147900462bf84e100de3c82002c01f000a006c00a88f30022029c4ce817900f2000c0098df90016) (ReplayFast.packedGroup 0 0x62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21571 : (runProg 6 (evenMask 217) (s21571,get4 s21571 0) p21571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h78 h86 h87 h90 h92 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21571 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,(R Z5379 u124 124),Z993,Z993⟩,⟨(R u43 Z1793 43),(R Z7365 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2613 113)⟩,⟨⟨Z192,Z4568,Z192,Z192⟩,⟨(R u87 Z1181 87),(R Z5787 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2025,Z7655,Z2025,Z2025⟩,Z2893⟩,⟨⟨Z395,Z4878,Z395,Z395⟩,⟨Z1360,Z6800,Z1360,Z1360⟩,(R u43 Z2222 43),(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R u109 Z660 109),(R (R Z5135 u78 78) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1575,Z7155,Z1575,Z1575⟩,(R u45 Z2338 45),Z3570⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4052 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1009,Z5667,Z1009,Z1009⟩,⟨Z1869,Z7429,Z1869,Z1869⟩,Z2681⟩,⟨⟨Z262,Z4652,Z262,Z262⟩,⟨(R u87 Z1198 87),(R Z5851 u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2058,Z7698,Z2058,Z2058⟩,(R u43 Z3009 43)⟩,⟨⟨Z459,Z4931,Z459,Z459⟩,⟨Z1419,Z6852,Z1419,Z1419⟩,(R u107 Z2240 107),Z3339⟩,⟨⟨Z750,(R Z5159 u78 78),Z750,Z750⟩,⟨(R u87 Z1607 87),Z7196,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R Z2457 u16 16),Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4180 u78 78) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1067 u22 22),Z5712,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u45 Z1899 45),Z7455,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u126 (R u86 Z2769 86) 126)⟩,⟨⟨(R u87 Z334 87),(R Z4751 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1255 26),Z6504,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2082,(R Z7755 u92 92),Z2082,Z2082⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u43 Z519 43),Z5012,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1471,Z6935,Z1471,Z1471⟩,(R u107 Z2273 107),Z3434⟩,⟨⟨Z823,Z5247,Z823,Z823⟩,⟨(R u64 Z1638 64),(R Z7253 u92 92),(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R u113 Z2511 113),Z3684⟩⟩,⟨⟨⟨Z164,(R Z4504 u124 124),Z164,Z164⟩,⟨(R u86 Z1134 86),(R Z5758 u124 124),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1973,(R Z7578 u92 92),Z1973,Z1973⟩,(R u64 (R u56 Z2842 56) 64)⟩,⟨⟨Z369,(R Z4846 u124 124),Z369,Z369⟩,⟨(R u26 Z1315 26),Z6753,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2155,Z7825,Z2155,Z2155⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨(R Z590 u16 16),(R Z5057 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1513,Z7004,Z1513,Z1513⟩,(R u109 Z2319 109),Z3488⟩,⟨⟨(R u86 Z921 86),(R Z5282 u124 124),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1731,(R Z7315 u16 16),Z1731,Z1731⟩,(R u49 Z2532 49),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z997,Z5407,Z997,Z997⟩,⟨(R u107 Z1827 107),(R Z7380 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2628⟩,⟨⟨(R u1 Z200 1),Z4572,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1185 87),Z5796,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2044,Z7668,Z2044,Z2044⟩,(R u113 Z2934 113)⟩,⟨⟨Z399,Z4893,Z399,Z399⟩,⟨Z1382,(R Z6819 u92 92),Z1382,Z1382⟩,(R u107 Z2226 107),(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨Z679,(R Z5141 u78 78),Z679,Z679⟩,⟨Z1582,(R Z7176 u16 16),Z1582,Z1582⟩,(R u109 Z2360 109),Z3578⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4096,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R Z5684 u124 124),Z1025,Z1025⟩,⟨Z1877,Z7437,Z1877,Z1877⟩,(R u113 Z2712 113)⟩,⟨⟨(R u86 Z276 86),(R Z4684 u124 124),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u56 Z1221 56),(R Z5867 u124 124),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2062,Z7713,Z2062,Z2062⟩,(R u107 Z3042 107)⟩,⟨⟨(R u26 Z475 26),Z4946,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1424 26),Z6869,(R u26 Z1424 26),(R u26 Z1424 26)⟩,(R u43 Z2244 43),Z3372⟩,⟨⟨Z773,(R (R Z5169 u78 78) u124 124),Z773,Z773⟩,⟨Z1611,Z7227,Z1611,Z1611⟩,(R Z2484 u128 128),Z3654⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4214,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1077 86),(R Z5722 u124 124),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1939,Z7477,Z1939,Z1939⟩,Z2787⟩,⟨⟨(R u87 Z343 87),(R Z4759 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1301 u90 90),Z6654,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2093,Z7776,Z2093,Z2093⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z545 107),Z5016,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1488,Z6973,Z1488,Z1488⟩,(R u45 Z2300 45),Z3451⟩,⟨⟨(R Z827 u78 78),Z5257,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1654,Z7273,Z1654,Z1654⟩,(R u113 Z2515 113),Z3710⟩⟩,⟨⟨⟨Z177,Z4532,Z177,Z177⟩,⟨(R u86 Z1138 86),Z5763,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1985,Z7601,Z1985,Z1985⟩,(R u64 (R u56 Z2848 56) 64)⟩,⟨⟨(R Z378 u16 16),Z4858,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u26 Z1319 26),(R (R Z6769 u16 16) u92 92),(R u26 Z1319 26),(R u26 Z1319 26)⟩,Z2178,Z3211⟩,⟨⟨Z596,(R Z5067 u78 78),Z596,Z596⟩,⟨Z1519,Z7028,Z1519,Z1519⟩,(R u109 Z2323 109),Z3500⟩,⟨⟨(R Z959 u23 23),(R Z5300 u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1755,(R Z7338 u16 16),Z1755,Z1755⟩,(R u113 Z2552 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1001,Z5653,Z1001,Z1001⟩,⟨Z1849,Z7402,Z1849,Z1849⟩,Z2664⟩,⟨⟨(R u65 Z226 65),(R Z4580 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1190 87),(R Z5825 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2049,Z7680,Z2049,Z2049⟩,Z2949⟩,⟨⟨(R u1 Z414 1),(R Z4905 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1408 u92 92),Z6830,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u107 Z2230 107),Z3319⟩,⟨⟨(R Z694 u16 16),(R Z5147 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1591,(R Z7183 u16 16),Z1591,Z1591⟩,(R u45 (R u43 Z2393 43) 45),Z3598⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4146 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1037 u92 92),(R Z5695 u124 124),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1883,Z7441,Z1883,Z1883⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z295 u78 78),Z4708,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 (R u86 Z1230 86) 87),Z6009,(R u87 (R u86 Z1230 86) 87),(R u87 (R u86 Z1230 86) 87)⟩,⟨(R u56 Z2066 56),Z7730,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u64 Z3063 64)⟩,⟨⟨Z500,Z4997,Z500,Z500⟩,⟨(R u26 Z1428 26),(R Z6885 u16 16),(R u26 Z1428 26),(R u26 Z1428 26)⟩,(R u43 Z2248 43),Z3392⟩,⟨⟨Z808,(R Z5178 u78 78),Z808,Z808⟩,⟨(R u87 Z1615 87),Z7239,(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u49 Z2491 49),Z3672⟩⟩,⟨⟨⟨Z139,(R Z4244 u124 124),Z139,Z139⟩,⟨(R u86 Z1123 86),(R Z5740 u124 124),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1959,Z7520,Z1959,Z1959⟩,(R u87 Z2828 87)⟩,⟨⟨Z354,(R (R Z4765 u78 78) u124 124),Z354,Z354⟩,⟨Z1306,Z6725,Z1306,Z1306⟩,⟨(R Z2100 u120 120),Z7787,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u107 Z556 107),(R Z5026 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1497,Z6987,Z1497,Z1497⟩,(R u45 Z2309 45),Z3456⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5267,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z7296 u16 16),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u113 Z2519 113),Z3716⟩⟩,⟨⟨⟨Z184,Z4552,Z184,Z184⟩,⟨(R u86 Z1143 86),Z5769,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1993,Z7641,Z1993,Z1993⟩,(R u56 Z2853 56)⟩,⟨⟨Z383,Z4863,Z383,Z383⟩,⟨(R u26 Z1323 26),Z6781,(R u26 Z1323 26),(R u26 Z1323 26)⟩,Z2202,(R Z3258 u128 128)⟩,⟨⟨(R Z615 u92 92),(R Z5077 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u26 Z1531 26),Z7086,(R u26 Z1531 26),(R u26 Z1531 26)⟩,(R u109 Z2327 109),Z3519⟩,⟨⟨Z971,Z5353,Z971,Z971⟩,⟨Z1778,(R Z7351 u16 16),Z1778,Z1778⟩,(R u113 Z2556 113),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,Z5663,Z1005,Z1005⟩,⟨Z1860,Z7421,Z1860,Z1860⟩,(R Z2677 u120 120)⟩,⟨⟨(R u65 Z239 65),Z4588,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1194 87),Z5838,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2053,(R Z7691 u92 92),Z2053,Z2053⟩,(R u126 Z2989 126)⟩,⟨⟨(R u65 Z440 65),(R Z4912 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1414 26),(R Z6842 u92 92),(R u26 Z1414 26),(R u26 Z1414 26)⟩,(R u107 Z2236 107),Z3325⟩,⟨⟨(R Z746 u16 16),(R Z5151 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1603 87),Z7190,(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u109 (R u107 Z2419 107) 109),Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4158 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,Z5708,Z1042,Z1042⟩,⟨Z1888,(R Z7447 u92 92),Z1888,Z1888⟩,Z2734⟩,⟨⟨Z305,Z4741,Z305,Z305⟩,⟨(R u86 Z1238 86),Z6320,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2076,(R Z7738 u92 92),Z2076,Z2076⟩,Z3076⟩,⟨⟨(R Z509 u90 90),Z5004,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1466,(R Z6907 u92 92),Z1466,Z1466⟩,(R u43 Z2252 43),Z3399⟩,⟨⟨Z812,(R Z5186 u78 78),Z812,Z812⟩,⟨Z1621,(R Z7249 u92 92),Z1621,Z1621⟩,(R u113 Z2507 113),Z3679⟩⟩,⟨⟨⟨Z159,Z4474,Z159,Z159⟩,⟨(R u86 Z1129 86),(R Z5751 u124 124),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1966,Z7534,Z1966,Z1966⟩,(R u87 Z2832 87)⟩,⟨⟨Z360,Z4789,Z360,Z360⟩,⟨(R u26 Z1311 26),(R Z6732 u16 16),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7819,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z586 u16 16),(R Z5044 u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1506,(R Z6996 u92 92),Z1506,Z1506⟩,(R u109 Z2314 109),Z3463⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5271,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7302 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2527 49),Z3733⟩⟩,⟨⟨⟨Z188,Z4560,Z188,Z188⟩,⟨(R u87 Z1176 87),(R Z5776 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2017,(R Z7648 u92 92),Z2017,Z2017⟩,(R u64 (R u56 Z2857 56) 64)⟩,⟨⟨Z390,Z4869,Z390,Z390⟩,⟨(R u26 Z1327 26),Z6787,(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u43 Z2212 43),Z3263⟩,⟨⟨(R u45 Z628 45),(R (R Z5085 u78 78) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u126 (R u86 Z1554 86) 126),Z7139,(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,(R u45 Z2331 45),Z3547⟩,⟨⟨Z989,Z5374,Z989,Z989⟩,⟨Z1782,(R (R Z7357 u16 16) u92 92),Z1782,Z1782⟩,(R u113 Z2602 113),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z994,Z5381,Z994,Z994⟩,⟨(R u107 Z1815 107),(R Z7366 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2614 113)⟩,⟨⟨Z193,Z4569,Z193,Z193⟩,⟨(R u87 Z1182 87),Z5789,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2032,Z7656,Z2032,Z2032⟩,(R u113 Z2921 113)⟩,⟨⟨Z396,(R Z4886 u124 124),Z396,Z396⟩,⟨Z1362,Z6801,Z1362,Z1362⟩,(R u43 Z2223 43),(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨(R u109 Z663 109),(R Z5137 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1576,Z7160,Z1576,Z1576⟩,(R u109 Z2356 109),Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4080,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,(R Z5669 u124 124),Z1018,Z1018⟩,⟨Z1873,Z7432,Z1873,Z1873⟩,(R u49 Z2688 49)⟩,⟨⟨Z265,Z4656,Z265,Z265⟩,⟨Z1201,(R Z5854 u124 124),Z1201,Z1201⟩,⟨(R u56 Z2059 56),Z7701,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u43 Z3018 43)⟩,⟨⟨Z466,(R Z4934 u124 124),Z466,Z466⟩,⟨Z1420,Z6853,Z1420,Z1420⟩,(R u107 Z2241 107),Z3351⟩,⟨⟨Z752,(R (R Z5162 u78 78) u124 124),Z752,Z752⟩,⟨Z1608,Z7198,Z1608,Z1608⟩,Z2476,Z3641⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4186 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 (R u86 Z1070 86) 87),(R Z5714 u124 124),(R u87 (R u86 Z1070 86) 87),(R u87 (R u86 Z1070 86) 87)⟩,⟨(R u109 Z1918 109),Z7456,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u126 Z2777 126)⟩,⟨⟨Z335,(R Z4752 u78 78),Z335,Z335⟩,⟨(R u26 Z1260 26),(R Z6534 u92 92),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2084,(R Z7757 u92 92),Z2084,Z2084⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u43 Z522 43),Z5013,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1477,Z6937,Z1477,Z1477⟩,(R u107 Z2275 107),Z3436⟩,⟨⟨(R Z824 u78 78),Z5248,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u64 Z1640 64),(R Z7255 u92 92),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R u113 Z2512 113),Z3688⟩⟩,⟨⟨⟨Z165,Z4514,Z165,Z165⟩,⟨(R u86 Z1135 86),Z5760,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1975,Z7586,Z1975,Z1975⟩,(R u56 Z2843 56)⟩,⟨⟨Z372,Z4849,Z372,Z372⟩,⟨(R u26 Z1316 26),(R Z6754 u92 92),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2175,Z7827,Z2175,Z2175⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨(R Z591 u16 16),(R Z5062 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1514,Z7006,Z1514,Z1514⟩,(R u109 Z2320 109),Z3491⟩,⟨⟨(R u86 Z922 86),(R Z5289 u124 124),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1742,(R Z7332 u16 16),Z1742,Z1742⟩,(R u113 Z2549 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,(R Z5409 u124 124),Z998,Z998⟩,⟨(R u107 Z1830 107),(R Z7389 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u56 Z2645 56)⟩,⟨⟨(R u1 Z206 1),(R Z4577 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1187 87),(R Z5804 u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2046,Z7670,Z2046,Z2046⟩,(R u113 Z2937 113)⟩,⟨⟨Z400,(R Z4895 u124 124),Z400,Z400⟩,⟨Z1383,Z6820,Z1383,Z1383⟩,(R u107 Z2227 107),(R u64 Z3283 64)⟩,⟨⟨Z688,(R Z5142 u78 78),Z688,Z688⟩,⟨Z1584,(R Z7177 u16 16),Z1584,Z1584⟩,(R u126 (R u109 Z2361 109) 126),Z3589⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4112 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1031,Z5687,Z1031,Z1031⟩,⟨Z1879,Z7438,Z1879,Z1879⟩,(R u113 Z2713 113)⟩,⟨⟨(R u86 Z283 86),Z4692,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R (R Z1222 u22 22) u23 23),Z5953,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u56 Z2063 56),Z7721,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u107 Z3044 107)⟩,⟨⟨Z477,(R Z4949 u124 124),Z477,Z477⟩,⟨(R u26 Z1425 26),Z6870,(R u26 Z1425 26),(R u26 Z1425 26)⟩,(R u43 Z2245 43),Z3375⟩,⟨⟨Z774,(R Z5172 u78 78),Z774,Z774⟩,⟨(R u87 Z1612 87),(R Z7228 u92 92),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R Z2485 u128 128),Z3656⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4216,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1082 87),(R Z5729 u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1943,(R Z7502 u92 92),Z1943,Z1943⟩,(R u56 Z2795 56)⟩,⟨⟨(R u87 Z346 87),(R Z4761 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1302 u90 90),Z6719,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2096 u120 120),Z7782,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z547 107),(R Z5018 u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1489,Z6976,Z1489,Z1489⟩,(R u45 Z2301 45),Z3452⟩,⟨⟨Z828,Z5258,Z828,Z828⟩,⟨Z1659,Z7281,Z1659,Z1659⟩,(R u113 Z2516 113),Z3712⟩⟩,⟨⟨⟨Z178,Z4536,Z178,Z178⟩,⟨(R u86 Z1139 86),(R Z5765 u124 124),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1986,Z7602,Z1986,Z1986⟩,(R u64 (R u56 Z2849 56) 64)⟩,⟨⟨(R Z379 u16 16),Z4859,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u26 Z1320 26),(R Z6770 u16 16),(R u26 Z1320 26),(R u26 Z1320 26)⟩,Z2195,(R u64 Z3218 64)⟩,⟨⟨Z602,(R Z5068 u78 78),Z602,Z602⟩,⟨(R u26 Z1520 26),(R Z7059 u16 16),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u109 Z2324 109),Z3501⟩,⟨⟨(R u87 Z967 87),Z5302,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1756,(R (R Z7343 u16 16) u92 92),Z1756,Z1756⟩,(R u113 Z2553 113),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3980 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1002,Z5658,Z1002,Z1002⟩,⟨Z1853,Z7406,Z1853,Z1853⟩,Z2670⟩,⟨⟨(R u65 Z227 65),Z4585,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1191 87),Z5827,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2050,Z7682,Z2050,Z2050⟩,Z2960⟩,⟨⟨Z429,(R Z4909 u78 78),Z429,Z429⟩,⟨(R Z1409 u92 92),Z6833,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u107 Z2232 107),Z3320⟩,⟨⟨(R Z695 u16 16),(R Z5148 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u87 Z1600 87),(R Z7184 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u45 (R u43 Z2394 43) 45),Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4148 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,Z5697,Z1038,Z1038⟩,⟨Z1884,Z7442,Z1884,Z1884⟩,(R u113 Z2720 113)⟩,⟨⟨Z300,(R Z4726 u124 124),Z300,Z300⟩,⟨(R u87 Z1232 87),(R Z6061 u92 92),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2067,(R Z7734 u92 92),Z2067,Z2067⟩,(R u64 Z3065 64)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4999 u124 124),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1429 26),Z6892,(R u26 Z1429 26),(R u26 Z1429 26)⟩,(R u43 Z2249 43),Z3393⟩,⟨⟨Z809,(R (R Z5180 u78 78) u124 124),Z809,Z809⟩,⟨(R u87 Z1616 87),Z7244,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u49 Z2495 49),Z3674⟩⟩,⟨⟨⟨Z141,Z4252,Z141,Z141⟩,⟨(R u86 Z1126 86),Z5742,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1962,(R Z7522 u92 92),Z1962,Z1962⟩,(R u87 Z2829 87)⟩,⟨⟨Z356,Z4774,Z356,Z356⟩,⟨(R u26 Z1308 26),Z6726,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2101 u120 120),Z7788,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u126 Z3191 126)⟩,⟨⟨(R u107 Z557 107),(R Z5033 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1498,Z6990,Z1498,Z1498⟩,(R u45 Z2310 45),Z3458⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5268,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1675 u128 128),(R (R Z7297 u16 16) u92 92),(R Z1675 u128 128),(R Z1675 u128 128)⟩,(R u113 Z2520 113),Z3718⟩⟩,⟨⟨⟨Z185,Z4554,Z185,Z185⟩,⟨(R u86 Z1144 86),(R Z5771 u124 124),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1994,(R Z7643 u92 92),Z1994,Z1994⟩,(R u64 (R u56 Z2854 56) 64)⟩,⟨⟨Z385,(R Z4865 u124 124),Z385,Z385⟩,⟨(R u26 Z1324 26),Z6782,(R u26 Z1324 26),(R u26 Z1324 26)⟩,Z2203,(R Z3260 u128 128)⟩,⟨⟨(R Z616 u92 92),(R Z5078 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1543 u22 22) u62 62),Z7109,(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,(R u109 Z2328 109),Z3521⟩,⟨⟨(R u87 Z980 87),(R Z5360 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1779,(R (R Z7353 u16 16) u92 92),Z1779,Z1779⟩,(R u113 Z2557 113),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4038 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,Z5664,Z1006,Z1006⟩,⟨Z1862,Z7423,Z1862,Z1862⟩,(R Z2678 u124 124)⟩,⟨⟨Z247,(R Z4612 u124 124),Z247,Z247⟩,⟨(R u87 Z1195 87),(R Z5840 u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u56 Z2055 56),(R Z7692 u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u65 Z446 65),(R Z4915 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1415 26),(R Z6843 u92 92),(R u26 Z1415 26),(R u26 Z1415 26)⟩,(R u107 Z2237 107),Z3326⟩,⟨⟨(R Z747 u16 16),(R Z5152 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1604,Z7191,Z1604,Z1604⟩,(R u109 (R u107 Z2420 107) 109),Z3618⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4160 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5709,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1890,(R Z7448 u92 92),Z1890,Z1890⟩,(R u56 Z2737 56)⟩,⟨⟨Z309,Z4745,Z309,Z309⟩,⟨(R u86 Z1239 86),Z6366,(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨Z2077,(R Z7739 u92 92),Z2077,Z2077⟩,Z3105⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5006,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1467,Z6908,Z1467,Z1467⟩,(R u107 Z2269 107),Z3410⟩,⟨⟨Z813,(R (R Z5191 u78 78) u124 124),Z813,Z813⟩,⟨Z1625,(R Z7250 u92 92),Z1625,Z1625⟩,(R u113 Z2508 113),Z3680⟩⟩,⟨⟨⟨Z160,Z4476,Z160,Z160⟩,⟨(R u86 Z1131 86),Z5753,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1967,Z7535,Z1967,Z1967⟩,(R u87 Z2833 87)⟩,⟨⟨Z363,Z4793,Z363,Z363⟩,⟨(R u26 Z1312 26),Z6739,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7820,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z587 u16 16),Z5046,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1507,(R Z6997 u92 92),Z1507,Z1507⟩,(R u109 Z2315 109),Z3464⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5272,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7305 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2528 49),Z3735⟩⟩,⟨⟨⟨Z189,Z4562,Z189,Z189⟩,⟨(R u87 Z1177 87),Z5778,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2018,(R Z7650 u92 92),Z2018,Z2018⟩,(R u64 (R u56 Z2858 56) 64)⟩,⟨⟨Z392,Z4870,Z392,Z392⟩,⟨(R u26 Z1329 26),Z6788,(R u26 Z1329 26),(R u26 Z1329 26)⟩,(R u43 Z2213 43),(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨(R u45 Z634 45),(R Z5127 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u126 (R u86 Z1560 86) 126),Z7140,(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,(R u45 Z2333 45),Z3564⟩,⟨⟨Z990,Z5375,Z990,Z990⟩,⟨Z1784,(R (R Z7358 u16 16) u92 92),Z1784,Z1784⟩,(R u113 Z2603 113),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z995,Z5384,Z995,Z995⟩,⟨(R u107 Z1818 107),(R Z7367 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2616 113)⟩,⟨⟨Z194,Z4570,Z194,Z194⟩,⟨(R u87 Z1183 87),Z5791,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2038,Z7657,Z2038,Z2038⟩,(R u113 Z2924 113)⟩,⟨⟨Z397,Z4889,Z397,Z397⟩,⟨Z1365,Z6809,Z1365,Z1365⟩,(R u43 Z2224 43),(R u64 Z3274 64)⟩,⟨⟨(R u109 Z664 109),(R Z5138 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1578,Z7164,Z1578,Z1578⟩,(R u109 Z2357 109),Z3574⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4082,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1019,Z5671,Z1019,Z1019⟩,⟨Z1875,(R Z7434 u92 92),Z1875,Z1875⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z270 u22 22),(R Z4664 u124 124),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u56 Z1219 56),Z5856,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2060,Z7702,Z2060,Z2060⟩,(R u107 Z3037 107)⟩,⟨⟨(R u26 Z471 26),Z4936,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1421,Z6857,Z1421,Z1421⟩,Z2242,Z3352⟩,⟨⟨Z753,(R Z5165 u78 78),Z753,Z753⟩,⟨(R u87 Z1609 87),Z7200,(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R Z2482 u128 128),Z3652⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4188 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 (R u86 Z1072 86) 87),Z5716,(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,⟨(R u109 Z1924 109),Z7458,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u126 (R u86 Z2778 86) 126)⟩,⟨⟨(R u87 Z336 87),(R Z4757 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1292,(R Z6540 u92 92),Z1292,Z1292⟩,⟨Z2086,(R Z7759 u92 92),Z2086,Z2086⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u43 Z531 43),Z5014,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1479,Z6944,Z1479,Z1479⟩,(R u107 Z2277 107),Z3437⟩,⟨⟨(R Z825 u78 78),Z5252,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u64 Z1643 64),Z7262,(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u113 Z2513 113),Z3707⟩⟩,⟨⟨⟨Z172,Z4516,Z172,Z172⟩,⟨(R u86 Z1136 86),Z5761,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1982,(R Z7595 u92 92),Z1982,Z1982⟩,(R u56 Z2844 56)⟩,⟨⟨(R Z375 u16 16),Z4853,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1317 26),Z6755,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2176,Z7843,Z2176,Z2176⟩,(R u126 Z3209 126)⟩,⟨⟨Z592,(R Z5063 u78 78),Z592,Z592⟩,⟨Z1516,Z7019,Z1516,Z1516⟩,(R u109 Z2321 109),Z3496⟩,⟨⟨(R Z933 u90 90),(R Z5295 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1753,(R (R Z7333 u16 16) u92 92),Z1753,Z1753⟩,(R u113 Z2550 113),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,Z5411,Z999,Z999⟩,⟨Z1833,Z7399,Z1833,Z1833⟩,(R u56 Z2646 56)⟩,⟨⟨(R u65 Z221 65),(R Z4578 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1188 87),Z5806,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2047,Z7678,Z2047,Z2047⟩,Z2942⟩,⟨⟨Z402,Z4897,Z402,Z402⟩,⟨Z1386,Z6823,Z1386,Z1386⟩,(R u107 Z2228 107),(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R Z692 u16 16),(R Z5143 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1585,(R (R Z7178 u16 16) u92 92),Z1585,Z1585⟩,(R u126 (R u109 Z2363 109) 126),Z3591⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4120,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1034,(R Z5690 u124 124),Z1034,Z1034⟩,⟨Z1880,Z7439,Z1880,Z1880⟩,(R u113 Z2714 113)⟩,⟨⟨(R u86 Z285 86),(R Z4698 u124 124),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u87 (R u86 Z1228 86) 87),Z6006,(R u87 (R u86 Z1228 86) 87),(R u87 (R u86 Z1228 86) 87)⟩,⟨Z2064,Z7725,Z2064,Z2064⟩,(R u107 Z3045 107)⟩,⟨⟨(R u26 Z478 26),Z4992,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1426 26),Z6871,(R u26 Z1426 26),(R u26 Z1426 26)⟩,(R u43 Z2246 43),Z3378⟩,⟨⟨Z775,(R Z5173 u78 78),Z775,Z775⟩,⟨(R u87 Z1613 87),Z7229,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R Z2486 u128 128),Z3660⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4228,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1083 87),Z5732,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1944,Z7503,Z1944,Z1944⟩,(R Z2813 u23 23)⟩,⟨⟨Z348,(R Z4762 u78 78),Z348,Z348⟩,⟨(R Z1304 u90 90),(R Z6721 u92 92),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2098 u120 120),Z7783,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z548 107),Z5020,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1490,Z6977,Z1490,Z1490⟩,(R u45 Z2306 45),Z3454⟩,⟨⟨(R Z829 u78 78),Z5262,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1672 u92 92),(R Z7293 u16 16),(R Z1672 u92 92),(R Z1672 u92 92)⟩,(R u113 Z2517 113),Z3713⟩⟩,⟨⟨⟨Z179,(R Z4542 u124 124),Z179,Z179⟩,⟨(R u86 Z1140 86),Z5767,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1990,(R Z7633 u92 92),Z1990,Z1990⟩,(R u64 (R u56 Z2851 56) 64)⟩,⟨⟨Z380,Z4861,Z380,Z380⟩,⟨(R u26 Z1321 26),(R Z6776 u16 16),(R u26 Z1321 26),(R u26 Z1321 26)⟩,Z2200,Z3237⟩,⟨⟨Z609,(R (R Z5070 u78 78) u124 124),Z609,Z609⟩,⟨Z1522,Z7071,Z1522,Z1522⟩,(R u109 Z2325 109),Z3506⟩,⟨⟨(R u87 Z968 87),(R Z5304 u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1768,(R Z7344 u16 16),Z1768,Z1768⟩,(R u113 Z2554 113),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4010,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,(R Z5660 u124 124),Z1003,Z1003⟩,⟨Z1858,Z7412,Z1858,Z1858⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u65 Z233 65),Z4586,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1192 87),Z5831,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2051,(R Z7688 u92 92),Z2051,Z2051⟩,(R u26 Z2962 26)⟩,⟨⟨(R u65 Z434 65),(R Z4910 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1410 u92 92),Z6837,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u107 Z2233 107),Z3321⟩,⟨⟨(R Z697 u16 16),(R Z5149 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1601,(R Z7185 u16 16),Z1601,Z1601⟩,(R u45 (R u43 Z2395 43) 45),Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4150 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1040 u92 92),(R Z5699 u124 124),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1885,(R Z7444 u92 92),Z1885,Z1885⟩,(R u113 Z2726 113)⟩,⟨⟨Z302,(R Z4728 u124 124),Z302,Z302⟩,⟨(R u87 Z1233 87),Z6308,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u56 Z2068 56),(R Z7735 u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z507 u78 78),Z5001,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1432,Z6902,Z1432,Z1432⟩,(R u43 Z2250 43),Z3394⟩,⟨⟨Z810,(R Z5182 u78 78),Z810,Z810⟩,⟨Z1617,Z7246,Z1617,Z1617⟩,(R u49 Z2505 49),Z3675⟩⟩,⟨⟨⟨Z154,Z4274,Z154,Z154⟩,⟨(R u86 Z1127 86),(R Z5744 u124 124),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1964,(R Z7526 u92 92),Z1964,Z1964⟩,Z2830⟩,⟨⟨Z357,Z4778,Z357,Z357⟩,⟨(R u26 Z1309 26),Z6727,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7791,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 Z3193 126)⟩,⟨⟨(R u107 Z558 107),(R Z5039 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1499,(R Z6992 u92 92),Z1499,Z1499⟩,(R u45 Z2311 45),Z3460⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5269,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z7298 u16 16),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R u113 Z2521 113),Z3719⟩⟩,⟨⟨⟨Z186,Z4556,Z186,Z186⟩,⟨(R u86 Z1145 86),Z5773,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1995,(R Z7646 u92 92),Z1995,Z1995⟩,(R u64 (R u56 Z2855 56) 64)⟩,⟨⟨Z386,Z4867,Z386,Z386⟩,⟨(R u26 Z1325 26),(R Z6783 u92 92),(R u26 Z1325 26),(R u26 Z1325 26)⟩,Z2204,(R Z3261 u128 128)⟩,⟨⟨Z618,(R Z5079 u78 78),Z618,Z618⟩,⟨(R u86 Z1547 86),Z7126,(R u86 Z1547 86),(R u86 Z1547 86)⟩,Z2329,Z3545⟩,⟨⟨Z982,Z5363,Z982,Z982⟩,⟨Z1780,(R (R Z7355 u16 16) u92 92),Z1780,Z1780⟩,(R u113 Z2558 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4040 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1007,Z5665,Z1007,Z1007⟩,⟨Z1863,(R Z7424 u92 92),Z1863,Z1863⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z256,Z4620,Z256,Z256⟩,⟨(R u87 Z1196 87),Z5842,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2056,(R Z7693 u92 92),Z2056,Z2056⟩,Z2999⟩,⟨⟨(R u65 Z449 65),(R (R Z4918 u78 78) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1416 26),Z6850,(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u107 Z2238 107),Z3335⟩,⟨⟨(R Z748 u16 16),(R (R Z5154 u78 78) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1605,(R Z7192 u92 92),Z1605,Z1605⟩,(R u109 (R u107 Z2421 107) 109),Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4164 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5710,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u45 Z1892 45),(R Z7449 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2759 u22 22) u62 62)⟩,⟨⟨(R Z326 u23 23),(R Z4748 u124 124),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u86 Z1241 86),Z6458,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨Z2079,(R Z7746 u92 92),Z2079,Z2079⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z5009 u124 124),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1468,Z6915,Z1468,Z1468⟩,(R u107 Z2270 107),Z3432⟩,⟨⟨Z821,Z5198,Z821,Z821⟩,⟨(R u64 Z1634 64),(R Z7251 u92 92),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u113 Z2509 113),Z3682⟩⟩,⟨⟨⟨Z161,Z4488,Z161,Z161⟩,⟨(R u86 Z1132 86),Z5755,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1969,Z7536,Z1969,Z1969⟩,(R Z2834 u120 120)⟩,⟨⟨Z365,Z4839,Z365,Z365⟩,⟨(R u26 Z1313 26),Z6745,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7821,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨(R Z588 u16 16),(R Z5048 u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1509,(R Z6999 u92 92),Z1509,Z1509⟩,(R u109 Z2316 109),Z3465⟩,⟨⟨Z883,(R Z5274 u124 124),Z883,Z883⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7310 u16 16) u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2529 49),Z3741⟩⟩,⟨⟨⟨Z190,Z4564,Z190,Z190⟩,⟨(R u87 Z1179 87),(R Z5780 u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2020,Z7653,Z2020,Z2020⟩,(R u56 Z2859 56)⟩,⟨⟨Z393,Z4871,Z393,Z393⟩,⟨(R u26 Z1330 26),Z6794,(R u26 Z1330 26),(R u26 Z1330 26)⟩,(R u43 Z2214 43),(R u64 Z3270 64)⟩,⟨⟨(R u109 Z657 109),(R Z5128 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,Z7141,Z1572,Z1572⟩,(R u45 Z2334 45),Z3566⟩,⟨⟨Z991,Z5376,Z991,Z991⟩,⟨(R u43 Z1789 43),(R (R Z7360 u16 16) u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2604 113),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z996,Z5397,Z996,Z996⟩,⟨(R u107 Z1819 107),(R Z7379 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u1 Z195 1),Z4571,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1184 87),(R Z5793 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2043,Z7663,Z2043,Z2043⟩,(R u113 Z2928 113)⟩,⟨⟨Z398,(R Z4891 u124 124),Z398,Z398⟩,⟨Z1381,Z6812,Z1381,Z1381⟩,(R u43 Z2225 43),(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R Z665 u78 78),(R Z5140 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1579,(R Z7173 u16 16),Z1579,Z1579⟩,(R u126 (R u109 Z2358 109) 126),Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4084,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1022,(R Z5677 u124 124),Z1022,Z1022⟩,⟨Z1876,Z7435,Z1876,Z1876⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z272 u22 22),Z4672,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u56 Z1220 56),(R Z5861 u124 124),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2061 56),Z7703,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u107 Z3041 107)⟩,⟨⟨Z472,Z4942,Z472,Z472⟩,⟨Z1423,Z6863,Z1423,Z1423⟩,(R u43 Z2243 43),Z3353⟩,⟨⟨Z772,(R Z5166 u78 78),Z772,Z772⟩,⟨Z1610,Z7218,Z1610,Z1610⟩,Z2483,Z3653⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4212,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1076 86),Z5719,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨(R u109 Z1930 109),Z7459,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u126 (R u86 Z2780 86) 126)⟩,⟨⟨(R u87 Z340 87),(R Z4758 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1293,Z6653,Z1293,Z1293⟩,⟨Z2090,(R Z7761 u92 92),Z2090,Z2090⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u107 Z542 107),Z5015,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1487,Z6950,Z1487,Z1487⟩,(R u45 Z2299 45),Z3439⟩,⟨⟨(R Z826 u78 78),(R Z5255 u124 124),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1646 u16 16),Z7263,(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u113 Z2514 113),Z3708⟩⟩,⟨⟨⟨Z175,Z4528,Z175,Z175⟩,⟨(R u86 Z1137 86),Z5762,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1984,Z7599,Z1984,Z1984⟩,(R u64 (R u56 Z2845 56) 64)⟩,⟨⟨(R Z377 u16 16),(R Z4856 u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1318 26),Z6758,(R u26 Z1318 26),(R u26 Z1318 26)⟩,Z2177,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z593,(R Z5064 u78 78),Z593,Z593⟩,⟨Z1518,Z7027,Z1518,Z1518⟩,(R u109 Z2322 109),Z3498⟩,⟨⟨(R Z958 u23 23),Z5298,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1754,(R Z7334 u16 16),Z1754,Z1754⟩,(R u113 Z2551 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1000,(R Z5416 u124 124),Z1000,Z1000⟩,⟨Z1837,(R Z7401 u92 92),Z1837,Z1837⟩,Z2648⟩,⟨⟨(R u65 Z225 65),(R Z4579 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1189 87),(R Z5815 u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2048,Z7679,Z2048,Z2048⟩,Z2946⟩,⟨⟨Z403,(R Z4902 u124 124),Z403,Z403⟩,⟨(R Z1407 u92 92),Z6824,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u107 Z2229 107),Z3318⟩,⟨⟨(R Z693 u16 16),(R (R Z5145 u78 78) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1588,(R Z7179 u16 16),Z1588,Z1588⟩,(R u45 (R u43 Z2383 43) 45),Z3595⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4126 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1036 u92 92),Z5693,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1882,Z7440,Z1882,Z1882⟩,(R u113 Z2718 113)⟩,⟨⟨(R u86 Z289 86),(R Z4700 u124 124),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u87 (R u86 Z1229 86) 87),Z6008,(R u87 (R u86 Z1229 86) 87),(R u87 (R u86 Z1229 86) 87)⟩,⟨(R u56 Z2065 56),Z7728,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R Z3047 u124 124)⟩,⟨⟨Z489,Z4996,Z489,Z489⟩,⟨(R u26 Z1427 26),Z6872,(R u26 Z1427 26),(R u26 Z1427 26)⟩,(R u43 Z2247 43),Z3384⟩,⟨⟨Z776,(R (R Z5175 u78 78) u124 124),Z776,Z776⟩,⟨Z1614,(R Z7238 u92 92),Z1614,Z1614⟩,(R u49 Z2490 49),Z3671⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4242 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1122 86),Z5738,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1949,Z7507,Z1949,Z1949⟩,Z2827⟩,⟨⟨Z353,(R Z4763 u78 78),Z353,Z353⟩,⟨(R Z1305 u90 90),Z6722,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2099 u120 120),Z7784,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z551 107),Z5023,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1493,(R Z6982 u92 92),Z1493,Z1493⟩,(R u45 Z2308 45),Z3455⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5265 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z7295 u16 16),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,(R u113 Z2518 113),Z3715⟩⟩,⟨⟨⟨Z183,(R Z4544 u124 124),Z183,Z183⟩,⟨(R u86 Z1142 86),Z5768,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1991,Z7634,Z1991,Z1991⟩,(R u56 Z2852 56)⟩,⟨⟨Z381,Z4862,Z381,Z381⟩,⟨(R u26 Z1322 26),Z6779,(R u26 Z1322 26),(R u26 Z1322 26)⟩,Z2201,Z3255⟩,⟨⟨(R Z614 u92 92),(R Z5072 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u26 Z1525 26),Z7073,(R u26 Z1525 26),(R u26 Z1525 26)⟩,(R u109 Z2326 109),Z3517⟩,⟨⟨(R u87 Z969 87),(R Z5311 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1773,(R Z7347 u16 16),Z1773,Z1773⟩,(R u113 Z2555 113),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4012,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,Z5662,Z1004,Z1004⟩,⟨Z1859,(R Z7413 u92 92),Z1859,Z1859⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R u65 Z237 65),Z4587,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1193 87),(R Z5836 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2052 56),(R Z7689 u92 92),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u126 Z2978 126)⟩,⟨⟨(R u65 Z437 65),(R Z4911 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1411 u92 92),(R Z6839 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u107 Z2235 107),Z3322⟩,⟨⟨Z724,(R Z5150 u78 78),Z724,Z724⟩,⟨Z1602,(R Z7186 u16 16),Z1602,Z1602⟩,(R u109 (R u107 Z2409 107) 109),Z3615⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4152 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1041 u92 92),(R Z5706 u124 124),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1887,(R Z7445 u92 92),Z1887,Z1887⟩,Z2731⟩,⟨⟨Z304,(R Z4733 u78 78),Z304,Z304⟩,⟨(R u87 Z1235 87),Z6314,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u56 Z2069 56),(R Z7736 u92 92),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u64 Z3071 64)⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z5002,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1433,Z6906,Z1433,Z1433⟩,(R u43 Z2251 43),Z3395⟩,⟨⟨Z811,(R (R Z5184 u78 78) u124 124),Z811,Z811⟩,⟨(R u87 Z1618 87),(R Z7248 u92 92),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2506 113),Z3677⟩⟩,⟨⟨⟨Z158,Z4472,Z158,Z158⟩,⟨(R u86 Z1128 86),Z5746,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1965,Z7533,Z1965,Z1965⟩,(R u87 Z2831 87)⟩,⟨⟨Z359,(R Z4781 u124 124),Z359,Z359⟩,⟨(R u26 Z1310 26),Z6728,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7818,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u126 Z3202 126)⟩,⟨⟨Z565,Z5042,Z565,Z565⟩,⟨Z1503,(R Z6993 u92 92),Z1503,Z1503⟩,(R u45 Z2312 45),Z3462⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5270,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z7301 u16 16),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,(R u49 Z2526 49),Z3721⟩⟩,⟨⟨⟨Z187,Z4558,Z187,Z187⟩,⟨(R u86 Z1147 86),Z5774,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1996,(R Z7647 u92 92),Z1996,Z1996⟩,(R u56 Z2856 56)⟩,⟨⟨Z388,Z4868,Z388,Z388⟩,⟨(R u26 Z1326 26),Z6784,(R u26 Z1326 26),(R u26 Z1326 26)⟩,Z2206,(R Z3262 u128 128)⟩,⟨⟨(R u45 Z622 45),(R Z5083 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u126 Z1549 126),(R Z7128 u92 92),(R u126 Z1549 126),(R u126 Z1549 126)⟩,(R u45 Z2330 45),Z3546⟩,⟨⟨Z986,Z5373,Z986,Z986⟩,⟨Z1781,(R (R Z7356 u16 16) u92 92),Z1781,Z1781⟩,(R u49 Z2588 49),Z3858⟩⟩⟩,⟨⟨⟨⟨Z35,Z4048,Z35,Z35⟩,⟨Z1008,Z5666,Z1008,Z1008⟩,⟨Z1866,Z7425,Z1866,Z1866⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z258,(R Z4640 u124 124),Z258,Z258⟩,⟨(R u87 Z1197 87),(R Z5844 u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u56 Z2057 56),(R Z7695 u92 92),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u43 Z3005 43)⟩,⟨⟨Z455,Z4927,Z455,Z455⟩,⟨(R u26 Z1417 26),Z6851,(R u26 Z1417 26),(R u26 Z1417 26)⟩,(R u107 Z2239 107),Z3337⟩,⟨⟨(R Z749 u16 16),(R Z5156 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1606 87),Z7193,(R u87 Z1606 87),(R u87 Z1606 87)⟩,Z2435,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4178 u78 78) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5711,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u45 Z1898 45),(R Z7451 u92 92),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u126 Z2768 126)⟩,⟨⟨Z328,Z4750,Z328,Z328⟩,⟨Z1254,Z6460,Z1254,Z1254⟩,⟨Z2080,(R Z7754 u92 92),Z2080,Z2080⟩,(R u45 Z3125 45)⟩,⟨⟨Z512,Z5011,Z512,Z512⟩,⟨Z1470,(R (R Z6922 u16 16) u92 92),Z1470,Z1470⟩,(R u107 Z2272 107),Z3433⟩,⟨⟨Z822,Z5202,Z822,Z822⟩,⟨Z1636,(R Z7252 u92 92),Z1636,Z1636⟩,(R u113 Z2510 113),Z3683⟩⟩,⟨⟨⟨Z162,(R Z4502 u124 124),Z162,Z162⟩,⟨(R u86 Z1133 86),Z5756,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1972,Z7569,Z1972,Z1972⟩,(R u56 Z2841 56)⟩,⟨⟨Z366,Z4843,Z366,Z366⟩,⟨(R u26 Z1314 26),Z6749,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7823,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨Z589,(R Z5055 u124 124),Z589,Z589⟩,⟨Z1510,Z7003,Z1510,Z1510⟩,(R u109 Z2317 109),Z3467⟩,⟨⟨(R Z906 u22 22),Z5276,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7311 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2531 49),Z3756⟩⟩,⟨⟨⟨Z191,Z4566,Z191,Z191⟩,⟨(R u87 Z1180 87),Z5782,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2021,Z7654,Z2021,Z2021⟩,(R u64 (R u56 Z2860 56) 64)⟩,⟨⟨Z394,Z4876,Z394,Z394⟩,⟨(R u26 Z1333 26),Z6797,(R u26 Z1333 26),(R u26 Z1333 26)⟩,(R u43 Z2216 43),(R u64 Z3271 64)⟩,⟨⟨(R u109 Z659 109),(R Z5133 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1573,Z7146,Z1573,Z1573⟩,(R u45 Z2336 45),Z3569⟩,⟨⟨Z992,Z5377,Z992,Z992⟩,⟨(R u43 Z1792 43),(R Z7364 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2605 113),Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21571 ok21571)
