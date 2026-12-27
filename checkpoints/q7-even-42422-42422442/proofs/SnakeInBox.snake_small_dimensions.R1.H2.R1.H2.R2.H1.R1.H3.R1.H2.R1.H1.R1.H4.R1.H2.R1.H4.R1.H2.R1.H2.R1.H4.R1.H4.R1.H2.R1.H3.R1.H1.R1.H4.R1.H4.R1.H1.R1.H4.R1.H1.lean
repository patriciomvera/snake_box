import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s33399 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 1071986464424575084) (lf 57349)) (node (lf 11342749829) (lf 14228676732) (lf 11342749829) (lf 11342749829)) (node (lf 8560262142083443769540) (lf 8855355982071061905448) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 801728703729385480) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92919001325703) (lf 3490145) (lf 8707655929791062081578) (lf 92919001325703)) (node (lf 1400875) (lf 100065222819894) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771788) (lf 1008919572671742016) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 69826572574799) (lf 765699906978791436) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97317584773263) (lf 10939924544) (lf 97317584773263) (lf 97317584773263)) (node (lf 2007205) (lf 756688308603781144) (lf 2007205) (lf 2007205)) (node (lf 2023575) (lf 9372026976508780085344) (lf 2023575) (lf 2023575)) (node (lf 16712114419) (lf 1153051256375050252) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330573028832560971784) (lf 1008898686447255592) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819292319) (lf 954863187164315678) (lf 12819292319) (lf 12819292319)) (node (lf 141302345441489) (lf 1004407181514620964) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358985967) (lf 1098968479770247204) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1597587) (lf 3424567) (lf 6789167521225479897124) (lf 1597587)) (node (lf 15503515783) (lf 136350381604984) (lf 15503515783) (lf 15503515783)) (node (lf 8634004080183119200394) (lf 900819985864589366) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915945) (lf 6494001586253917896712) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454317793767399558) (lf 3211631) (lf 8560118009296671146032) (lf 7379454317793767399558)) (node (lf 16040468651) (lf 1117002668415320136) (lf 16040468651) (lf 16040468651)) (node (lf 132505178579089) (lf 1144050653250650176) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718439) (lf 7231862344203410636812) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 734173610880778264) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 1116976278525181976) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885001) (lf 1004392886252634124) (lf 16711885001) (lf 16711885001)) (node (lf 16712130743) (lf 6494001589552452780046) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269899) (lf 100066497888310) (lf 1269899) (lf 1269899)) (node (lf 1630403) (lf 8265042151815214858270) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1004407182319927344) (lf 1925349) (lf 1925349)) (node (lf 141304291852528) (lf 882798996190953514) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 1153022670682914852) (lf 13221568645)) (node (lf 31338833158153) (lf 1116976280136253464) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323533) (lf 954876382914658358) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 7674674271766769500168) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940491) (lf 3424633) (lf 1153051258790969392) (lf 9731940491)) (node (lf 1071961176731369638) (lf 136353670103160) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728659) (lf 1080980472492589132) (lf 1728659) (lf 1728659)) (node (lf 141303419363565) (lf 6789167508031340363788) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268876933) (lf 89620399226904) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023593) (lf 8855364980474223640600) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056415) (lf 1004399483456716814) (lf 2056415) (lf 2056415)) (node (lf 136905775456441) (lf 765699907515662356) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10551960982613777399830) (lf 131954482479168) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 1008922875367522334) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1062972119954849848) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 140749300826160) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3178833) (lf 1153018272770555942) (lf 11208302727)) (node (lf 101716705222821) (lf 900812294115098664) (lf 101716705222821) (lf 101716705222821)) (node (lf 8191291231262545068174) (lf 1144014369366966326) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389533805) (lf 6493893502061884063756) (lf 8389533805) (lf 8389533805))) (node (node (lf 87420906365063) (lf 3408255) (lf 1153055657777070142) (lf 87420906365063)) (node (lf 3691405331) (lf 7379409281792660979736) (lf 3691405331) (lf 3691405331)) (node (lf 581655) (lf 9150666037728258162766) (lf 581655) (lf 581655)) (node (lf 9445818464107210014896) (lf 8707664920497642422284) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10268893331) (lf 116559172583454) (lf 10268893331) (lf 10268893331)) (node (lf 1414164371210584090) (lf 9372062965723380514840) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1810637) (lf 122607493185586) (lf 1810637) (lf 1810637)) (node (lf 1040507) (lf 8707655917696434176020) (lf 1040507) (lf 1040507))) (node (node (lf 15100813465) (lf 116561924350028) (lf 15100813465) (lf 15100813465)) (node (lf 99135754527527676485877768) (lf 7527091329569755938856) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 6272523563778688778248) (lf 16443547845) (lf 16443547845)) (node (lf 3195157) (lf 882809991307231294) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 140753461575790) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1117015863829921888) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769480) (lf 1117009267095699496) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642313) (lf 936836692550746120) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 92918464454789) (lf 3195235) (lf 8560118005998136262698) (lf 92918464454789)) (node (lf 3288686605) (lf 113259361976384) (lf 3288686605) (lf 3288686605)) (node (lf 132505178595533) (lf 131955623329856) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503584177088541573198) (lf 882793497290637324) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 114909770817677) (lf 112163273441356) (lf 114909770817677) (lf 114909770817677)) (node (lf 34638441930803) (lf 7527091320773662916632) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120967257) (lf 1117024657305698416) (lf 8120967257) (lf 8120967257)) (node (lf 16443547861) (lf 747685508603494414) (lf 16443547861) (lf 16443547861))) (node (node (lf 119309428007049) (lf 107213659013160) (lf 119309428007049) (lf 119309428007049)) (node (lf 139650796011678) (lf 819742001921966110) (lf 139650796011678) (lf 139650796011678)) (node (lf 9445746397716005191888) (lf 1044957720103157796) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304358887615) (lf 801732003874881574) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 8781415881189735350308) (lf 1409359877)) (node (lf 31338833174565) (lf 139648916504700) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162629) (lf 1008906378532094006) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899561) (lf 8781397851398063046664) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2885804043) (lf 3441009) (lf 8560145030894435418160) (lf 2885804043)) (node (lf 12819243151) (lf 116561923932236) (lf 12819243151) (lf 12819243151)) (node (lf 132506252353681) (lf 9150503904843137646664) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946281) (lf 8781388846397831544844) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7748434236364146507923) (lf 89620398735384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 7600959361861928157208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 1004403881369075724) (lf 761931) (lf 761931)) (node (lf 17114783927) (lf 8560054940210190172174) (lf 17114783927) (lf 17114783927))) (node (node (lf 1319067) (lf 109964249595968) (lf 1319067) (lf 1319067)) (node (lf 11953940559313576148996) (lf 9371846796239801221150) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925351) (lf 1044957720908464176) (lf 1925351) (lf 1925351)) (node (lf 141303889133792) (lf 1071950180540858410) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 8560226089090658467876) (lf 11074183301)) (node (lf 57728186064937) (lf 819742003264143390) (lf 57728186064937) (lf 57728186064937)) (node (lf 8117504253868195217548) (lf 1117009268035223606) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846266603) (lf 8707745983091911983112) (lf 16846266603) (lf 16846266603))) (node (node (lf 13758505101) (lf 3539321) (lf 8781713126461723738162) (lf 13758505101)) (node (lf 1071961176328683662) (lf 1117015862554853472) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8117540287063797563540) (lf 8855446073854818779212) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363505) (lf 8707628891700623392780) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 117108257235077) (lf 1144021517937393688) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639145) (lf 1080980469002928152) (lf 12416639145) (lf 12416639145)) (node (lf 2056395) (lf 116009215361044) (lf 2056395) (lf 2056395)) (node (lf 141303956185273) (lf 882793497827508244) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8191075032088930599054) (lf 13087244352) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490512007) (lf 1144030864188882974) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 1099000917779185732) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 1044932980823097394) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 8707745999584586399782) (lf 13356032135)) (node (lf 128105521160357) (lf 1008898685172187176) (lf 128105521160357) (lf 128105521160357)) (node (lf 1712209) (lf 1080973869248479296) (lf 1712209) (lf 1712209)) (node (lf 8389501005) (lf 8781289767206029213708) (lf 8389501005) (lf 8389501005))) (node (node (lf 113810124972175) (lf 3539327) (lf 8781695128555888640080) (lf 113810124972175)) (node (lf 1089971177395601554) (lf 8855148807692109463576) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827033) (lf 1080987070099226720) (lf 1827033) (lf 1827033)) (node (lf 7852679219) (lf 8707691942095406694412) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546515) (lf 1080953531370700830) (lf 10671546515) (lf 10671546515)) (node (lf 1414197356559417370) (lf 7379454321087469649950) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 778271) (lf 129753110380627) (lf 778271) (lf 778271)) (node (lf 14020088513050675347548) (lf 8781713109969049321492) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 303139) (lf 112163273277516) (lf 303139) (lf 303139)) (node (lf 128107132035271) (lf 819747499480105000) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 8707493781512778776584) (lf 7449944167) (lf 7449944167)) (node (lf 3326229) (lf 936856485370658884) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 6789149506826970382372) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1144037461594194016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7181279307) (lf 9150593959243499175976) (lf 7181279307) (lf 7181279307)) (node (lf 108807751488355205487820872) (lf 1098966279136378888) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 92919001391241) (lf 3178857) (lf 8707746001783609655338) (lf 92919001391241)) (node (lf 7315218445) (lf 136349106503744) (lf 7315218445) (lf 7315218445)) (node (lf 114912858284177) (lf 1080987063388209216) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175194347) (lf 1098966279404814348) (lf 16175194347) (lf 16175194347))) (node (node (lf 114910844559497) (lf 123158389719136) (lf 114910844559497) (lf 114910844559497)) (node (lf 93696104730989123407855638) (lf 9150404799263056248856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 122606285029384) (lf 8120901657) (lf 8120901657)) (node (lf 8523817079) (lf 1062937482520002574) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969822186296669536392) (lf 918841538581725238) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926223028280) (lf 116558836269086) (lf 175926223028280) (lf 175926223028280)) (node (lf 9445746397715736690848) (lf 1004403883113906214) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 9445881521099733975230) (lf 1044926383753330726) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 7674638258362913259556) (lf 2483134469)) (node (lf 26940786663433) (lf 819738704729260056) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947140) (lf 1144014369366474806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835670185) (lf 1153014972222357512) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624254603) (lf 3178869) (lf 7674728336952530599984) (lf 13624254603)) (node (lf 11476983951) (lf 112159850725452) (lf 11476983951) (lf 11476983951)) (node (lf 8855446076609906966672) (lf 116561655332936) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129722695761) (lf 6789149493632830849036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 151734215417874) (lf 927848735823216664) (lf 151734215417874) (lf 151734215417874)) (node (lf 1515577) (lf 9371846792941266337816) (lf 1515577) (lf 1515577)) (node (lf 1007691) (lf 1004417075508805644) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466164312) (lf 8707655914397899292686) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1319061) (lf 113262784528448) (lf 1319061) (lf 1319061)) (node (lf 112713432342661) (lf 9150503881753393463326) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 140752455073840) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 828759099197292592) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3375437) (lf 8781713118765142343716) (lf 1105927)) (node (lf 101716168335525) (lf 927828394321231902) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898083468) (lf 9150593966940080570422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 9002947931467330224136) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789794827) (lf 3391869) (lf 8707908139066776682552) (lf 43432789794827)) (node (lf 7583834161) (lf 131951060025456) (lf 7583834161) (lf 7583834161)) (node (lf 729171) (lf 9150666036628746534988) (lf 729171) (lf 729171)) (node (lf 141303419347153) (lf 6789194529629104635916) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1745045) (lf 878301993499017246) (lf 1745045) (lf 1745045)) (node (lf 136901614297257) (lf 8855446045267516456984) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321741) (lf 116009483894820) (lf 6510321741) (lf 6510321741)) (node (lf 9445854497302812360888) (lf 1098966279941685268) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8191210140077751713934) (lf 1008916280780783688) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259986953) (lf 9371954882630858309662) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 140753326932051) (lf 6778560549) (lf 6778560549)) (node (lf 3195149) (lf 855785095008075832) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205143286557491204) (lf 3359067) (lf 8781695105466144456742) (lf 9740205143286557491204)) (node (lf 128104984289417) (lf 1144006673993547816) (lf 128104984289417) (lf 128104984289417)) (node (lf 53331750412361) (lf 927853678659469376) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080994218402152652) (lf 6272559594774731063308) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671480967) (lf 83572547936280) (lf 8781713156148537688168) (lf 10671480967)) (node (lf 2007219) (lf 6715371531134182948888) (lf 2007219) (lf 2007219)) (node (lf 1728711) (lf 1117024663211278448) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 1153025967607234572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 89620801880094) (lf 12282159239) (lf 12282159239)) (node (lf 8523358271) (lf 8264898036627138740254) (lf 8523358271) (lf 8523358271)) (node (lf 1826975) (lf 17181597856) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675347548) (lf 801730904363253796) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1351843) (lf 1117005970372755534) (lf 1351843) (lf 1351843)) (node (lf 114912455598217) (lf 1008898681950699560) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 7674485120582419595272) (lf 7449927719) (lf 7449927719)) (node (lf 3522841) (lf 140750643003460) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597575) (lf 3309875) (lf 8781397866791225835556) (lf 1597575)) (node (lf 100616656707719) (lf 131952335093872) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772262603) (lf 1080956277868068904) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487591464) (lf 7674584199774221926408) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 6198790635083801870468) (lf 3309929) (lf 8781713122063677227050) (lf 6198790635083801870468)) (node (lf 7315169293) (lf 927851484065415240) (lf 7315169293) (lf 7315169293)) (node (lf 123709085556937) (lf 1117024657037197376) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735759) (lf 6493992581253686394892) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674638256168252850316) (lf 136352529252472) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802505339063) (lf 927825091357048856) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564368537) (lf 1004417075240370184) (lf 14564368537) (lf 14564368537)) (node (lf 8523800679) (lf 6493992582353198022670) (lf 8523800679) (lf 8523800679))) (node (node (lf 253979) (lf 1008913531129298998) (lf 253979) (lf 253979)) (node (lf 1597507) (lf 86869740617758) (lf 1597507) (lf 1597507)) (node (lf 843843) (lf 1004399485335765034) (lf 843843) (lf 843843)) (node (lf 141304358969585) (lf 140748629737510) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 1153018272636338212) (lf 4630814725)) (node (lf 57727112241161) (lf 927825095786348568) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 8265060179407863906358) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150634525732254580904) (lf 8707655911099364409352) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624500363) (lf 3342709) (lf 8781587024572645507120) (lf 13624500363)) (node (lf 16040583335) (lf 113259362353230) (lf 16040583335) (lf 16040583335)) (node (lf 679955) (lf 1117002667073142856) (lf 679955) (lf 679955)) (node (lf 111225344864161882050265136) (lf 8781397853597086302220) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10268876947) (lf 1080947480969371672) (lf 10268876947) (lf 10268876947)) (node (lf 31339772715033) (lf 9150503878454858579992) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 140752454778892) (lf 1810635) (lf 1810635)) (node (lf 13872496542763149099064) (lf 8707908115977032499214) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1810573) (lf 123156241842240) (lf 1810573) (lf 1810573)) (node (lf 125907840311429) (lf 8265069173412979130398) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990819) (lf 1004410481391730744) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 1044931881311469616) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 6789194543922755797030) (lf 2617368583)) (node (lf 97318121824393) (lf 1116979578671136798) (lf 97318121824393) (lf 97318121824393)) (node (lf 100949364644900102929432590) (lf 1080963974449463350) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 5460875833932270125068) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1216014782356905990) (lf 3506557) (lf 8781587032269226901566) (lf 1216014782356905990)) (node (lf 16174686353) (lf 139647641436284) (lf 16174686353) (lf 16174686353)) (node (lf 974931) (lf 9372062994310682837068) (lf 974931) (lf 974931)) (node (lf 141303419314353) (lf 8707655913298387664908) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3691192343) (lf 900827138461597726) (lf 3691192343) (lf 3691192343)) (node (lf 16711622809) (lf 9150666008041444212760) (lf 16711622809) (lf 16711622809)) (node (lf 15101305037) (lf 122606956314666) (lf 15101305037) (lf 15101305037)) (node (lf 9445854496202495295672) (lf 6494019607249497178132) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 88521357598865) (lf 1144024269602144328) (lf 88521357598865) (lf 88521357598865)) (node (lf 57729796874249) (lf 1116979577328959518) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 5239505895649074839560) (lf 15638241445) (lf 15638241445)) (node (lf 3244303) (lf 1062950677867495480) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205152083657170948) (lf 3375457) (lf 7010555475006696325162) (lf 9740205152083657170948)) (node (lf 8560081976655523119240) (lf 116560447537206) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62127843418185) (lf 1117004865827602496) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957302001868) (lf 8707529812508821061644) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 97316511015053) (lf 100065222246435) (lf 97316511015053) (lf 97316511015053)) (node (lf 1515669) (lf 7600815246673852039192) (lf 1515669) (lf 1515669)) (node (lf 2023647) (lf 1144050659022061688) (lf 2023647) (lf 2023647)) (node (lf 13724936103172250681444) (lf 8707800028486463782924) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10330428896601853558792) (lf 92369916002344) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228309023) (lf 9371702681051725103134) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 792723699941113892) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902398014) (lf 936838893184614436) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351717) (lf 123159530987616) (lf 1351717) (lf 1351717)) (node (lf 128107668971721) (lf 1144006672785080360) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 738678308946083848) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 140751448309840) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 1099008062188847212) (lf 155653)) (node (lf 15369314469) (lf 139652205404286) (lf 15369314469) (lf 15369314469)) (node (lf 7969930299079227113608) (lf 918826691282436136) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 828750301493657608) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370119) (lf 3514795) (lf 8781442906086034505770) (lf 110511187370119)) (node (lf 876587) (lf 1144014370574942262) (lf 876587) (lf 876587)) (node (lf 12396716473473078771784) (lf 1117005965339246656) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 69826438324303) (lf 792721504743063564) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114910844559503) (lf 13087408192) (lf 114910844559503) (lf 114910844559503)) (node (lf 2007189) (lf 9371702677753190219800) (lf 2007189) (lf 2007189)) (node (lf 9076798002143725928598) (lf 1117015861212676192) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662549) (lf 720657313769357326) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715094462601) (lf 1008913530189774888) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325175) (lf 8264961087021922041886) (lf 17114325175) (lf 17114325175)) (node (lf 123709622460577) (lf 1004410480049553444) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304358985919) (lf 140748495519780) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 7010528450110397169700) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 136352529088632) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 918834384642506806) (lf 1679437) (lf 1679437)) (node (lf 136905372803301) (lf 7674593206973476683784) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7379454317793767399556) (lf 3244399) (lf 8707691961886615994416) (lf 7379454317793767399556)) (node (lf 12819243175) (lf 109960827469896) (lf 12819243175) (lf 12819243175)) (node (lf 132506252353737) (lf 139646433460288) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718415) (lf 7674584201973245181964) (lf 17114718415) (lf 17114718415))) (node (node (lf 3422724115) (lf 878288798956634136) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 83571205734424) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564270233) (lf 1004396184787566604) (lf 14564270233) (lf 14564270233)) (node (lf 17114783987) (lf 8560036925811680657422) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579283) (lf 107214598537270) (lf 10671579283) (lf 10671579283)) (node (lf 1663171) (lf 8855337962174994251806) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 950367285326413872) (lf 1990885) (lf 1990885)) (node (lf 141304291852512) (lf 936842191719497770) (lf 141304291852512) (lf 141304291852512)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 7674701308757696561188) (lf 10000375941)) (node (lf 57728185999397) (lf 83572548403224) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960629957) (lf 927841587118587958) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742763) (lf 1153022668803866632) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787531) (lf 3449251) (lf 1153025970157371442) (lf 112709673787531)) (node (lf 1071953479747289230) (lf 14228258940) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 134704738771141) (lf 1117009269511618636) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363561) (lf 7010528436916257636364) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1253525) (lf 83571205759000) (lf 1253525) (lf 1253525)) (node (lf 66524816023577) (lf 9150512885654113337368) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826971) (lf 1004407180038225934) (lf 1826971) (lf 1826971)) (node (lf 141303956283625) (lf 792721505279934484) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10551960982613777399822) (lf 136350381572160) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172895966150788) (lf 1080980469405581342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 140752455139384) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 828760198708920370) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3211601) (lf 8560118003799113007142) (lf 13355786375)) (node (lf 97318121808009) (lf 918826692624613416) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092566125297806) (lf 918844280247222336) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194637) (lf 7231763265011608305676) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956871) (lf 3441023) (lf 8707800059272789360708) (lf 9731956871)) (node (lf 11289920813158002606098) (lf 7526983234382605828120) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 974871) (lf 1117005965608026190) (lf 974871) (lf 974871)) (node (lf 8892402629997261095088) (lf 1153019370537369612) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671562903) (lf 116561320067102) (lf 10671562903) (lf 10671562903)) (node (lf 1414197357364789290) (lf 1143997876692549656) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 794719) (lf 122607895838776) (lf 794719) (lf 794719)) (node (lf 17114816755) (lf 8707691946493453205524) (lf 17114816755) (lf 17114816755))) (node (node (lf 15100813457) (lf 1008918479804039244) (lf 15100813457) (lf 15100813457)) (node (lf 99135754527527676485861384) (lf 954863187835404328) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 6493884492663606050824) (lf 16443547813) (lf 16443547813)) (node (lf 3227925) (lf 1062953976402378814) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 140753864228980) (lf 1106053)) (node (lf 10846928731713944436742) (lf 1117015865977405536) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8560262142083443753096) (lf 116559507849256) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642281) (lf 1044923083607834632) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110510650499205) (lf 3228003) (lf 8707691958588081111082) (lf 110510650499205)) (node (lf 7315267627) (lf 14228258880) (lf 7315267627) (lf 7315267627)) (node (lf 114912858316945) (lf 136353669906496) (lf 114912858316945) (lf 114912858316945)) (node (lf 13503584177088541540430) (lf 936836692819181580) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 114910844559501) (lf 113262785069134) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339772796967) (lf 954863186761662488) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 9372063014101892137072) (lf 6510288921) (lf 6510288921)) (node (lf 1117027414004498644) (lf 765699907113009166) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 6789122479188201341064) (lf 100066497396790) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356228145) (lf 9371765731446508404766) (lf 35738356228145) (lf 35738356228145)) (node (lf 8302034753247350751392) (lf 140752454975524) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 140204578889919) (lf 828753601639153702) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 1153014974101405732) (lf 2483101701)) (node (lf 22542605918217) (lf 139651063988348) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 1080963973643763766) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 6494019600652427411464) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9597722763) (lf 3457393) (lf 8707718983484380266544) (lf 9597722763)) (node (lf 16040583345) (lf 1008918476381487180) (lf 16040583345) (lf 16040583345)) (node (lf 8855446076609906966728) (lf 9371873840927309676616) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946257) (lf 1153011673955860492) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 107212584779800) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 954873082366459928) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 950363984375562252) (lf 1007709) (lf 1007709)) (node (lf 9372063017957968363702) (lf 6789194530728616263694) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269909) (lf 112161125400640) (lf 1269909) (lf 1269909)) (node (lf 11953940561512599404548) (lf 954875281792401438) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990887) (lf 1062972119417978928) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 1098971778305130538) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3490121) (lf 8707800041680603316260) (lf 13221666949)) (node (lf 57727649128457) (lf 86871082795038) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707800064226900869260) (lf 116560447373366) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 8560226073697495678984) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758472325) (lf 3187075) (lf 8707718987882426777656) (lf 13758472325)) (node (lf 1450033) (lf 123154967003232) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 9150593979034708475980) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507191877809) (lf 8781415867995595816972) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295441557) (lf 756694358199435294) (lf 14295441557) (lf 14295441557)) (node (lf 12416639129) (lf 1117009266021957656) (lf 12416639129) (lf 12416639129)) (node (lf 1663131) (lf 122606285127700) (lf 1663131) (lf 1663131)) (node (lf 141303956054201) (lf 936836693356052500) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8191210140627843104918) (lf 139651063988288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503843527) (lf 8855446048566051340318) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 1062972121565462608) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 1062947379332612146) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3424599) (lf 8560226090190170095654) (lf 1122313)) (node (lf 128104447385737) (lf 1080956279210246184) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523156041) (lf 1117002666804314176) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824881924623630630988) (lf 720657313635139596) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13892722831) (lf 107212987195422) (lf 1153049061915164752) (lf 13892722831)) (node (lf 1515699) (lf 9150296712871999160344) (lf 1515699) (lf 1515699)) (node (lf 1777863) (lf 1117015867118256224) (lf 1777863) (lf 1777863)) (node (lf 16846332147) (lf 8781478918390379118604) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 1080971123556745246) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 7527028273677414498334) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 129756533358700) (lf 1843423) (lf 1843423)) (node (lf 1711436586065756268) (lf 747687708834709540) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 319523) (lf 1144026468625399884) (lf 319523) (lf 319523)) (node (lf 114912455614601) (lf 900812289283194920) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 8781280757807751200776) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 1044942876427747396) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 7674593222366639472676) (lf 1138823)) (node (lf 10847144912192639614982) (lf 1144037463741677664) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167996939) (lf 1008898683830009896) (lf 5167996939) (lf 5167996939)) (node (lf 108807751488355205487820840) (lf 140748226887688) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 110511187435657) (lf 3211625) (lf 8560226092389193351210) (lf 110511187435657)) (node (lf 3288637453) (lf 9664692288) (lf 3288637453) (lf 3288637453)) (node (lf 132506252353743) (lf 1117015860944044096) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735783) (lf 140748226920460) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6493974569610265067656) (lf 131952335257712) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 93696104730989123407757334) (lf 819738703387082776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272277) (lf 792708306778325000) (lf 15101272277) (lf 15101272277)) (node (lf 8121147495) (lf 1098966279539032078) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969822190145161576584) (lf 927848737836482614) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 175926223028272) (lf 1008893184392560670) (lf 175926223028272) (lf 175926223028272)) (node (lf 843877) (lf 1004407181648838694) (lf 843877) (lf 843877)) (node (lf 9445881521099197104318) (lf 1062940782262845478) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 8560081973902582349860) (lf 4630618117)) (node (lf 57727649128487) (lf 83572547911704) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114947084) (lf 954873084379725878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063176) (lf 7010555456314998652936) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403045515) (lf 3195253) (lf 8707746005082144538672) (lf 10403045515)) (node (lf 12819193999) (lf 1144026465202847820) (lf 12819193999) (lf 12819193999)) (node (lf 8855446076609906933904) (lf 9371954905720602493000) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722695729) (lf 7231871351402665394188) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1243006692703223812) (lf 116561320017944) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35737953558569) (lf 954875281389748248) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007643) (lf 1044957718492545036) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466164280) (lf 8707691943194918322190) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1319053) (lf 14228414528) (lf 1319053) (lf 1319053)) (node (lf 117111478853765) (lf 918821193724297246) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 140752455090226) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 855780696961564720) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3391821) (lf 1153051257985663012) (lf 1006706695)) (node (lf 92919941079177) (lf 116558836924446) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028331806735) (lf 1008906380411404342) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 1153035862943596552) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789794823) (lf 3416479) (lf 1153049060304551992) (lf 43432789794823)) (node (lf 62126769446953) (lf 1144046256412147824) (lf 62126769446953) (lf 62126769446953)) (node (lf 974937) (lf 1080976069077368908) (lf 974937) (lf 974937)) (node (lf 141303419347121) (lf 7010555458514021908492) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14295408773) (lf 89620801388574) (lf 14295408773) (lf 14295408773)) (node (lf 136901614297241) (lf 9150593950447406153752) (lf 136901614297241) (lf 136901614297241)) (node (lf 8389402717) (lf 122606553661476) (lf 8389402717) (lf 8389402717)) (node (lf 9445854497302812229816) (lf 140748226986004) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805829785) (lf 1080973874818842696) (lf 10805829785) (lf 10805829785)) (node (lf 57729796874309) (lf 9150666011339979096094) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 140753327874156) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 882806692772347960) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152082650513412) (lf 3391835) (lf 8781713119864653971494) (lf 9740205152082650513412)) (node (lf 128105521160329) (lf 100065222328374) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843434569) (lf 116561923375168) (lf 62127843434569) (lf 62127843434569)) (node (lf 131957302051044) (lf 6493920523659648335884) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13892837519) (lf 107212585435160) (lf 13892837519) (lf 13892837519)) (node (lf 12013838485) (lf 756688304577249304) (lf 12013838485) (lf 12013838485)) (node (lf 2023635) (lf 131955623428208) (lf 2023635) (lf 2023635)) (node (lf 2007157) (lf 8707745985290935238668) (lf 2007157) (lf 2007157))) (node (node (lf 6715326495144419672198) (lf 107212987924510) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356211743) (lf 8855193846986918133790) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 17181696160) (lf 1843297) (lf 1843297)) (node (lf 1711436585663037532) (lf 828752502127525924) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1368227) (lf 113262784905294) (lf 1368227) (lf 1368227)) (node (lf 128107668906181) (lf 1080956277062369320) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 8707502788712033533960) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 1044949473497514064) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3326259) (lf 1153012775078117412) (lf 1204363)) (node (lf 127005875314855) (lf 131954482577520) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980235) (lf 1116985074887098408) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 8560027915313891016712) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7379382255801213173892) (lf 3342697) (lf 8707664940288851722288) (lf 7379382255801213173892)) (node (lf 11879669927) (lf 116561655496776) (lf 11879669927) (lf 11879669927)) (node (lf 114912724066449) (lf 131949717749824) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114734831) (lf 6567779557548658819084) (lf 17114734831) (lf 17114734831))) (node (node (lf 7674638256168252850312) (lf 10939924604) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101717107859607) (lf 116558433615896) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 140752454746120) (lf 15101272265) (lf 15101272265)) (node (lf 8523800631) (lf 7010501416418004992014) (lf 8523800631) (lf 8523800631))) (node (node (lf 221203) (lf 1080963977066709046) (lf 221203) (lf 221203)) (node (lf 565315) (lf 1144001175226941470) (lf 565315) (lf 565315)) (node (lf 843811) (lf 1004407181917274154) (lf 843811) (lf 843811)) (node (lf 141304358969569) (lf 792727003643379754) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 8707664933691781955620) (lf 9463472261)) (node (lf 31339370061861) (lf 116558434271256) (lf 31339370061861) (lf 31339370061861)) (node (lf 130306155323589) (lf 9150503894947532996662) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579047833768) (lf 8781442887394336833544) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 8707908134668730171440) (lf 7453250302387237781643)) (node (lf 16040386703) (lf 1144027564714475598) (lf 16040386703) (lf 16040386703)) (node (lf 1745107) (lf 1144024264971616328) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510795824) (lf 1153012773467504652) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876947) (lf 1080971123154092056) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136297) (lf 918817895189413912) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056413) (lf 122606285078542) (lf 2056413) (lf 2056413)) (node (lf 136905775554793) (lf 8781713106670514438158) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 990879889287708812) (lf 123151745310784) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8412670172896167502018) (lf 8855364983772758523934) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 936849883133509688) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 1062946279820984368) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3408207) (lf 7674638259462424887334) (lf 4764852231)) (node (lf 128104984289447) (lf 86871083286558) (lf 128104984289447) (lf 128104984289447)) (node (lf 131405666967755) (lf 9372026953419035902006) (lf 131405666967755) (lf 131405666967755)) (node (lf 1941613) (lf 6051171644292049518604) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 3539325) (lf 8781713133058793504830) (lf 87420906365067)) (node (lf 132503030800529) (lf 6198817661073102192664) (lf 132503030800529) (lf 132503030800529)) (node (lf 679959) (lf 1144026463994871884) (lf 679959) (lf 679959)) (node (lf 132506789224625) (lf 8781442889593360089100) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080563219) (lf 918841536971112478) (lf 2080563219) (lf 2080563219)) (node (lf 136901614182553) (lf 1080947481775046680) (lf 136901614182553) (lf 136901614182553)) (node (lf 1843421) (lf 116010289201200) (lf 1843421) (lf 1843421)) (node (lf 2056315) (lf 8707628896098669903892) (lf 2056315) (lf 2056315))) (node (node (lf 123705863954585) (lf 116561923375139) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135754527527676485877828) (lf 9372062969021915398174) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 720652915320127496) (lf 16443613413) (lf 16443613413)) (node (lf 3293455) (lf 1071957877122252856) (lf 3293455) (lf 3293455)))) (node (node (node (lf 84122371432583) (lf 3408225) (lf 7231916403891613597738) (lf 84122371432583)) (node (lf 8560118005452542083208) (lf 1008906381753581622) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 62128917192781) (lf 112158508154944) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 100065222352950) (lf 114908697059469) (lf 114908697059469)) (node (lf 2007225) (lf 954855490180153368) (lf 2007225) (lf 2007225)) (node (lf 1826967) (lf 139652204839036) (lf 1826967) (lf 1826967)) (node (lf 1675405039932162148) (lf 8781587004781436207116) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10330573011789929414664) (lf 107213658521640) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523341879) (lf 819741997895434270) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 950356289404665892) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544365527102) (lf 1044925284241702948) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2751766533) (lf 131955624009840) (lf 2751766533) (lf 2751766533)) (node (lf 119311039013001) (lf 7527172394363048755240) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 747685508200841224) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 1062977066146562152) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548869) (lf 3326245) (lf 140753327358060) (lf 548869)) (node (lf 15369281669) (lf 1080987066810892384) (lf 15369281669) (lf 15369281669)) (node (lf 8560226109437932765320) (lf 1008922876038610984) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642341) (lf 855771899257929736) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 110512261111943) (lf 3539297) (lf 1153018273038991402) (lf 110512261111943)) (node (lf 128654337392778) (lf 109960827043904) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912858317001) (lf 113258019799104) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503584177088541573222) (lf 801728703997820940) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 97316510998665) (lf 109964250185800) (lf 97316510998665) (lf 97316510998665)) (node (lf 1098979476094877844) (lf 819738699360550936) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1777753) (lf 9372063005305799114848) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 8707529813608332689422) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715094446217) (lf 1080971124227833896) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200551833759) (lf 8855256897381701435422) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345441441) (lf 936838888017231908) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304358953199) (lf 765703206855852070) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1089541) (lf 3277113) (lf 7674611236765148987428) (lf 1089541)) (node (lf 1384489) (lf 1144050655733727352) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 927841584031465526) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388489) (lf 8560036922513145774088) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1138699) (lf 3285391) (lf 8781478938181588418608) (lf 1138699)) (node (lf 11879637135) (lf 1144024266179592264) (lf 11879637135) (lf 11879637135)) (node (lf 123709085524113) (lf 954875284610973768) (lf 123709085524113) (lf 123709085524113)) (node (lf 9372026984762366017742) (lf 8560027917512914272268) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1812127763) (lf 878294296514854936) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 1143997876692058136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711884953) (lf 950356287794053132) (lf 16711884953) (lf 16711884953)) (node (lf 16577880247) (lf 8707610878401625505806) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579275) (lf 1144021519950659638) (lf 10671579275) (lf 10671579275)) (node (lf 1613893) (lf 9150485867354883948574) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1004410480854859824) (lf 1876163) (lf 1876163)) (node (lf 141304291786976) (lf 1044928582776586282) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 8707718976887310499876) (lf 11074117765)) (node (lf 57727112224777) (lf 1143997877900525592) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 1008922876978135094) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960491) (lf 7674701293364533772296) (lf 7449960491) (lf 7449960491))) (node (node (lf 13758472331) (lf 3473785) (lf 8707800049377184710706) (lf 13758472331)) (node (lf 1071961176731369614) (lf 139652204986494) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 134704470204565) (lf 116561923768396) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 7231889365801174908940) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295441557) (lf 107212585271320) (lf 14295441557) (lf 14295441557)) (node (lf 66524279021593) (lf 927825094444171288) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056403) (lf 1062972117136277518) (lf 2056403) (lf 2056403)) (node (lf 141303956283577) (lf 801728704534691860) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10551960982613777367054) (lf 136352529055808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302198343) (lf 1117009266424610846) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 1062972120357503038) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 882803394237464626) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 8707691956389057855526) (lf 11208351879)) (node (lf 128104984289445) (lf 927833891879370792) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092566125265038) (lf 116561654906944) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389501029) (lf 8559928838321111941132) (lf 8389501029) (lf 8389501029))) (node (node (lf 113809185431687) (lf 3473791) (lf 8781713136357328388164) (lf 113809185431687)) (node (lf 12282388627) (lf 954849992621932568) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038938879508502) (lf 9372062995410194464846) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464107209818288) (lf 7674674273965792755724) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268893319) (lf 1008895937332641822) (lf 10268893319) (lf 10268893319)) (node (lf 1414197357364789274) (lf 6715371534432717832222) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 778319) (lf 122608298491966) (lf 778319) (lf 778319)) (node (lf 17114816747) (lf 1153025968144105492) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863905425) (lf 1080976073842098252) (lf 123705863905425) (lf 123705863905425)) (node (lf 128106595147973) (lf 8264961092519480180776) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 6789032397843495747592) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 1071961175657136190) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 6272640672762163413028) (lf 1138821)) (node (lf 10847144912192706764834) (lf 123156242071648) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1663051) (lf 1144030864859971624) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 1062937482117349384) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92919001325701) (lf 3309923) (lf 1153022671085568042) (lf 92919001325701)) (node (lf 2885984269) (lf 123154966773824) (lf 2885984269) (lf 2885984269)) (node (lf 123709085573321) (lf 14228095040) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735787) (lf 1044923083876270092) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 97317584773257) (lf 14228414608) (lf 97317584773257) (lf 97317584773257)) (node (lf 34638441930791) (lf 8264961083723387158552) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901705) (lf 1144046255204171888) (lf 8120901705) (lf 8120901705)) (node (lf 2023543) (lf 792721504877281294) (lf 2023543) (lf 2023543))) (node (node (lf 7969714099905612644488) (lf 107214598045750) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1441187619047669808) (lf 900806791725056030) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9445746397716005191840) (lf 792724799452741670) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 140204578824383) (lf 882796797167697958) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 6789194542823244169252) (lf 4630585349)) (node (lf 57727112241189) (lf 711652313672171544) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162573) (lf 1116992771199598646) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803241) (lf 7674611221371986198536) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403029131) (lf 3482023) (lf 8781505959779352690736) (lf 10403029131)) (node (lf 16040468623) (lf 1080976070419546188) (lf 16040468623) (lf 16040468623)) (node (lf 8265082710607389065360) (lf 1008922878186094664) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856946225) (lf 6272640659568023879692) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1243006692703223812) (lf 900827138058944536) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653869361651826838) (lf 9150485864056349065240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761883) (lf 1004407179904008204) (lf 761883) (lf 761883)) (node (lf 2039929) (lf 7231916388498450808846) (lf 2039929) (lf 2039929))) (node (node (lf 1269901) (lf 112163272884288) (lf 1269901) (lf 1269901)) (node (lf 117111747322053) (lf 8265060166213724373022) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 1099000916437008432) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 140748898172970) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3539273) (lf 8707908128071660404772) (lf 13221798021)) (node (lf 57728185999369) (lf 900806796556959774) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132620) (lf 1144030865799495734) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 8707800026287440527368) (lf 15906726059) (lf 15906726059))) (node (node (lf 918813498284261508) (lf 3219847) (lf 1153025970560024632) (lf 918813498284261508)) (node (lf 4362477609) (lf 1144037460319125600) (lf 4362477609) (lf 4362477609)) (node (lf 9002984002601856041108) (lf 1008918475039309900) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347177) (lf 1153014972490792972) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220741) (lf 878294296917508126) (lf 1220741) (lf 1220741)) (node (lf 16711622839) (lf 116558434107416) (lf 16711622839) (lf 16711622839)) (node (lf 2056347) (lf 1004399483859370004) (lf 2056347) (lf 2056347)) (node (lf 136904835801273) (lf 1044923084413141012) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8191210140627843104910) (lf 918844288233209928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893165191) (lf 9150593953745941037086) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 1062977062656868435) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 1098976176351641650) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40134926082057) (lf 3490135) (lf 8707800042780114944038) (lf 40134926082057)) (node (lf 101716705222793) (lf 1116985076229275688) (lf 101716705222793) (lf 101716705222793)) (node (lf 53331750412365) (lf 109959484866624) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873101) (lf 6051198665889813790732) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10671480971) (lf 83572547674136) (lf 8781713142954398154832) (lf 10671480971)) (node (lf 1466533) (lf 711652312329994264) (lf 1466533) (lf 1466533)) (node (lf 2023641) (lf 123159530405984) (lf 2023641) (lf 2023641)) (node (lf 16577880243) (lf 1153022669072302092) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 1116982328389730334) (lf 10671546503) (lf 10671546503)) (node (lf 4362592311) (lf 7600815249972386922526) (lf 4362592311) (lf 4362592311)) (node (lf 1827023) (lf 129757338665068) (lf 1827023) (lf 1827023)) (node (lf 1711436586065756252) (lf 765702107344224292) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 352291) (lf 116562058567758) (lf 352291) (lf 352291)) (node (lf 128106595147913) (lf 918826688061112360) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986864231) (lf 720654014831771656) (lf 7986864231) (lf 7986864231)) (node (lf 3424537) (lf 1062957274937262148) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3195187) (lf 8560036937906308562980) (lf 1204359)) (node (lf 12282306727) (lf 1117024659922944112) (lf 12282306727) (lf 12282306727)) (node (lf 99740291179273090748661770) (lf 9371954888128416448552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807456308923179341512744) (lf 6125057697579801018376) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261177481) (lf 3228009) (lf 8707800044979138199594) (lf 110512261177481)) (node (lf 7315267621) (lf 139647641436224) (lf 7315267621) (lf 7315267621)) (node (lf 123709085573265) (lf 123153624596544) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192058063) (lf 6125057699778824273932) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7674566190327676371080) (lf 131954482741360) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101717107957927) (lf 900803493190172696) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368585) (lf 1004407179635572744) (lf 14564368585) (lf 14564368585)) (node (lf 8121147447) (lf 6125057700878335901710) (lf 8121147447) (lf 8121147447))) (node (node (lf 7969822190145161560200) (lf 116561320263734) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1441187619047669808) (lf 1080950779504230430) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876647) (lf 140752454991910) (lf 876647) (lf 876647)) (node (lf 9445881518900173848766) (lf 1071947981517602854) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 8707655926492527198244) (lf 2483200005)) (node (lf 31338833174537) (lf 900803498022076440) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724082829) (lf 900819989354315830) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063144) (lf 7674638242969750470664) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476787339) (lf 3277173) (lf 8781532981377116962864) (lf 11476787339)) (node (lf 16040419471) (lf 116562058149966) (lf 16040419471) (lf 16040419471)) (node (lf 8855446076609772716176) (lf 9150666034429723279432) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722499121) (lf 7674593209172499939340) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 151734014066692) (lf 1008895936929988632) (lf 151734014066692) (lf 151734014066692)) (node (lf 35737953558553) (lf 8265060162915189489688) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 1062972117002059788) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466033208) (lf 8707745986390446866446) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1810593) (lf 14228676672) (lf 1810593) (lf 1810593)) (node (lf 125908377247941) (lf 9371864810638310735902) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 950363987328352312) (lf 1925283) (lf 1925283)) (node (lf 3252619) (lf 882802294725836848) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 6494019617145101828134) (lf 2617319431)) (node (lf 128104447402149) (lf 1008893187614048286) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465414) (lf 9371954895824997842998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250155) (lf 8781695088973470040072) (lf 16846250155) (lf 16846250155))) (node (node (lf 1216014781350232070) (lf 3441021) (lf 8781713129760258621496) (lf 1216014781350232070)) (node (lf 11879653521) (lf 136349106536568) (lf 11879653521) (lf 11879653521)) (node (lf 729111) (lf 9372026965513663807564) (lf 729111) (lf 729111)) (node (lf 132507057660081) (lf 7231916387398939181068) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 107212987432990) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 1008889887736987672) (lf 12416524441) (lf 12416524441)) (node (lf 8389369933) (lf 122606687879206) (lf 8389369933) (lf 8389369933)) (node (lf 9187586568371679461560) (lf 7231862348601457147924) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805829777) (lf 1117002671837872200) (lf 10805829777) (lf 10805829777)) (node (lf 44535120437257) (lf 1080950780309930014) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 140753462091886) (lf 16443580645) (lf 16443580645)) (node (lf 3162383) (lf 936849888300892216) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605869319544422404) (lf 3490139) (lf 6567833617236861780010) (lf 79791760605869319544422404)) (node (lf 6789194545579406164104) (lf 918834389206007862) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 62128917192783) (lf 1008918473160097856) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957302051020) (lf 7231790286609372577804) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 7600770206283894702214) (lf 107212988088350) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443138213) (lf 7379454317788934766616) (lf 16443138213) (lf 16443138213)) (node (lf 1728663) (lf 1144046260975550576) (lf 1728663) (lf 1728663)) (node (lf 68727597867123) (lf 8781532961585907662860) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1253401) (lf 1144003926154002462) (lf 1253401) (lf 1253401)) (node (lf 69823350956087) (lf 9150341752166807830558) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 1004393987374891044) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089087) (lf 855774099891798052) (lf 2089087) (lf 2089087))) (node (node (lf 1400995) (lf 1144027568137027662) (lf 1400995) (lf 1400995)) (node (lf 119310502109321) (lf 1116985074618204200) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 720657313366704136) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 1062963872007028816) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 6494019616045590200356) (lf 1335435)) (node (lf 12282290311) (lf 1144046257687216240) (lf 12282290311) (lf 12282290311)) (node (lf 15772278987) (lf 9372062974519473537064) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 8781388844198808289288) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7379454313395251101828) (lf 3195245) (lf 7010591507102250238000) (lf 7379454313395251101828)) (node (lf 12819243179) (lf 1008916277358231624) (lf 12819243179) (lf 12819243179)) (node (lf 132506252353741) (lf 1144046255204073536) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194319) (lf 6789140486433576091660) (lf 16175194319) (lf 16175194319))) (node (node (lf 7674638256168252833928) (lf 13087408252) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669479) (lf 1008889885857677336) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 1004380791624548364) (lf 16711950553) (lf 16711950553)) (node (lf 17114800375) (lf 8560027918612425900046) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302683) (lf 1080971125167358006) (lf 1302683) (lf 1302683)) (node (lf 614467) (lf 7600959365160463040542) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 140752455024682) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358904033) (lf 801734202898137130) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 8560118002699601379364) (lf 10000343173)) (node (lf 26940786647049) (lf 1008889889079164952) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724033677) (lf 918834387863830582) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052578913616040) (lf 1153018270757289992) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1155085) (lf 3375481) (lf 8781713125362212110384) (lf 1155085)) (node (lf 16040583311) (lf 123159530569824) (lf 16040583311) (lf 16040583311)) (node (lf 1728707) (lf 954876384391053388) (lf 1728707) (lf 1728707)) (node (lf 13577312604388730732592) (lf 6494019602851450667020) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220755) (lf 1116976278525206552) (lf 1220755) (lf 1220755)) (node (lf 66524279136281) (lf 9371864807339775852568) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810587) (lf 1004392886386851854) (lf 1810587) (lf 1810587)) (node (lf 141303956300009) (lf 738678309751390228) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1302559) (lf 123158389325888) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 9150512888952648220702) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1004417078461595704) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 1071953479075741744) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 8560081975002093977638) (lf 9597689991)) (node (lf 128105521160359) (lf 1144001176435408926) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405666967695) (lf 1116992771468492854) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501035) (lf 6124958620587021942796) (lf 8389501035) (lf 8389501035))) (node (node (lf 9731956875) (lf 3359103) (lf 1153051259730493502) (lf 9731956875)) (node (lf 131953274978448) (lf 6715326495137909162008) (lf 131953274978448) (lf 131953274978448)) (node (lf 778263) (lf 1080980472626806862) (lf 778263) (lf 778263)) (node (lf 141303419117745) (lf 9002803818478277361676) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2080563207) (lf 927831144039825438) (lf 2080563207) (lf 2080563207)) (node (lf 1116994424628641944) (lf 9372026936926361485336) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 14832804045) (lf 122607358967856) (lf 14832804045) (lf 14832804045)) (node (lf 8523849851) (lf 1153014973027663892) (lf 8523849851) (lf 8523849851))) (node (node (lf 123705863954577) (lf 116561924087884) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135164195684672269221896) (lf 1144001175227432990) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 6051162634893771505672) (lf 15906676933) (lf 15906676933)) (node (lf 3326223) (lf 1098979474886524984) (lf 3326223) (lf 3326223)))) (node (node (node (lf 92918464454791) (lf 3440993) (lf 7674638261661448142890) (lf 92918464454791)) (node (lf 8560118009301034123400) (lf 1080963975791640630) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 62128917192777) (lf 1144026463994478656) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929871) (lf 738678309214519308) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 97316511015049) (lf 107214598701110) (lf 97316511015049) (lf 97316511015049)) (node (lf 16443187365) (lf 8264898033328603856920) (lf 16443187365) (lf 16443187365)) (node (lf 2023623) (lf 9150666047623862812768) (lf 2023623) (lf 2023623)) (node (lf 1675407238955417700) (lf 8781695091172493295628) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10330573028832560988180) (lf 918841537642201128) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8523341855) (lf 7379517371482252951582) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457315920) (lf 1004399484933111844) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884494345342271550) (lf 1062939682751217700) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 6778331173) (lf 136353670520952) (lf 6778331173) (lf 6778331173)) (node (lf 128107132035209) (lf 954875282463490088) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 765699906710355976) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 1071984265401319528) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 1099009161700474990) (lf 155655)) (node (lf 1026913085091496068) (lf 1080987068958376032) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262138234951729288) (lf 1080980470076669992) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500738633) (lf 882793497022201864) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 84122371432581) (lf 3162467) (lf 8707664936990316838954) (lf 84122371432581)) (node (lf 3288686629) (lf 112159850332224) (lf 3288686629) (lf 3288686629)) (node (lf 123709085573325) (lf 123159530176576) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503521126143666995278) (lf 828750301762093068) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 114908697043081) (lf 112161125957708) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 7379517368183718068248) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 1144037459111149664) (lf 6510288969) (lf 6510288969)) (node (lf 16712114389) (lf 738678309348737038) (lf 16712114389) (lf 16712114389))) (node (node (lf 101715631349897) (lf 92369916493864) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114325151) (lf 9150404802561591132190) (lf 17114325151) (lf 17114325151)) (node (lf 141302345375905) (lf 1004417077119418404) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358953151) (lf 792724804620124198) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 872488965) (lf 3359035) (lf 8707628904894762926116) (lf 872488965)) (node (lf 26940786663461) (lf 1144050657881211000) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 116560446881846) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899593) (lf 8707610875103090622472) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1006739467) (lf 3342703) (lf 1153022671488221232) (lf 1006739467)) (node (lf 16040468647) (lf 927853683088670796) (lf 16040468647) (lf 16040468647)) (node (lf 132505178546321) (lf 8855355999663247949896) (lf 132505178546321) (lf 132505178546321)) (node (lf 1974385) (lf 8707601870102859120652) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 878301993096364056) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 7527172385566955733016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 1004399483322499084) (lf 761939) (lf 761939)) (node (lf 17114783975) (lf 6494019603950962294798) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805797005) (lf 109962102112320) (lf 10805797005) (lf 10805797005)) (node (lf 97926681079912863791333380) (lf 900806795214782494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 1004417077924724784) (lf 1876131) (lf 1876131)) (node (lf 1157564758855909600) (lf 1062942981286101034) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 13221601413) (lf 3424585) (lf 1153025969217847332) (lf 13221601413)) (node (lf 31339370061833) (lf 756691608480841758) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854109071898132676) (lf 1080980471016194102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 7674728314962298044424) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940485) (lf 3506553) (lf 8707908135768241799218) (lf 9731940485)) (node (lf 1071961176731336846) (lf 1080987065535823968) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 9003002018649834406084) (lf 1144030867275890764) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074417) (lf 7674611223571009454092) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268876933) (lf 1144003925751349272) (lf 10268876933) (lf 10268876933)) (node (lf 11511308765289750265880) (lf 1008922874964869144) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1728667) (lf 140752454795278) (lf 1728667) (lf 1728667)) (node (lf 141303956185305) (lf 828750302298963988) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 86441664369572064459407374) (lf 10939760704) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893181639) (lf 116558836760606) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 140752455188542) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 936846589766008882) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3342673) (lf 1153022670817132582) (lf 11208417415)) (node (lf 101716168319113) (lf 116559508013096) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092016033906830) (lf 1008916274136809536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315693645) (lf 8707502790911056789516) (lf 7315693645) (lf 7315693645))) (node (node (lf 10671497359) (lf 3506559) (lf 8707908152260916215888) (lf 10671497359)) (node (lf 16308953267) (lf 8264852997332330070040) (lf 16308953267) (lf 16308953267)) (node (lf 1777875) (lf 1144027563506499662) (lf 1777875) (lf 1777875)) (node (lf 9445818464106941382832) (lf 8560117989505461846028) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282175639) (lf 1008913529518686238) (lf 12282175639) (lf 12282175639)) (node (lf 1414197357364723738) (lf 756691603112132638) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1040479) (lf 114359947386960) (lf 1040479) (lf 1040479)) (node (lf 139654823035114) (lf 8707800032884510294036) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 1008894837821472912) (lf 1117004870861127756) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 110514274869385) (lf 9150404808059149271080) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 7674476113383164837896) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 140750240350270) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 6494001601647080685604) (lf 1335429)) (node (lf 10847144904496058220550) (lf 123158389555296) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 8855446054063609479208) (lf 5302231115) (lf 5302231115)) (node (lf 66527500509225) (lf 1071944681372106760) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110511187370117) (lf 3342691) (lf 8707718980185845383210) (lf 110511187370117)) (node (lf 7315218469) (lf 131951059927104) (lf 7315218469) (lf 7315218469)) (node (lf 132505178595529) (lf 139652204838976) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192090831) (lf 1062937482385784844) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 114909770817673) (lf 14228676752) (lf 114909770817673) (lf 114909770817673)) (node (lf 34638307680295) (lf 8855256894083166552088) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 1144050653250683000) (lf 5973286937) (lf 5973286937)) (node (lf 8121147507) (lf 828750301896310798) (lf 8121147507) (lf 8121147507))) (node (node (lf 7969822190145161576596) (lf 900819991971561526) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1441187619047669808) (lf 918821190502973470) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9445746397716005126304) (lf 1004399485067329574) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445881521099734106334) (lf 936839992696242214) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 7010555471708161441828) (lf 1409392645)) (node (lf 31339370061863) (lf 756688309945958424) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928551661581) (lf 100063880151094) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 8707628889501600137224) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476770955) (lf 3506545) (lf 1153025970023153712) (lf 11476770955)) (node (lf 12819194023) (lf 1117004867438575692) (lf 12819194023) (lf 12819194023)) (node (lf 8855378520966094717072) (lf 1080980472224153672) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856913457) (lf 6494001588452941152268) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1243006692703223812) (lf 918841536568459288) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653868811560468630) (lf 900803496679899160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 936825693877698572) (lf 1007699) (lf 1007699)) (node (lf 66528306077753) (lf 7674638246268285353998) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805747853) (lf 113260637044800) (lf 10805747853) (lf 10805747853)) (node (lf 125907840344261) (lf 8855355976573503766558) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 140751649767472) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 801737501433020464) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 8781695104366632828964) (lf 7231862348606289805445)) (node (lf 97318121824421) (lf 918821195066474526) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854107422429315212) (lf 8855446061760190873654) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846282987) (lf 8781587002582412951560) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171471) (lf 3375485) (lf 8707800052675719594040) (lf 1171471)) (node (lf 7583703081) (lf 1117024658647875696) (lf 7583703081) (lf 7583703081)) (node (lf 9003002017000365523092) (lf 9371954907919625748556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856689) (lf 6567833600744187363340) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295408773) (lf 819744752982736926) (lf 14295408773) (lf 14295408773)) (node (lf 101717107875993) (lf 1144030863786229784) (lf 101717107875993) (lf 101717107875993)) (node (lf 9224371956932425629850) (lf 140752454844436) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445854497302812360920) (lf 1062937482922655764) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8191210140627843072142) (lf 116561655914568) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1646665) (lf 1008893186271871006) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 1099008066416705644) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 140749435043890) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740061028098481635332) (lf 3539287) (lf 8707908129171172032550) (lf 9740061028098481635332)) (node (lf 128105521225897) (lf 92368641425448) (lf 128105521225897) (lf 128105521225897)) (node (lf 62127843434573) (lf 1144024264971190336) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 6124985642184786214924) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892706443) (lf 89620399390744) (lf 1153051260938453072) (lf 13892706443)) (node (lf 1466517) (lf 9371657641756916432920) (lf 1466517) (lf 1466517)) (node (lf 1777815) (lf 1144037464882528352) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 8707718963693170966540) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282224791) (lf 1116999920575774750) (lf 12282224791) (lf 12282224791)) (node (lf 4362592287) (lf 954855490582806558) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 17181179987) (lf 2089183) (lf 2089183)) (node (lf 1711436586065690716) (lf 792723705108496420) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 417827) (lf 1008919579315667022) (lf 417827) (lf 417827)) (node (lf 128107132035269) (lf 116559507357736) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927751) (lf 6493893499862860808200) (lf 7449927751) (lf 7449927751)) (node (lf 3490073) (lf 1098986071956291652) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335431) (lf 3277107) (lf 8707610890496253411364) (lf 1335431)) (node (lf 15503532199) (lf 1117024662070427760) (lf 15503532199) (lf 15503532199)) (node (lf 13893214411) (lf 9150666016837537234984) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 6493992579054663139336) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 110512261243017) (lf 3260777) (lf 8781695107665167712298) (lf 110512261243017)) (node (lf 7315267597) (lf 918844284810657864) (lf 7315267597) (lf 7315267597)) (node (lf 132505178595473) (lf 1144037459110920256) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194343) (lf 6272631652368769122316) (lf 16175194343) (lf 16175194343))) (node (node (lf 7674638247921714299016) (lf 136350381768824) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105015777091751) (lf 918817891968090136) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 950373879711924232) (lf 16711885013) (lf 16711885013)) (node (lf 8523800691) (lf 6272631653468280750094) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269787) (lf 1008906383028650038) (lf 1269787) (lf 1269787)) (node (lf 175926222979120) (lf 1116979577060065310) (lf 175926222979120) (lf 175926222979120)) (node (lf 942183) (lf 792726998475997226) (lf 942183) (lf 942183)) (node (lf 9408965512754617893054) (lf 1098969579281874982) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 8781442902787499622436) (lf 4630683653)) (node (lf 57728185999399) (lf 918817896531591192) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886871749) (lf 954875283403014198) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855486620552901755048) (lf 8560081958509419560968) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476885643) (lf 3309941) (lf 8707800048277673082928) (lf 11476885643)) (node (lf 12819161231) (lf 1117005966950203470) (lf 12819161231) (lf 12819161231)) (node (lf 942163) (lf 9372026963314640552008) (lf 942163) (lf 942163)) (node (lf 13577312605488510992464) (lf 8707610877302113878028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 151734215417860) (lf 1008913529116033048) (lf 151734215417860) (lf 151734215417860)) (node (lf 66524816023607) (lf 8855355973274968883224) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827037) (lf 1071979316256817164) (lf 1827037) (lf 1827037)) (node (lf 13872496543862660726840) (lf 8707800029585975410702) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1220749) (lf 123151745286179) (lf 1220749) (lf 1220749)) (node (lf 117111747289221) (lf 954876381304045598) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 1004407182856798264) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 936845490254381104) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543626759) (lf 3490125) (lf 8707628905994274553894) (lf 1543626759)) (node (lf 101716705222823) (lf 1080950781652107294) (lf 101716705222823) (lf 101716705222823)) (node (lf 100948774286038799349235726) (lf 9150666024534118629430) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 8781713103371979554824) (lf 15772246187) (lf 15772246187))) (node (node (lf 1216014782356905994) (lf 3473789) (lf 1153051259327840312) (lf 1216014782356905994)) (node (lf 16174686377) (lf 1144050654458658936) (lf 16174686377) (lf 16174686377)) (node (lf 680007) (lf 1117004866096398412) (lf 680007) (lf 680007)) (node (lf 141303419314385) (lf 7674638245168773726220) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2080579607) (lf 900809546275553310) (lf 2080579607) (lf 2080579607)) (node (lf 16711622825) (lf 9371954879332323426328) (lf 16711622825) (lf 16711622825)) (node (lf 15101305045) (lf 116009886548010) (lf 15101305045) (lf 15101305045)) (node (lf 9445854497302006923448) (lf 8707610881700160389140) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 15100813471) (lf 109964250021960) (lf 15100813471) (lf 15100813471)) (node (lf 57729259970569) (lf 9372026940224896368670) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 140753864745076) (lf 15638241477) (lf 15638241477)) (node (lf 3211535) (lf 1044936279357980728) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205152083657170950) (lf 3318163) (lf 6789194546121779052586) (lf 9740205152083657170950)) (node (lf 8560118009301034123428) (lf 927841588460765238) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 53331750395977) (lf 1080976068271767616) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307833233612) (lf 7674512144379207122956) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 79724190736521) (lf 107213659177000) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515685) (lf 7527028270378879615000) (lf 1515685) (lf 1515685)) (node (lf 1827015) (lf 136353669939320) (lf 1827015) (lf 1827015)) (node (lf 68727597867109) (lf 8560226075896518934540) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 31337759285257) (lf 1144021518340046878) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956063) (lf 756691607138664478) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 1004396186398179364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529118) (lf 882795697656070180) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1466531) (lf 123159530725472) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 92367298756648) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 7674512142180183867400) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 1098992669026058320) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597579) (lf 3408183) (lf 6567806592340562624548) (lf 1597579)) (node (lf 15503646887) (lf 1144046259834699888) (lf 15503646887) (lf 15503646887)) (node (lf 13893197963) (lf 1144006672785571880) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 1153011673687425032) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379454317793297612932) (lf 3162479) (lf 7674674293757002055728) (lf 7379454317793297612932)) (node (lf 11879669903) (lf 1080973871396290632) (lf 11879669903) (lf 11879669903)) (node (lf 123709085556881) (lf 136347764326464) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718443) (lf 7010501415318493364236) (lf 17114718443) (lf 17114718443))) (node (node (lf 1204243) (lf 139651064135806) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 1080947480969347096) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272217) (lf 122606285062156) (lf 15101272217) (lf 15101272217)) (node (lf 16712130791) (lf 8707601871202370748430) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269907) (lf 1116999922186387510) (lf 1269907) (lf 1269907)) (node (lf 1614019) (lf 954873082769113118) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1004403883784994864) (lf 1892581) (lf 1892581)) (node (lf 141303956250849) (lf 828755800662409258) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 8707691955289546227748) (lf 11074084997)) (node (lf 57727649128485) (lf 1080947483117223960) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510062301325) (lf 9371864823832450269238) (lf 121510062301325) (lf 121510062301325)) (node (lf 1925227) (lf 7674647250169005228040) (lf 1925227) (lf 1925227))) (node (node (lf 1207006482449645572) (lf 3408249) (lf 9003074054247129382960) (lf 1207006482449645572)) (node (lf 855780697633505422) (lf 131955623592048) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1990867) (lf 1008922878454530124) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 6567806579146423091212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295408787) (lf 1116999920173121560) (lf 14295408787) (lf 14295408787)) (node (lf 35737953443865) (lf 954876380901392408) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827019) (lf 1004396184921784334) (lf 1827019) (lf 1827019)) (node (lf 141303956299961) (lf 747685509006147604) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10551960965571011592206) (lf 131952334995520) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412634141899923931268) (lf 927828392979054622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1044957721445335096) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 1098975076840013872) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3490127) (lf 8707655927592038826022) (lf 10134560903)) (node (lf 128104447402121) (lf 92368640933928) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297862) (lf 9372062982216054931510) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 6272532573176966791180) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113809185431691) (lf 3383707) (lf 1153052359242137662) (lf 113809185431691)) (node (lf 1466419) (lf 711652308303462424) (lf 1466419) (lf 1466419)) (node (lf 974919) (lf 9150593980134220103758) (lf 974919) (lf 974919)) (node (lf 9445818464107210014928) (lf 1153018271025725452) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3691241495) (lf 927848736225869854) (lf 3691241495) (lf 3691241495)) (node (lf 4228276267) (lf 1116976278794076184) (lf 4228276267) (lf 4228276267)) (node (lf 1810645) (lf 116010423418930) (lf 1810645) (lf 1810645)) (node (lf 1024123) (lf 7674638249566820237332) (lf 1024123) (lf 1024123))) (node (node (lf 10805780625) (lf 116561923375171) (lf 10805780625) (lf 10805780625)) (node (lf 99135754527523827993837576) (lf 819747495453573160) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676901) (lf 6124949611188743929864) (lf 15906676901) (lf 15906676901)) (node (lf 3178773) (lf 140749837697080) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110510650499207) (lf 3473761) (lf 8560081977201117233194) (lf 110510650499207)) (node (lf 8560118009301034107016) (lf 1116992772810670134) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12396716465226540220488) (lf 116562057609280) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856897103) (lf 747685508469276684) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 114908697059465) (lf 9664200739) (lf 114908697059465) (lf 114908697059465)) (node (lf 1351829) (lf 9150341748868272947224) (lf 1351829) (lf 1351829)) (node (lf 1630359) (lf 1080987064193646688) (lf 1630359) (lf 1630359)) (node (lf 1675407239156768868) (lf 8781713105571002810380) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 10330573028832560988168) (lf 116561320149032) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823216672799) (lf 7527091324072197799966) (lf 69823216672799) (lf 69823216672799)) (node (lf 141302345474257) (lf 1004403882979688484) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358985975) (lf 1071946882005975076) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10773348921001831055364) (lf 14228414588) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107668906121) (lf 8265060171711282511912) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 792721504474628104) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 1099005863165591656) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p33399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x391400a8e3f0bb645641af8e2c841b07a40ff41fd888638641068e2d051e39341438e3504b60a8c711822d1c961b3c1558e4f0be219141548df1015201641468de703fa07ec00a8e3f03d209ec72886e9061a1674447882d10221efc10982e100110c362e9839b1c8e111433c427b84b6110c70c82a31c4608a417d8e4084b7110c70c825b1c460a8c1578e35050e38b212dc4431c320834716825b051e393212dc20d1c5a005471f84431c3207a4143828d1c6a379c15482ab1be2393c32285f1227a201c40488cb119a1ffc444825b1ca2173c37481ff000a167212dc4431c3207a468b8d190786176c0ff85d10cee1114723420d888638640fa829d1c6a0a4c14a91511bcd005600a91651c69005600a84431c3245a46f3829d051a38b200ac015044a110c70c8e45041a392c2e2825b100621dc42182eb04f6456c726829b1c5a0a346f38e530da619d421184452269096e2218e1903d21142106c22505d6390412d8e23061a46242218e1903d2083410585f100b245e200ad16b05d639042218e190452388c1218e4b0bf200540fb8d171a32461472691870d9e174c31b852105e21d4c39e82dd064219cc33a83e50c9615840648448802b07dc3768323002a088a8b5c4431c3245ac8ba8e2ca2d70bac720916b2313201c46587ff088638640f482f105de39446fb85cf006a07fa8c3c6cf0ba617e412d8634a30b110c70c82eb1c8208a4711915b88863864147915a88a311440ff458389d613b42c151838e42460629086310ea945ae2218e1905360a747118e45045245aa8bfc39b085e0eaa89ad1351c8d45f643b8842a2f7202c3ff51799c9e0ab46f851778872153a8bac28d22d2379a8b9c5f50b7545c61e4802287530e6c1d44015802a0ba28b2c1f7088638641498287052a379c71691519c9a22e6057915088a300d401884511bed0f0e2ed84431c32009401c80350062391c6fb8de7073e13141e147c18a2a140a034c06904451d663e088b88ea31d442768758912b22ec44a47d18d8219ca3d8c8cd0fa11eae3d580088f5f1ebc00444438f6238d40f89165088545ae0f5830d041a082c2f880591c9e0ad46f844438f6238d40f88d171a320bfc6fb8443005e00dc6f38e4722d639341459170a2d711148b544438f6238d40f88d171a32110c72682970516379c8b8ce2d22df02bc0dc81ad01720a1432a854e88870bfc6fb84431bce0c0417682f71ca238fc720916b0846111472385cd22db1eb43f1516b9a2e346433b48b3916623344494677837206b43248676a2d306cc7045167873e0f0e22283c28fc70e6c2e683aa88870bfc6fb87b11c6a0a2471681f10c9a0bb471f81230cee108c14280a5026a02fc3f188bb0fa510de22184370a9d45962d085df1c9a0a5c1458de71c5a204e05782848fe3232c40947c582fe1f143f851638a9211328b0c6fd026a1d1e3de88b68e7b17e4111863500ce01a43a3873d0a05457e1cf83c2a2bb01a428148b590821ee645288b48f5b048c37481ef107621043d687b910261f9445a82e30df6453e19e81329017232c40347b58f6a202a8a4c59d0f82223a324c6490c96153a3d8c7b122921ec48ad835f229d456e14d8e2c8f631ec41808e50a2b3394c32686d30ce5205e3dc88169047204c4658822a2af0e7c02685e5077d45562d88672a2a70e7c02685e50781454632682848f631ec471147e783d608323dec7bd0fcd1ec63d8914f85da38fa3d8c1eb05fe37dc17b8e4102461ba418582e310261eb441d88b10f62195c723839b0b9a00dc37d83a90e5a1cbc1e78e4b1ca61b6431d47b185ee390418581eb0dd20bfc6fb812305c620543d88809044a099472585eb04194536404914b919a20528a4c2a31c89102e0f782370616102a228cde7035e3822205c40b000e0b8a225c4510a72112a8a3c41b0899451628a91438abe132a8a0c7d3107f22ec41f465783e201342f282068173195c05c828491171ed4445859ca27f155c289858a8ceb19d42d08678a27b07b402c820ea277237c3f94af186820cdc1a18af0a2730cec1a28b04a26f01542f5820ea26b0e6c01c83aaa26709f413a85d90c6544c61ca91299182230c41945838ad616142c1878f0a92117a5d1d12916d22e943058ba2a25f2314424c8ad109144b62b5851b094a162a895cae115d2182457540e181c24032894d12916ea18245b951298c1a183c5e9463d8dae18ee31e859f0c7544462b584bb0a26140a70dc233044e386a806c19d039136962b6911087e707ac0f481ed20190f961f983e50a05368e6d28da30a0534ae6958d2d0a05449e89086a4a1ff43fc0e89125834a008a205c5eb0421101620584eb0809448e3c387a6a2431944327854ea23f148c0c8461b833e068401146198c36164c30c40bb834a02ea88ec8d310f5446e20f8466a23307c40f9827a90bf15bc281877f0a9d1e2e2b785030f16153a3e1c7c310bd445e1aa814b0321137627184dd0ef144562b683c7082e121423051138ad61234888c3c708c9443e2b584990ab21622886c17f22171fcc46f87eaa2130d4c2928192a20f15a40cc8761038644163bc81958ff6220c473418b832a13bc0c55103816e0a12880c5e90c8a1a1a87fc1690346074287ec5d50c6543ee288833d0e6943e61b990f4a1ef06740e550f582be0702879c50b0ae902b605680b10a9d) (ReplayFast.packedGroup 6 0x49c62b080c9037549be207843089971c1c26550f38a16158c0bf91c321e549b620b844ca4d718ac3a7519f8ade0e148cf526980760262933c5530eba1c44468526582b20c4a931c55f018e053c0dd52618182008a92fc56d078e140a92ec7750eba1e943b6862b0de61d5292dc8290fe9036e2b880daa44f15ac2ac84990b15211e9138846a4b3236442bc88310ad47362b591cca26b1c741ac88818ea61d5c38088b88fdb158c89a888110fa220c46188c70fda48ae288834500da183c91545798ac615e292bc4a70126063427f840891a31424468525586761c5439a52538ebe346290bc157242d49462ac8487088d2346468876ca40b0d2c902524f8cae0c12926c56902ae0702925c47107c14436036910ca49347040bf47f389aa1fca923c73d071d49164178392a487230c42352418fda230c4198390a47f134c88e522ba45605fa91ec16303b2024c0c651ff8ace47fa91dc0e7023547fe3b091fea4731cdc45e88dd91be159c46e8778a31315bc8c452378ec2159c1bd871b0ef137c66f884d509a6441291ac3590ea148ce284876106fa37c2918c33b245f1c5439b522d8ae248b2186c571070a0c32916c387039547f62b491fc8fe715a41ca882f1066237c46187f311820704915c4e30e6d0f861e283e0a4531af44609227918622a2912c33305a60e52911c71d0ea5486616c8118a40f0ddc38883410ad2055c2889219240d1eee00488770f75471e2b491c6a363055c0be50f58ad20dfc87a4e29878e46c270ec4ff0319216672a8e1d045a38a20c0c8df10b105e60c084d502f148868e08832888b12ec222521f910a487641b8396915722b4455521b89de14043a9521991be20bc45e87eb072a1cdc125817ea42f1d7c388920ea37315a48dc521586961bb2468c735064f0c9c468521386de055c1c887ef1c69484671f8830a41f0df4882c567220944762b3911ca41b04f40a68022a417054c8dd52098d361ea28efc5630aa61d748ef52078fe623740e085330ef10c9e46988be864b0c942808326a20b44140e05205828a059c901c519031d480628f91cf82ce0d2c8e751ff8e220dc488e51fd838247ee3f78394a3f31cf41c951f78c3606ea8fac08700f6008a68cc5630a12154c68c5145897645128f9c523031d207e1888365103e20a64698828a3e300ec066481d91be20728f7c69f23d545d68ba818aa3db456445e486991be21a427251eb8e461c9c2dd51e986e6201c8d151438976450a89fc533227d479e25d81450a32132a8f2c6f30e69478e2b584a30a36162241cc6af0e6d20de41c8836a3c3239442ec8ad10b946f62b4837f2379477e3bc915b0af14776254858ea3b714348ecc6090e6d475e031809ca3a715ac0eb91d28aeb141c23e8574a3ab02b401151d382de0e0487b51d18a4a1d4c28091cf8286063a8e6c559093a16228dec75d237a43d28e5c36505be0ca28e4c67b05894646417883511be220c3f98881232207028e3d13502ae22140e087fd90721ff28e2c559093e162a410c8c31041470e43e91c191861fb28dfc55b234d46f60ca913ea37704fc01151b9900e07028dbc8d311a21dba8dac82f106a237c44187f3110207042968578a3670dd472891508e7b1cf446e51b18d32117a8d7c15906f246ba8bcd1790fe546be2858563033246640e051ad8eca1d8c2dd5169897e1d8c37847fb8ff645a41c951ab87060ca28d4c4bb0aba132a8d3c4bb0995469606485610916105c22451a382be38d235ac5530ac620bc43c88cf072615ec35a876ea343174c339519f82de4652263c4bb098d46764418880a337078c2c65199a21605f28cbc1571c6946560ea90f6a32715bc1c380a38d361e52050c0a10016028a45cc6231171464626a8578a31f0b7c1a983830dd9463634f86a10b75462e38087050b75462634d878e8d271d7c3b6468d8d1a1a4c2dd51858a4a063a6f8c5671be145e646f88789be315e443c88df0fe623746f8517580f6021c30d4e4f8a4a223a0d2c5671c9d03860b680e081b7069406d81c8a2d70e444409169910620d28b2c5210c561d5a8adc87922b3237c46e51518ace1c6c1ba8778a27f159c38d837f0ef144d62858578a23b1de4728c8dd11be20bc1c84e4f8aa619dc71188d109a6234c43d85789c8f1c6c1ba8e228283050409c80229c8b0f1c2044e419a2e1db271fc8d311a138d62b4836f03320702716c2f10651388e2b3875d0cee1de46fbc8d111a623826f8c1c109c61de26f3c163031d34663b685791a2f447446848b98e3a15bc30e85bb0eca1a343c7488f82ce063a421c6f30ed9205644187fa9027220444188c6900f0e443f7c7f30e7b237c41746ed82ce1ca4194467986e60cdc7e846778eba1db2325c56b227d17fe38e87070a2e1d4a228c5150abe1322222c55d075a13221f2c3430a2205fa1e1c0730647201c46587c6864317fc2fe8502861b1ca43c8406983e617fc0344003888638640018e35050e0a541498e2d1c9a379c13dc1f51171096e46381ff91061fba0fec5d30c6907a62eb83e50c7100560fa8812800707f472280151c7e110c70c81e904b639442e786e906be38b414f829b054237c47118e4f00b20c3c2f88213100e202446588cd0ffe20541718003024607fc6fb822905f2390212dc25b1c9a110c70c8d171a320a3c71681f522de0a646f3425b83fa)) (q (ReplayFast.packedGroup 6 0x6649735347847a429a9a2c62d0ea14a3e0af928ea687233c3b453418ebe21b2463c7bf118d488e3cd9222a67f1ff4464533d818a06ea99dd19d0af14ce61aa818aa66f059404e533587b6180c16b827ea66711a427e8408a6630f1c22f532f81024cb60b2818ca36b15748d484c90de60e948da532b90ee490c8da532983be024c0c5531789424c5a993c4ed0a020632992c501031d4c8e93884a10192152c2265321878a46421adc5250c5a0d6c3ab531f8ac203248d28417263b0f042ee844ca637074498cc0ed01e2008a98bc0c908994c563079230a6271224955c41725554c463cc871d0ead4c3e448861291031c74440530d8122062a985c16301b603840a053098e3a1e3a983c4eb09fe0642982c71b25394c0e31485baa60317948af52ff82c6064a97bc14325ed4bf61bc92fb83324a0a93ec16524f94be6301873089e713cc2a752f786b2062a97ac06104ed4bce1d286f3098d4bc627e8466a5df0e140e552ed8976153c26481bb008e10e487a52eb90ba23943be52e9807a06ea973c37d24994b9602383be88ab11548f08776a5c702ac06652e18946156c28d858aa5bf06740b7838103954b760b7900ca58f05bc394838506510f8e28786f3099e0e941f192c707b94b6e2a4844ea5b3010404d52d78e520e143cb51e5a3ca469a947c199251d4b5628a815108894b4e2718734a5a30d2490b52cf8702485a966c72505ce1bc289fc1c10a661de287ac0ad0199386e89d9159227e43d2347c5131c35107620e868f08bd4b2e34785ba84b74aec12d922ea52f00f404d416b82d64a5a95ec0c525794b2695d825b21f54b1e270872f02fd4b163b092c38e221de2917c33d245d4b061e38460a57f031401152bd8836112295dc159067a05fa95cc71123bd4ade1e28456a56b184c437c86f11254ace2ed8754a56314743cf859091bf05c446f52af81d6118a956c0eb023546ee16d80c9023a01f404491baa5571a7423151bb882e158406491a50c36113408c81bb0cde037c8dd83c0a3ef158406491f6a2b7456c2bc52a381c203ec06080c725454a2e945900ca54b03842af92a48f87115435b87c3115d4aa608392a78ab647da952d263037603ec06092a3a01a4a860b48022a53f1c4494ec75d0ef14a6e06782d502254a66277900ca52f0b9409452958bc20efa949c41708bd116606783c508b14a462ad858aa51f1d841bc9104a51b05a4094528b819e115a944c7bb10e149ce2eb83bea42f085419651b5a42e1cc28cdc877233646d41d286f3099d495e3d587dea467204c171521789be0f6a8dac6090e71466e92188770c120f6c26f8736a323103c22a517f898e469c0a983bea273085419251378d02115289ac7af0f91445e1e38400a20f00f402084c8a1ff05c4714c0630a05386e2ab858891bf05ac01148818f322202469c1d524e523462929134919b154c46848cb8ac646d2461c563232123062b890fe9177148c92b48b98332485a456c1992465229e3cc88b8914b0df4883489f891e38a244ec56b2335226e2e4917e911b0d0489c48898462386a441c239226d15f628c9116838715a40e1420b83d6082a171c5630af907be0f782e2841f07ac107421383d6084a1d3c39b074d0eae1cd83aa88af159422b457b8ac615ea3bcc5670ef1071e2b481c6837f15a40df41c58ad207123bdc5670ef51dde2b3877688b3159422c44558aca115229ac8830a691efe44187be9097220c42547b391761eca3e5c8bb0f9521be466886e882b233420a47af919a1eba41ec8cd10791f8646687e0910f233444e4855915a2152427c8c3109d21de46188c090d7234c435485391a6214a436c8df10d9209e46f8826905b20b44534875905a226a433c82d10cd211641688448fb721dc3ed47cd90ee1f32412c8a510491f9645287e48b3b232c2ce47ab91961eaa439c8cb113d1f5646587d48b3b221c2ce4871911a1672437c8890b3914d643a853490db21c429a486b90e614d2272c86f09c9213e43584e48f7f21b42724415909e1052004c7bf00111ede3db80088f671ecc00452878e22483e3b08199241d4a162f5821183d608422bac5630ae94a0e0af81c18ad207022bbc5630aed4a060ce81d302c6072a3bec5670ef943ee38a90faa1f315a487c51c58ad6471291ec523247948060f092009c9f0d4c7274451897611423f1c0370fc5460e1a8918281c315c4070500d8ae2403288dc56d22350eee1cf83ba87830e7c1e046f1897e1bc2881c1f5220504a62608128840f07c4103422383e6088a2c7c56b0b1d16362b5858c8b1715ac2c545898ad61622267c4bb099d132625d84c8899b12ec2664421874610821dec39f07790efe1cf83be88c315b423045918ad61642142c1f50509118e2b6846288bf15b422f44658ada1192233c56d08cd1e5e2b787968f1f15bc3c747938ade1e4a70cc4431c310ba60fb82e8a213059c88441cf8ae2073a87bc57121ed07262b881c8839715c40e541cd8ae207323c8c56f0f211e562b78794a44f146c91351698e4645a205cc1f50171443e28d910ea4ff077c06380c124fb008c0a08161031947762ad856b03c6477293dc041089149e6290862b0ea949de09581ba83a315c40e840a38ade0dac05151958ae205bc1c09194a4eb15c48ca44cb8a2e157c25d8151099549ce2b880e1018203dc01181692019) (ReplayFast.packedGroup 6 0x2bd457e847127b1360e2b7856b0ae229bc5388a47281629a269bc5d91a6d353627d84e91a9a06c40c84d4d8ade15ac2b881e7022e1b5c3d24d3784d600fc1034d3584be505a699c62328360bc4698c4f90ade13ec2b893fe8c47188c6968d290716349c69c8d290ade15ac3d187a52832504ca0d872d0d4e1b2436c8d311a6a0c0469b8d331a4217a432084530b8a090c309868710e62242311d41f0c46371c3e9cdb10716370a311d41f28425094053853f09f215bc2b584fb0a6e13a43d187a50eaa1b5c366862d0c4618ac226917f077606c46c8940306520bb46c180331b0e02fc3e9883f059a35343f18daca84b13e427d82f128470ca46c85421a83e3684a10830105263602a10c4f90ade15ac27487a30f4a1d5436682971b89507e27c84fb283e504ca0d82f106020ca46c88dc505323602a0fcdc709f213ec6c88d8f06520a6c176941d9b160a346ce4d1f9a3e150c29b81bb05fe0be41818d531ae6506c1498d5ca83713e42b7856b09d21e8c3d286d90ea950662b7856b0dba1e92a09c56f0ad61b4c3d254098d9e0b726dec5fb044536de6db823b1b0136e62b5856f28253456112856f0ae20e246d08db7045e091c68a42218b5a08840114da78bf2088a6d1c06100ba0b0a6c3cd871b4608ec6d3842b1a4d368e694842b1b79361e690842b1b0d360e27b84f909f613a46c18da3047636e26c8c56f0ae250246c8837b1b270de45cd4d91a81215bc2b88b7b06fa30c26c7c4f909f60cbc175832c9aff0c7c18b83049aeb35d46cf8d7d0452363a6bacd7f1aea08ec6c84d7f845e089c6bf4d159b263454a0bc5f9282b018411154138f4635caa08c4532201503e029806ea51f1c6c947540da2f64feaa05c553269d50261b8856f0ae20db41b78b8aa80f15ac2b8814303cd5016157832aa80715bc2b8940316ce0df45fc54038ade15c41b7837116f1500627c856f09f615c41c482b706554fd602a93f4a7ff0e24151832a8423015410853fd8ada15c405580f71b7d4fee02c93f4a7f3018401153f780b2083a9fac5f1041d4fce1a4934aa7e317ac10753ef841e4fb630a93eb90ea20426dfc05d01e936266c48dbf1b3e08fc6bf53e98a3e16326d4c5250ead36266c48da9048635f26c4c23b049236228a0c033074e450405f53e787e2455a9f2c51f03ca47129f1c3c508e2115a34ac9e113ba008a1e5c6950796117a9f0c55d082e122433783b5088d4f7e1fb85d700820f029eec1e125c1189604988bb031a189427f915f08054f6e28384710aed4ef628393bca7b3141c17153d78a1a182499541498a32021c0a4818ca7ab05142af85190992469c2f09263037649c406083bf012649f40c64fbd8a0e11f49b54ebf8082175c1fb83be9c4340047de86b31ff9385e0a284c89c2b385c11f82330496385270bce17048a08b47104e179d7e385a9e9c03d013d39d67b88f89045a3f222efca0b0c12274201cc5df040d00c601a8039006239d2843c4870b11414e81c8eab052e414a81dc0b90ca6440c2a7481390261cda80fc28f1e9d3afe11c900e9d373afc74d828f051a3b8274dd03b05223a6a75fd087203e0a6475f53d18aae144c2c653cf8bea1caa9e6c5090af14f2e2769192a79315442bb53c78ebe23329e2c55108f615da13cc1f303e209e29e1c049009a13229e0c55f098d4efe3349004a6e3057c38a850906fe4dc49b0d3610af148ce3af9388a3b3142423e923323b14ef62a98576a77714440be53b991ca217489b51e590161f7a8ccc7150a224bf40cc87f7233221dc09591e4896312cc22284b0a76f107c01153b588ca118c27f854b03a1111628a8444a24b010c02384c880fb01f4071811282db4e740e781cd02da44929d9d1eb0f29037606e80e300454ec62af90f7273a0674277816d039a06ec26480ab008e008a9d7c1a1033e4eb6044807d004547be3c891ef0f254eae2858578a753046408d88d3818e234a004c0090c294e9e3b0936aa74b13bc27f8406a74720f43eb40e5879a039423053a1852a408a9c3c095270d4e7e92d8364a4c3031c930528d894e04720d1c1a325191dce39a83270ee54e760b490f6a73715243c952a182da4a8289bc479081e0f1489b539981ce07329c7c559271d4e5e2868b2aa72b039c0e748c7918e1cda9c9c4ed0f214dbe2ac936ea723146c2528590a71f127c2c7538d8cbe1d7c3b7538b8a36128c2c8528386f246660af919925050ad614282b50eca1e5a9c4c6690edd4e1e31784a708094e16277858c87f314241fc538382ae466492653818a5615e21fcc511168d0fa61fc83e90a0517de2fb85f50a054dfe5a5850b19d54dae9b58576a6fb05640be537b8aaa330a9bcd19d0aed4dde39a8813902615da9bac51110ee470439b84e302f94dce249858ea6e314b42959104913b156c44e536f893a163a9b6c51b0b1947b687d848fa3da48da228c3c7091e10221d9c37302be232c1c842f3864a0bcc13a414f8766053c228536b91ba21e29b4c5210c5610029b3ce3f0fe94d96006809aa6c703cc233486f90de185a9b0ce1b10f14d7e2448462a4d30184934535d8746153a9adc69b0f29002643a8008a6b31a6422f53578eae1e443ca87050be646b29aac50103a14d4e8d6878ea6a30de40cc887922764a0a9a7c19906fa1d846f8534d8e221cd29a5c21504ed4d261018276a5cf))) (q (q (ReplayFast.packedGroup 6 0x44ec2b4875f1c6a066426d886c9b73078c8964db783a6379a6d9c39f0abe36c60a884c89b5b103c9f14dab897a0e84292871d0a0536860ea819d2731367e28589f89b2336444f48663143536762d685a50c72222431a4d658b6616946b286731b370e7c1d18561019212842244d99a6f223626cac51727813646334866113c935962b08d649b1f050c7274d8b91c238fc3b44d3b8abe34ea6c4c39f074649426c1c5130aae131a6c0c3a30742125407584609aff0e7c1d18559093e111a695c39f074216b42d2851b094a100420180950c69216669588590472091480c4d7d873e34ea6bbc7670a9d35d628689fc9acb0e7c1d180c9089d358e38893a69aab126c2244d4f8c12211a6a6c263040d351e03581129a8b24fc304892c9a573954838822b209d177e2ef8a069113129c69c423d9c2a34ac4449015047a38926a1c39f0742148c2034d41833234fe1be87791a7b138c0e04d1f8e52347a69dc5191c2d34e61cf83a10126148c2014d33892e34b2312c5230c4934c67688ee905163b02696c3a307424d62695ce151c6e40cc115905c9a530e7c1d093689a47099427b4d218a4a12f41d087211a3f059c2814d1d82de0cb268dc3432775211e23983e1108e1af206fc0df083e118268ac7992611344624a81e30b1d1b8633d86030dc113162ab84c886c713141e0436186c614cc1b04b6d8c424c0a57cc5f30c9e16ea4c4c51d0f361c749ab92229107156c9f447d386f20cf48cc46978a5614cc8e3448f8a22123c91746918d2e1a442dd4659842a0caa311c3c1089109ee022827a8a8307ac441453f824600a437491608a6f45ec10644fb820a49a227cc1f5050a16cc011427b8bc6081a086c5d9040d00e613d80390ade15c429b84e90a7e043417682f105de469c0d98d6507120c7c1838d4b1aa6355401a84f9041a1ffc405820b00aa016468893fd1a7513e62de85d10b9e172c6e48dcf008e459a086c27b007206cc6b284fb007206cc08684f90ade15c4698838906560abc6b98d5d1ab20a1c1458d530c4635b229fc27b021a00e427c84e9036636e429f82ed05e21d4c3aa941b1a2a35d418f8db71b4114fe0868039036609ec6b28d31059a357227bc5d9008a081a13dc10d007213e427d836b1b220cb4194821505de500c27b827b067e06cc6b144f789f613a40d9818e821b14dc27482f905f6469c086836f06e215bc2b88bc884f70dbc2b7857106e22bba086c10d007206cc6b2410d85ee00e42b7856b0ae20e241a6810d04f613dc3d18d8b1b3a0a1c6d844f78ae215bc1c48317069a043418382fb05f20bac15482ab2826353c6d98dd71b2a351c6ea81230dd201642f881ef229a084a086c2f7021a362c6e98295051e36c414e8d9c821b15bc2b587a2807304342a080390a7e13dc6a08293052e34f46a28d470c470c0431144f78a7e00e42a0810d09f213ec27b86590fa650943118989071636ac14c8d7d05da508a4c4cd9f052e3702311c4f90ade15ac27486228cb313e42b7856b09d2368414982971b0237146e383010c471e8c3d286cd0ea914fe01c8541021a34746948d27071634b427bc53f05da500201cc10d09ee13e427d84e90072347415482a51a56363c6c840399a3e15042b6856b09f615c427486230202079ca0382a9054a0a7c0c88d8f00ba364407a8d9b001a0a341488d811b8a098c01c46238a82043427c84fb0c46350c6a38d911c5a506a311c623131234f22a0c10d0a820bdc32c8d431a7a34746c88d430692500c166828d1a8234fc14d8d8e8cb3150417b8af906920d2c5b69403059a363c15882a50cb12db627b84f90ad613ec2b884e91aca34ac6c081e702020a4c6d04af985ee150427b84f909f613a46c88d2b1b020a341498d9b053e36822a0c2f7021a14fc2a082a91a791506086853f0a823474311c28d053a34fa2a0c10d055214fe29f85411a7a35f414482b31aed1506149828d1a820acc6cc453f9a3a349c69082870566348a086c56f0ad614fc08687a30f4a0d3427b84f90ade13ec2b884e90712364469582f71b020a4c6d086d305323712086cd390a7e347c2a08db1021a346c013862305ee0be417582fb1b16353c6d98dd70dd2048c2e78af9060e0c5c0f78d950fe208ac3ff820c95f315bc2b883888c47371c69c82f71b1636446c7828d05363672086c56b0ae2061c08681e68a8314fc69c82f70526362a29fcd1f09f215bc27d85710c4614fc57c8db11a722db41498d8b0a820e225b6cdb11a720a246ce4af99a3e14fc3118989053a507469c498985da34c232ccd271afa0a346cc454185da501229fcd1f0c4634cc57c8b6d06d6150429f84f90ade15ac27d857109d20e243d187a50eaa132c37982f106020cac6c481f305720abc10f8d4d1b06077c57d8d7f0cb619648c589890cd225f26bfc5711afe2dbc6c3c199249935fe3fa8e3f18161dae3af876a9a9b150429f85371afe1b4432c8d4d089d35fe29f8537089a11243368d4d873e462a5b6c4f90ade15ac2b884e90f461d5418093f307112be657c856f0ad61e8c31687a495f315bc2b587a50a7e1b5c29b86cd089a1b0c68f86230ae215bc0678d331a9a06c469b838906d615ac3d187430c560c146bf82df1aea0b0c1408d8303be2be42b6857116da2ddc5b58b690cd211ac6e54af98ada15ac0cc83611056467440a924d15f2) (ReplayFast.packedGroup 6 0x518aa4cc36f190d525e1b78b1ca92b0d0c90954938cd233ca190c321044552462d685b70e56501a6bbc5b70b660e8c6bb46338b4a16b431951f182864d5c8f8548f8b4e16bc0f981f10c6609daa46c01b0199522e131827aa91303048fa528d81264a3203ec07d0c35384e0508e12a90f1c443b0837d2471521633186bc879b0f34011548387fa18ea956c491255909fe2d085a30ecd0216952808504fd520681f82931dd151fe1e68502a8fb144c8df9295098951ee1f89107077d51e6331946ea67f19341425273a1f64cfc97e50fd84fe09d42fc90fc8f271e4c46b43ef87de49caa3bc46921ad51d610e832ea88309d4a20827ea8e71bac3b3547180ba02626c5c75d1b1551bea368fd898b71c5462d546d9e9e05dc706546b82d61ca446f8023043a0cb2a34c7290f294d0e3af93412685362e6c5929ea8cf13a42a740af8ade02e4057854f28cb1d9414254638e521e5c3b293ff042a005416053418ad24d02a30c50d1959517e23693c8a83b507439a545d815e0332a2dc49708c551662af943fa28a50faa2bce3f271151563889436a55f125c34e92aea89f1554a2754538aaa48caa28c0b5058d513e6fb9232a6f3157c26752a5a54a09fa9a6c21505814bd643b934c8e471c8c9ad52a5a5ea026a0b5c19f02d543be1be92c49ac74de48778c9102864a042a892a51ac630ac38a85090aee21f443b94510e6a0cc4a298db6a54b11dc634923d151d43bea2b93791922513c6348a8f03aa11dc4e089bf033a108c39687a9193619d43348c89254a43baa27cc91163e513c615945528af054464454558a1215442bc887d10ee43ec37991451911513ea278c9a9ac714241b583851ac63272a27d37902de3244284819d289e372487b8c9d06d64ae2a27d379289b07545474c5b8e22316aa22c99b133a008a9bccc9b289a3244284855108465144a278c2b02ce4de463484770aee322443e8d3b0abe14640a2927d074a441c99581910c1e0d3c5f95379a6f23274a28875d0a1215442bc887b1c7e51129bcc1670ade1ca4644937903be2a3aa28d45128a7146464454518de64b04644544f992215445ca8c910a124d442bc544d963e326c648944b8aa250ec43d8e3f24655126030809ca88f19a43b542f3842a0bcaa22c6690ed1510e10f91aca883086c87e543fa2ae133a9fec52301264c0c9fe818ca87b1bcc9dbc51925810f261e493b6a87715449d551c3a362470c9d55439828a49f4883818ca86f055c9074a618c12182c5305435871e48443b55433a4220e4a722c51b091a39123f9c19906de1fcca165229a4521cdaa15d42b218150a689d9159285150c61bb91b90a664472a17d18d0f1d50b60cc836f23f950ae7dd8587216d435e86b8fd891bb1c441bb839523fa20bc29988dca8530ddca13d2c30a664932a12c371248e371a885c36f02ae361c88583e4a1af435c2c390cea84744ec8ac81c30a664b0a6d8c55b0a2636c2a10c51106861cdaa0fc19906de3712a0ec3270ed1115620783c508a9506e0fa92a7015e008aa0cc69b07060b1aa0bc4930d3a162c2758464a8271c543888c30a593050c9645407874212f428146bb8cc61aea93ecd3b0a324a5496050a589de49f2848c4e709ea063283dd07b052e0a24848507ba1660a4483d509fa13e3cac22990a4a80b16842d48638a8070584094540189ce13d40c7532589da4c92110c22104454ffe29d854d03754ff66ce85230126031c93f85a70b5e457c31a93a4a7ab07dc0f9832a9c3b13ac70e4d9d812636746a1507186de41c29dbc4090806175c8af52ef8abe146497753a780ba00ec04e5399828634ec2af8519258217841df9397a20e4e1617d818aa3e306840a1835523e2062a9bcd3790f814dfe0cf81f705d216dc30d53798a4634ec0a283e7031901e60a5935680ef01dc00080788e671ccc2698738a68306649a041499a764b040a49294a6d3059c048834f0325485e1c1872902ce0d3c90b530b86de4c2a9abc35526194c5e06681ba81df03bc88d530b9caa236c4a8c83724a1253e4a7895100454c0e0b2808303194bbe69d8145258217840dd9125077d4aa628f855b0b16021c03d92a8a593025c99c52c1828a450a95ec14306aa063a95dc1cd039e14f49c252a38e220ddc711526989224b0222ac7110ec21a0422a525185a20e3a917c51b091a162a911c6f322f7156c8bd5199839e0734277853d0b15462e24a917f09d6162a8bfc0eb0d461192897d1a7098a1bcc1d28739225e0f6a8bdc51302a2469a8b7c4950b1613ac27784610a9607228b3c5af03e607d42da86a50581421e305860915e941c61b68371171501f616a807ca033077c9ea4e558aaa4e3215ac0b5056938de28892c8821304249514e2d83aa4c2a12dc51104b523463cc88d09c4b07d48b7422183e608821fcc3f926fd385e288922e9c2b158498b4de78a224aea20ac39d082936ae2b78daa9a23156c68843638bc20d8a6ebc75d22a113ee12c84fa9bab15648434dd38a224e5a6e7c5612579372e28e92229b9305bc977489f8ade227a44dc033113536e62ad8db8898b144c262488383c2220a070c1d501c1371e3b08371258535063ae83771be120ae1b2882b105220544708d409b8b1fec0e14dc388ca118c1e693b690ff15d423e887f0f2722ac35e47238e4e1c8c8d6868d0f251f0625d87c09b83)) (q (ReplayFast.packedGroup 6 0x19fc56581df26ae304c1668341071d19fea278dc689af108c26b81992732077c5658acd0cfb46f453d44d78a32157c93e9107028a13460b3834b0321115e1e78423151a077c219d399190d0a0e0688282873b0b4435d40d183fe03441ce8a42883f1ca41c18412873b07fc068839d0de645ec5a6439d81a207fca3c841f16b60e741a08b01169a2d6c1ce83311b722cbc23c86090a1a078c2ad84230e5a144c325917b1b62054437a83a522ae51ec99590fd11520b2ca42439d9b722cbc23c86090a1a156c5a68513297605441ce8b44883f03440ff872d296652f45a640d3a2b2371a068c8ff1b7207fc51d88ff1b7251e40ff841f1472488c6dc88ef147e23b4478846f0cbe103c2aa856903321d7c3499343119e236446a84d109ae136425b84b90302527442b88770e62115c33f867d086210cc30280d101a621c401987ba91df36e42aa855b2982532220fc8ff029e12ec0ff8db911e623bc28d94790e5a123434794cb0f42107ca588a30a997156c6dc855508225326522917b0de619a46c554c786ee4a7a6e9c87725a5362e1bb8d8a96830a041b348ff83fe2d0447f8a3b298e2cac0f18dd30c12197c2aa938d017a2cfaa63d4c70ab61cb40f18d1123161e8247fcb4128f207fc47f81e30c9611a4a5d865f0aaa4e3446c885729962ca420794c8a997488c304850d0aaa4e3446a8877119e44ec39884e31c6923fe32f8555146a11e49c68a350c12235c45588fea977078ca5d4b41a98e07fc51f81e31692192c23484951682103c334875f0aaa1dbc46c8857299310c41d28db0a98f51e40ff94c7147652cc33494caa98f53342aa947903fe5324a598a39081e370446794c6a99b07fc2ad8411299228ec2ad81e3084d532e2aa8b4f06ee1d7494f91b711c153262aa947903fe1cb4a5e8a4506ee4a7c4708e3f298f45eca62c6f30d25530e9b392fca8f307fc519946583fe2c8c2aa855b1b72078c58a850d28f22c7c32f860928ca462c58c8b1b017a1d7c9118768817b0f142078479119e236446b818110ae212c455845708660f8435e80cf017a01ac1658112a8cb1cb4a32547983fe1cb4a599465a97a2c6aa18c6091c2d505e28991bea2e30e848b85373867a29ca979c513224a51f26b4c87724861ce497983da935f1c44a1841ffa92a07fa47fc2d10d791c4e7f98fd5069218ea387c72907061e5a303c6090d79160e394838326b5109e0759416884b08541a4827488271e749ad439d878a44ba0ffc1ff191a1cb454981e30ab6108c8bd8db10a2605449e8864b297a1c243ce947b0cea326c17d947883ff07fc1ce8a8a88231e7434c849326e6160c2c4439d83fe078c1ce94c5067a0cc4a5981e31b72155421186750cd2514c6b488cf22764d046c3840f06d610447f68425084e3fd474784950182031c0db8c25135e26c4a354411877a012c020946c873b07fc0ab9287191d07fe396917b1b621c2438181ff068a0cf41ce84110cd20e941cf8513097615540ab819928a6233c46c913b10ae361c0df836b019e104c0a7855b298224045398a8f083e2a24207846f0861104e1cf8423252a003c0068a7314be1ca48c682150f2e5194164441182ae531a1cec1510a2636c48bd855b084636e40f194bd252a52cc88386750cd251b20ffd17b0e5a530c37986690aaa055c28881990ebe514ca0e88cf11b2235426c87130e1e44ec0ff8877268206fc0bf8733073a103c208841300d6014c30188ff1512035472287d9150a181c44554c7a50e2a52a61c1e3297a52cca6154c58ab636e4a598c6528a6235443b88cf0aaa32248ed84d92682103c8c58c7ea987108c8bd86750cd20bec7ec441f8e52156c2b5925f078e12340b888df0b12186c20f854f0f02117aa60c79d23c552fe1d286f31b0552f60f194b6a977125432554b98e520e0c3ca54b7a7a2192ca5ac4a90f4152ce3ce91dc8437086c19554b1866e0dcc0af86f6a95f1c5419b8734a95b182491454ab961a52a619b91e8a9430cdc0af91b885070a0c58e949729522d540cc875f28a6233c46d913b103a209c41b836706ca0a0416f94a1161a1c5419b815f062649441c781c704122d4416580cf0d360b0aa50c38329560cc41a094a1064952ae1c19251071e2d4416582cd0d364d3457e54a985062c745ab8dc711c238fca298b54a94f0ddc1b98c54a8af054437a4283a92a0a0a904c83713770b341cb46f78aaa1bda4dbc8310a6646da37bc391294e46e2141c283067a30a41a28bf10662085464a88b9192e0e0c394832d09de0c9417882ef2286321a29ad49b253e325a141cc950a6a0a0c61446f58e12450a141c7150aaa26ec4db81570a2206643af83790cd248cc3b988cf11aa1bcc37b86f5227620744138877190e071c18983671c2e05442f58283228a452463388110c1e44f229acc950aaa1d7c45c8c970e520e0c29a8d8728ae1fd2640c79124121e5a29acc951172325c3af855502ae144439686692466236446a81ff10ee05f40bf812b0a6a3204546453590ae06642b4853509b2526439a87370abe1bcc8a284cf18ce0e941ec8430990310342078c810d4603ac3ca945b0f51529e418853328ad52963dd880ea84f44ec8ac9426a947085416a82be892312446d254a1842a2bf2a4fd17d07515276207818110da135c8c8549b86de0df464b545b8d32516aa31c2d70d36) (q (ReplayFast.packedGroup 6 0x1fda4a8cb270a3e4a4459392010ae606641b794a912a202f461b49518a3e155c0a584c5234e1784a3d818d031605544a84c338a3e4a44a5484a527ca4dbc6198555186d4e5e3af836707264a8e145876e98834d9c3494c33894a12549b78c37188e30cc9518c40a6df147c2ab814b28fa4e5c8d3520f8ab212742c551718fbe04b2843c2dd14fa0b443308fba94d70b341688a6a911f0d2c4474b27964e22e4593875d06ee1c443ba872d210e15648b8936f161612740cc91ff241e20ac2c583310682055416f84ed0cb22bea843cb270eea15cc3969087296e4ebe05e8a36a6df1cb43ba91710f424e3c51d508797c62cca593cb27210e12749b7864b0f3a52545a751ab81920b6c93893af0239421e593872d210e1e849c7918ba92a2912843d495210e4f0c51d5087a92a4f0c8438b0ba9522c2a843d3c3093e2d248e280c903320dbc3af908706620d0457d918b0386033c16a8118a31713bc27687f510520d9416f91aaa10f489c24f8559210e462c5958473167d421e39687131faa0d248435221a4420e5aa3cc55923154f0e32593c3068651e29e1c64b093e52f41988341066e4f0c51854bd8c9651e66d8917b087a10ec17d83011d0e3f6414c8f72a787144c5178383042a0c9417882ef237d44b61db910727852c9e593912d292a2cf259bd4b715652c9e8968b270f3a2cdca20c36f288d2c9e8968b27166f52f419b834316112c9e89694bf06620d041a18af706de51e4599855b1b6245ec325851302a21bd4a3d84690de60e9459b872d164e455c9eb944110660b2c1c954bfa25a52f6909819906de0ecc8dc883310ee4b4c379917b166552c621894bf0ed14f0e9e1804e8ff71fec0e0469988221a6424985390a76117c27e878ea64311ac99054ada73e38d2a53c2150e520e0c19654298a120ddc388815728521a5c9c6c879271a4412a4ec50927114cb62ac932ca92710f40dd5485875a34ea996d3e92032162a8b8c64b27a2406624e87a0994f406428c81451a7606840cf83b7004647d49964c01875a14548b8807f08052fee5fd8ca70c1e3002a3ccdb9146d2fee305860917f5513e1a19382a88f0e0c7f354338ebe50cc3b653d9890e162a8ddc3b51b05232e1e78509106620d44658877233a138c0ab93d923b21cdc4a2894108d211c45ad860f168a290c8dd8b00a7fb0a0c1c88c4b11964edc0ab8b129b9b0e444198dcd11954e362968578a713154c2bc53778a124dda9c2c69b0e1d487690e88c8a6871e749b7530b946a11cc51c52d389aa4b4a896c57317c5374e2aa876f0a6210c26e6c4d51ba535a6304850d10ee35a426f91da99bb0b4c1cb4cb189521e742c84caf866e0d0c58943b386de0e42141c509066e0eca05ec283062602f428f814503c2108c69d855b0b1646fc2f0947b270902f65f18283062607842ad851f0b1632342aa8caf18ca14346588c890cbe18245458495017a31fa658c4a9151532be0f0855b225a2a2a5f1c2830626147c2ad81e10b16108c0a18be31a7646fc9cc83f127092f8e141831303c2156c90081430a3e162c23488830e5a4d0c252849509524d5c31e8be30ad24e2438a815f195e0b449858663196132be2118675195e301c66e94930a1a183c1e28dcd118d4e26625930b188d2f8e1a0833717c54d0e141831324024d0c19b8a78a68747a453c52a38cbe143430480bc996332c49518c4aa6571c5491452a38e2a447e28694ac9b1734ec93e81450082062a05ec0bd2719254619891b88f83103c642473992a22322312c1430f8234ea22bc55f0a3249f4883819088670b4c30583410fe50c4e2198abd08662b2c2aa82830e72148c54684571a76051496086f30c4a29a43e08a7b06e6057c38a83410d26233c46a88db103a21dc41b83130e6608cc1c747c18ade059c394834b0f820f9c88f462585061ce40a2843315962a3431294b114f52a762ee83ba8e7310cc54e8a8d05062b2c9518a690682183c55e8a9d0a1a146496086f31b161ce2951c43315962af42198a9d0a1a2a3414184230abe14640a292c124fa1bcc88388ff14f61c5419b87351b1722fc71f944691ff059c1a7819089af148c0ef8145029e4c0c69d839f09ad23b6166838e88670a0c21988ff11da0cc40a1932891db0a0c0a1828311da362a47fc4330506077c47f92a306620d04602814326194a8e14181430506362e0ef8ced26ae3014166949928a632b6908838e91ff108c9cc44338506077c0a184330a464ca417d92c1190d10ce211843291df0b34923473d9b8e19fe39e92508c4b059c04b834f223d135e30d901888af135c55e82830cfe115c26b8cad0a46050c312872d0f4606f421181df26524b248e7867527fa529c17b838921ba3bc414c904689af115c31282830a324b0426b86f311da2b2c5668ac70aaa197c6c548ed8a324b040a182fb2651115e312872d0f460a0c0de8423192a2a3464b84571ac6050c633865f26520d2c33a8c2906fe0e2486e4625850619fc4778cad157a050c291842303be024c2538e1d0c4a100c02388ec91df0a0c39687a30cfe23bc28c92c10de623fc5658acd0aaa4a8a47fc1bd03be4814a5388f187123f9a477c9b9137a2a3463381df0126148c0a1930324fe23b616c928c8cff0a0c1e7845709ae19fa438c8e10f7738fc35dc555271119fe141814306de33bc6e388e9106e) (ReplayFast.packedGroup 6 0x35a45f48b169ad3054428a80910e5a35a4805815101921cb45f151bfa4b60d9a805c4ef18ea154c3f68bed1fb70d24a534d6998c62fa60648be3a7fe5102593c09111e31554189944b11532c5423b8b270aed201e8e284ed093e192c0648db90ab6201c93893ff2966152c224844d0bba19cc1e0864700821e5c08e82a90229201e6dc855b296e032424f938f24e21e842a58e15089219bc36983c1008204723f9d2bf254d19e6286931488270d9c067820905020b0a1cac56102860d540c581470102186c0dd9403257d082e26b939882bb35a445440d185de0c92048c15d0ae603441ca84130eea024439681bd07121fcc1aa820b0cf22f8a3f9c0d1100d0576068872d08261dd43d181bd06ee23c2068c0d124020572105c51f2659057639684130eea1e8c1ca8377042a3e64068816706920c1c1128199250e1d840ad815d1056082c16f88090656452c99281ef06061ba480540d18fe62fa41a183950692104c1bb809103324a1c3b0815510560b7c10a832b09da290c1a18091238a034459d4be988262fa41bb8c3da3f24b125f4c0910fe60d0c5aa841306ee0b2c2848711258a239c45288ad233a033c2a882e3167611a452180c902311fce8ff8412872b1fcc2098091072a20e69478be8872b0e54048841306ee1fcc90388390a3e15cc3ba872d037a0e247f387a1241e4a3c5f1cbe3187920e63ba872d148652dc5a643958fe6104c04888390682024420987f310720ddc166839511ba20bc41a84d502be45648ce8c5311974e04961483997d24dc460947f381221fcc1a0834311962c023f9c7f3284a104a3f9c0910fe620e41a0834324022c0241cc7f324021fcc2098091250e13540ab93fd290e2c04970860f165d1fce209809110720d043f988cba40a302a41cc41306ee1cb43ba87a31fce02447ef834b062e3e643f9920704662d5428494868fe7304ca148b008827024446594ab119646fc28f883908260dbc1c9882f227638d40aa92bc8827104c04887f3186b0d0419b8be88fe720e42098199119602443f991fd17d2182c3078c59186a1e749c548399196104c0488839066e52f41688c58907346fc209836f0332232c048931d06aa3f7c7e8879d0f123f6c1c891b910661354271815f10ee20e462c531d919646fc04888830f3a4ff28dfc413100d373698e84488827232c0488413068637349008b629b9b232c900841306860d04465809116020cc43948383042a0c9419682ef05e213bc8df8b4c8827232c04884132402518a209c36f1b9a0dbc4658091297e1fcca1681570e520e0c7e88413069251aaa60c2d116b552fe394836f119602441c18fd108260d249fe54bd8f3a4f446254147811a051c0c554ad8cc63eeaa55c72d15b252dc67d51fd86e6057c8fe546b96b6182c58048b1893e192a2cec59d11614ff616882cd18314c36239871291970244465930d2952314a986c0911196341c98683410686304c90b8b54a61b02444658d0706de484c5aa8dcd869651aa465c8cb100e02446e6833106820cdc5f48143261a2a026e6c091183f0dbc2848dcd0de64ff2403c091195e0dbc4038c1586de066487c8d871625232e048872d11960d2c60a87a31fbe0d0460f814326ae2b62a4cc383288248543ad947585be0d9260ac091182a0d049029217181530561a58c14919702444659463a92a2d8a99ec2152831232e4658091267a0d0c5a6533d919602449098b4ca413230c1c848cb82a2232a60ac36f28d525462a694409197024439688cb06820d0c580836f288e1ea41c1946291971424048819906de484c6e683910de6230c8a28551165e232c59d487fa4122212048c72d037a2544048877506ee1e8c7f3838910fe050c1bb94c711ce4674a4e887f240a0d2c7ef8341180a08540b3932506560b7c3ae8199105521fea6388e7233a5274474883711c220a43ae8377033252541b38393017a2cd41448a3d01923a4a1d9c4a10895024643f8143182a30cc43f895107660cc41a0833703162f940488a7a87670ecca548c4487670dbc0cc83b3237220cc9db88770de64b4a60acc3310fe2544396834b28ea1e8c7ef8341182a284c508834b028602f40b5818b199e0234040933ca8eb21fc619895128ea0d04a4c533d8046186c99e5499a40a485c602547590fe0d2c9028c3312a25264a35c3831fa14cf62b0933ca8831ca41c18c8090ff21fc4a88c33292a52aa9e1c4a1235521fea4a887e96174e141c1872902d64ffc06280cb28d6237c01182eb28e91a362ae8b0b0d1a4e5e38483b5099d2c2e38186f090ff21fc4a88c3316162d5a619c5092712221441b887b1c7e21e4413855303320dbc9cb4b0b968e02f459a8151270a15349388a3c960f128408c41218242048ca56487f92a230cc9e194951616054422294a9161a2c3c43f8b06a787525439689510f524f0ca2085092712221441b949786de5116168839290ff18242a9866105a221faa20cb57292e511a9e1d44116b94dbe23e919aa10f04ac9ba4c33a10e30cca4a94a91611421e39689510f5230cca4a9441167930ce05e850927122c9e43d898f9c7e514a4a8c98f164e147c948849d12a1263e593920118662544a548a7929522c9c28f85590b1611a4913814b235235f426286f3074a0edc21e843b03760bec0d0819f210e063c99781550c36511471a898f27ae))))) (q (q (q (ReplayFast.packedGroup 6 0x5f403e93430952192c04888b9191d05f603e8091117252cc0ff8c7c81a31cb42b9868d0f5202441058c9b0f8203240ba80d1185e0cf438a8fdf23b20d74636809509360b5408e40d1841602440ab928719461cb42b9868d0f52326c3e085110e5203440be87eb238244ec43e8d8705c60dac23a87950d463212068c20b0122055c9438ca30e5a15cc34687a90f820cc41a28bf7288e1ca4064836b0f224ffc10a80d082fb032435b817c8d1b1f042508091041603244e389c90a22055c0ba872d250e328c45d87f7238232343c7817d115a1a340958fdf0e524f0c1ae478f8942271c4e4834517ee05448d5468d819205f4456812b1fbe4ffc175868d0f1d22ee0cc8157037e033c90c48ad894203242b0817d02fe04ac0359271023a152c369844c8f83082c0488c7b287621f48e0887710f244ec43d85510ae6055c048872d0ad24bf46c38199115a30bc1b581bf19461ca40678c810eb6152445d87a91ade1e5443686a30f8122ee2a882d928b64cf46428bf708da103c915886b18da129c6b3420b8ae6082a454c3790a690c4e58b87ed17d901f6048820b062601f463a89b9137a329c6434731a35a153a2d4c5a90ce5188e064856124e2062c398854b010e169c3114731a2ea49c2193c8e310ee1cc2105c20b00fa02446b28326911f19348814327911e050c938819f03424d5c2a9850913662fbc3af91f503160cc41a58c270e2a22a464486610c161dbc19387369153032425082d90239223e0a19357276e481465386f3131625e438a833b278d082e03e80910416050c9ab85530a1231cc5f7923311b223548ce88770aee11ec23b8d6318ca22ec2918603111e48c4613489f8e2a4dda105d3b70de605141059399240a4ca44c5875f06622c9a378c8d9233a5272228c5610a9649ec30d430f8cb634c4148829720ed01fe2b0854b0c360edc224407d80fa0c3c048807f125224ac58e8b170ebe154c58d8151088a1bc49388b15111a152c579845127861dbc58f88d9233a15d2378c0c90ac2154c495892902a2111493893ff162a152c228876f11b246749de857527b611a458f8b19089a4f841e5866d0b761c0c96644518cb6198470a8b1e80ff01f41878091062614242aa8b1b00fe22344548af32466025446c919d05aa15dc956846d163101fe49589290a12155425d815102d622a49199145029e145446c88d50de6467443b857708d211ec2368d6316320f1c06f88df0046497c03f870d25f2114203ec30f0de201f229ac553238d01f6048807d0a6a321a35bc12b17c514d603e833d0122309c2a993ab10fa470443c913b00fa0d14048851102ae31cc4788bef019204ac0cc817b037e01ac94d407d868a0cf4048872d02a21adc63a8c29137226f45f880c927864ffc648866100fa1bcc3b588cf22b2510429a407d819249c42af84cf076e01f235bc09102a20d1419e8553275621ec71f86b7184626344c58bdf0ebe4f0c3b7866118551ade9298553275621ec71f8879104e44ec0a883310e5a1bcc397914309da13bc0cc875f1b0e1dbc1b5832905be0bb41b4828b051e3dbc7c18f7b0a871b643d4430f861e1adc048889f163a1d7c58d8b170ac2154c4958929097605448a184c9088a49c437983b7162a150c0d0861b0eda233446c870d0e2a467458293db11be51fc58c489f861e1adc0488b1b0ebe0c4c284855502a2450c37988a90cd248cca0e88cf11b2499c26c919d164a4d042bb840d081e11ec58c889f1ac50c3e35b80910de20c3c6438d69012205448a186f318ea30a40cc875f01920de487d88bd117e0c0417d88271c7e0d9c3b5828f05223a72187c6b70de235a4288815701221cb42a993ab161621e443d887d025644ec71f91c102fe01ac7de8c73019249c40cb924d037e033c08a811309421ea47ef835d05d6095c7e78f99061e309a7dec553298a450a6b4c0911f7a321c7de8511012212ec0a8855f1b66450c2648c751372111493883b71ad2150c0d0861b11be0bec178872922ba0caa7dec5110122154c9d58b0b10f604ac71f94c5228623c60ab872d18e6032494393ff2882323a35bc0910d6e23c458d4b278e2a2332478c8f10d6e02446438553275621e489d92fd184d23c647886b701222c6a478c6b70a0a024437888f10256321c585c553238523c664381570aa64eac43d8e3f0ebe4a1c3b78661136626d46398c8f16163222378d44b06251ade04881510a2a14144788b270d6e2c542af84ed0e5a24a44958b1d162e2c147de81990ebe032438a815f06f223349ff881f0de60b7c26786f1249e0ed43d4942e8d6f055c282851502a223c459384ed01221cb495f8c7518ce26e44de8c29019206643af871506f24ffc40f82df249e1ea4648866123b6182445e88c522b222ac29a878f0f2219ec15e82ab023211a435b524f82a249c42a580c90abe12849e1844906ba130c92752bf8abe154c9d5887910fa44ec5f4936f0fda4bf44c6898b184630ac9e18bde97d34bf461048a98aaa22a2478c1510a2a14140488be911e235a458a8fbd925224ac58e8b170ebe2c942a9871106fa521c7de860f163e4f0c5794d69812235a40a880910e5a1e8c8058d65257e26e464b94870c1e18245f893c319214afe2a993ab0fda3f7c43c834922764b9c5fc500b82ae4a1c63e4d69917231ba5f4c1510a2a1414048872d164e) (ReplayFast.packedGroup 6 0x6f42b981e700fa142403f8be900fa06f42b981e700fe03242b0872d10f221f489d915910ee47041e883cf033243bc1da8b1f193a055c6c3922b037e0dac5f980cf06920854a5182d5058e194c14280b90d4200346e6810f22650ed625083b487a301f40de857303ce01fc06485090c0a126c64483b590f2456487780c90a12066443e91c110f244ec58d8c8f02ae06fc06782d9267a045c1e88bee80ff31c428483b527120b8c234888d08e2326c25d80c91646271c64281570ada469420b83cb27c203949438e1500fe328c8d68436911b05442228c6c876b054422280c918e2142443c887d2276456443b9243238218140cc90ef076a26fc64e8b1f02ae48ac6c381bf17e60dac067834905aa0854a538325058e13bc17386f523190ed60a885610a12223492986f32352133c27584ef074a0ed4592906b16320f1423883db0c1e3f6c57943b58332055c9158d87037e0dac06783b4911b06645918157245606fc067888c876b1bcc8d484cf09da13bc1da86b717d62fe416c9385288650625f5c6f3235213bc27692d0911b328c5fb82d92679181643e91c110f244ec6348b15094206649738157037e31bc06782d9267a045c5f583d180d60d140bf407d911a0a0c44683d100fa077c3028a8b028614242229351183f4e2445e8c6c8c0b142464d938910f244ec6b4407d911a0f442b981bd03ce1814095815119122c6c9b887150a120cf48d891d9238221f41718c8f18ca11a423a807d18fd18162b08c1f0c0a14249a88be9a7123232302c509088a181458a92fd22f222f2302c71502be0cf48438be9033249cc1bc91af0fee14d443b91c11042385c6f383110c0a14fa60fc71502be14246b48b1f0fee0cf40cc927306f221dc8e08821235e1cdc2e085351bce14fc1884c1582ae346a446cc1f03be0f44284888d195e525c4178835227646749c48c149b0b345c3b74d678fca210260fc3d1183e34be6198a80995f30cc62c4c1f8a1222366178c2b0aa64e24434c87b1c7e14be3af86610edd0f461e8852f03be21a45898283164521a66198509271221e489d92fd160914be2978a9305062a023b4c561097645dc69d452f837a15cc0f38c330a124e2443c913b25fa309c3af840da76e1bcc68c43e380d606421e8c573037a05d40f3817507a21c541f18c2f195e484a1f1c3d10e2a0f8ca4a8c2687c70544a4a84450a124e2443e91c1248621dc43d8e3f10f244ec2a9871509b2128406481570ac2504c610922b03321d7c9a08bdf037e103416d80cf1c2a045ca2d865b00d630943b4847107c50f460ba83d10a5e21a4646452f87a205d40a884450a5e21a66578c1e8a5f14246178c6d25fa1fdc89d8877238221e470b8de707b20b8a1e8c509271221e489d83d1292a359c6c343d18a124e2443e91c110ee21ec71f88790aa612840648151088a525489d81570ad22fa4446873702fe0f641e888690a5e34bc6dd876f05320bdc6c2488d82ae05d4446833d05b6066445c875f1b0e06fc618876f06d6033c32d869b022e1b8c12f82c68803145420051c78c5e10028cdc41726bd06be20b8485035d44b6065912ca10f142430488bd08fa21f4843919aa38743bc5b151ab907a224a0b5c13d02d545d620b8485266145763948215058e44d615a82c0835f15841d68445035e1122835c41709124d62725ce4b209208ac835414786aa051a897c4f502ca475287dc68125d646427dec1430315362e30592309adf058409d818c9ad34bf46154d6786f2309a638cd9b13812fc66b18c76964f46c48e0887d164e31ca446c88d15e60cf45ef4be3866e0d0c586436380d609f2025c04b06c52c9ea1d80bc96174dd441948f1a26a01ba465c2991f7522fe4618392917b11f417148bb8bca0f02456c82d1021227e2649295234d201e99d88348f831c4491c478f80da442a389c509105e20d48ac919d11951ade0fb81f3065d1a3626388788bbb08c49fa45db85a20b3460744c7a27638d203ec3c722fd01e6048807900fa3232252c2a90f2d03460a1935680fb03440488079164601f42b993e5067702f463d407d81a2024403c8b23192a14644e389c90abe329c96084d7287231ec3798c6d1b16059c2a884770662227c617407980f20cec9f2807c867701e40688091163622c403e4079812201e42638c7280f301f40688091098e2c5c32584a518c6125463883c50a1a12a463b860908d2155c2898079240a052c5f68c23067644ba263c07d0ae602f2032c065044505f62ee85db098d0346048817d01a2325434686b7238a13bc3898331067a0d1461794a717ed1c4e048817d01a23254346922718da4e3c35b879d19361824288872d0332326c9138c6d238a144c24f8807025605349c1931f06f232149868c2e8d6f05f4048945519451a360be809102ea034464a946518f5082e23983e083ff1774339417d80fa05f404881ff0e5a4e3c3d091c50a2613bc1058331067a0d1461394a717dd082e0cc91c50a2632249138c650c121444396820b100e309c095928284174714289922718ca322424f8713100e11cc0a6931f18fd07fe04880d1041601f435b8495094a11a404880d102fa1a34289855703fe45ec6d881510e1251ec33a866128d907fe2ab85130a2207fc6318c710c120f140a8912e8d6f0244068807d0c96082a346c0bd18ed082e05e8c7282fb)) (q (ReplayFast.packedGroup 6 0x6648ac913b0ec234fa0d7c1af0af518960ef8a908c0b4f7c02083c10bc21d522b6c6d70d9a112a299c69b1a2913863168756897344ec8ac877b0efa14cc69e44b787460e7c227448b8eba1dba1dac6a3076912268ce938888fb01ac1b4c2d906d1115e88a82ad22e910de2a98cf6883b467440a93ab0a5a49321bfc50b02ae0dfc38d93610d2e14b488243e3a2ca148492e43cd8a2e46a21b4c0dd022d0d160ab81c48627142c9c442f38d2e055c2848711284e4e3210dc34306822bda072cda7058d01f610d831301ca04ac03e8509028605441b4887d238230545a6421b8626142403e821b10f244ec97e8c2f10fa47040cc80e5025615cc0de814302a2079c5918b2702ae4934198834502f60dac5fb806b05aa0bca1b4c5790aa23312189cc3301ca154c284938910f638fc03e8151246631ca072c0e506260a0c1b481df00fa14241e68b3b162615440cc836f269e15e44618b6307c653041c943cda92a0c4a1b4cc33062703940ef83131646055c03e8c7b0aa2142410d887d238221dc43c882722761cb42b9856903324bf49a78d87037e30bc651836b019e51043ad854906d22fdc1a287ed02fe46c4636802924d23214207886d09b212dc25c87350e6e17048b04369844a0b5499e836886270c4c284807d043621ec71f855324650c4e072850900fa086c43d8e3f03be0f342a98879227615cc58b81990ebe055c80581bf019e34643b786f30cc22fc416c933d0626318c8a28c72879b142410d887b10f244ec4c792fd18450f2e198832881cb06f42b981e700fa03941b781990a121cb42b983cb079a15442bc88792276209c97e94991a5d0f366198ab0879703946198ab10aa24d3c56c40e58a12086c43c913b10f6039454992fd1c7e154c9198c23079631ca072c50901ca086a1e5c34b02ce189422b421ba71215e42a88c7a835f11d455a407f897a4d7203ec1af00fe01f41e581df043630cc56143cb879601fc284819906de30cc1e68c3306de1424a4a8b5b288a20d48ce88bd169a1114597440d82ae0d0ca1643cb835e01fc03e8c330796077c10d8ac2879701fc619836f033206bc03e85090ae606f40f383cb079b04ac0a8944f16990f2e6cd84a11866158428483cd07c60b8ca4a89410ade2d3420684bb082e4f841e58730881b2d345a2844508e22cba1f1c36f033221e4442913b106e361c0e183910726033c1a082cb267a2c021e6c72d0ae625421d8ce150a92510210dc1670e520d2c9ea814302d615bc2b084bb276e146469d94850dea35f40c883b721fe027430d80230836153c178821b2359070641b9444835f070403f81af03be0ec46198ad887631424388837723be2b0a0e0c1af03be01fc0e094850a120ec41e683e3271222f468643e3a90a4edc3798d3b074a0ec443e83e3186634321f1c47d27ad0f36a428aa507631424388837723be034c55188bd15a1034e0698878838306bc0ef807f00fa14240e083b127122b621d8c07f035e077ca4293b700fa070455284bb0ac20f341d8840d0ada105c244844d0cda51cc0d4854e876334ec1d2814507610f3643e924300fe06bc0ef9485276e34ec1cf807d03822a941db8509034e031421e83e3081a15b43b4816b0e061d9c2da83cd083910366198ce6876321f492185190a1211c41e283b107ba183c03588ff14e10f8e69d83a5028a14640b38471078a0f741a583e2838334ec1d2839f276e178437981450a32059c284871106ee477c20681c10af20b8c296852b08d211c43bc891b1572239c20b83cb102a070c067919b0e064b2a0e0c5090e22477c43c887d22764564a11887724864b0c3be80cf0e6a14cc33d83310382466c0c884e100d60f742388ab8881b1424388837723be521455141af80fe06bc2068b4f0ca614249c48604881b1424388837723be18120d7c07f091606bc6198b62835f122c21b807f0ac214241a1867727120b8c6868475210e339c0d7840c8cef01fc329c1570d19122e21b81bd0ae6079c03f850928521c441bb91df16b6122c3be88e7233a0b8c45e8475081a06bc5a2448b8cf61a041da8b44886f01fc28484372712122c302cb4d285233ea245c509086e0b8c9c481bd0ae6079c03f9463094250a438888a5019e0544222840d08e24aac5a2443790f201fc21b91592276465c8e14437986601fa206ccbb28522cba1e3c3c715090d3e0b3834f0cb10f1e23e8a8e875f154c33b407f875e01fc0ef8a92875f01fc0ef83ae8763490c43b851923690ebe3af840d1515039643c915921de2a5206fc87b1c7e0f4203fc07d02d614242b981bd03ce01fc21b83af05c622f44d989b518ca11a423a8c7f234a105c1e380e501be0ec401143af80fa06f42b981e700fe21e443e8877238218141d78b2322b243bc0cc88272276055c9158d87037e0dac06786a70e5a15cc65183698e521ea45fb848b0f220d24a5183250eb60a0416f8368875f1814591860510f24564877913b00fa06f42b981e700fe1a9c06485610e5a361c1b587a918da27244e38ca309361ca43ca94410d4215248d683af0891181643d8e3f07a201fa21bc50902a2111460f856102a2142443c887b10fa44ec71f88772486470421b860908fa4dbc8da833109da13bc1e88b231b0e48ac1b5832d091708545fb443782a2111463683d18aa614ba1dac0eb0916043e20b846280ff) (ReplayFast.packedGroup 6 0x2a422980d527460ea2150c2f71a96352479e8f451e7e0c542fc806705421d348c38f4e811701a417b808b1e7a3cfc1508f4f05fa461a248c6ab0a790a8614d828f1e81022e13983f300d20bdc150808b092213f42fc85d50c6a1b6424d453d88a611fa248c08b0a7a0a6c24843e98db60fa431d453d8116171c37484fd0bf2048c151829b0a7a0a3c6ac8d57063607a47d085bd060e44cc40c881b22fa1d643f186690df916f66ab8d590bf2019c7d686d90f52147c1ae45a98dd2048c8b0431b89de0c6c033453d9eea0d7c7b644fd8e92126e14d8c1489233e041478faa8117022c2e982a30921022e2fc808b093618d436c9004893735b46b585f90e9a019c18b84919fc60a6c1af8fa681171b3c33a94090bf21b3c31b849b054a07cc33985b301920454030808b23ed0a861398069054207f67c984fd0ba61b3c2d481fc854309cc03482f71ed613f41508f95051e3e1414c8e7f1f321b6431d82dd053e042c2488f091f1e1aac2298ce100f22eec91e92dd06b913f63a48f98854317cc15042fd8e923d4a086c3151f9d01a61f982731e863e1c034810d062a0bf47d7410d8bf2088c005810c85fb17642fc84fd0c720f3c6ae8d5b060e0c6c0f48fb5006e048c17e8fbf22661734a4f881889fb17e46ae8d5b0e9a0d34033406989fa1d247e0406780d2088c033850289fb3d0c7b780351f0e17e46ae8d5b07e609cc27e822306ba019c0ba86f503d218e431d85bd0ba614f41758fae8a7b3d0c7da8fbb02463f0473686d708523eda27ec5f91aba356c183831b062a07a47d78fb509fa0bec7df44fd8ba2048c01a86e92266206440d917d0eb21f8c1d486fd079e19a431c85d31f750fce1f9919b04e60c743a084ed0a0206341ae43f384e63e1c1f9853d0bea1d040fe8f9309fa13b431d86350bb2175c7b58403053239fc2d8c10b05b90a860fe8f930d8e0a8431a8f850bb20a3c7b543f384e63e1c1f982dd1f0e14f636c8f9887e71d042fa81fd1f26041473f8d3705323daa0fec6cf03f900c615482ab006109ce137825d1f0d053e1fb814e8393503410640318632466c3a085f504e60d740c2818705ee0bec0e4853d006218ec31a81fd22460ff41fb85a107e60a7400a844b23610fce16e82c2806314f4139874123360c641ae8185030e0bdc17d82eb00620ff41fb85b1058650248d2863d04e60b0ca04864d1f0600dc1cd83f30ba21cac8018fcb1f4e3e4c8008f110dd2048c02c85f10c8a02a4944472b851e3eb2326c72b1e7916c614e864d0b621b92395c2c31e82502480f40318a7a0c643a0827305d60bdc1ae8187030a05d42fa94050c72053c8d785a30b7a174c3958787006200ec00a80cd084618f46588f411e9e0a3c79e4cb1806e30547e581231cd930567d6828f1f0518f67bb85919fda0a3c7d0403180623a247bb82991fd900c674980310b220a7436d8e9b0c7a048c736842b1ff118f67a082911e9d16462c88fc08a7b09cc3a0919b06320d740c382f70bea024c29e94050c720b0c2e985b1002a3f047498591852630520e4c5f509da072404986390c76168c658872a8393505c9ef84ed0b220b0c32681c907fa501431d863d002a483c8d8d1b11f8146d673587471d0946c67c190051fe23e64749842f044e298a2c8c4fd09da46949f485910a7215641fe86db08ce12ba8d2c5f50f0e1b648d2453d81260b6431d41c98a0213b42c8858b0f0e14f40e483888b6314043c393cf071216c488181c8a35f004c006809c8c9b07d428085d30c9a0a14881801f039247ac1c451a98026003404c51a5a79e168c31a519b863a34d28bcd47100ba4a0407a516f83120ffc05051338dd207ba2e7c5cf006a083286fc30b1a814366114820c9fcb43647f2858721bd1df60b7877d222f15340e85115870e1a8c07993b49b9f0cd44a84c01866a4df20a7c5d70c7104fe24d814f088a0eb46e7813f1802482a87fc1d5201943ee0b780f320d706740e840e9892a03a2805c18f266e062a7aac2fb276d052628c84d703be329c0a44ea187024a023a3c1230dd204cc3a386fc9cdb04cc6b383aa9c2f048c0964dbb803a003c0664d6988de43ea5f9cb7716e6197c5b548138a12204a421c843282d2fae5f58bf29a83202c3f882110b2e07ba69fcfd11f3e0d7c7e14d3d8332057c1bc81c6960f03245834d2f83c64f42653c1df194d346e01380729a2b16fc2f583d90d621852673c5c30a820e9c41e8808995f51441424c858caa0a12634c571033a01fa069c0d318c90f2e43c8885104e20dc1b2839105be0f2a632c50905c506561bb875d0ef606549264c338a220d0c39a45898a3a156c2c44c1f8a4a1d4a60acf6f17e23df2018c031182a39b401b8ea0982b00bc0198f54846740b481e823320212fce7b78f7304923dea0e6c19d03992fc614b8e7c97d72fac11f823b1fad2fae7dc82431f612fa61668a66825f495c0974485890a445a3bec7290f2d03a6074877d03ba14e429e846109fe0722593c1d725c12bde0eb90f69367009c2df842f07ae0e9a4c7c37523f2375a4a8c36d072123fe25492b0914b14743cd858c86b71c743cc835a838706641b781c2911b059c390835327a9187e313861f23591df60ee916e8ed31424a30473181ee4e9a37ac52326051a862af92ec8d2f154c6a041ff83fe1122346d2f10f2919de06f82e28ca7))) (q (q (ReplayFast.packedGroup 6 0x1e74020856f0a9a06b452985fd14752a6e1478f9a947728ec7b74a8b8f120b0c6d182208bfb15342a381432402156c2b7903b220617f42d9890e94a7050c0f0851f03e20bdc103818f0b4a21fa020c143220e023c020803f007618ec9ff81bb1f72294c7b74a7985224072529c54b0a8e15bc529844f1f760a641478ebd20763b6c3548cf30cd23302529c88f14773e6c1468e828bfb147c4418a3b03c21d042b7890d25520b1c3c3850307d6475a163c797058e17f4a0a4a3b8ade00642d69407044626263c38785058d243e441856f121e21fc3c4890c921f05840b281e110fe506c0f982be90ff156c0f0816510fe4a9a486c1f303ea0b0a464c4410ce921fe0b0912e88b7448422d842090b70784786482b8a3e07949b443278e220c9c877425d84ba369a411c347104644ca40bc0290b820f5c1d491ab0c2d20360c091592322137c3bb47bd8ab6078c2c5477182ce0ca237fc55927b11bc624488d88dc349643b8469f805e2a2a2dec6f10a5d11de283847728a6345c9e4459d8ec206641be882a8823142495c43cb900e0e4a0d7c4d3267504862ce86fa805f06bc5298121158a2b0c017940b157906be1e5833115860484562802f157a154c0d78a3b0a1615e443c91591bae29e4442883710fa21dc43d8e3f0eba1dbc1cb865b05960d340178121158a16f455f8ac30eba2b043d1871128421b843bb43cb95860484562802f157a154c0d78a3b0a1615e443c91590796371c56043cb835e28ec5618121158a00bc55e85530a1615e443c91591bae29e41c0816f0e420cb410a8a67067e21fa0d7c1211586074c96f8d6c8243048455f81af15850a8643c913b03320dbc71a8155079506be0178abd0aa60f4446c88db233a20dc0d7944506de294a090c1210542294c561802f033a10446e48bba88230a84529819d158200bc55e8ac303a6527451d8885068620dc5dd816f0e520e141cb81d105961a6c15a934d17d10a860178abd0dfe048634d82a0805f2b0c2088a53033200bc53c869f0fde43e2017c02f158a048453387bd242e28ea3dec02f158a1044529890f121a52549098ac106622622090c41114a6048451d827d867e484a090c02f158a10445298ce115820784048402f8822294c1b78653105e0e44198839305961fac3ba8d6d10b62b043af8199240228ec0ab833f220a299c2698215005e05ec035827d0c5a511455f402f8822294c1b7875f0eea35b4183885b1582480451d8d8703321fd441483670502194c41783930596065433d8391067e299c10a82c3066220ac16f87210656055c88287170e32243c486812103de206440b87bd101a04d43f38025005e237c05594451d761e7c55f485b8822294ca4a809103c228ea087c487021d0e76455839c8823104455f91d311922b0a208d1d31586216c6b681d725c22a6c2ad879d268610442c6858f15522ad42778469078a103c945485b9586075c8e98a7910b6217471f88e51bae2b149a194531551352628e858d8ab6075c2c642a18f320a841c18d5f158523264648aa91caa358446d48c994f2357c5608715066e2eec46491db1536489c8f48d48919335844644d6d94f2357c560833723fe2b126afca7906da357c562930511d2358641b869e9abf29e45dd88b50ab628ec4528335242635260eb8a528d3f2eec53c89511b9e0cc419b833314762b04533851f0d3e2b149478a5302c6076c95e469f921e243438e8dcb0f361c046d48b6d0eca1a7c9844bbb94f20db455e85531a9628ec6a48d5f12a20e4c19b83331582299c6b08a9b0a0e15e443c9159246e2eec5624d618a4a154c487890d0c62025c1688abf11a22b149828e4711ce1bcc8ce9181266615ea6afc553121e24344178835227645648ce92fd246e4e24a4e8a53158a14145608881035e2afa6a5c5530a16201c6e74d49957a29e41988951106a46749c4949d0a162b041ac8a3a93130e0c4c441af8af606bc234911499c32a2c5ddc8b5157a1494487890d028623441ac8db7157e2b0c529855319c229e40b3819906de230c1c982d3177533861ac8525028636dc5298ac3121e24344688abf116a2af4658c37325fa1d7c89d86b49777529c53348b58f36220a3a6c38725011d0628f92908e57058c389c1430d9f0d648c245bd958616f453c83750d9d16f656183710b791bfe56086fd80fa0242367ca7903824c122decabd0aa61d749a78a530b7a1ad2326c50922b6371a322c16f15ed18e61b88713288916f68ac85bd0ef517d61c090fa8383070447445d5866a46ca2e6c711068644722dec681070243ec55a453d82de3f6a27ed3550f2d12fe1a191fe89730ddc25c9244893719bc2dd43f3a20e227a18dc557220e51f217ec7050ba61d42150c71d0f2909ce2e6831a83fb28ec533806d153504362eb83c0811710a41ea83a680d309cc1f9806905ee022c08681fd05fa0a846d3829b09361bd41ae449b8c761b647c1828f07d30bac7ce42a1862a3dc414d82a085fb0bf42fc87490e9a0a6c6b98067062a3dc4150c28f1f3907f61758f88821b0a8417b810d03f90c6e1d488b50dfd07a61d488b50df504360f482fd021a0bac6b042fd898212fc6af831505d104363a687490bf2043403341e9854a17e48c38f7d1f9635ac6b68f11006a0c5418d8d351b4e0fa40f48e0d05360a9c0288ff51fda3e9c80083d50ba2) (ReplayFast.packedGroup 6 0x26fc4e3898b0ce6182433090c721a20c2c837478583c2006c441879d05ba019c035851f257a058427f8143265e051c964874d0e4e0b2c45a87410ae61e1425786a301de008c4aa80bd13591e162ad81e10e82121c3f98d7d139227044d489b11aea19846a74727828648040f0801b11061e7428f88b50ade270c4e2872705ba4af40a3839502c221fc3b182e88e4f186c37ad3991915186e96482dc8bf718ec137827103150b3e63180bd17190b1e63b80bd172901fe0488a48808325ac0488a1680370104441879d0a3e07842ad88b50ade050c00d81bb27fe067403f82c70bf60d549648147265e523c30d82d112290b1e0a181e126ae0b441668c1701222dca03fc14303c215cc03f93e526ae0b1c1678c77172a02f464c42c7858e2d9a03fc14303c2147c03f835525924af40a3948f120621fa00dc1430082220c3ce851f03c222d43a0801b0dea4cbc0b2818d020e1cc4806807f0bf707842fd8727148d006e441879d03c21e149f287410a3e156c020801b2402031c0838d6f09f2050c8489357035a116c42247858a3e078444187410ab61e74020801b0286480445a856f04420d5496492bd028e019ca00948f02c22ad40118d3b0b4a16dc2d983a30e160ba400a8305035a094c2a787830f020b02393c1e105a2024460b45fb85a62b3c0488a56858f2fd405e8bec8037030400d92c9044329ac03fca5f059e2a3a00dc0ab018203140d0801f003a006c00681430ade12bc110911b0f02116c897807f212108860a184ff1c3a01fe95e91ae8083220c3ce851f03c2156c45a8741008208840a1835526ae4b2495e8147265e500427f816100fe121c8f8845b262e02ac88d407f86aa523c2b784af058e031427c8023035a2b1403f42c7815603ec3a680f484430104441879d116a08841638097011a0204112855b03c205d4900814306aa06eca47854b26fe4a9c2d285b70b660e7c319870b0ce60c1422782531b22417c85f8f612176426c85181230e5e151e1858822858f025c046808103c2147c6d98145254e0d54a4742218082078403340ad949602f4543406782864ce2020c8830f3a078445a87410082050c0c582fb276e019c24c93e50c763ee40568a6714c2183c54f40ad959e151c5364067808207840a1818b015a0bec9db82f70ab606ec0d083310a3e06340b1816502aa42449938d6f2402220c3ce88b50ae615bc33a85fb1b7218ec110804f0776167c2d08067220608f43c38ba3058e1e122fdc1e10082050c0c582fb04bb4edc34f42218c7613e43c38ba3058e1e14110823c815b01040f081430a3e0634441856f04ba1e0c05681f1008a1c9c43f40ad8ade07840208143212238942b781e10082050c848855b110609743c180ad2402147c0c681630f1205946b7879d116a1d04422890f0bf618ec6d3848d10b5243e42280cb090e088442dc0f5058517ee0f087412402010428f8d6f028606340b2888304ba1e242ad81630ade42443c180ad108a062c19881550f3a22d42fd84af01ea4e946a18047121d211607d80c704420b0a2fdc573091a125433a85fb0f0e0b1c5d145fb8bf61e145ba45fb8bf61e1a3c2d42d17e917ee1b5885b071e20c471f8acf0c1a32a472a8cb884bb0784020851f028606340b181652122062c90088830f3a22d43a085730ade232471282f705f64edc3c28bef108a07cc111825d0b5a17ec93f82c50156429407a80cb091a1e1c5d182c710b731ac3068c98908b22d40f088830082050c0c582fb276e1e142b790911c4a1d043ce82f717de06b42ad823d108a18ea3c2c04103c2050c2b790911c4a06b428f818d02ca48042ad88830f3a22d43a087850c76369c422d22708b60b023c2c04103c2050c2b790911c4a1d0428f8883035a06340b181650ab61e149f28487018a10d407a8ac30a9d1e1602081e10286062c17d93b705ee15bc8488e250e82147c441879d119206b40c6816302ca156c45a845b058a02ac07d80f5091a1e143c38ba306de38cc122902e8f0f40cc55e90ba8f0b301c3c2836f17462fcc85d445b8ade1e04056845b0a9d1e1685490ad0d5242aa393c5a5040d17f642287cf00e1067e2b78d1e808307843a08aa9025601040478abf244e220c3ce8675153501060f08741033e03fc020885a8a8f1834550445d82ca38a2163c0bd17f5067e554812b03c21e142ad81bb033a065c9ff8741116a220c3ce94831d063ee45d180411e1a0174059809d08ba1c3c01f8f6f033e1e5c39382230582223c465419f9e1a0dac15b8dc51f0e08b452f404183c22aa4095855b0f0a06ec0cf81a111061e7428f88b5019e0b1c90080410bfa2a2a163caa9025607843c293ff110622d43ce82c70f2e156c0dd85470a3e15bc0208a53207628ea163c0cf058d1e160f087411106147c01d81070e6202740b2806300c215bc6ad89890a050b1e3c387290f0a0b1a55fc0ff00ba156c04e9227091a02cc0dd80ab262d02ce059819d01e92aa60f081431e852a6e0f08741116a220c3ce851f0ab601040a1856f155206ec0838a9b157e0fac91380cd28ba02c4560940121ea2b163c18ac38f020b1255fc107235e402c04e80cd03060bdc0318435157d2b060c182f7157f35ec42f4abd851e41fa54dcaa90ab607840a18a9b03752ad621e83f127320ef254dcd5b1f7602bc54d4aa98a3e078444188b50ab6)) (q (ReplayFast.packedGroup 6 0x26c028820e810309647c285eb007605d4040863d01564fdc785463d9c2e04b47ce811f000e07dc01192850b6e0c1c17445fb820a00ec04e805100c24fc47c241c98b960a3c14a8f9b05323a040158dfd03f2300c106880322fa041401d865b04e2313c31e809d0e62402c0308f0b0a4a3e142fd822903921b1c7d4463d851e00ac6fe85cb03f2196c1e783f707fa18f47d18429074d313e01d80a123520f3c1fb80cd0c7a0ffe21183a6841b041401d820d21b208941218f851f4a34d403084fb02ce02741ff818e988f4f7c13883f7276e028261fc0590c350fa630a85eb0bd23e141538fa880570a3c14c8e81052a196c6238c3f036e2fbc0bb8f9f00560bec7d5402b852a0a3c32d82991d02311c61f81b717de05dc7cf83e90cb60a5414782991d02311c0db8bef0b9e20043f2802b024604d2623c1b7188d30fe14782991d022eec2e5802b187e0832623c245048208ac7d280691f3d30fe40087e5026d30ae03a80070259300e7b9828f1f3d2fee41e8875074e198c30a4bf39aae0a3c6b54befa03e3d025f6cfa5051e3fea5f4c5d7077f011c1df914522bd2eee0db8f4091373d047ce8f9f00661eb444d4b85807e353259bc80b0a812b1617f943e90331cbc7d246679ace04da332cac3158219943338fa7050e3df40db830128b21a7a333c29505163db402281b71e820c04a2c8fab0b8e0bb47ce86670cd20bdc7cf93011f4200dc8b646679e8251647d58b0f26023e82332cac315823e6c7dd8d5d1ab60a3c7b78045036e06e47a190f50cca206433382ed06023ebc7df9459158a2c3e01b85a8903306dc02282ed05ee206463d8faf1f620c2c19a83331f0e2cec6018253031519960db8f43008a19a433282ed06020bdc40c8faf28b23ec4185830902463e1c7d98fc10f0609fc103915f04a63ed46ff803702ee39b240ccf4305da0c047d78fbf28b2048c899881922fa1f8c562d3011f692b0e561829705223e6a561cfa705123eea560ce831d1e0a2c7404abd998e05142658cd8956b079403c498b83ba2982460d319118105166638ab5028a333c39681e110b602449ee8bb5033a4bba0a2c6fd176a262c59e8519028a3d546db4ab5967a262e663898b156a333c03e8abd17692ad64c581d7156a2ed24c5c72d166e02445da83430e5a1e8c7ef8ab305f6262c3284abf9a9630fa55ec1d515652ad60488ab300fa078c667498b89de262a554d27d07792a7e0f0874089b7136c26c9104953723843fa876109ba38d2545c55f037529f61a1942494cf4a5c04d803b0375298607392dc94a7077c03c4a3b86ee12324e3c3770ca649124e1c1990ff5269e1b7833723f64bf24cec7310375266e0b181d31317039c8064989866e25424aec19d0ae2255e25e8d768d1b4e6c34643cd8e0e0f320c8c52506b2064248bc07d00f1243e07390fe8e57074c39547898f12316246ec15706862372328c151228510863288420916b077c068478994fa1e2461581df03aa078c5878b85189e06641b7853490ff0dac6d047898f12315c2658c468f131d7c396887f161e216c6278d190de61e2243fcc4718560d0c0488b850e5a00e44cd899d02a24ec41b5887f189e45aca4e487f833a157c0a881bb276212ec9e885131b62192c3d09125087a04243c190f490b7220c0c9c01b0f41050629280c1018e064c03d91f5028205848c24193a14a064a422c0c90ac2067471681ba8f134edc62344098a4210223c2c1f703e60c92393c727202608e4725472783f2091472546f583a6403230dc20f27d6184a2e2c07d017912961c380f30f2e15242a6846709fe0742246c75d23f24b0a09dc16102761b3a1aac215267a1a6c89a414786ae4d12020c3372365006e45a88830f3a006c37a804103c2051c30d82c7a7321a7a0a3c14303c2147c16e92bd028e4cbc0b0891712321fca077c7830a9d010607786f5058e006c441879d03c222d43a6809103c21e140209399175501060a182cb03c21d0428f848705ba4af40a38067265e05840358355008212344b889730fe5010602089690fe512362868609094a1fcc246895c894b257c246c661108d0d564ac89570fe503be37a801b11061e740f0842301de1e149cc40ef8f1207843a08727091a220c2b980bd08461bd4163801b0f3a147c2ad88b52402050c2fd874d17020cdc4228225257a051c033825904c60d5427f85010cea19a4351903f20ca3d8c86890d501de171401a81c9262e3ccc2a684a4908b1bd400d88830f3a0b723c4c573017a1bd43a68a5a8f0f06746e4472783c2220c3ce801b0dea108c393478583c2186a393c7410c3612ba37ac2c700360b2c0f0874108d2220c3ce851f020604449f28db9059e1bd40b387850e4e01e45d58b81066e1c5403c8bc300f22f1c5cf865f223d1c9e45a851f03c2220c3ce87850e82006c163811127ca040c16786f502ce0b2c3938cd11762335c61d837326f61e1c1c792110a5d1c9e393878786623ef23c2cdb927ca07849cc472782ce33c467b82cb178a31241b98cad1ca91bd60a1818c858f006c16581e10e8211a4441879d0a3e22d42b98727020604449f28db9058e0b3e0b190fe858f050c0c5818d0662059c37a8079059e0b1c5c78b9916f61434304865f26551c9e39381432402006c441879d03c222d416e83552592019c12c85fb0f0a07dc2d385b5134e) (q (ReplayFast.packedGroup 6 0xea413d82ff05ee0a941308053009602a415382a3005a0bb42e4839b03da0fa47e68fdd200e048c12686a90bd200221f4c25105ee0bb417f80811a7d0ea6025825105220bfc18082f71cd63a441398e8681031cbc0f48df51e8a1ba404042679f163cfc1398f9684c33c4c78182731e1d0946003804b052200ac73e82611ed609441528f07054e3dfc13384291ef2042c1d3c2dd0dba3e0a133c5c9074e17a43548643107645f443988990d0a44043088f830eea114c39687a10dba3de2130c02b04c237e4125c2390495098613085eb0056012c1488e7d000e180c08282671ee6041417a8f0705ba00ec1f682091aa635442e481b9035a06dc8068f3d0752108c21480cd1ef202c48d786cb07f60fac164850306330c643c58388875301640548209073607b41d3883b10161eac89e812305d639d217ac03b020a02ac39882ad07d245d40664267852239f401d85eb0c060e941988237041e44f478380ab0e620174a3880cd0a4606dc6db848501e90986015804b052239f4128c0370bc5001e02582910056001c01680370bf60944148828b04c60bd2128c2910516099c6ff400780960a2c01580070b2e17ac1308f6f1f0e094412983011f6237fc0408fbe84c3001c2f585970056102c1d48261049e3e2c18080811f2d0ea601580070bd617a42c84007844a012c148828b00560ea400383ff1ede3a0c1338f8705ea09441808fb11f7e1cbc40b81b71e850ffe1d48007044a172402582910c7a093c2a38e7f1e12185c02280ab01f2224c066883d07fd18f601583a9000e3c1c2e5c2a51ed50ea6112820f0b92012c145802b227a172c449883d075117ee73e85e3836e3cf22e5c2250b92185c30a86a90b963dbc7c3825106023ec43978fbe8b97151c2c8cf6b054e3dfa2a3c261049e3e2c39783011f2d102e2058dfb049e37e2205c25904c63daa107c5c910122fec4084007844a092c2e4804b05220a2c01582f504ce098c13683151cfa300c21183a7036e20ec420917d1e7a202c3f28899041e1f9c30b8007229d099e7b78e8304ce0c047d881b71f7e09cc7a1431584c639f4783803b020a4b8a17acdf91bfe376c1308e03060206dc7088df504e71cbc0f4424b8bd60f5c01685c919ce150433193ec83d300dc2e4820d04e607a48be86610b2e226430841c9846e3022040c72f0b9200b41268081074e19a433186f911661862040c84122fa1ee444c86f90cc21862025c0811f42172402583cf005607247b6420d806e0ea20e4c24b05fe00dc7a0408180960f3c0158f6d0bca195c11281c91f3e02046fe8d37170a094c7d28f9b1f0a16fc35985eb0c2a224418082ed10161fc47d58f9d0dd2102a040c1c91f3e00ac7b6808106023eaa0e4c02b05ee3db2040c02b1eda195c112804b079e02047c2824f04aa3e6c7d286b30e5e186417f889311323d043f087cd005205dc615408180563db432b822500960f3c02a80811e8200a40bb80750f8e0724099c12321bd020601582ff1ed9012e0158f6d010237f4099820d044a099412782611f4a3e147cf83151f420bfc0258fab0e5e3d040bb82ed1f3a048c2a3404b80960bd47a08f9d0a6f00a40bb812308af385c86f87de862b04cc0158f6d041a09947d280810b7e37f41eb802d04970bfc180824b1e8108360408dfd00563db432b8fa10b9200b418a8fa50bb213dc1038e8100920c042178f411f5608343f1431580563db417f80811bfa00ac7b686571f420f5c01685c91e820c5474089b3041b0c041068faa862b195c7d085c904f6092e7d583a9041b0bb417b8f9d0f5a3e7a099c0811bfa00ac7b6865b15863e6c560813309ee195c7d28fa105fe0bdc1eb824b1e823e7c0c5817715e904ce32d8ac3158206dc112802b1eda0c047d585c7010237f47a0802905da0bdc7ce8f9f02461ba40bb81330fbe1fa486f87591f0a1bec12a881883930bb47ce408180563db432d803f1a6e3e942df808115863e6c56086b306023eac0e4822504a6099c7c28f9f0bd61cbc30988911126202c41e93f71e1603dc02e866501364edc0db842311763d043f18fa083930c047d58ac3158234dc7d286571f420bb417f82f71f3a3d047cf86e9006e1cbc3d681e90fc60f4c2118fa3020e1992040c02b1eda34dc7d285bf007e2e1413185e30bca3eac7d080811d020bb417f82f71135020608291af014203340ba814308463d043f180370ccd00ae32d8bf3052a172c14782991ab23e6c740802b1bfa00ec082808104da0b741f681c9013a0284398805100c601840c281890a063e145f7803500622fb411685eb0a6e083a018c6c70061072601d8f9b020a09b41f682dd0d4e35645f983cf041a03340d681b708ae0c541f48f851e1607247d2916f03f10fb602f818301310fa61549178862b09b401d81f300c213ec0c1818906420c5418e9403280e008a106c3cf1f3609b408282dd0d4e35645f98013015646a47858183030a06240fc8bed03923e141a5832083f31b1c1f680690a060824018c0310591072611685eb00b24fba040c28f05323a0404080351775020614782991d022eec0fc8c03051e00ac6fe82991d020a547cd85cb0cb604ac10687ff1002200c402880b0fca45f443a81c917da090c04083cf07d20f3c147802b1bfa172c32d86630d620e9c7d183f10b210206082803b0bf609647c285eb0102) (ReplayFast.packedGroup 6 0x17941768657044a0c0417f8291170a0994127803704a207246ed8e871d1a3a447358e85041a39fa128cff31faa3f1c7fb8e191e963e3c106c30b0e5e05dc0918822839310f41df40378cae093c13285e5170a0bb411282ff006e3d347e48e0b1fae14dc7c8412f8f8e01ba01bc657049e17945c282ed044a0c0417f86b1006e102c2a38f3f1f123e2c096c3d90c3205dc01480818246224c3f0812c806f1ac42df82250bd600247018e111c021cbc018c20d261d00260e48d14800b001c0258291051600ac17b80090b7e35447b78e7d1eee011c01b80051ef210f406681b9035a06dc05880ab00620e9c11282571ed617ac2a0881110ea01a41e786150c2e1a9c354872d1f063dfc22d87a080d30ef494a9417113e12d425684eb0d96119a018cf791bf20fc40404005806e011c6a98d51006237e413683ed000a3dac03084fb013a06241f38503063a0c82002c26d05ea3c1c16e804707da1ac42348d531aa216fc30186430cb604bc3ef8891000a0f3c05091af013a0624066806308ba06e40d68741087201a436f885f0e7e1e8a002c0590bd600141098811105a50440348f7e800b17ac308872d04da07b4183835d02ea061417d82eb1e7a3e047b886e91f061b247bf84532202228c44580051c2d04be78380590bd6202c4398213025e50447bf412f8d360aac7ba81cf06f60de41b68b9a80631ac42df83d900623c1c09782a51ed609441568f7e84a317a430a81c9966e2242097c2390b9500c603580cf0152014c01840378b7e041407c810b1bf23c1c7bc80a900a61ac4018c0311efe114c880803701a900c66fc8f0707b200c41538f6a80d31b247c140318bd608e430a93eb22790026321800905ee3dbc73e8f7b1eee09bc2eb812f1ef20be40348055006203e478380a9039201447bf85f30c6a1d2460a40518d5601420e4c6a70d8e3dfc028c5f108a603543438037905a1f72018c03105b900b6023917721e9001e0258291051600ac0038051006e0bdc01685c91ede39f47bd826f025e3de421483d5011620fc432803105ba03e478384911efe0aac7ba835f05d63dc2097c6db0b6100de028806b000e012c01581c918063dec01b818b025d083e029802d0b920f542fe808a825f3cf40bb828b1ede00b41cd812f05e23dc4091917103f307e478382a51ed608d486f412f874a3cf40bb82911cfa04bc1458f6f169a19840188b48806f00ac0e4804b052200da0fcc1ed0152014c3d541c980a2001c025829103923a340db83011ffe3f5c0168f4d02ee07a41768fc883d317240f441c980a200b42e4804b05220a2c17f81f91d0e39ac0bb830105da3a4474291b5024607220fcc2ff005a172427b830104ca0bb47d88f431f7e3ebc0bb81e982461d1c0e4c6691cd90146003804b05220a2c015800900a207246ff8ddb1a46382a0e4cd371fae0c047ff82ff05da3d340f48fc880a300ac6fc802b000e3dec025828b1ede0a4473e8271020a0b74003802b1ef6012c1458f6f00631b647c1400985ee35446a98f6f1cfa37e47bd826d007604141f6916f05ba0bd400480a1013a0184018845c80130be40fc400780960a44145802b000e0f3c1eb83d300a20024040c2f71aa2354c7b78e7d1bf23de4040826d00760b7405091af013a1cc41f686cb0312033403080630dea0b2422e8435087e06b418c405185fe00de0db8e7c8013001c1eb83cf00960a44145802b00123cf46fa8f471cd63d0c131803f29160414050809d20160bb47a8932500c205942928f450e5e3cfc195823706162f9a004c00707a60f5c1e783a50736012c148828b005600dc0048f6f1cfa37e46018081007601447b882f11f0204bc397820f0142027480580610a4a07247b5420f852239f46fc803b05163dbc01b82250816083c783831500ba108c04d87e302ea199a107c5eb0b92016489e861b1012198c41e87e280a337e401d81ed0246083c70b81750142026c112840b00a201742f58f07227a02a4a52420f824637e401d81ed0fbe1f94106809d0e62014478380a90f6d08364058225081617ac18587e6825f06e42674009806e001c1eb83cf0736012c148828b03da0c0417680091f7e38447e68e9104c600fc082809d0e62048c05080511e2605d405492571c2d00261768037000e0f5c1e7839b00960a4414581ed0012380c7d88e871f86098c01f8105013a1cc409180a100a23c3c0ba80a9025d00261768037000e0f4c1eb83cf0b92012c1488009041a376c7458e8504c604443d680a1075605d433491b4841b1cbc022808103d23804131809d0142402c0308165230a14640e48f8883d300dc2e487ad075619a45874081820a042c7044009806e001c1e983d70b92012c148828b0cb63a0c6ff8fb71f5e041c3d6866508460eaa003c04b051600ac0038f6f06020bfc17b8fbf1e8609cc7d84007800e012c32181ed04a20ea4022827b040e0bfc17682f70b3e002417a82610152092c13385eb00b202047a88fcd1fba00dc1858237041e084a040c5c90736020401b820d03d220ec39787ab02463f0a040cf451e8e1ba439780808497041403084fb044602740b391f2810317ac11b886e8013094400383a905ee0bb417f827b0012380c0408e108013094400383a905ee0bfc13d80090496099a004c00704a20ea413d82ff05da0bdc0048f5101023d1a004c00704a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ac26443dda426065419f868107ba132c4fd43dd821a0f744be41738022008400f801902e6253c386943687bb14743cf91cc87af078c8e243d38996280a038c5b7005e16cc3b38c690abe280c01785b70b660efc3b38c690ab61d7c03885d5133206d496f407186e216dc2d9876718d2157c2ad8d9f0ac24e246a5887b1c7e01c4a29899080e3221441b8391067e221441b839106620e040388da111ed09ce1e2847104e605fc1ee85c3067e4ad21a8c35100e109ee3b086810ef500be1df827b06de066429a802f054f132c4fc402f8a3a1e6c44e84cb005d09ee13d83bf054e259c3cd851d079b227447a42a7873e154c285938910f638fc34986f31b2a258a0b9c1750022008400f801902e60a9c1e6894f1a96259a1e6c36f0332484c29a833513310efe2658a008753148425943a7922a39544844347873e0e8c2b08446863b1c7418e427b84f60c5218ec799232509ee1a38d49068e0c7450089f91b3e1c746a59389132a21e40b7827b061a0e140c085210a9a51a44e781d10cf611c422c4347863a1c743cc879b140227ec4fc8d9f1a964e244ca888504f620dc3a5807112fe0c8619f8cdc863b145c6d943198e420a9a18ac9ed073e36c44f6831913ea0c5449889b113de0c744af837705e6132c4f8431d936200e418c89f513e60c5449889ef0a164e2443c91591bae264c2a9816f063a19344f8431d8a2e1c84a03431993de0c5449889b10632257c4f98d4b1326467c4854319862a24c44d8819906de14d44f94315873e34ec4f643098072348217ac70702610ab62ab8d7c8557154c2de41318a3204c2153c56b0a3a501a13dc57102de501a139c507249509c61388293051a41e2138ced3050e3b0a137c21505b909b674e8ec1051e3ba2135c6890b2a1a2a028c64100a1099e32491a084cb14743cd874e84c710f455442619da23a741438ec084af052c9014253a712134c94e42518d024022127c2850589093611d9060849718243e0423f81e612ba106c229214104363908351021907e60f1807883930e1c6d041378f3a1a62098c14b099900b695e802c825b052c1e6412789ae329c9cc411f8f32160a086c51d0f3e1382082c46f0cbe1d74245868101f3203446740f582c61bd2058d3dd10b5020615682ab039901de8fc877a80eb077447f407182de1c849674069870a51a2030c1f303e209da00ec017003a03d4486404b8e3e18743ab4045803200840b99406806f418c11f90588063079447f402d82c6074c806819d133a0632015c06b221500262e986bf0ce5001ea3987670dde0c12002c02b00960a440048e7d000e3ddc0028c0305163dbc01b8f79005a041407c8df91e0e014c0db80c91e7a05dc014803100de01c412683cf1ef6175c9724031836e3cf401481770f921f3c3f088751c2e3dc41788f8117d23dec358872f07b2093430c402d8056012c14880091cfa001c7bb800518060a2c7b780310e5a00dc6a98d51037206b40db802d008a3dec2eb80610dd61c2c32585431f050186396804717d23e0c2a19227282e0432022c72d0e5e3e047c182f10bc21bac3858f710c961e8c3c1835f1ee900c6004802b00960a2c7b782911cfa001460180071eee00dc7bc80471aa635440228f7100d23dec2df86b1037206b40db802d1e7a0c1437580611efe17a401883d902ee00a4040861080c3354c6a891210ece1e047c140319bf217a40308f0705ea089401840618bd237e403a840b1ed6504403088a3013a22541e7861080eb17ac11b8c3e80d300ac02580050012300c0038f7705163dbc1488e7d008a3dc402381b7060a01a46fc83f704e24f7c05084c3201501a679e8123052239f4023828b1ede01ac0bb80290316385c3ef81f9128624f433087070e861cec49c91650219011601b8f79008e0e7c6a98d5103ee0bbc1788f3d008a3dec2eb81b9035a311c0168df903161bbc0bb8af91efe1aac7c186d905ba2d6431884cb0219011601b8f790d620bc47c085c705de3cf40fb8047073e354c6a881b9035a00b42a486ef00ea0114034889102ea05dc4058df909f63dac2f5913d1e0e02ac02e9471019a008c04d8127244e0fd41f38f8310be0b5c3d240759aa63544112824d046e37e47b58061049613ec04e821f0a460ba4093832080d31ac42e38f3d008a224c44b87e1104a0d1c18382e9023e04c2022c6190c260f642f385eb1bf2102c1258f6a806f011c085843d07de03347bd81b9036e02c40558f3d00d23c1c1e783f11bf205dc014824d00a601d43e487e1026d0026002800700960a4414580371f6a3a247e983011fde348c7f5872f00123fa408581b71e920bb47e28123008a3fc436e82dd044a098c41181771c0d0116184830b1fc20a8c7c6400985223a240db828b1f6a0a447448d231fd61ac402283011fde3f4c39785c71e92002410382ed0b3e3f14374812300ee381c1258f8d0bd608dc0e44077849a04b2004c2911d120a2c7da8d231fd60894131824f1c0e00247c64037800a012c148828b0056195c17f8301044a0bb401b8e831f623efc7a18faf0b8e1ba409180771f6e08347dc826b04aa37fc7c381770052115a106c1230dd2171c11286b10e5e04b46ff82531f0e17ac0e4c30b0c2607bc8a58892825b1cbc0964077809a195c112843d07de455c9f38fb9079e37fc39786fb02ee01dc3e688b6806f) (ReplayFast.packedGroup 6 0xe6449f809112450e6648c8347a92a258a184d4b3095215ac25e855b03c635dc325819d059f27f403c896281df366c49740d181a2274401789d513ae1d7c1cf8d190de609c44e740d181a203bc18a850728be21e40c08dad019e44ec2a8840f012a00bc1a383090732267c1b682cf25f625ba167c2cf127e352c5114399873225bc0b790fe8733370451143098a0e517c43c81811b5a033c2db85a5061243fc16784ef02de36cc3858a01055a352c49943098a0e517c43c91591b8e0604990867b1b5a033c442883710f638fc1cc807906110e662e2830992ee25cc2a8875f0eda26243798308868f0344077847712390c261cf82ad07ce09c44b142ad873e09c44ca40ef862a03441568909062a00bc04a80d1055a0c242d9801f050a0c542388507005e0b8c4428837073203bc16583470726160c1b688fc81df03bc18a84710a0e0b8c43d8e3f10f2060434d8561058a033c9f185310a5224743b7865b036612da1ccc36b07060e4448c833711f90d1e36e86d3068d03be18a84710a0e0b8c43d8e3f10f20604002839901de033c9f185310a521dbc48e40ef8d3615bc2b083a3097a0f741a384b70dba03ba1eec69b0ade15841cf83a3097a1b44369844901df0b140d680ee873300147fc8fad200a1b542208fc105123a4a184c5b3003e0a142b0839f074612f43d180391aee06b40d4844f08923a4c7d686d505123f02156c4711b3627a43af8553277a21ec71f876d0de60e7c4f0827182a24de2068c0d10612278a127c36d1681034601780d11221067e25e83a10a32067a068ca0b017a259c48784ef1b6627e204cc099080502564818095005e03444de824f04e225540fc89c484e325ec4e2831503ba09c43ce89c11a56298430589a9131a14342398679118a21241f0806d12560ab44da427183ba0fb2127c02f138a03444de89cb049e16cc2db8398849f1c444aa8ab5286e24aa068c02f138a0c5406883e907ba09c412743e988ea11b41f442718aa226b40ce8270849f27144e587110ec214242d9801f26d615dc1b5887922b2039c3bb867b0d02270416c824e81a300bc04a831501a2255448b89c481a303444d489b507df14546d940d192f6271423889c9277a21f443b8679233e263204ac02f138a240c04a892b14a625540ec80d087db4f444da4095920600bc04a89c107da26f425489c507de25540ee864b13690fbe2548157250e272c3ce868f13690fb64e08c71135a0e7c9c389a908ee27221f4cc7113590d8e25481dd0c95025601789c507d2263419e81590e2a02542888903062a15941cf836313520f1423988c70a4e26d44098db113790d8e353802f138a0c5469589bd08ea0d8c40943e9920600bc4e2919512aa01e44aa807d03c626f204ac903005e27141cf83a10c0618244d48095080e14544da43e7870a1df21eec91712a90f4e2898db2879b0e7c1d0851b0946471a1dfd3cb0b190d8e2a989c886330e14186816f222d00be01784cb136909ce1cf83a30ac23552138c571097a15846bb417384e240bc81182891d3d01c60ee91c4808b1e6c44e402f805e01c44a2804500e209cc2b58d2113450116038827302e60d8c017804500364a3c5154045860e14742b580450e3a4a3c4a4407184e614742b5817306c606640178315077e01c449380450e3a46f44a440718a3a01c449783d711e501c62d985a50846103c2aa8071127619c40828e550cbe2524467879b1ba24d02038c8f306de066418c8155002200643cf8071021a12a44968925013e11ac4e191b9048e394a1dfc273077e15ac690839f1a7626521dfc2730ad634840b9836303320c542d985ad077e220c00d879f07121a941e991bd07990f4e25e856b0ab6006c6bb88830f3e0dbc2d985a50cc219cc86d81ad0d0212dc4f543cd8f361e7c50f43bf873e220c3cd879f1a761554501810513f50c266cd891084e709cc017893702e60d8c184899902be06641b791b90666260c45a891087331d9c2ad8c6886c70c541398967005e248c1b1896b0032007c00880210ad634844a7836d0b6616b454f801b08d225dc35283890d023f921b1c79f11050a9e1b8827a84e70c540b98273054e0e7c69d8a00854f1d7c2a9839906c60dbc0cc8df1054e057c18489a486c70e640088021003e00641b1897710f2456491b8309129d0e666d581550aa60e7c153836310f638fc34986f30262258a1b1c55327b615ec4ac84691a7223d2153c5530ebe0dbc0cc8e3513861fd44148e3f05434a8c1b3427382e600bc18a8923033209cc3af85530d2e252438e82a710f20a8489d90f9124d0a9e9ed82a70af50a861c182a084e700bc4a24173805e09cc0b984cb12650a9e496846908ea34a449d4273805e16cc2db87670e5631a42af893282e7058c6d54071894634a2017c02f062a0efc03883d306e21d7c2ea8173079a09cc0cc8535054d09ce1ee833f06621d7c2ea817306e21cb41cc88eb12ce2534285938923be069443c887d110a138c38c87170de6456492191c1106e460c3bd827b07262564341896b059609cc10a862d06c50f761b8875f24260e4488e8967106a134c24443cd897a0efc017856b062a156c6bb81970a3a01c41e9875f0aca0f742078555020a0f9c4b5879f07990f9e1b88a9b09b621aa1eec4bd077e00bc2b583150ab635dc0cb851d00e20f4c1cf83dd12c6)) (q (ReplayFast.packedGroup 6 0x39c2187cde1051637a2108c23104210c2e756828b1d6d084601483e900aa08441458ecb0bba203c3e6806f02ee0bdc187421180aa00a41f48eff0bba203c3e6806f02ee0bdc69841ef825e0fa469b82970512425471790572132009c02a85dd04620bfc4078f5b0f9a346c03783d502ee41ec1f782690cad04be0f78ed920be090c81a8d3705fe38e47b0805500523b64121903505da0bdc097909a83df07bc1218291203a415469b82ff1c563d64014805505da0bdc83a812f87da0c2c091823502ee350409741ef9db63af4757828f0be23a6469b82ff1bc639cc176830105ee3b3c76e83ed0616048c3748235042245340f743ef861e34c4144908a87db0c3c85143e987d20a4c14b8289204d0fa61f38ea7050e3b221f3c28b052a3a5a1f0c341066e2d921eec5611b9905160a28cd8879b3d7471881772119014602c8050877f022c1ea883f10ca1242028c0a700a10e9e392917284c309841d3902d051240821d3c293051a41da1cfc55b26d90e661ac91d08637009ca07413f8a260c6a045c5c9011503be077813e84cb1c7413240098c8e00221a3cd8100410c566968020861334cc01042e39b120082042c00b01090b3e0ea93a883cb079495442ada61628fa139c507117909462ab92f2849306642a988be84870a641469080846f0a545f842338aba44b2116d031052e3a8a106c22f207e0a5c74e4037806e0834119822f046e40ca01bc22d006e08ec121905c845b4044807824920290836113822d041900360fa939d001a13e400c80f102d900360fa800d003e02d40b641a78b42003414240df9c42037c35686af1ff5037e7dd86a91f71034e35184a481a30e1c35180f30d1a12943bf84fc812b16cc2d280948133058c06f40958ce635fa038c82f2889019e0028fba805f1474038402b8c1a0f82010c09900ce00840d380d1012a00bc18a85b30b5a034c015827312ce24448cf81d50d4a284c3d3825084e734ac8e988f480570e7c1d080bd04e6146c6958909244e12640f08403005623ca04cc0670042069c0688095005e026405e82731a5652a447e4273922203bc4f1409980ce0084068802f0132266469588fc813300bc04a80d10042019c069809912ce34ac47a4099813220c471f82731222075c91383a7123909ce69580ef13c6395450740d3922a34ac503409986da5112033c021034e034404a802f062a142404c806704e6034c291830905c621e447a913b25fa23f2033c099012a0344017806701a70fbc4ca89331a962802033c09303be019c6ce409981a60262139c4751229026604c891c81a702640d3891701a607544b940d3862a025406881a701de034c48b809904e6467c4b94273a5be25da077c0c904e502660d3802101a21d7c1cf949d1a3221ec3798e3f059e0f444fd4021862a025406881a700420264077839f123a1d7c68c86f3059e1a7a077cd9b1112034c077919f122e0fbc4b140ef9b361424077814528be21e489d9197232a25da069c50906e21c4406991df08da27a2077c0ef129211b406940998042069c06882ad013224dc1a38d9b13c60e64509919f017a259a1ccc711286e46544b3434781a20ab404c8910855b0d1c0684021834e034404a8021055a0d1e9ee888912210c262b8816325020e1ca4842ad8132266449b8511073e26244198877295e1bcc16789f8813336e404c4021834e034404a83150a12008418482e310f638fc4d1875f0aa61db437982ac861311b447e8d9b13210b3e28a93c0804300841f7869e80430cdc38a8509073e004401083a1003e00646cd84a7131220cc41a8877233a1cdca2f860308021a5204cc39f00220e8400c851b079a128c04c413183b2058c09841a7805e03441f789fc80ef1d841b8868100ed04c61c3939481bf07649ca40d1834e00bc0688095062a1ea406f89fb0262282c4ea8437144611d443493bc8263069c017809501a21ea406f89f9034e00bc04a80d10f52037c5008315005e025406881a70f52037c4fd84750ed219da06fc02f062a0e7c06f89d3142e281c50d84710aa64ef443c887b22b238fc6e38693143e1bcc098893b292a352c3f6896b0f1214f44c240df805e0c541678a0b13aa288c23a80df27790b3e2af82cf005e18cc18a8d7d126e24b46a2847121d612ac6b284b2859f00bc319839f0686157c167875f02a2133c379830905f6434a184cd190bbd0b3e1a18a0f210e275a0d3c56b097a156c0d382cf033a35da167c1a70ae6034404a802f059e25ac50b8a1f1b8e02f447389e5102a4b9c49d93e512290b3e0d38095005e0c5416789d5144e25bc15388e511ce217440a913725ce279c49f93e512310b3e2d980d10b5a069c352802f0c660c54167895912ee11cc304868108aa43a44ad849f11e90b3e04a85b301a216b40d386a5005e18cc167850d0c1207e41848343290e247a184c31511e618240f08ffd0d02247a167c573017a27644e68dc711ce2054973892d27ca24120d3c02f0612078c0d383d3059d069e2ad8c6901ce069a184c3d30d3d069e0eb900d039a13bc3c1858c81a3025401780d10612069c1a3801b11e62464a4a88f4868f1e741df41a78ab600bc2d985b707a61d9c63481a712320d1c2ad85b70b661d9c63489630ae602f404881e1125d069e2ad85b70b661d9c63484bd0ad635dc1e9839f074612742248a9f034e) (ReplayFast.packedGroup 6 0x42141468ede842342ac1479078841f06648df92fc841b08348228287211d083614593a083ff0b2c829829505263c020fdc55b0b1d036e0ea819d01c2036c90681ba83df162c2c7851d0f4107b64388dd683d7067493141e987d240d4840828d1db106be1c9882f106a069e8ac919d04a506261668a6c830f0dbc1b68b86830b0cdc90e8736829f053c0c2902305223a7a0c2c299051e3b0a0a7ceef208a0a3484740d781ae2bc40a7418384da0a4414c902082ff06c487b414f867e0ccc588413383320dbc904412f8a421c743cc926a824b05bc1c0931a822f48840bf40d781ae2bcc5788afe81af035c5ef833d17e9035e19a8af117cd03568b2852105f61d3a05fc7970d921e42054c0051d1e3e9c1468f7c80ab01542a083d900520f0a053c709234d02963b18765231a4eca045c1f303ea0b02039c88d132d01be0cc88a880b722344d0405982c6076c0e5405783fe19d2028c16f01ce0742026c65f0f263952024c76106e20e4488e81af106900ce1de81a70775009e40d9132804b139ca3340018dae1b3436186d9025e01240008ed9217a42dc79880a708a600948598027006640d412180b90ac21132019cd370cae38e4112825500a607b482f4027814e3afc71c805301aa1f643da8027206a195c3179156804f090c157905f04564fea012c6d90d861b3436b812f0092000479890b7217a114c76c80a7074a00cc215856d004a34dc81a82430ba20abc82f805901aa1f6441f83aa804b3b6485b842b1e6242f422981171c722a9c1ea8da5152d000602486d90d861b3436b812f000242e47978ed705220a6483e9031055e02e469b82ff0886416c2318025022e3d7c01380550ada42c42178aa7009a089413493fb0422427a026c2f714c608d484f400180921b6436186cd0dae04bc0008e6105220a647938f19055e02e469b8f21022e37bc0128f2d0ada02a411a82f71e5500962ec804c8003012436c86c30d9a1b5c35380011db60a4414c9083206e02e42ec8d371c76009485a804d8cae0134317830b07810096053842d0b920f548a0400180a2000475782af1d7a0a3c74c85d91a6e095432b82071bc63b5401281ee8003114c320860306d60a4414c842d014e00043ec87d70fba01bc443841510ce20b447088e3090211fc052868704d6490c2b185930b32166c2f785ed0cd6154c3ae805b109e21ac02b81250f6600cc01383de80b736341578d968003029c216845301aa035c000805300b6015c039808b017e2282045c42d0c821a1c13585ed0116029443180bf8f6202fa052c4810a0e11fa045c56909ca1efc3fe88e7227d01ce6bc8d371a2501be32087d70fba221c416868704d6164c2f6929d0cd50146229864100b217c40ec868711461ed441f8213060e0144112806f0bb234dc32b82071bc63b54012808a80df349469382251d3208a411581fb1da2378c3a4835d02ea06240c2818305d60bec2fb8e731d9e3b740a781e91da9012636c86c30d9a1b5c09786030d4e01241578133014a0a54037822d1cb63aa474a864108a601642f880b903b21a1c23182cd046208344518a891bba1d243da81191906084c0c3825b163101be36b86c31a6e01cc2218efb1d6a08c402a85dd05fe203c73b87cd005201bc0bb82f71dc901ce69b86d70d9a1b0c0f58e5d1bb239a417f823100aa177472c80b91012203c014883d0f9a022c0398e63079e0c3a0f5c6d90dae34dc08b86cd0d8607ac75c8deb05fe08c473d80b9044618bc1348eeb02ee083c77a830fa2a60c2e8ab855d0899088e36186570ada3bd42148a6283d734dc2ec864103d6089432b8207004a088c118822f05ee3792111cddf1d6607be21483be83d7114c36c86d71a6e045c36186a703b2377c17f8e6f0172118c5448a650c5e18b41348a99156e3ac41ea833702ee3acc53b8a3922a6059c2be41d98be24fec4568686814b3be477f8eb71cce114c02c85f103b234dc6f480a50bb907662f880591d4e089c9fd80a5901e20443ed882d01aa1a1c052863f050904ce02482af0db21b0c36686d7025e1a9c14982970266405c78f904b20a201642f880a708a602e406a84630fb21f743da882d27f6084c1358225059a0834183877515121d241ae838903b20462099c2ff1a6e176415786d70d9a1b0c0f58207044a09a40f780270446014c0998f6721da41b486793fb042305dc10842239e663c947828f3b02ee01542ee8211864601ba099c02700a6084486a90731ed205dc176806f219204cc3e3421180a6029c22980d50fb21ed43e585dd06363d5c0bb906483df000c72b8e271be6029c02c845303db07b49fd41eb8db21b5c69b8117055e1b34361804d0ada07ac0018e571c9237cc2158453154e02e423141eb83d6091c11882f720c907ae026802503de3cdc7b390e321da41b4053805927f60bb41cd81eb1012431409187ae83df02a487290691e6a177402a80a708a607b640787db01a902a61ea842b14c618bc54b40498db21b0c36686d7025e0b0c1f485f90bb234dc12a81170cae081c2b6800b004a01241118317063e0fbc0548297051241ec84a8e2f0856091c53140a9861e091c0f7817701520a2c72f8ec7041e3b12054cec91de6399c77081ed01520e6c029812311e107be1f483f51cf104be15982b7025e0fa469b81ef06160c3c10883f505fe39e21fac28b05fe))) (q (q (ReplayFast.packedGroup 6 0x13ac276860126a5139628e889c89c3299451c806d1531087610e816b004507760ee80e7070e4aea26dc37106da315226bc335242505160ab80bd068626bc0a244d3859a29a2266c33323d108be253822f251908660cc821889932c5c05e8b20898f4ebc52044c39caa4d9c8cb437f8ec60dfa255c5550915117624c8a32831f063c22e837114b9117624c8ade831f0dbc24c837d164905860b0837d06de32720b0cb9506e22f5a05bc4ab19fe198c66640b58a3e15aca0093250316063c22e81610ad607a405c84f9016a02dc08c857f0a9e1954003444786022b1200ac0b9088e113402383c10b42005221dc43b1b0512f6262843b8876192a25bc5a322a912d632a87668967327c03c8b988897195c27b844a895b194c46744ab8cc219a46644449889611242a5840282fb05f420144a5894a19843318c7a894b326c3348c7689371d74a0b88430de64bd446a4247a26e4784123449994be01b4542424d88de093224bc2971dd9073e0b783850e52073a248d4311741122638a83370e6d10061688bd681d7033c07584011771067e2ae91e6814f1d9429d819f0a32052c053448585be1962240c2d115a511fe90b8a8088db362c894922488d711cc303441b866e44c4a57432f883637320e7c32f039d10be38a8337243a1cd21f3c391225230ca124c36f0491098e0238262820b155408243a3846e370a061c0c3085d0896112829707cd0ad615982b487430e841d141eb83aa07aa028c38100a1119e0ef862286ab0e0c1aa414183be0502230cd9b2785117e035872688b70df454d445983a6211222bc0911459095e8f382fb04ad115619b834315b9076622981d886430d0c3058b0b0641110e1c380a488830bbc1789416887f1c248dd443981ba0b12119c2f90871054e0a9823288730beca0b43cf859a0f3a21ac6591835029e05385ba885f12848a34401881e1002215c33323f902a617f80a8874716942db83a288532d7c19a8c5c814b02948f7421986de1fea0b8c17104320caa200c46b256d024e049862b260e1002096c3590e0e04b215cc061046a0ae49a442f587061c3c3c283ba825b486c383814b05ea0d6409681911d7e1d42211c371082b4ee413d440b867e26ea204c721069a1d52203c335067e2f92201c6490ce5100604984a708110eae3f783aa874708d41d193630041039631686c301c90ffe390877087f70d4411043f5904e472a172c38106520cb4172821d118103663ea80d882430cd409043ef890e4a4a1f6d28f18a50f7e3798c411c690f5633a82d129590f3e1688c1687570b341d543c9890e49b21e1c335244230021c5cfc107163f9a197c2eb065d073e39483851a3905b61c381cf273a00840b641cf870e034c0798501039d0efe3d48794877b39049c442db802e07cc00781f1223209dc16d809a87771a8c010918c87570ccc1c6439b89aa131a1b9c37302be1fea1bfc76516d90c36186854d1b910d76297921128890d4e10b91ac86471e2418fc3352482300218dc7a900d10c5e41984e3249100ae015806d0f8a2132187c0eb01720b12185d2fd17810c1e28485530ebe0e3c4188833106a38fc43b919d0ede1cdc3588576852b0d4c3908c1e852700148db4287844e00da136c66d093509ae28084ef06ae18b43aa412186ea142c1c885d50a56201a018c03118e504362ad81d70b1d01161548fc0806301145d58031198e02660e4869e806300c461b80990eba331204cc045175601042ea8cc30e562cca022ccc5008a30dc0868098808b011465f810d198e0ddc1bf93710e362ccc661814306b233148ef8507194a4ca434f410d998a04346608045197e04846588c368243011465f810d19820dbc0cc82490a6a0b4c1358b32821b011465f810d0dfa330a086c10d166627744f088d0821b011465f850b232e44ec43c9389198901160228cc1021a330c3cf91dd0d3d04360228cc1021a331c090879d0b0630da022c04504da330a135d21717f901161358cc7008a1a7a136c1f90d3d09ae0188c3706ee386c038403180623312022c51d0089048634f828303f232fa086d45516662ad434f4099998e00c61b8810d01322ccc34f8bab138e048465f882b156a2ff466182d300623302090c55301324d3c5d5409987020dc40868b3301321a7a086c69f13be276c0908cbf0ec21734661898b1756271c9098a9b03320b2c19f8829032a0d9c5fe867b0502043410a82c3198203ac3408cbc82431d742e685530a1606949c491df10f221ec38b871922b238fc3bd848b0b8e19040904269a2a2096e19a924684ab4674189424d8d021d742aa865f081e203442888cf2961091e1be827a8057143c036802a83b7147c0ed8163031908ee2da85a70fa1060e0c1908b04da0a3481f422f818e024c291927f09ae0f22108c3a30421019612a85f900c908a611a82c0844f08bc11d8d350452429c1139066845308a4126422fa08240e4123822f1c3e34d480d42538476410481c82471c3d08ee1298e43047638f2129c241268d090e07b890c846f0e841d1845f004108461d08211004108d634e80210d21084624b846082db4c640b6420d841a0842118c231046e3df41498e8e84633dbc4658e8283d30fa40f4422d87de0fb2109c213207107a60f48225844a0a6453c42259d320a3c75e4211842240ba111c76103320df49cf92e68427) (ReplayFast.packedGroup 6 0x29fa128c4c725c2126c01980430f3e0d14325849d0da209442ad844704610d1634f84a90f7a047408d84e70192033c5a58bc526f615ac1bb83450fea38fc2458e250009131e24d803300861e7c0d881d703c6078426294170eba296452085d514fe0c044e38425031113160f1869e893700cc3cf84c509362a7a262c0330f3e1e7412084bf0936045c0738ad4897f10d424dc4a915a910d65af8bd91a1e156c2c584ed09de271c9098223059a0cc421482df086909060f18ad4806700cc0ce824125c2126c24e84a909731a7c202c55b0809126e2ad864b0b1613bc241c90f0d3d09460db825088cb12a4231c7bd09de243a229c4a9247510160a88251037506368e98a808067090497080430f3a101454f851f0286473c6b7849d09261b440c6818b21220e2483893990042059417b820d0ad63894019804f2835101612080430f3a101404884530952047432580c91792117e3ae8dc711c21eec018445384821e740488a5d0482114a22ec75d06e2173457244538e22115c6e3869f11c6144c32888770de630ca202c405085a12a403c864b178d10b620684bf15d91036a4a8a42880b2f7403c8ad8848b155401842418b0e2a7c0eb81e30b0a010c3ce8241097e0912120ca4304822912122d49514b909063ae8041145a28c402982cd145e1a7c21283010ca107161a18a5b15b2055c4d740438f3e071402182d9152104062ad80db09de1ef2021c0430dba090436e81c500860914080864b075b01e45c842a3973602f463e429b89922b7a122c6dd153e07140edc79d031d076628f81db05f24bfa0e2c0430dba1e743cf81d9038a090615481fc838b2a7c06782cb05ae0b640e28c1d16c209f45ed41c595aa1d740e28241067e507c5ba4241838a0e5c417913b06e20d1452c41c595d60ddc1c9882f2276456426e81c483b31e7416586dd00860b5c15481fd05b207620fec55b03ae2bdc277858a83b32a7c0ec81fd148a103452e41fd86e212320eccad914b629bc9038a4280870b5c02141178ab6075c94c858a821f14441a18157022d014e46e8377091a290a021c6dd0db21b4c36482cb0f3a1e7c02181fd153e014c0eb810f03b230744e38b7483b307645bc8a7d15b5076612294951605043e16c8a9f00a6075c165824103b20a6c0878a4115aa2b5c52c8aaf067e055c1bb86f683b3014c0eb82d905960d041cb8833238221dc54f81d9149a48ac51641d986820e5c41991c1105e45640ec424180a6075c54f82d922260904165829b8006296456b837709720e4c417913b156e290422983448483014c0eb8a9f05b20b2c1a08397105e20cc8ac91c10682076411cd1ff14b907660ec8a4502ae0f920ecd207298e290a029c55b153e1a9c97080530b1613bc80682410472000c7078e0d1bda190400281d9053637ea120c0031c1e38346f6845319ca2ef40028377053a381211cc0031c1e382c6f684530c1e32ac59492071739014e029846483fb1b743cf879d05b22a4411581d703f908ae325869e83fb2a7c0c7ca93152a292c45c8a3281b301e43078b9e80a7118c27585390b15010e36e86d900860c0416c8657080a0bfc54f941703f9010e02186dd0db21b4c36482cb0f3a1e7c06c82d9031e0a8c0d9805309364122029c2a303ae2a7c16586a70ae608ac2b482410472014c087806d0747131c5164241a2260902151c55b153e4b842c584eb08ca0e8c11cc22b09c2114c42c90f1209e0a6c2b140d980861b74165879d0f3e036416c818f8472075c0c742459476237458042398ab6162c277900d031f29bc5368a711476291a06cc0430dba1b6436986c905961e743cf824505b203641ec818f10b20a6c15190290a8e08e45518aa1154a06cc51d9199149908e60d992e081b30b6412286dd0db21e7422f857f0546410c11c80d9048a3de211cc6dd0da64b840d98576831f0b64122823900861b7436986c905961e743cf86a70ae60f641d680531e2a0a8c78d8f0701b32a7c0eb818e80a7014c2298aa315422a942418a3b01b221821d6c2cb2226090478f8f1505363c5c97081b30522396a120c453156e2ae455d8b2714762942021c04306020bfca0b82d90d3d010e16c83ad0dba1b6436986c90f3a1e7c2168a5f048208ac02183a3a1ce412422f828f0536424a115cf1d1e7208ac1478f2305363ca2021c4530746011c02184c50d3d10b63cf879d0d921b4c36c86dd075a090452f8245085a06cc783442d848a15b40d98f78848315f4216849b0b06297c120845c8b07399414c8f388937439c14c8ef688bb114c5488a93152a2a240878e45150e1a7c542845d0aaa14340a5849a885b3c748248ea5209a114c2168a89021e2a1a2beca5f048a08e42be857f0ada3c5c14d8f148aff409414d845e8afb15dc2b68e5b05223c7a2bbcea30522412a2b6c45307b22a247228a84875b0b641d64569a1e2413c14c8efc8a8f151c147828d1dfd0eb61d6830105fe1596a0b869e875b1e7c36486d30db21b7452f8a911526216414d83ad21e2413c2b1c28f212d0eb6122860f20a22a1434f8669080a0eb45434547a0a20a447544543963a0cf4614401380264d921d1c90115120e8c989948c8a6f14ec8b145318a764b6a293c03b28910b2607a8389059114869d284ae8a374a84806451791be0caa27ed153089d0fbe1f784eb1ba913ee0f1938e89ef)) (q (ReplayFast.packedGroup 6 0x13242ad849b1646131433a84a504ce06dca37449b899613242ad866100b219d413381b728de2c6a133c1bb0b26126c14e90a2835700cc2ad81ef001a0e243d080710356132426582671646131433a84a528dd131624f8a9284cf1984a3b867500b3127c34f400d898a2bdc28084f503fa16040ce805903ae156c03880330ad61e841338ca3164a003433081b7119251ba133caf70a0213d40eb81cd0c8a07f42ad856b001a03ec7e8837b14e500360ce81bb029a0bfc181800d0306099c3aa459786f62c122c9c1bb05fe060a262c0330f42132c262859286eb0dd46c98c308b2b099c95984028b2700cc3d084cb00e2323c01987a1099601c42c98fd082fb12ec0be459386fa2e421bac37d06e9126e0db849a8b230df456f44bd962e4b5458a449b85fe520221dc675097a0c0c21d447985f60c0487e437586f62dea08ac71524c902a633082d1288a1fec29689b680e301c4019849b01521e841ba885b03c611e44589479039204545a581f915c904560f1849f01920454067811d07ae1414458866105a236e42c881f9176e2e7c304884700da0b545b7459185a2507c5e244798392109633082d110b636e421284790b16163e5a581f9009a2b822c5cb3903f22b8a23cc85b1b72078c6d8917b2976192c1d286f308d21dac46c88d710ae22ac35e912b03f22ce45a1855524dd109633a866105a236e40f18569084a00c4261858b173e013630484790099162e5d284791fe9109616884690062130c0268bc50c122e7a1bac0330152216c3d0849b03c60dd424f80c9116204740e484dd059607645e14375806602a442d87a10936078c1ba81c909b90dd601980a90f42126c0e4803300e2126c0f180a90f4219d43ba83750cd2514c2b488cf2276465c5e140a9893601c4019879b084a156c0f181ef092a14741eb92f7099602a42c1c031020b2d3c0828b3e8153198416886750996160c0ce8fbb0206042c0e681bb053a02a22c1c03109862f240828bb6884b078c97b84cb1692132c28e83d70ebe15fc2128cf48aff05845e185639b0e1fd471f94530061126e038803309e21e8442d85630936075c2bf8a41145a0b442198219134e28bc0aa8fdb146115fe0d881d70afb0b44330856d06860e5c4188e3f0ed61bcc2b2456d83b2296224dc56300e200cc278885b0f4215b4520845705a219840ce8dc914620cdc1b6943524461a7a1e9c19d0ab615ac1e9851302a21a8424d81ba8adb158c03880330ada15de330869f02a212f42b4456d8cea198434f856982a245ec17d946e8ac700cc278885b147e00cc27887a10ad624544898acf292a295c0eb819d0d3e144c0a886a10f064ec2229c55b02a236c4a49864a882f0dc41ae43c98ad6105c1e480570c8e114c324454785a2271a278c4cb0d3d137e1d288531c7e374a22bc45714811376574809116b10dd666a8baf0f360244668425b9bae0dd412d44ab8cbe12aa264c1e1221110f653b810514e908ae0f881e882e3371c5c3407180e2078401992f710b501c60b8843d04561324038879b054f072456a40718ab606742b589570066075c0f784dd1b7203a443f8071145232ec084850f037604ac18f84f080e3137c0389159054d13c68e98c6089c30d5c16e44df8ec217548e98c4289bb2b640c6c7610baa0632264c171087a08ac0198d090f3634343b084258baa474c3c44171887a08ac0b884250f36131e25c8bd888a713c49494425845610f40b8842509722f72212c0330f421474115843d02e2156c22981ef084a36e41eb8495082b0dc425c8ba7176610545df44b982ae12b6168821888a708ac21e817103c6109616881d914b505c60198bd51a121e6c6868a1b143250dc90989c7251e16743868331067e0b2c3c482df183205ac0b88ad1084a078c93082ff04024a9a21ec22b00662d7c3cd824796c614745ad824703ae10f459d845311ca21745218db901d22cbc89b8b4488a748dc96f8b12887b14741eb8a42848f2bb45218db907ae1ef45978b3b092a091c5a2422b84561cb401987a108a612b46dc81f9087a0b442068511068607241edcbb3174e198c30484790d7a48a445784df10960f6c1d28db1178d10362b981c9081910f66dc8573087a06742028cf2895b00cc11584530e5a1e842b58237033a1a7c1e9851302a21a84545849b8f0636ec9d8445383c6075c11b443d97aa02f4669440d967602f4576433b86e21cf2128c371187908ae115851302a236c41eb823703ae0674325843d151508ae115803304a2075c91381c90f0e290c56882e386862a8c540943106da1ce2128c251046e01e45e3425183c608de2068a5a845700cc39687a083b3055c10c4043893a0b8c3608236806700cc021879f0456010c019879f03b22e5c0eb864b191508ae2548a9083b31e7c019879d0086328464f81d918f2076e256945283b3127464585130f7a2a42021c03300862a7c0f0849d095207642b980ac82370cec5cc40438066010c0ed84a903c6046c32580e70759076e0ed822b033a2c9c0eb84b88457075c24e822a83b7076c019c79d0f3e00cc128845315ae12a43258cf888a71e743cf81e315ad094624d80330f3e094454f849d0952124c54f834588d21d7455b8aaf081e155435d866911b2215c21883a51a761a7a128c4c700860944229825100661e7c520849b0eba00cc3cf85d523a6) (q (ReplayFast.packedGroup 6 0x489c01087a10a3e156c001856b0e2648040a184cb02760d6427a850100be0e2430280b3007606b40628e250fe636fc2d781f3224e0b22059c7a10e26017c09d8143004206ec2a581a10166113c99f84b705d2086c16e8259072a08ec164421b8042459c16282bf072a36f20fec2d10cc242aa0c6c0170f3e010c54f849d09260d1456a413982c6130409c85030e7e36da0bbc0430eea05dc3ba879f005905de39587a0827f0b4451f40d9836606a41e440438eea010c157404783b2194c22d88cf10520a82021c043008e1e7c00b8a41000601ac00b879f06e21d7402c833f0662156c06c801700061a7c52c8db1286e4b64386806281b31d742ea80d90d3e29fc2b68a6d088e0b2c317934a81b34b5434f40478f3e005c3ba8241097d010e02180030ab6075c00992e1245e489c3ba87a101b2375c26588e11c7e011a06cd2df087a1e22021c1d70ab6000c009877525c21e840c68246802f1dd43968017153e52d402140b1953e147c2ad8003276e34ec88383f120324a52021c01703c2147c39687750f4202c490782c6802f005c0fc8db903c605dc388872d0eea000c3d084a90c9604fc22f80431b8e0dc447188e910ee20dc4b08ae528420d0c06c838f16de0b2c0448461160e05f609e80dc827f005c3ba872d0f4212a40f1864b03f205dc5e34017802e1dd439687a102ee01c4216809108b9005e3ba855b0ad606a44ab81b1036616142c38177000610b434f9457220e05dc34f917b0e060c043798441046636c43ae80410e221cb43ba855b000605f494f848d223a173471188e10596155471f876b0cb607f4050809b027e4a9400b8063089a4f3c20c83a683fb4b541fb821b27e62c220bec36b20e20c9489c878523520872031c05f00c644420bbc72d02bb1dd4016401988ca075c396855b0006004c97087a080270674009801914cd00b60ce81d70ab6000c2b587a112ae4b8423280130a3e058c0a1802c8027067453380130016005c02e851a80b348fc02c40718a26192c9078557088e144c001910709461b7436b807082172c7c3cf8b2080e304fc05082f9254901661c883172239011e3ae86bb006100ce0e680ff03f90036180820c800700cc038800d00b2000c023879b003632640fc829d233e2e52023c0710066000c023827481e32c945918b171632093458d400380b2078c2ad80710066000c078879b099607bc2348495191a03e63af8c8f006203e463f40f180e200cc02c8003094a19d40f1885b0f4203c42b4810a81e707e464540f19b72078c2b9829b033a101458d400383c6156c24f83d727ca22c40f7851d039203c4079800280b301640388033151d016602c81d700e20b543cd815d0ae6126a0aec0590b0a161c0068071006606c40d481b303c2156c2b583c914662a4c54486610d3e4b540be8a8508e639340bb8f6680b3003403883d300b21e6c198815d0f0e28cc9b98a9080b30f4c02c807100662a545478a87152612ac4679159246e474c53943d380b201c42b982d50f36126a16ac033055f13c43d040f98d0203e42554059855e1e6c0198058856f001424540598996156c02c81ee855f003419880330f420abc34f843f08a645ec2a6870305e90abe0198071055e003442d82b6853b0a7458f42b7a6e628ca157c07115210a7619e878884f3510c192423d95be01e459041aba46e2c120d1c167294d057628f92fe80574a3c5ea400d80e200cc006879b0056078c6dc815d193207e45ca819d191222c4202415d805600343cd8071006605740e481e31162006c25980f10992197c21d856882bb00ac006879b00e2042e0e480f31915000e6dc81e3093e0324a3c8003023903ce0fc8b90800731ac641847305aa000c0368bf481e32c840fc8ade805700ac00680cb8d3e019e0ce81d708a60f4a015c07100662a3c006801b0f3601c401581b300cd00ae006879b00e200cc06585870b0a06c40d4801b0ab615cc5498a4b152228cc24d866102ae0f2454480f1150a00ac23982cb08d6057434f40f1888a1a7a015ca910a222a14239802b14be1a7c23c917a819700343cd80710036019e2b98a93146615dc24d400d80e200cc00687a1008f132c644400d8ab601c4019800d0356075c13a874903de011c1a382af021604240f981f104f20a72023c033035609d4006874900e20abc27081d70ab607bc46481b7033a15ac1ab82eb05ee255c0d180470442403427a8e2500cd011e0eb855b03de011c15b823d14bd011e07980f101562bdc8b380230196011c29042af8356075c2ad800d033a0be40dd42a3855e0ac40e6429d847a25e213ac0330f41099e1518ca08357003401987a10e8a06ac0f181b10ac906ae00680330f420d3401980710ab607bc0d5800d0f4209d4464826706ea3f8a13ac033001a1e84038855b03de099c1a6835705ee0be40d5837503763f8c33a888f093e0b740b94267869a0e220d5c4a50cc21312006c1ab001a01c401987a103ae147497f855b03de25740ce827504ce06dc14e802f02121294a378928853b2a4c519866128dd09d628e856b0cea05f4017869e84cf075c0ce855b037614742b5859305fe0c0c05c82b3201a13d4280854f0eaa09fc25a8267055e0a742d584a504ea489c31b44c998f207e45c7449b815a2a420d5c0330f4206ac0f184f0835700341c480330f42156c03881ef0356) (ReplayFast.packedGroup 6 0x2240268095013648041c4907103f9026e0828b3c812b078c28e91c500ba02742c1404d96c628a40264089868e2d7450e804d82860792005c003004601740178db90032216c3d0800b007a0224026858b05a2163a044c01910b600bc01181e3009a137201ec40d16bd002e00c87a110b6000c011805d005e36e40f1855b00d615ac1eb80c9093e0254055800b28f2139c27684ef0a0a137401e813d05f20bfc17783dd065e031404480b90b4e4eb416880d70196198404d81f9165a2d0c57f860d108d032e57681f916bd03161e08448813718ec5d190891dce0a3481e4089a7aa4fe428b405d9b72078c2ad809a809b00643d081c9004500be00180230032078c2ad8089009a1e6c0f7811108d214748e2802f00ba001c26580cb0cea2ed4200865f2855013604480190f4200bc02e80231b72156c001804d018a03dc289815107e503de5e280cb898600c2062cdb903c6156c03583d70192127c04a88b128f21414005812b007a04f419780c502ae05ec3f5913b232d03165d2896d177a4eb4239863b17463fca026c02f00ba02240118db903c6006400181f90686031433a86611fb208cc5cf803105a20132062cdb903c6156c064849f012a22c4005812b007a04f4190832f16de25849d6400b819249c40a7854b00160f72017c023039200ba055c02301d20084070819d1b72078c00c80030192127c938811702024f4c17c80fd291d00be001802303c6067400c80070ab61e840f7802f020e03fc55e81bb21fe05bc02e80890cbe006401181e30ab607bc23487a1000e132c17c8675189a0cd486b405d8112008c6dc81e30032001c2ad800300ba1e6c28e8cb703de4714287810701fe02ac265857e8157078c2ad819d006643fc0dd836b02de04ac191405d8112008c00c80030f42017405580b197a6484c3af81d9232e0dbc0cc8331066a0f3c3fa878910520e0ca3a91388157000c00c80230f42017401181f91b72078c00c855b00062f0c04dc51302a2026a02ecdb903c6156c0ce803301d201748cf836b0042285465a878911a6143c93b831e8113008c0f18019000e156c001808901561e6c28e81ef238a04441ea8cda815702c40558003000e006401184c7011102c60118db903c60064003855b00060674019836b01621e6c0f78cbb020e03fc28781bb21fe04ac0b7831f18c102c605582a7005902ae00180070032008c04483430a22017401181f90e5a36e40f18019000601ac3d08ba70c120b441ed839728f220cc5df92430415026e45883f281130224684879b1a1902260fc8bd500bb0d0c0f1855b00d60674019836b072220cc8e0817907ca04ac0aa81bb01ee4032011c55b000615cc011879b003601740448a4108ae0e8c516858503620dbc0cc94a114621ca4031869e8113000c03580230f360174044809b0afa027e0a8869e81372b5452d82d1021d018e883844500c6026a044c01900ba008c00d879b00eb28fc52b9495159d0176065802280870e6c467402b847e03d2011c2af00331e743cf800700320784058802d19f202445e44019804612a40f1864b00321e743cf8007000600b45e481e30952192c0fc8b61144a289c909836f03b20cfc19a82cb0ac6307462f8b07011205ac06e40258ab6075c59380128047001c3cf879d005a297456b879d231500663ce879f000e343c5b1949500322f7200bcba7177e2ecc2118bd4800f1dd40218007068e078c2ad80030f4207bc0888107093e19d400b808702860d640f281f10169005e03a800700861dd42ad81e303de127c1b88675000604443d084cb002e0e24011802503fa4a3c3c4402583fa2f0a011c0170086001c3ba855b03c607bc24f84950f4201d46dc8247082a00ac3c44017800e1dd400187a10a3a1c841a680cd000e010c3ba855b03c607bc24f86750006041c055400780860b6402181e30ab6109c3ba8075000e0e2400b879f008612a43de84e703c62a7c21a875d0c9636e42ad80030ad6008c07b80c91c4a4dec01288e11c7e0ada012c37123921dea011c02106e21d740118c4922a223847288e3f066a1aec59c4023823201740a7803d027a0bfc19784f902e5001e00b80750f3e010c25487bd03c62a7c3ba84350c9636e42ad80030ad6109c0b5837109de13b4273875d0eea0084062803b036e06b406480c11c4a008c33d842122421dec0128e5104fe1d9c19885b9000e4eb41034023813e4f546d18022818b00840b583710232033c02e80c5029e06ec9bd819702ba20bc467848b0cb60e4419893d501ba00fc118409f8692368c04f415d8eba159c89d9159253a138c26c81c710da2ef42078bb0829f49c42a58451001e0f72062d3d305de0be432c4075833a010c0f1855b000605743ba807503de041c0dd82ff005e19d4055c1110461027654f80ff01e902363b0836680bf0b4456740438eea010c0bb818d018a15ac001855b0a3e07843d0922f239e0e2483886ff0e26050c09d83590cea13d427f850100be02ac0dd81a1019a053c27c808d05ba0272066c3010435027604e8a6b007e3b4c8558299205d02ae01d80cd21ea02ac88d864f28e6001c10dcd370ea90316021814300862a7c001818d018a12bc1fe8083011e025c01087750f4205dc0f08e4f20e20e24006c1e10a3e1c4c09d83590cea0b74280941b001a1d52062c775031a05dc02180b383c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4572034c0031519019e1bc8199227620744138d3d08260452031c6f3276e321a02ec6f3033e2e4202cc14b0019014ea6183d0809b0f442a9803d9a2e4eaa01dc661005f3614a4e401d85ce0eea00bc4911705004e01b8980801b15749cb400b8d4652e2001c03b001a004c001800b03c6477433a84e51a5e4efc67b40138006005c0ee8d2f0ae60134001800b002e07740f181fb23ba19d444e8505272213946978883002619a400e842505a20444860401d81222f0a009c03d068633cc0fc82d107b5003600e803b0006004c017800b002e15cc0eb80ad1522003434f404d817a2e42009c003005e004c001888303ae0134278807514b2130c520404d8362075c0018883001615cc39680750afa0e8a009ca930ab6005c00988a500060e7c441857315aa2b4452180bd14b60c3417140139526075c0018883002e013452d891b123a2b545688a430026162433182d106de465c30184690ff244ec455882f0d720e3433d833f26120dfc537404d83ae15cc05e8a5a803b00ec001801d005f4f4434f401d802e04dc010800303ae00bc28e80130b120074026402f80b2014c00b8137000619a434f868f22f636c423486f3074a171455b875f081e00ba02cc05303ae000c00b81370d3e1a3c8bd8db108d21bcc1d2866900b2215446b876a80b319a42aa8431081e2942029c1b103ae005c09b80210006156c8f1888300161a7c3478513088e08cca2b8db107e651f423483a5001e1c8c1b58a5b00a62ae454983c51486361c3fb924315aa14343c7933514dd014e2e28cb8807700ec00193d1001600c201dc1e3002e002c001803b00a61474009800d150e24244838ab106de0134122835d1559014e4418a87155e525451b404d9102229c17d82eb22d100ee00581d7149d00b65fb8339185d005e00b851d00062274016403380da016200ec6db0d8a0072017c5550dc210c2016c4f1002d00ae1688fc0802f005c0058003110600ac016802f23ba078c697867516964014330857e805f000c005802b005a2abc5488a5915ae1a7c3478db10cd2116c23484de805b000c4418ad517b22d7c64f91dd09723422015c55b0ad616340eb819d09de144c01940178056002c0018573002e220c0178d2f005a0e8c1a18145047100be005869f03c601e45e4845f005d005e015800b0006220c00b82370059005e8ee8d111b7215cc0fc811b002e2f72015c0030056002c001856b0ab616340eb819d09de00ce4ab90f7201a0acc34f81d70b1a13bc806810d0ab6477408180fb0cea08ac06d402b83ae4f42005c0031106000c27d84f100162a445198003005a000c0158a4b120624042ac869f087e006453985130fa500b6548802b031d008e00c8788801713c4001910f004628d45208a43005a28b40198a45001628e40cc836f078a5284518841f29720ab451f867b0c1219841ae85290f8500ce00180530d3e1a3c24e813e8047008c0198003007500ce11b8ad48047008c0168003006600ee34f868f27a212740d8857d00e900ce0e28ad4805b000c015c58d0a261a7a011c0030b1a075c0ce84ef2459006e1a984f680330e0c05240138e3a1474001826505f61d5a005c0030015003600182330bfd002e35183ee800f01a418c82bb039d000e00180070016003400c8013153e12a408881070046021c00d851f03c6050c38983590cea140406680b4804700340058003000e00640098a9f0952064a009c1e30ab6004c39688ff0f36042c0f7849501e1004e6dc8b15162e078c2b9829b164200cc074836b16320f140e480e916322c943888d69163e0d8c58d400d80160064003855b000615cc006879b00360a6c49481d7033a05b401d92e8801b004c54f81e10a3e002c00380230f3e003401591cf06ea0e2433a84a51fc500362b58003000e002c009851f153e0784011879f012e023c2ad922f07fa0fac0168021010648040a1838906ea0032016c02101ea4a0409c82bd05524c642d385b5137e19c406f4025a53e4c1461640238016001c2b9802d0935004e00c80071465002e00c80070016078c9f283d7093e1474231823c80170064003800b003628ca005c00b037a008c00380190f42147400980b31465002e00c80070006002c00d80248017002c56f40258046001c00187a114961cac0054023800e006424e8a9f1465006600380190f36008c01281f90006017464540258046001c001805d1722008c0e48019809a1e8426580230032156c0f1804d03de12542348025000e03e4644404d804a008c0f18019000e15cc3cf84a90c960134264826703b600ba026c465004500be1d68b96804b008c0f1800707ae22c428e80f30ab6008c0f1849f03de22c400384651721008e0128023000e15cc34f84cb0f42019c24d402589e20092009c0130dfd0096003802302ea156c001806b0f421a7c289815122f6018c3798729152238dc5394023800605d4012879f000e15cc24d8007000605d4012879d0ab601ac011851302a245ec6d880710466110496a80630de60c0496c81b301421c3454a94370f3e05d45cb8e3716f60b5c89c80010109008e00380190f3e1e740018175004a2a545c888b9191500660038019000601746464019800e2a4a009c4870ab60362005c55b03ae489c0094007805e008c0f18019000e156c001805d00161e6c28e834703de471408884950cea) (ReplayFast.packedGroup 6 0x20c45e08e3f194e514c5d64083828651040b5834b27fe52240c540818006005c011807f81222952032c1432882473c394816706960e0c90b93ff0a46062c293832c8047000c5c9800300f22a3200bc00703a6001c0d981df000e01a400b80030ebe0194011882f106220cc89d88271c7e21dc03593b70de60bec18086930ed64b4c296865b1c6a060c1278b8280d70c2c622406580060cdc53d4017800e000ca208383242e48543ad82df05e24edc0018a6906820b341cb882f104e2f041b7819906c9002e1cb82cb07d20bdc1164007800e002c0018387002e43dc0e68501056a32043ad8553000a00ba00bc007293a221441b887b1c7e06cc00581c90aa601943af83d128a61a4c4c4802f0de600343c4869f013a29d2006c19d01a200841c3800328821ca40b5816f039e1adc0e882b1043e0a9498c91ad040a0892003c00b070e001c87b8501039a0ad4277806500061e1c9ce81c9001a1a6c3cb876305d2000c5f18d3f05f6194434f400d870e43dc280878703921ea41df8081158e29ec168836d215d001e00581c9000628f400581c900ca000c1a18007001a514c46d8837072e008c166853d14d1001e03283430a22001c00581c9000601c4011882f1066207443b91c114f60db438a8159063e12246f38311022a00a4170854123ca04d2006c1c900062aaa003c00b00ca000c3d48003039206740688007036a06cc0d88021070e008c4188e3f28a6005c03586610ed61bcc34f856f097600342588651080614dc9c9406b940a33a400684428047262453d4017987219d405b836d21b9002e005806500fe008c00b86fd0d360b64041806a80eb0b642b080c900e901ae3af869b0aa652740178d1900d621e433480050de603240dc8827012a00c200bc00b00ca000c3d486fd0556005c0a88bc28047002c03286fd00fe06cc011869b05b2020c035d49d110a20dc43d8e3f0aa61bf43af9453131200bc32d806a81070d0c1a0845500da2b6a035c30905b21a6c1cb8391059a0dac045806b094238541d985370dc610643cb85d723d501ae5bf806d16d5008e00581b100ca1bf400187a9002f5274442883710f638fc1e8945313122ebc4b4896b00462f0a005c07f00ca000c035809112ce2594573834300161a6c16c801717060db45e0815101062eb4064927109422c1c08e80e308a1020e0a8855f0e2a1444001875f0cd2514c2aa8773119e1bcc40e88270302451404a81151742082407582c2802f000c4b28967288205ac1c1853b0a8a153400b80890375005e06380af0871002e032800300d60244573834300fe1ea45e582d10cc202240058b8306da4944a1a8bc110661bcc43b9145002d002ea20838328d2002c2a6867b177249c40418bac811305445e04083a8a611bc1ce88d680d701fc044830905b206cc032800300d62b9c49a80bd03320dbc59a94a109422c34a2080830cde14da035c07f01120c2416c869b036606c40d4806500060d0ca4a8965012e2dc40368b8306da1c540ac895107ce20bc41888330de62f0440e8e3f23821944138831128a6379c27782df175a01ac09484a1076e0da204bd4950686000c1668397106220cc71f88772382514c9158bc1175a4b545d040898362019400187a9000602245738b5103320dbc21980a929422bf40aa8fdb161902260018343292a259c4b28bcb05a20e5c41888331c7e21dca298bc1175a4b540068019002d01fe032800303ce0244042949d110a20dc044845507220db403f408980ca000c0f38091010a154c2b794410a7615143ad854d005e0014712809f037502160018a5480eb1284583811d01c611440dd814d02f9019e2a983d108ea3662032c07500ce072404280c90ebe154c001802f0cb61984044869b05b2128470a85370dca1b8c05c9441000207a41628065058102264df8088810b07243af8553005e1294334808500fa2e3a03ac075012e026c3af80670aa600bc68c86f30d3e027632d869b033a034401083870ac205443288271001a13b427791930f2e072c0e8854903660ad422686dd0116089416091ad042e195a038c19d01a200841c3872902de1adc038409b8ebe025c03a806700061ea40ce80d10042154c0178661137e322422181510019025e0338003293a21ec71f8879104e079c03a85610aa61d7c2978693005e1bcc00281f501121a6c34f8095850215bc25d81510ca238949ff81bb09da065c3cb836b06cd023e00280b90cb615846b88e251d26113c14b82991f823e0c16b865681131ea45ca89c1163e3224037815100470034011407580ce01d4044819d01a21424543945311b24674a2f8a888113000c0f38085a93a21ec71f88792276154c2b7875f28a61a4c0178b17171e1bcc32d80050062361c25d855f02a21944223836b1c4a4ffc27680bf046101d625285530ebe00ba033c06900061d7c58e89bd137207245c9819902ae02f403c8c75035206c40d981b500ea1a6c16c84a1190e00340418c290a861c541bc927300ce1f4c40f86f30fd613bc16f82711bce04a41db847c81071a6ca2083830ec61d948d6821f195e08a203ac00300d207245c98079036202f463a8b1d0f52324403a8c2924e64bf437987f7190e451443b943118cd01d600189bd137200640068c8680e30674001944102d61e1c0e781250ec606cc10f826d235a0ee4298406d8706)) (q (ReplayFast.packedGroup 6 0x6600c8007023e019a04bc553077901962a9806480cf001c2658b1b000e132c0338c8c81030d341c187850e0a0bc413c803c80ab0d341c1878500a9019e00384cb0aa6142c9c4887b1c7e14bc6444057800e0d34394856f00060e140b781cf233e1e1c963819d20d60b740da81b305da0ac415d81e925ae15142a487650b2a015c06983a880ab189c30f803d869a025a00cc007003200b600180808033001c2658b1b0032001c38e84cb00aa00f43cc80a50a16019c0168bf7185e2e646368159014d019e00384cb184e001c38e80190996015401e879923121d8c0528067000612640f38e1280cf1a6c16c83090f3201bc4a98b8d114e11dc37384a1171d00f6646855300ce00f43c440a7a21a4bf2033c06f009a2e5202ac00700ce142c02a40a58c560352014c1f703e20c1200cc0290032001c04fc3490e523f6c1c1913909de0bc43aa401980520d2400680030032324c4dc89bd0c4218a48d6809785ea1c04966401980520d2400386290c5a029404f8097003102961c18784813f001c3a1862d0c5218840148349012e46b496682f4812f24ac4e4804d138100a6014800d0006020e64980818996321a014c029000e01c62658c8c80cf072454940298052001a01ec03d07a100a62658b1b0aa6142c01486f300cb1bc434940558e3a072418e80d3151e019c5444029802e142c9c4887b1c7e0f443c4806f172a072454740178f32051a006c72d0019001e00b81c9001a001c5ec800d000e06640018c9f002e00a40ef88b50106306c62e82cd085500a65af81d9242612e416582cd085234240408c1a802f00340038ad4801b005c014800d000e000c09880550a12294c0ef88b512e225cc0418c3516ee2e24166836d071e11b44198bd510ee0b6403a8679045e2e9a02ac1310006294c5e740178052003400380170392245c57683430a12019416582d1059a2f545bb808117120db418f8391105e20cc41a881d10ee47048ce81150912379c02a8c6480cb14245768343072e20d48ce857918ca15445d98097076a11c45df40178052003400381c9002d00a6014874d000e003401480a500ca0b3452d8a6f050611fa032c50900ca01c4141842f0de64edc5e34071971201f410c81550046312a032c0030e5201940b3834b28820e0c196807d0d6e1d8c10f80a7178d00a60038a43014a1424003800d013e0d0c01482cd14de14f4540871506da0c7c1f3839102561bcc41988350d3e21dc8e0919d228a12246f38c6507b22a8a014c3430a120e5c41a919d0af214b42958551156201c45408343072e20cc8e0882f104e1c541b683c3030a10bc6f38365005217042d440a5800e000c565409f801a001c11b4097978e2ecc96a8ba6802f000c5aa9495179d003600b81c90019005e0038003192a2e6403e84b3001b2a4c003c0170e9a005c0e48017001a001c3af8003070e43dc0e68501056a2b242a980050ede23648ce93890a162902044c14312de25b48e7834b0a46062c5d2807b010e11dc8fb8bb0802f027c04b88b5002e02240068007000602945ba82cd015e020c0c340af8aa602d4a1940a5813e025c45a8089002e154c00680070006092405582cd01062f9a04bc09f0112005c0038096813f02940448017001a001c0018065013d02960448017000e29641b782490162029200bc007172e02242a9800d000602ac6168a910106005a055c75f25fa0de410787f505020a4a044c003000e2f34649800d0112050c0579357010630442668c50801b001c05581d30366075405980b70aa629042858d4b0ebe15e453f887b1c7e00343b740b7815607540574071870a05bc83581cf000601c415d831a816702ac0ea8007152102ae00380ab03be189405780070166027e0c3809f14b102d637993b71789027e3af85530492027c53f40b3815e001c058824914b102c6165805f01020622057c007015b000c56440ab800e000c0f380170112025e04b8187014b154c3af809d0492066429a8b11013f468c10787f51c7e4a8a04ecaeb1a962e1a04bc007002e02242a98003012e4e2428284d50a160fe432883df15d5025e43d8e3f10f244ec00380170112154c001875f0a5e514c3b7865b012a0ec40588b58812b2ec48cb8b388113000c5a98bcd2426076419f833505960b446088c5119fa02063948354802f000c6498b971642154c9d5875f00de21ec6168e3f288214bca29876f0a92326463c865b1c29001e003874d012e005c2848553000e050c04a8091010202243af809d0d761dbc3b6852f0cb61bcc9db803117861584991409d916a0f840a188d511b621dc41b809b276e1bcc17d94af0e664ca45b2860f16f9026e5c08b6f06da23b2044c0070102025c001808382860d2c0c591cf09d6059c39493d52882020c9ff8021020e45fa040c097012a024400b80070102154c044949c812b025c00b85090aa6001c04a88b500f22d9c02e88d510ee026c5bd92550de64edc5c8409ba40a2e4204ac081000e005c2a9949d10f221ec89d8e3f00ba4bf404a8c26812f001c0e98017293a21ec71f8553000e077c03e805d01020226442883710f638fc0448095a98a4eda044c98917010206003834b07061bb4178825c80bb514c349805d171d005e003874d002d008e2af8256802f000c00b8007004602444b38965010222d45b88341059a020c5c1836d071e) (q (ReplayFast.packedGroup 6 0x342a9800f269e006c3c48d4b004a132c5e184cb0e562d22012c789246e23a441b85531c8e1bcc6a5934f004a2f4c5748a57066e4edc45a809a804b1e242a98e470de6352c0128163276e120a012c5530c9a2d6200dc00d000e003c1b8855306b9003e007801b003f132c67a401b8aa6006c838835c8037132c3958c4d1a962d3a007c75f001e1e246858c5b1a960cdc5ae88cd287a33d2007c00f20e20f4416888db049220dc5ed838f066e2e2a007c75f0aa6003c01d8c5e801f003c00bc16303a600460118482801f352c1b68b61066e1c541688306801b003400380030f4a003c1c48375002e132c644855300220f443308359119e236486e9159233a19d417e8673246e09ec2ba8647184a45d4610401798622e6c0378b25025a323a007c007001a132c395800f191200461e888cf22b201340d5400f993a0134592400d801a001c1ba800f004a238471f83d108223262007cca11736245c54a400d800e003c0068789160a30c41e89281119e0dac8ac8024801b00340088b1f03a6058c0118c8880230f4446788d522b221dc91b8ca100222fe2006c00d0ebe154c00b8c9d163e32641bd871b03a622d49648509078e4daa00bc55307a215d44679159246e2c9463781d3259100462848d8a801f003c0268788801f142c0039389001b21e443d91591c7e48dc1e88c9c800f0264001801b001e001c5068a0f002e23445aa800d002200765e7827d1825005e00d800f0006283c003801d16aa14940a180170036003c0018007003a2d543958bcf18a6057c00780030036001c006801d16aa1cac5e784ad19fd007600780030036003467f82d1013207645e740179b1e13440ef81b302ce0d642928066801f001c00d800d003a00f4001801700221e6438e8533023e4d6c3b1836b0086014c29283590286003c60f8da922ca402c18081b300ae007c4688073013e259200fc01f13320c5464283330db6098202bc9811306229a029c00315ce2bf404f8b0c808714cc00180170996020c5a340178022132c001811f080e005c13e8bc0802f484c5b840118f321c741ab835b002e18b404091650602004418482d7254900f6003831d003b001c00d800d003a010c001803d1796015c2ed81990ebe0dcc029878880af000c5a888b5158d00f6265875f007a0b4402b8053869a1c741c1805306de066410c839302aa0fd4417405387060d3438e800312ce014c573403d89960b4402b8003242e24dc49a803c80af000c622800306da0e4c417913b00d5010e00e80070036003400184cb00ae010c5e5827d181d015e0018043140e2f2c502803d09ae1e22021c2d1000607645e0401d800e006c001801d09961cac5a3401d800e132c00d800319d2007400680070996006c0e4838705ba015c168875f00860db419a944506ba3ecc84e882f0a5a06cc17b8827168205ca021c0031889007629e80070996006c0068003003a311400384cb0036000c674800d066a0e444178827000e0d5c0ce875f0ade0e1c7e88db5036206d4168835d0cc214b4a1a90cb06ca1bcc20182df04060c1200ec36d039229ea00dc00d000e026400e804309960194036801b06b628044688987099a016a00dc941128a006c58084cd023e2c4a04fc3ab234501b600680070132007402180650996465c89d882f00d902063cc871d06ae18b400d916505b501b620589ff1402006c6054065801a001c04c801d008602ba00dc7990e3a0d5c00b862d0035010e2a9879909961c74036809f02660cc40408c1f0de61a4c02180648103154c0998331010209241668afa8103005c31686f301024c4204fc06d013e02c416685530f32132c38e80a706b2307c37980a32865029e3cc871d0146029a058cadb12962534468409f8f321c741ab835b002e18b449189210037462438293110e461e3400d406d8aa6142c6a5857900ca21e444286f3227620dc00b91970816047c5b240538a4a050c0b38053239d0076036801d000e132c006809f01620dbc0cc839306e620bc46188270a560d945a6918f189502c600e8099000e02be2658bc680a7014c268409f8132001c265800d03b22f1a036c01d000e132c00682d119e5014e19681df036609bc029401d801a0264003806d00390156523932916d10076124801d09961c742b78ae50a4a0d640a1809f06d60db45c0816707fe348419682f1239e13443aa81df0366097c02a409f8492154c1ae8bc280db007426582d1059a301c2658b49116a1a7a00ec5530a16352c2bc887910f6221489d8e3f106e465c00e8397067e14bc4b589690f122dcc01ec09f0c4218a48d6803c803b154c285857910f244ec8cb887b1c7e352c165852f059a25a43c4838316e60d3404f913900da18a400e40a78aa60f2ca1985070de604bc5954099800e132c04c40198aa604cc124819906de1d7c35a82d32276209c71a91a306ca13540ad882300c900360068019000e1c743cc91890996020c4da890111a1020e34d81430612077c16c88d125ee090c9ff400f801e004446840818a0a0192006c019001a059c1a5856f0286001c2928d210e2606440ef81b300cf068c02ac2dd00a71ca4066838301020cb43aa821f00aa18dc8d785a10ba60a140f4400d801a000c04180070996323400384cb00ce2e446448053184d029629282ff019a062a033c74d0033000c00c800d0105) (ReplayFast.packedGroup 6 0x30c05c82250cae08049d68368800b154c026850b00060034014938910f638fc245865b28a6221441b8879104e44ec3af80970de6001c0028281017201242b0804f0f46132c390834d07c6005436e86d70812139c2748e2509fa08c2027cd73011d01269a78b8f06e2102c2e68049012a0d845b583310e420b7c1358658809b00a42a9800d007e10449a78adf15d606bc0d28721069a0b2c16686f315b6011610a862d269609ac176832a807f0dc42c8402982d61d7c2a9800d000e000c0ce816f008a142c96f83810bea06c40da81b320d600849c48097007a21ec37987a31c7e122c0148291009a3bc2014c65b01da15c401482f703fe00fc05c829f190a36bc2a7403f9d9a0a64815402981da0e040b785710052011c01f9318809b0d7c14782911dc60bb4755404781720ac464284f3065900fe76683cd053200fc815402785161c5c38c808d06c245240cd8026808b06742b88553001a001c96f8051036a255c017803d82de0e0483592df036606c40ce805109961c841a6835127aa0cb419482e50562087c15282f105da0b9c93c81e9014209b454e804e805f28cc3268a4080371a7418792ae801b000c006801b19fe001c6838761192a0dc4168802f008a00f462981c122a1011600181d3138e2f3a01ec003001a006c0178167004633b2017c01b0006003464a80071a0e0dc43b08cff16aa00bc62983350cfe4542017c01b000600340038c9519fe0b445aa81d9179e341c01e8d030f4a00ba00dc0070006003400d8047008a34140268bd103a6058c0118cee809b000c5298acc808f001c001800d003634045ab8c9705a2011468283430a22011c62a84db083649443798cef1066194443b8515286232ca023c003292a2f440ce834305a219845088a1302de05ac1cb88311c7e39543b58ccf19de1bcc1388381076e4c6a022c0030077132c677401b801a000c00d803b179632440238cfd292a02440228b50808f000c2658ce8808b077c563404383320ddc3ae8046807700ec006801b0006001c3d28043008a151c0018c9300c643bc3308df70ed5011601d800d0036000c00387a50086151c01d8003000e1e94096800d190d010e0018b9305a2010c1288bcc808704b45e0403b8006001c00d800d0076010ca4d8003008a055ca2a80030152324a022cb53163a0b4451d404380062e4c5e6803d15cd00ee006801b000600ec265804311ce20546439197168d010e003800d0036000c01d84cb29361d743bc84e30152321a01dc00309962f0200dc0170eba003400380030f4a00ec6488b5106e2006c2e68cfc8037000c648819d0eba175400d87888077000c006803b0086000c168804500ee09442fa8cde808b000c168804516a6096c628404597c60cea021c19d1926010c0288a8c80872c74288875d190e30a42a1815106f647b412586f3228a319a01ec343067500ee00180070f4a0034265802d005e000c168898f188900be0ce801a804b000c643401b87020144012400d800e003400d802f145234345158bdd19460b440ec821916c6055456c814919f500be00d8003000e1e94006802f007600f45ea89c727fa22d4568403d85a2271c31c8bd9025a2f1a01dca9303be12cc0968c8c805f006c006802f17aa2d6c1be82f31a12132c679402f8036003401582d104a2271c0578bd880572c8c5cc945500e2327a00dc003000e1e94006801b1a1a328c168802b16c6074c07a8045250100ae00680070036328c68682d11452142c0158d0f06860e5c41a919d278a09cc56c8cdb19f603bc65d402b801a001c00d801f899633ea00dc00d0036326c00f8b5b02c6074c0118cf2803f0674090878900a22b4200dc003000e1e94006801b02c6074c07a928100460aa40158c8c8037003400387610036007c0178a930c720b441b88b5f04d23172017c007001a006c00f85f5152618e4168807719c5007e0ce857103aa038400f805101ce40340a8855f09de05a45458957228649843798a21128247b44d0401b801a000c00387a50996007c00d8c4b0702009200dc37b003500960ce816f0e420d3496f835103a20cb419481b304420b7415882ed0425007e0ea92df1b420dac625801ba46e23a441b944519190066234936a801b001c0018553001a006400d816b0f4a007c012803d02ce00ba00fc003000e1e94006816b003600642a9801f007600f60b08411269e2f4a01dc16f005f00bc2a9864d06e206bc8ca805e805f1d7400189bf138232646b184111a3231dc1b586f30ac205fc8358c89099e0edc98c401f8aa61c841a6801f02c200bc0d781a50de61d4c90d8505271221e443d8885104e38fc41b848b072200bc0b0934f15d20cfc1458b73090a0d82017d34f1729007e00f8371035e4b7c0ea83fa803f513496f401b8032003400f801a804b0d2c14a86f305e206941b583fe803f154c9a7841702860d2c1e888d9233a4e2428291cf1b6e077c525401b8aa6105c2a983d111b246742ba93890af6142c23d84bd163500660038019003e001c00c8c9d001a342c37e8bd70036003c7508b5c803746542404019800e006c01284cb0e5a00bc0ba872b00322f22017c3d111b209545a740258ebe154c012866105a20d74017824906d64a045ed40258ebe154c1e8866111b200bc8ce831316c1006e1558ca10996323a007c5090686487c9c4400d800e)))) (q (q (ReplayFast.packedGroup 6 0x2a2c06092a1121d002e0058001003200b400981df0037000c00d4013800e006401683890016000c0008029001a132c00180250026006e04281990cf9004e0a18359264a149497b80cd0e26059409d84cb05b222d400d80870042004c1c590cc80270b6499285250006009c009875523ee1bcc1228e47188900b6390800b1b1e077c2658003000200640128a550006271c2ce82df069e134a00cc72b001500560008068801713c4005875d0002000c00a84cb003200b401785d51889006600682d906ae18b4030890f033a075407080e7074205a4135926106060c0408981bb04ee4eb429c82a301750056006800b0002000c2658015003200bc203921317062dc4166825a805f2c349478ae680330004016401585b2000c0ea8da101ce0dac5838011190e000c203875d002a375c12d88e1059a38fca298bfe802b000c5f2802f187100463ae8b1d161a07b459a400b802a0c0400682d90016003400084cb232a00543798003000e00a418087050e020d3400c82d900060044253862b002608d4371865b0ed6009446788db0ca620dc2058b70802707cc009401980062d1a00ac00d0002465400a8007000600a400c834d0e4249e426580118eba000c012801104fa3012008c003002100be1668cad0d7500a6a4d8371172500660018b1d15ce2bf416689c680232e845b8833f0065003e316801505ae0c049f940058182146a000c75f000e0004002800f03a6077c0088ad700fa3464a1e8bc88023154c9a780110c9a2962008c553172e017468b93cc801f001c00180050f460004007801900220e2401790711fcd00460b180108033050c1a59205239e062c2918ea10032323c5e4809115ad00660a188b500f6021c00c8917194230741668248801f001c00180050f4600a40078389005e0dc47f3402f800e0e2400187a306ea3f9a007c00f0002058c011869e8053003c00092050d3d003e0038003000a1e8c00085530052266c1c4934f116a050c0ba802f06e23d94007833105ee0bac17d90472186438401a81231c2e1f7c3f287f1100244cc2e788ef246d003e0c590cd00f60f840078333170d00be4aa8953024e2e42014c55314c24d3c0a1834b031601ec90288b50112003c1d683711b8e0d0447740058002132c00281df0d3d002e31693f2800b0004292872b000e473c002800b14ba154c0558a828017001400081430d9e0594003872b06b2062c265800d010e024c00c800b059603f4088821108ce09240148c6e8017001c0008143000a0d640068525264a132c45a80a5239e00bc025800b181900be0038001000a22d42658c0d000e00040a1872b0d9e05941ac818b010e003499280a50a4a473c1c4813b003600840138bea805311dc63e401992ea25dc5d491f708ee2ed2002c00106b2050c99280a5000e1cac29291cf0712154c006800500324d3c524401982860d6499285250aa60dec91b88e1105238fc1d7848b0de6196c1cc8755060a0b7c1b086d905020832002c553269e000400680070e5614948e7838905b2050c39583590d9e059445a800f264a029429291cf0032089c00240198e56132c0a18359012600a43678165116a003c0c58087264a029409d8525239e006c0108027003200da014c507173d009e36180e50116037200cc0870a4a154c0f98d35028203743aa81190de611a46cc83ae801f062c04380551296253423b91f716d5002e143941504a500166d4923506064c92000c00700020014005800f0032142c9c488792276465c0378c3080332e6c6a58b8a801f001c00080050016142c3af8553001a4e2404b887910f61bcc89d8e3f28a61dbc32d800f0332055c8cb8535037e31f41b580cf152a385416c80c901720ecc0f494a30cad003e003850b2712221441b800d00062e6c5da840b16f20d2400a87a317b6013c1a1800f0366125a00ac00d05ae0d243908044801700140008007164a2bbc37e8b6109962d3a002c007001a0004002850b271221ec71f9453002a154c3af876f0cb6221441b819d0ae22a5448f8ab30816352c2b08a7115060d240b792df070200f483581b315ae03b40238343001500560ce81d500a2039c16c8b07157e31f2002c007001a00045228949128e075407382d900ea0b3c59e84a708ee2cc2000c75f0aa600340008005269e0054285938910f221ec8ac8e3f246e122ca298b7b16fe0dc40b881af0ac21dec52482cb0cf612840648018802b154c9a7803f15be104404e84cb15c90016000875f0aa60034002850b2712025c43c887b110a1bcc41391591c7e20dc91b848b28a6171c32e801500520dc40d791df11f623e40134029801a154c3af8001000a142c04b86f32712221441b887922b248dc43d8e3f28a6005453940198cb6113437180b90c5a112c11240158a16075448780e71b420b6400a8b0706d6102c2e68c3b04d62f8200ac0e71b420b641088b0706d6308c4d5871b00320b3a002c0010aa600340148005075e514c379801509e200ba00ac1d5002900a61b88596802b243c07382d909de2c1c3288030800b233c0d388d880031d7c2a9800d000605ac014804d0a164d3c9c4809710f221ec44286f32276209c8ac8e3f106e122ca29865b000a06d40d981e705b200541b881af0ef60a5c145867b0092385425080b90dca1b8c0008ec2802b0b6432d895312aa2e3c70a84a10766) (ReplayFast.packedGroup 5 0x74c0118c8c800b0004004801302420064002801b0015001600c8013000200240b580210ec20dc42e68a2114462f6420e934f242609f40ec9437044600144738551086e0cc460d82cb0e1a0b7c1408ad50ef6335c10a86590cf60052010c0190012004c00084cb0042003e007800c80432f1c13e8c0a803300240098121000200643b083710b9a317400dc4cb189500660ce80090026000401c800d000e4b7c02881b512ae00f43b083710b9a2b52009c00100262bb45a68a430996245c5af4013801200043b08013162601045af84cb1699004e0ce800100a2290a004c0011646002461781590e360dec0088c9f067a123c8f692c50b82238c8e0882106224eec29f8de680230004038400b9712515462e4009800200ac000838102de49d454940058332493492d808c800300040018007001200340028acd1422284c0ef82d900ea08bc9cc8cee800b002400380030002002c5088a1316ae0044a4a8bd119de0544566855f033a075407381eb000a06ea008c0090006001c0008d050012000c00380010075002e0048001000e000c64b400980060004003800b0022004c00c800d0f4600841b88025253e239c40a88e110521c443ae807f0366123488e801b0596134c198800914a9009652981df12ce25940938bc080432b245058a0903be0b6403a822f273233aa00cc0130022001c001800b0f46000400689b919262e4c0318029017a0664877802518ea238469d93b700b24b544148e3f06021c0c633808d0ed608d4286865b05220a3c1938eab0c06098c36f40138022000c00580010026006401081e700fd008600680010016001c001801100261d7400c8371253e238471f86bb11ce205441487110f460b6401081b3008244742e6848d161a0cc41a08ae715fa002610a819903864a1c2ce808d019e055416f828105160a24161832b22723c0400487250571008603c896712ca01d45d64019800628245058bcd16a60dc40cc92130b3a271c22d928f04fa010ca1b819506620b7c165882918a230442aa870d0cf62b24046816b0cb208546758ccb0502005627782c302a60372009c00319262e4c45c8b1c8023000c3ae80010022058c94081d300460dac009929f13ee27e44708e3f0d7600c422c869e8027000400580030022266c56440118002002c0018011002602b43ae83710b9a28f2009c0150023067400380030016000400681d5002600643889195121e136c277929f11c2238c71f88770042054432892710de630cc008402183aa000c4fc89f728a601d4018401983aa1d740018a0914164654628923700ea23843dd8cca802707540ce8003137226f4643815103d6)) (q (ReplayFast.packedGroup 3 0x14000800917ba002c5158a2916c6465c89d88792876336c03a807d003e343a005c007000a00046514009800a00040038ad9000e00140008ca3033a28ac514800d03aa266c5b1805105b2039c03a8c61059e336c19a815908d204242a88d4721e5001600080050016002434f84cb0a32296c56a928f00fa473c5404009801600240008005001a001c00181df116a00443d182d9002601e47e082cd1835004e16c88b503be25c44b98b7717b201d43b083710682142411787c10c1e2e9a008c8b503be132c6c7907107120b645e38fb3059a20e2005c0170009002600080091732004464f891715250026000800502c6) (q (ReplayFast.packedGroup 2 0x1c6838e4f001e077c26989c68017005c004c0010006001c0028d07192a0dc43b08a0f001a2d54004800b18a600f4007801c8017000c0008005192a2d540038d070ec21752004c003192a341c2e68d02800b0004003800515b200040038005145628a400682d90012077c03a822f273233ea004c00d000e) (ReplayFast.packedGroup 1 0x6001c00080051a0e00240058bcf001e00341f6400f8006340c5298aca801b00240008003000a002c5e78c950286)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33399 : (runProg 6 (evenMask 217) (s33399,get4 s33399 0) p33399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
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
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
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
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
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
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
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
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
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
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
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
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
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
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h42 h64 h78 h87 h90 h94 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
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
  have u93 := (R u29 Z1466 29)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33399 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R Z7392 u16 16),(R u1 Z3 1)⟩,⟨(R u90 Z923 90),(R (R Z4688 u42 42) u126 126),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1884,Z5393,Z1884,Z1884⟩,⟨Z2626,(R Z6768 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z175,Z3762,Z7574,Z175⟩,⟨Z1042,(R (R Z4847 u8 8) u126 126),Z1042,Z1042⟩,⟨(R Z2073 u8 8),(R Z5769 u96 96),(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨Z2795,(R Z6919 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z387,(R (R Z4010 u8 8) u96 96),Z387,Z387⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z4950 u126 126),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u107 Z2240 107),Z5865,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2976 90),(R Z7033 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z591 u16 16),Z4294,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1615 87),(R Z5252 u42 42),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2478,Z6320,Z2478,Z2478⟩,⟨Z3239,(R Z7305 u16 16),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7413,(R u65 Z32 65)⟩,⟨(R u87 Z981 87),(R Z4722 u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1939,(R Z5663 u96 96),Z1939,Z1939⟩,⟨Z2663,Z6794,Z2663,Z2663⟩⟩,⟨⟨Z192,Z3820,Z7647,Z192⟩,⟨(R u87 Z1178 87),(R Z4873 u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2091,(R Z5787 u96 96),Z2091,Z2091⟩,⟨(R u87 Z2831 87),Z6939,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u1 Z408 1),Z4054,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R Z5018 u96 96),Z1400,Z1400⟩,⟨(R u107 Z2276 107),Z6044,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3035 107),Z7083,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4506 u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5280,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z6464,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3312 u96 96) u126 126),(R Z7325 u16 16),(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R Z7452 u64 64),(R u65 Z65 65)⟩,⟨Z1003,(R Z4748 u8 8),Z1003,Z1003⟩,⟨Z1985,(R Z5687 u42 42),Z1985,Z1985⟩,⟨(R u49 Z2682 49),Z6842,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3860,(R Z7684 u64 64),(R u78 Z275 78)⟩,⟨(R u87 Z1196 87),(R (R Z4891 u8 8) u42 42),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5824 u42 42),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2868,Z6961,Z2868,Z2868⟩⟩,⟨⟨(R u78 Z496 78),(R Z4114 u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1431,Z5038,Z1431,Z1431⟩,⟨(R u109 Z2320 109),Z6124,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3087,(R Z7175 u16 16),Z3087,Z3087⟩⟩,⟨⟨(R Z747 u16 16),(R Z4576 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1781,(R Z5298 u42 42),Z1781,Z1781⟩,⟨(R u49 Z2524 49),Z6556,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R (R Z7342 u16 16) u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3689,(R Z7511 u64 64),(R u65 Z117 65)⟩,⟨Z1026,(R Z4790 u8 8),Z1026,Z1026⟩,⟨Z2044,(R Z5707 u126 126),Z2044,Z2044⟩,⟨(R u22 Z2749 22),Z6889,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z331,Z3882,(R Z7817 u64 64),Z331⟩,⟨(R u29 Z1266 29),Z4928,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u43 Z2223 43),Z5847,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2888,Z6988,Z2888,Z2888⟩⟩,⟨⟨(R u107 Z542 107),(R Z4230 u42 42),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u29 Z1487 29) u30 30),Z5055,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6252 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7234,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u78 Z816 78),(R Z4628 u42 42),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1862,Z5355,Z1862,Z1862⟩,⟨(R u113 Z2556 113),Z6718,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3413,(R Z7370 u16 16),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R (R Z7396 u16 16) u64 64),(R u1 Z18 1)⟩,⟨Z936,Z4698,Z936,Z936⟩,⟨Z1888,(R Z5405 u42 42),Z1888,Z1888⟩,⟨Z2645,(R Z6773 u16 16),Z2645,Z2645⟩⟩,⟨⟨Z179,Z3767,Z7592,Z179⟩,⟨(R u22 Z1098 22),(R (R Z4861 u8 8) u96 96),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2078,(R (R Z5775 u42 42) u96 96),Z2078,Z2078⟩,⟨(R Z2811 u23 23),(R Z6925 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z394,(R Z4020 u8 8),Z394,Z394⟩,⟨Z1361,Z4994,Z1361,Z1361⟩,⟨(R u43 Z2248 43),(R Z5869 u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2992 90),(R Z7054 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z611,(R Z4308 u126 126),Z611,Z611⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z5256 u126 126),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨Z2482,Z6332,Z2482,Z2482⟩,⟨Z3246,(R Z7309 u16 16),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,Z7420,(R u1 Z37 1)⟩,⟨Z991,(R Z4730 u126 126),Z991,Z991⟩,⟨Z1955,(R Z5667 u96 96),Z1955,Z1955⟩,⟨Z2669,Z6803,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z206 1),Z3828,Z7662,(R u1 Z206 1)⟩,⟨(R u87 Z1182 87),(R (R Z4877 u8 8) u42 42),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2095,Z5793,Z2095,Z2095⟩,⟨Z2841,Z6943,Z2841,Z2841⟩⟩,⟨⟨Z455,(R Z4082 u96 96),Z455,Z455⟩,⟨Z1409,Z5022,Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z6064,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3044 107),Z7102,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R Z4556 u96 96),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨(R Z1755 u42 42),Z5284,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2511 113),Z6476,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z7329 u16 16),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,Z7474,(R u65 Z69 65)⟩,⟨Z1007,(R Z4772 u8 8),Z1007,Z1007⟩,⟨Z1991,(R Z5695 u42 42),Z1991,Z1991⟩,⟨(R u113 Z2712 113),Z6865,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3864,Z7727,(R u78 Z288 78)⟩,⟨(R u87 Z1200 87),(R Z4895 u8 8),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2203,Z5828,Z2203,Z2203⟩,⟨Z2875,Z6967,Z2875,Z2875⟩⟩,⟨⟨Z500,Z4120,Z500,Z500⟩,⟨(R u90 Z1441 90),(R Z5043 u42 42),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2325 109),(R Z6170 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3096,(R Z7181 u16 16),Z3096,Z3096⟩⟩,⟨⟨Z772,(R (R Z4584 u96 96) u126 126),Z772,Z772⟩,⟨(R u107 Z1819 107),(R Z5302 u42 42),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),Z6648,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3352,(R Z7348 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,Z7548,(R u65 Z130 65)⟩,⟨Z1030,(R Z4794 u8 8),Z1030,Z1030⟩,⟨Z2049,(R Z5757 u96 96),Z2049,Z2049⟩,⟨(R u22 Z2754 22),Z6898,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z335,Z3886,Z7834,Z335⟩,⟨(R Z1306 u93 93),Z4933,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2227 107),(R Z5853 u42 42),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2902 49),Z6997,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z551 107),Z4238,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u29 Z1491 29) u30 30),Z5199,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6277 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3179 u64 64),Z7287,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4644 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1869,(R Z5361 u126 126),Z1869,Z1869⟩,⟨(R u49 Z2576 49),Z6727,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3420,(R Z7377 u16 16),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,Z7401,(R u65 Z23 65)⟩,⟨Z960,Z4706,Z960,Z960⟩,⟨(R u45 Z1898 45),Z5409,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2649,(R Z6777 u16 16),Z2649,Z2649⟩⟩,⟨⟨Z184,Z3793,Z7614,Z184⟩,⟨(R u22 Z1105 22),(R (R Z4865 u8 8) u96 96),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2082,(R Z5779 u96 96),Z2082,Z2082⟩,⟨(R u87 Z2817 87),(R Z6930 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z398,(R Z4032 u8 8),Z398,Z398⟩,⟨Z1383,Z4999,Z1383,Z1383⟩,⟨(R u43 Z2252 43),(R Z5968 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3005 43),(R Z7064 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z615,Z4484,Z615,Z615⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5271 u42 42) u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2486,Z6364,Z2486,Z2486⟩,⟨Z3260,(R Z7315 u16 16),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,Z7428,(R u1 Z41 1)⟩,⟨Z995,(R Z4739 u8 8),Z995,Z995⟩,⟨Z1964,(R Z5671 u96 96),Z1964,Z1964⟩,⟨Z2674,(R Z6817 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z227 65),Z3842,Z7667,(R u65 Z227 65)⟩,⟨(R u87 Z1186 87),(R (R Z4881 u8 8) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2099,(R (R Z5805 u42 42) u126 126),Z2099,Z2099⟩,⟨Z2852,Z6949,Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z482 u14 14) u26 26) u42 42),Z4096,(R (R (R Z482 u14 14) u26 26) u42 42),(R (R (R Z482 u14 14) u26 26) u42 42)⟩,⟨Z1413,Z5028,Z1413,Z1413⟩,⟨(R u45 Z2309 45),Z6080,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3073 u64 64),Z7114,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R Z4564 u96 96),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1770,Z5289,Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R Z6492 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3320,(R Z7333 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3671,Z7483,Z88⟩,⟨Z1017,(R Z4777 u8 8),Z1017,Z1017⟩,⟨Z1995,Z5699,Z1995,Z1995⟩,⟨(R u113 Z2719 113),Z6872,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z315,Z3874,Z7759,Z315⟩,⟨(R u22 Z1216 22),(R (R Z4899 u8 8) u126 126),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2210 43),Z5832,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2880,Z6972,Z2880,Z2880⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4208,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1448,Z5047,Z1448,Z1448⟩,⟨(R u45 Z2331 45),(R Z6234 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3100,(R Z7186 u16 16),Z3100,Z3100⟩⟩,⟨⟨Z776,Z4604,Z776,Z776⟩,⟨Z1847,Z5306,Z1847,Z1847⟩,⟨(R u49 Z2532 49),(R Z6697 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3373,(R Z7354 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3733,Z7558,(R Z163 u8 8)⟩,⟨Z1034,(R Z4798 u8 8),Z1034,Z1034⟩,⟨Z2054,(R Z5761 u96 96),Z2054,Z2054⟩,⟨(R Z2781 u126 126),Z6904,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z343 87),(R Z3975 u8 8),Z7843,(R u87 Z343 87)⟩,⟨(R u94 (R u90 Z1340 90) 94),Z4940,(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u107 Z2232 107),(R Z5857 u42 42),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,(R Z7015 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z558 107),(R Z4246 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1576 29),Z5203,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6290 u16 16) u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3183 u30 30),(R Z7296 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4664,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1876,(R Z5377 u96 96),Z1876,Z1876⟩,⟨(R u49 Z2588 49),Z6742,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3439,(R (R Z7382 u16 16) u64 64),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3560,Z7408,(R u65 Z27 65)⟩,⟨Z970,(R Z4714 u126 126),Z970,Z970⟩,⟨(R u109 Z1924 109),(R Z5413 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2653,Z6787,Z2653,Z2653⟩⟩,⟨⟨Z188,Z3799,Z7627,Z188⟩,⟨(R u22 Z1114 22),(R Z4869 u8 8),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2086,(R Z5783 u96 96),Z2086,Z2086⟩,⟨Z2821,Z6934,Z2821,Z2821⟩⟩,⟨⟨Z403,(R Z4040 u8 8),Z403,Z403⟩,⟨Z1393,(R Z5014 u96 96),Z1393,Z1393⟩,⟨(R u107 Z2272 107),Z6008,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3016 43),Z7070,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4496,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1678,(R (R Z5275 u96 96) u126 126),Z1678,Z1678⟩,⟨(R u49 Z2497 49),Z6404,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3295,(R (R Z7319 u16 16) u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R Z7433 u64 64),(R u1 Z45 1)⟩,⟨Z999,(R Z4744 u8 8),Z999,Z999⟩,⟨Z1976,Z5682,Z1976,Z1976⟩,⟨Z2678,Z6825,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z3849,Z7675,(R u65 Z239 65)⟩,⟨(R u87 Z1192 87),(R (R Z4887 u8 8) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5814 u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2863,Z6956,Z2863,Z2863⟩⟩,⟨⟨(R u78 Z486 78),Z4107,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1421,Z5033,Z1421,Z1421⟩,⟨(R u109 Z2315 109),(R Z6100 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3078 u64 64),Z7163,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R Z4570 u96 96),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z1776,Z5293,Z1776,Z1776⟩,⟨(R u113 Z2519 113),Z6544,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3324,(R Z7338 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,Z7502,(R u1 Z100 1)⟩,⟨Z1021,(R Z4781 u8 8),Z1021,Z1021⟩,⟨Z2021,(R Z5703 u126 126),Z2021,Z2021⟩,⟨Z2731,Z6884,Z2731,Z2731⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3878,Z7805,(R (R Z325 u8 8) u23 23)⟩,⟨(R u87 Z1237 87),(R (R Z4903 u8 8) u126 126),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2217 43),Z5836,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2884,Z6978,Z2884,Z2884⟩⟩,⟨⟨(R u43 Z522 43),Z4220,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1455 90),Z5051,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2357 109),(R Z6244 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3104,Z7215,Z3104,Z3104⟩⟩,⟨⟨Z808,Z4620,Z808,Z808⟩,⟨Z1856,(R Z5310 u126 126),Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z6713,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3385,(R Z7358 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3758,Z7570,(R Z167 u8 8)⟩,⟨Z1038,(R (R Z4843 u8 8) u42 42),Z1038,Z1038⟩,⟨Z2061,(R Z5765 u96 96),Z2061,Z2061⟩,⟨(R (R Z2786 u86 86) u126 126),Z6913,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z382,(R Z4001 u8 8),Z382,Z382⟩,⟨(R u94 (R u90 Z1345 90) 94),Z4945,(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u107 Z2236 107),(R Z5861 u42 42),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2968 u26 26),Z7023,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4274 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1584 29),Z5207,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6301,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R Z7301 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z883,(R Z4676 u42 42),Z883,Z883⟩,⟨Z1880,(R Z5381 u96 96),Z1880,Z1880⟩,⟨(R u113 Z2605 113),(R Z6764 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3464,(R (R Z7387 u16 16) u64 64),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R Z7393 u16 16),(R u1 Z5 1)⟩,⟨(R u90 Z924 90),(R Z4692 u42 42),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1885,(R Z5395 u126 126),Z1885,Z1885⟩,⟨Z2628,(R Z6769 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z176,Z3763,Z7575,Z176⟩,⟨(R u29 (R u22 Z1051 22) 29),(R Z4848 u8 8),(R u29 (R u22 Z1051 22) 29),(R u29 (R u22 Z1051 22) 29)⟩,⟨(R Z2074 u8 8),(R Z5771 u96 96),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2801,(R Z6920 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z389,(R (R Z4012 u8 8) u96 96),Z389,Z389⟩,⟨(R u94 (R u90 Z1352 90) 94),Z4951,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u107 Z2241 107),(R Z5866 u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2982 90),(R Z7037 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z599,Z4296,Z599,Z599⟩,⟨(R u87 Z1616 87),Z5253,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2479,Z6324,Z2479,Z2479⟩,⟨Z3241,(R (R Z7306 u16 16) u64 64),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,Z7415,(R u65 Z34 65)⟩,⟨Z986,(R Z4724 u126 126),Z986,Z986⟩,⟨Z1943,(R Z5664 u96 96),Z1943,Z1943⟩,⟨Z2665,Z6800,Z2665,Z2665⟩⟩,⟨⟨Z193,Z3821,Z7648,Z193⟩,⟨(R u87 Z1179 87),(R (R Z4874 u8 8) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2092,(R (R Z5788 u96 96) u126 126),Z2092,Z2092⟩,⟨(R u87 Z2833 87),Z6940,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4056,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R (R Z5019 u96 96) u126 126),Z1401,Z1401⟩,⟨(R u107 Z2277 107),Z6052,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3037 107),Z7090,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4508 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5281,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z6466,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3313 u96 96) u126 126),(R Z7326 u16 16),(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z7462,(R u65 Z66 65)⟩,⟨Z1004,(R (R Z4749 u8 8) u126 126),Z1004,Z1004⟩,⟨Z1986,(R Z5691 u126 126),Z1986,Z1986⟩,⟨(R u49 Z2688 49),(R Z6847 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z277,Z3861,(R Z7711 u64 64),Z277⟩,⟨(R u87 Z1197 87),(R (R (R Z4892 u8 8) u42 42) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2195,(R Z5825 u42 42),Z2195,Z2195⟩,⟨Z2871,Z6963,Z2871,Z2871⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4115 u126 126),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1432,Z5039,Z1432,Z1432⟩,⟨(R u109 Z2321 109),Z6140,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3089,(R Z7176 u16 16),Z3089,Z3089⟩⟩,⟨⟨(R Z748 u16 16),(R Z4578 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1782,(R Z5299 u42 42),Z1782,Z1782⟩,⟨(R u49 Z2525 49),(R Z6568 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3337,(R Z7343 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3690,Z7526,(R u65 Z118 65)⟩,⟨Z1027,(R Z4791 u8 8),Z1027,Z1027⟩,⟨Z2046,(R Z5753 u96 96),Z2046,Z2046⟩,⟨(R u22 Z2750 22),Z6894,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u87 Z332 87),Z3883,Z7819,(R u87 Z332 87)⟩,⟨(R Z1278 u26 26),Z4929,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2224 43),(R Z5850 u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2889,(R Z6991 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z545 107),(R Z4232 u42 42),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u29 Z1488 29) u30 30),(R Z5056 u126 126),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6256 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3143 109),Z7253,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u78 Z818 78),Z4632,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1863,(R Z5357 u42 42),Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z6719,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3415,(R Z7373 u16 16),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R (R Z7397 u16 16) u64 64),(R u65 Z19 65)⟩,⟨(R Z957 u23 23),Z4700,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1889,(R (R Z5406 u42 42) u126 126),Z1889,Z1889⟩,⟨Z2646,(R Z6774 u16 16),Z2646,Z2646⟩⟩,⟨⟨Z180,Z3769,Z7593,Z180⟩,⟨(R u22 Z1099 22),(R (R (R Z4862 u8 8) u42 42) u96 96),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2079,(R (R Z5776 u42 42) u96 96),Z2079,Z2079⟩,⟨(R Z2812 u23 23),(R Z6926 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z395,(R Z4024 u8 8),Z395,Z395⟩,⟨Z1362,(R Z4996 u42 42),Z1362,Z1362⟩,⟨(R u43 Z2249 43),Z5870,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2993 u126 126),(R Z7055 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z612,(R Z4474 u96 96),Z612,Z612⟩,⟨Z1630,Z5257,Z1630,Z1630⟩,⟨Z2483,(R Z6348 u64 64),Z2483,Z2483⟩,⟨Z3250,(R Z7310 u16 16),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R Z7422 u64 64),(R u1 Z38 1)⟩,⟨Z992,(R Z4732 u126 126),Z992,Z992⟩,⟨Z1956,(R Z5668 u96 96),Z1956,Z1956⟩,⟨Z2671,Z6806,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z221 65),Z3829,Z7663,(R u65 Z221 65)⟩,⟨(R u87 Z1183 87),(R Z4878 u8 8),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2096,Z5801,Z2096,Z2096⟩,⟨Z2843,(R Z6945 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z459,(R Z4084 u96 96),Z459,Z459⟩,⟨Z1410,(R Z5023 u42 42),Z1410,Z1410⟩,⟨(R u45 Z2300 45),Z6070,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3047,Z7108,Z3047,Z3047⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R Z4558 u96 96),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨(R Z1756 u42 42),(R Z5286 u42 42),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2512 113),Z6480,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3317,(R Z7330 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3658,Z7475,(R u65 Z70 65)⟩,⟨Z1008,(R (R Z4774 u8 8) u96 96),Z1008,Z1008⟩,⟨Z1992,(R (R Z5696 u42 42) u126 126),Z1992,Z1992⟩,⟨(R u113 Z2713 113),Z6869,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3866,Z7744,(R u78 Z291 78)⟩,⟨Z1201,(R (R Z4896 u8 8) u126 126),Z1201,Z1201⟩,⟨Z2204,Z5829,Z2204,Z2204⟩,⟨Z2876,Z6968,Z2876,Z2876⟩⟩,⟨⟨(R u90 Z501 90),Z4190,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1442 90),(R Z5044 u42 42),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2326 109),(R Z6172 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3097,(R Z7182 u16 16),Z3097,Z3097⟩⟩,⟨⟨Z773,(R Z4588 u96 96),Z773,Z773⟩,⟨(R u107 Z1827 107),Z5303,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),Z6660,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3353,(R Z7349 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z7552,Z141⟩,⟨Z1031,(R Z4795 u8 8),Z1031,Z1031⟩,⟨Z2050,(R Z5758 u96 96),Z2050,Z2050⟩,⟨Z2755,(R Z6901 u16 16),Z2755,Z2755⟩⟩,⟨⟨(R u87 Z336 87),Z3906,(R Z7836 u64 64),(R u87 Z336 87)⟩,⟨(R u94 (R u90 Z1334 90) 94),Z4934,(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u107 Z2228 107),(R Z5854 u42 42),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2924 113),Z6998,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4240,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1572,Z5200,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6278 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7293 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4648,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1870,(R Z5373 u96 96),Z1870,Z1870⟩,⟨(R u49 Z2579 49),Z6728,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3432,(R Z7378 u16 16),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,Z7405,(R u65 Z24 65)⟩,⟨(R Z962 u23 23),Z4708,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u45 Z1899 45),(R Z5410 u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2650,(R (R Z6778 u16 16) u64 64),Z2650,Z2650⟩⟩,⟨⟨Z185,Z3794,Z7618,Z185⟩,⟨(R u22 Z1107 22),(R (R (R Z4866 u8 8) u96 96) u126 126),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2083,(R Z5780 u96 96),Z2083,Z2083⟩,⟨Z2818,(R (R Z6931 u16 16) u64 64),Z2818,Z2818⟩⟩,⟨⟨Z400,(R Z4034 u8 8),Z400,Z400⟩,⟨Z1385,(R Z5000 u126 126),Z1385,Z1385⟩,⟨(R u107 Z2269 107),Z5981,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3007 43),(R Z7066 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z616,Z4488,Z616,Z616⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5272 u96 96),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),Z6372,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3261,(R Z7316 u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z7429,(R u1 Z42 1)⟩,⟨Z996,(R (R Z4741 u8 8) u96 96),Z996,Z996⟩,⟨Z1967,(R Z5674 u42 42),Z1967,Z1967⟩,⟨Z2675,Z6821,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z231 65),Z3843,Z7669,(R u65 Z231 65)⟩,⟨(R u87 Z1188 87),(R Z4882 u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2100,Z5810,Z2100,Z2100⟩,⟨Z2853,Z6952,Z2853,Z2853⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4100 u42 42),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1418,(R Z5030 u42 42),Z1418,Z1418⟩,⟨(R u45 Z2311 45),Z6084,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3074 u64 64),Z7133,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R (R Z4566 u42 42) u96 96),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1772,(R Z5290 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2516 113),(R Z6532 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3321,(R Z7335 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R Z7485 u64 64),(R u1 Z89 1)⟩,⟨Z1018,(R (R Z4778 u8 8) u42 42),Z1018,Z1018⟩,⟨Z2006,(R Z5700 u126 126),Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R Z6873 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z318,Z3875,(R Z7762 u64 64),Z318⟩,⟨Z1219,(R Z4900 u8 8),Z1219,Z1219⟩,⟨(R u43 Z2213 43),(R Z5833 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2881,Z6974,Z2881,Z2881⟩⟩,⟨⟨(R u90 Z505 90),(R Z4214 u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1449,Z5048,Z1449,Z1449⟩,⟨(R u45 Z2332 45),(R Z6236 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3101,(R (R Z7187 u16 16) u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u78 Z804 78),Z4608,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1849,Z5307,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z6700 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3375,(R Z7355 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3735,Z7561,(R Z164 u8 8)⟩,⟨Z1035,(R (R Z4839 u8 8) u96 96),Z1035,Z1035⟩,⟨Z2055,(R (R Z5762 u42 42) u96 96),Z2055,Z2055⟩,⟨(R (R Z2782 u86 86) u126 126),Z6905,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z346 87),(R Z3976 u8 8),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1341 90),(R Z4942 u96 96),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2233 107),(R (R Z5858 u42 42) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,Z7018,Z2946,Z2946⟩⟩,⟨⟨Z559,(R Z4248 u126 126),Z559,Z559⟩,⟨Z1578,Z5204,Z1578,Z1578⟩,⟨Z2435,(R (R Z6292 u16 16) u64 64),Z2435,Z2435⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7297 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4668 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1877,(R Z5378 u96 96),Z1877,Z1877⟩,⟨(R u113 Z2602 113),Z6744,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3460,(R Z7383 u16 16),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3561,(R Z7410 u64 64),(R u65 Z28 65)⟩,⟨Z971,(R Z4716 u126 126),Z971,Z971⟩,⟨(R u109 Z1925 109),(R Z5415 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2654,Z6788,Z2654,Z2654⟩⟩,⟨⟨Z189,Z3800,Z7639,Z189⟩,⟨(R u87 Z1175 87),(R (R Z4870 u8 8) u42 42),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2088,(R (R Z5784 u96 96) u126 126),Z2088,Z2088⟩,⟨(R u87 Z2822 87),Z6935,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z404,(R (R Z4042 u8 8) u126 126),Z404,Z404⟩,⟨Z1394,(R (R Z5015 u42 42) u96 96),Z1394,Z1394⟩,⟨(R u107 Z2273 107),(R Z6028 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3018 43),Z7074,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4498,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5276 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2498 49),Z6420,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3296,(R Z7320 u16 16),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,Z7440,(R u65 Z62 65)⟩,⟨Z1000,(R (R Z4745 u8 8) u42 42),Z1000,Z1000⟩,⟨Z1981,Z5684,Z1981,Z1981⟩,⟨Z2679,Z6826,Z2679,Z2679⟩⟩,⟨⟨Z244,Z3854,Z7678,Z244⟩,⟨(R u87 Z1193 87),(R Z4888 u8 8),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5816 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2864 u64 64),(R Z6958 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u90 Z488 90),Z4108,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1422,(R Z5034 u126 126),Z1422,Z1422⟩,⟨(R u109 Z2316 109),(R Z6108 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3080,Z7167,Z3080,Z3080⟩⟩,⟨⟨(R u78 Z719 78),(R Z4571 u96 96),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1778,Z5294,Z1778,Z1778⟩,⟨(R u113 Z2521 113),Z6545,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3325,(R Z7339 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3682,Z7506,(R u1 Z101 1)⟩,⟨Z1022,(R (R Z4782 u8 8) u126 126),Z1022,Z1022⟩,⟨Z2025,Z5704,Z2025,Z2025⟩,⟨Z2734,Z6886,Z2734,Z2734⟩⟩,⟨⟨Z328,Z3879,Z7812,Z328⟩,⟨Z1246,Z4921,Z1246,Z1246⟩,⟨(R u43 Z2218 43),(R Z5837 u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2885,Z6979,Z2885,Z2885⟩⟩,⟨⟨(R u43 Z525 43),Z4224,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1459,(R Z5052 u126 126),Z1459,Z1459⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6246 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3105,Z7223,Z3105,Z3105⟩⟩,⟨⟨Z810,(R Z4625 u42 42),Z810,Z810⟩,⟨Z1858,Z5311,Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R Z6715 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3388,(R Z7359 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z172,Z3759,Z7571,Z172⟩,⟨Z1039,(R Z4844 u8 8),Z1039,Z1039⟩,⟨Z2063,(R (R Z5766 u96 96) u126 126),Z2063,Z2063⟩,⟨Z2787,Z6914,Z2787,Z2787⟩⟩,⟨⟨Z383,(R Z4003 u8 8),Z383,Z383⟩,⟨(R u94 (R u90 Z1346 90) 94),(R Z4946 u42 42),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u107 Z2237 107),(R (R Z5862 u42 42) u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2970 u26 26) u42 42),Z7024,(R (R Z2970 u26 26) u42 42),(R (R Z2970 u26 26) u42 42)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4276 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1585 29),(R Z5248 u96 96),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6302,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R Z7302 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u22 Z895 22),(R Z4680 u42 42),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1881,Z5382,Z1881,Z1881⟩,⟨(R u113 Z2614 113),(R Z6765 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3465,(R Z7388 u16 16),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3496,(R (R Z7394 u16 16) u64 64),(R u1 Z7 1)⟩,⟨(R u90 Z929 90),Z4694,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1886,(R Z5403 u42 42),Z1886,Z1886⟩,⟨Z2639,(R Z6771 u16 16),Z2639,Z2639⟩⟩,⟨⟨Z177,Z3764,(R Z7577 u64 64),Z177⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R Z4859 u8 8) u96 96),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2076,(R (R Z5772 u96 96) u126 126),Z2076,Z2076⟩,⟨(R Z2809 u23 23),(R Z6921 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z391,(R Z4016 u8 8),Z391,Z391⟩,⟨(R u90 Z1357 90),(R Z4992 u96 96),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2242,Z5867,Z2242,Z2242⟩,⟨(R u90 Z2987 90),Z7049,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z605,Z4300,Z605,Z605⟩,⟨Z1617,Z5254,Z1617,Z1617⟩,⟨Z2480,Z6325,Z2480,Z2480⟩,⟨Z3242,(R Z7307 u16 16),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z35,Z3585,Z7417,Z35⟩,⟨Z989,Z4726,Z989,Z989⟩,⟨Z1944,(R Z5665 u96 96),Z1944,Z1944⟩,⟨Z2666,Z6801,Z2666,Z2666⟩⟩,⟨⟨Z194,Z3823,Z7649,Z194⟩,⟨(R u87 Z1180 87),(R Z4875 u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2093,(R Z5790 u42 42),Z2093,Z2093⟩,⟨Z2834,Z6941,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z417 1),Z4060,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1407,(R Z5020 u96 96),Z1407,Z1407⟩,⟨(R u107 Z2278 107),Z6054,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3041 107),Z7091,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4512,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1731,Z5282,Z1731,Z1731⟩,⟨(R u113 Z2509 113),Z6468,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3314 u96 96) u126 126),(R Z7327 u16 16),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,Z7464,(R u65 Z67 65)⟩,⟨Z1005,(R Z4750 u8 8),Z1005,Z1005⟩,⟨Z1988,(R Z5693 u42 42),Z1988,Z1988⟩,⟨(R u49 Z2694 49),Z6857,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3862,Z7719,(R u78 Z282 78)⟩,⟨(R u87 Z1198 87),(R (R Z4893 u8 8) u42 42),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2201,(R (R Z5826 u42 42) u126 126),Z2201,Z2201⟩,⟨Z2872,Z6964,Z2872,Z2872⟩⟩,⟨⟨(R u78 Z498 78),(R Z4116 u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1433,(R Z5040 u126 126),Z1433,Z1433⟩,⟨(R u109 Z2323 109),Z6156,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3091,(R Z7177 u16 16),Z3091,Z3091⟩⟩,⟨⟨(R Z749 u16 16),(R Z4580 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5300 u42 42),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),Z6616,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3339,(R Z7346 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,Z7527,(R u65 Z126 65)⟩,⟨Z1028,(R Z4792 u8 8),Z1028,Z1028⟩,⟨Z2047,(R (R Z5755 u42 42) u96 96),Z2047,Z2047⟩,⟨(R u22 Z2752 22),Z6896,(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨Z333,Z3884,Z7827,Z333⟩,⟨(R u90 Z1283 90),(R Z4931 u42 42),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2225 43),Z5851,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2890,Z6995,Z2890,Z2890⟩⟩,⟨⟨(R u107 Z547 107),Z4234,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u29 Z1489 29) u30 30),Z5196,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6264 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3145 109),(R Z7271 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z821,Z4636,Z821,Z821⟩,⟨Z1866,Z5358,Z1866,Z1866⟩,⟨(R u113 Z2558 113),Z6721,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,(R Z7374 u16 16),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,Z7398,(R u65 Z20 65)⟩,⟨(R Z958 u23 23),(R Z4702 u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1890,(R Z5407 u42 42),Z1890,Z1890⟩,⟨Z2647,(R Z6775 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z181,Z3773,(R Z7596 u64 64),Z181⟩,⟨(R u22 Z1101 22),(R (R Z4863 u8 8) u96 96),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2080,(R (R (R Z5777 u42 42) u96 96) u126 126),Z2080,Z2080⟩,⟨Z2815,(R Z6927 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z396,(R (R Z4026 u8 8) u42 42),Z396,Z396⟩,⟨Z1365,Z4997,Z1365,Z1365⟩,⟨(R u43 Z2250 43),(R Z5871 u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2999,(R Z7056 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z613,(R Z4476 u96 96),Z613,Z613⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5268 u96 96),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2484,Z6353,Z2484,Z2484⟩,⟨Z3252,(R Z7313 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7424,(R u1 Z39 1)⟩,⟨Z993,(R Z4734 u8 8),Z993,Z993⟩,⟨Z1959,(R Z5669 u96 96),Z1959,Z1959⟩,⟨Z2672,Z6812,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z225 65),Z3830,Z7664,(R u65 Z225 65)⟩,⟨(R u87 Z1184 87),(R Z4879 u8 8),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2097,(R Z5802 u42 42),Z2097,Z2097⟩,⟨Z2844,Z6946,Z2844,Z2844⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4088,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1411,Z5026,Z1411,Z1411⟩,⟨(R u45 Z2301 45),Z6072,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3052,Z7111,Z3052,Z3052⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R Z4560 u96 96),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1768,Z5287,Z1768,Z1768⟩,⟨(R u113 Z2513 113),Z6488,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3318,(R (R Z7331 u16 16) u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3660,Z7479,(R u65 Z71 65)⟩,⟨Z1009,(R Z4775 u8 8),Z1009,Z1009⟩,⟨Z1993,(R Z5697 u42 42),Z1993,Z1993⟩,⟨(R u113 Z2714 113),Z6870,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3868,(R Z7747 u64 64),(R Z296 u86 86)⟩,⟨(R u22 Z1212 22),(R Z4897 u8 8),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2205,(R Z5830 u126 126),Z2205,Z2205⟩,⟨Z2877,(R Z6970 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4192,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1443 90),(R (R Z5045 u42 42) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2327 109),Z6188,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3098,(R Z7183 u16 16),Z3098,Z3098⟩⟩,⟨⟨Z774,Z4592,Z774,Z774⟩,⟨(R u107 Z1828 107),Z5304,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),Z6673,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3357,(R Z7351 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z161,Z3722,Z7553,Z161⟩,⟨Z1032,(R Z4796 u8 8),Z1032,Z1032⟩,⟨Z2051,(R (R Z5759 u96 96) u126 126),Z2051,Z2051⟩,⟨Z2763,Z6902,Z2763,Z2763⟩⟩,⟨⟨(R u87 Z340 87),(R Z3973 u8 8),Z7837,(R u87 Z340 87)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z4935 u126 126),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u107 Z2229 107),(R (R Z5855 u42 42) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2934 113),(R Z7000 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4242,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1573 29),Z5201,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6280 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7294 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4652 u42 42),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1873,(R Z5374 u96 96),Z1873,Z1873⟩,⟨(R u49 Z2586 49),(R Z6732 u16 16),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3434,(R Z7379 u16 16),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3555,Z7406,(R u65 Z25 65)⟩,⟨(R u87 Z967 87),Z4710,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1913,Z5411,Z1913,Z1913⟩,⟨Z2651,Z6779,Z2651,Z2651⟩⟩,⟨⟨Z186,Z3795,Z7619,Z186⟩,⟨(R u22 Z1108 22),(R (R Z4867 u8 8) u96 96),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2084,(R (R Z5781 u96 96) u126 126),Z2084,Z2084⟩,⟨Z2819,Z6932,Z2819,Z2819⟩⟩,⟨⟨Z401,(R Z4036 u8 8),Z401,Z401⟩,⟨Z1388,(R Z5012 u96 96),Z1388,Z1388⟩,⟨(R u107 Z2270 107),Z6000,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3009 43),Z7068,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z617,(R Z4492 u42 42),Z617,Z617⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5273 u96 96),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),(R Z6400 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3262,(R Z7317 u16 16),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,Z7430,(R u1 Z43 1)⟩,⟨Z997,(R Z4742 u8 8),Z997,Z997⟩,⟨Z1973,(R Z5678 u126 126),Z1973,Z1973⟩,⟨Z2676,Z6823,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z232 65),Z3847,Z7670,(R u65 Z232 65)⟩,⟨(R u87 Z1190 87),(R (R Z4883 u8 8) u42 42),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2101,Z5811,Z2101,Z2101⟩,⟨Z2856,Z6953,Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),Z4102,(R (R (R Z484 u14 14) u26 26) u42 42),(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨Z1419,Z5031,Z1419,Z1419⟩,⟨(R u45 Z2312 45),Z6088,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3075 u64 64),Z7154,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R (R Z4568 u42 42) u96 96),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨Z1774,Z5291,Z1774,Z1774⟩,⟨(R u113 Z2517 113),Z6538,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3322,(R Z7336 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,Z7489,(R u1 Z91 1)⟩,⟨Z1019,(R Z4779 u8 8),Z1019,Z1019⟩,⟨Z2017,Z5701,Z2017,Z2017⟩,⟨(R u113 Z2725 113),Z6875,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3876,Z7763,(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1233 87),(R (R Z4901 u8 8) u126 126),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2214 43),Z5834,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2882,Z6975,Z2882,Z2882⟩⟩,⟨⟨Z512,(R Z4216 u96 96),Z512,Z512⟩,⟨(R u90 Z1453 90),(R Z5049 u126 126),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2337 45),(R Z6240 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3102,Z7195,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z805 78),Z4612,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1850,(R Z5308 u126 126),Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z6708 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3382,(R Z7356 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z165,Z3739,Z7567,Z165⟩,⟨Z1036,(R Z4841 u8 8),Z1036,Z1036⟩,⟨Z2057,(R Z5763 u96 96),Z2057,Z2057⟩,⟨(R (R Z2784 u86 86) u126 126),Z6910,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z348,(R Z3984 u8 8),Z348,Z348⟩,⟨(R u90 Z1342 90),Z4943,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2234 107),(R Z5859 u42 42),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2947,Z7019,Z2947,Z2947⟩⟩,⟨⟨Z565,Z4250,Z565,Z565⟩,⟨Z1579,Z5205,Z1579,Z1579⟩,⟨(R Z2456 u64 64),Z6296,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3211,(R Z7299 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4672,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1878,(R Z5379 u96 96),Z1878,Z1878⟩,⟨(R u113 Z2603 113),(R Z6748 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3462,(R Z7384 u16 16),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,Z7411,(R u65 Z29 65)⟩,⟨(R u87 Z979 87),Z4718,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1930 109),Z5416,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2659,Z6790,Z2659,Z2659⟩⟩,⟨⟨Z190,Z3811,Z7644,Z190⟩,⟨(R u87 Z1176 87),(R Z4871 u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2089,(R Z5785 u96 96),Z2089,Z2089⟩,⟨(R u87 Z2823 87),Z6936,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z405,(R (R Z4044 u8 8) u126 126),Z405,Z405⟩,⟨Z1395,(R Z5016 u96 96),Z1395,Z1395⟩,⟨(R u107 Z2274 107),Z6032,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3031 107),Z7077,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4500,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5278,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6448 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3298,(R Z7321 u16 16),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,Z7448,(R u65 Z63 65)⟩,⟨Z1001,(R Z4746 u8 8),Z1001,Z1001⟩,⟨Z1982,(R Z5685 u126 126),Z1982,Z1982⟩,⟨Z2680,(R Z6828 u64 64),Z2680,Z2680⟩⟩,⟨⟨Z247,Z3858,Z7682,Z247⟩,⟨(R u87 Z1194 87),(R (R Z4889 u8 8) u42 42),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5817 u42 42),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2866 u64 64),Z6959,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4111,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1423,Z5035,Z1423,Z1423⟩,⟨(R u109 Z2317 109),Z6112,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3083,(R Z7173 u16 16),Z3083,Z3083⟩⟩,⟨⟨Z724,(R Z4572 u96 96),Z724,Z724⟩,⟨Z1779,Z5295,Z1779,Z1779⟩,⟨Z2522,Z6548,Z2522,Z2522⟩,⟨Z3326,(R Z7340 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,Z7507,(R u65 Z115 65)⟩,⟨Z1024,(R Z4783 u8 8),Z1024,Z1024⟩,⟨Z2032,(R Z5705 u126 126),Z2032,Z2032⟩,⟨(R u22 Z2743 22),Z6887,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u87 Z329 87),Z3880,(R Z7814 u64 64),(R u87 Z329 87)⟩,⟨(R (R Z1253 u86 86) u96 96),Z4925,(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u43 Z2221 43),(R Z5839 u42 42),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2886,Z6980,Z2886,Z2886⟩⟩,⟨⟨(R u43 Z530 43),Z4226,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1464 u96 96),Z5053,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u109 Z2360 109),(R Z6248 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3108 45),(R Z7226 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z812,(R Z4626 u42 42),Z812,Z812⟩,⟨Z1859,(R Z5312 u126 126),Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z6716,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3390,(R Z7360 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z173,Z3760,Z7572,Z173⟩,⟨Z1040,(R Z4845 u8 8),Z1040,Z1040⟩,⟨Z2066,(R Z5767 u96 96),Z2066,Z2066⟩,⟨Z2790,(R Z6917 u16 16),Z2790,Z2790⟩⟩,⟨⟨Z385,(R Z4004 u8 8),Z385,Z385⟩,⟨(R u90 Z1348 90),Z4947,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2238 107),Z5863,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2971 u26 26) u42 42),Z7028,(R (R Z2971 u26 26) u42 42),(R (R Z2971 u26 26) u42 42)⟩⟩,⟨⟨(R Z588 u16 16),Z4284,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1588 29),Z5249,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6304,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),(R Z7303 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u22 Z896 22),(R Z4684 u42 42),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1882,(R Z5391 u42 42),Z1882,Z1882⟩,⟨(R u113 Z2616 113),(R Z6766 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3467,(R Z7389 u16 16),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R Z7395 u16 16),(R u1 Z9 1)⟩,⟨(R Z932 u86 86),Z4696,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1887,(R Z5404 u42 42),Z1887,Z1887⟩,⟨Z2642,(R Z6772 u16 16),Z2642,Z2642⟩⟩,⟨⟨Z178,Z3765,Z7584,Z178⟩,⟨(R u22 Z1096 22),(R (R Z4860 u8 8) u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2077,(R (R Z5774 u42 42) u96 96),Z2077,Z2077⟩,⟨(R Z2810 u23 23),(R Z6922 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z392,(R Z4018 u8 8),Z392,Z392⟩,⟨Z1360,Z4993,Z1360,Z1360⟩,⟨(R u43 Z2247 43),(R Z5868 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2988 90),(R Z7053 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z608,(R Z4306 u126 126),Z608,Z608⟩,⟨(R u87 Z1618 87),Z5255,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2481,Z6328,Z2481,Z2481⟩,⟨Z3244,(R Z7308 u16 16),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,Z7419,(R u1 Z36 1)⟩,⟨Z990,Z4728,Z990,Z990⟩,⟨Z1950,(R (R Z5666 u42 42) u96 96),Z1950,Z1950⟩,⟨Z2668,Z6802,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z195 1),Z3825,(R Z7651 u64 64),(R u1 Z195 1)⟩,⟨(R u87 Z1181 87),(R Z4876 u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2094,Z5792,Z2094,Z2094⟩,⟨Z2840,Z6942,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z446 65),Z4076,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z5021,Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z6056,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3042 107),Z7095,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4554 u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1754,(R Z5283 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2510 113),Z6472,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3315 u96 96),(R Z7328 u16 16),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R Z7467 u64 64),(R u65 Z68 65)⟩,⟨Z1006,(R Z4768 u8 8),Z1006,Z1006⟩,⟨Z1990,(R Z5694 u42 42),Z1990,Z1990⟩,⟨(R u113 Z2708 113),Z6863,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3863,Z7723,(R u78 Z284 78)⟩,⟨(R u87 Z1199 87),(R Z4894 u8 8),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2202,(R Z5827 u42 42),Z2202,Z2202⟩,⟨Z2873,Z6965,Z2873,Z2873⟩⟩,⟨⟨(R u90 Z499 90),Z4118,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1437 u26 26),(R Z5042 u42 42),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2324 109),(R Z6168 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3095,(R Z7178 u16 16),Z3095,Z3095⟩⟩,⟨⟨Z750,(R (R Z4582 u96 96) u126 126),Z750,Z750⟩,⟨(R u107 Z1815 107),(R (R Z5301 u42 42) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),(R Z6628 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3351,(R Z7347 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3696,(R Z7530 u64 64),(R u65 Z128 65)⟩,⟨Z1029,(R (R Z4793 u8 8) u42 42),Z1029,Z1029⟩,⟨Z2048,(R Z5756 u96 96),Z2048,Z2048⟩,⟨(R u22 Z2753 22),Z6897,(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨(R u87 Z334 87),Z3885,Z7833,(R u87 Z334 87)⟩,⟨(R u90 Z1284 90),Z4932,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2226 107),(R Z5852 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2891,Z6996,Z2891,Z2891⟩⟩,⟨⟨(R u107 Z548 107),Z4236,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z5198 u96 96),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6269 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3153 u93 93) u126 126),Z7279,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z828 u96 96),Z4640,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1867,Z5360,Z1867,Z1867⟩,⟨Z2575,Z6725,Z2575,Z2575⟩,⟨Z3418,(R (R Z7376 u16 16) u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7399,(R u65 Z22 65)⟩,⟨(R Z959 u23 23),(R Z4704 u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1892 45),Z5408,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2648,(R Z6776 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z182,Z3774,Z7608,Z182⟩,⟨(R u22 Z1102 22),(R (R Z4864 u8 8) u96 96),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2081,(R (R Z5778 u42 42) u96 96),Z2081,Z2081⟩,⟨Z2816,(R Z6928 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z397,(R (R Z4028 u8 8) u42 42),Z397,Z397⟩,⟨Z1371,Z4998,Z1371,Z1371⟩,⟨(R u43 Z2251 43),(R Z5872 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3002 43),(R Z7058 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z614,Z4478,Z614,Z614⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5269 u96 96),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2485,Z6356,Z2485,Z2485⟩,⟨Z3258,(R Z7314 u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,Z7426,(R u1 Z40 1)⟩,⟨Z994,(R Z4735 u8 8),Z994,Z994⟩,⟨Z1962,(R (R Z5670 u96 96) u126 126),Z1962,Z1962⟩,⟨Z2673,Z6814,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z226 65),Z3831,(R Z7666 u64 64),(R u65 Z226 65)⟩,⟨(R u87 Z1185 87),(R Z4880 u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2098,(R Z5803 u42 42),Z2098,Z2098⟩,⟨Z2847,Z6947,Z2847,Z2847⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4092,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1412,(R Z5027 u126 126),Z1412,Z1412⟩,⟨(R u45 Z2307 45),Z6077,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3067,Z7112,Z3067,Z3067⟩⟩,⟨⟨(R u78 Z708 78),(R Z4562 u96 96),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1769,Z5288,Z1769,Z1769⟩,⟨(R u113 Z2514 113),(R Z6490 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3319,(R Z7332 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3663,Z7480,Z87⟩,⟨Z1016,(R Z4776 u8 8),Z1016,Z1016⟩,⟨Z1994,Z5698,Z1994,Z1994⟩,⟨(R u113 Z2718 113),Z6871,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z300,Z3873,Z7755,Z300⟩,⟨(R u22 Z1214 22),(R Z4898 u8 8),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2206,Z5831,Z2206,Z2206⟩,⟨Z2879,Z6971,Z2879,Z2879⟩⟩,⟨⟨(R u78 Z503 78),Z4206,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1447,(R Z5046 u42 42),Z1447,Z1447⟩,⟨(R u109 Z2328 109),(R Z6232 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3099,(R Z7184 u16 16),Z3099,Z3099⟩⟩,⟨⟨Z775,(R Z4600 u42 42),Z775,Z775⟩,⟨Z1837,(R Z5305 u126 126),Z1837,Z1837⟩,⟨(R u49 Z2531 49),Z6696,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3359,(R (R Z7352 u16 16) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3724,Z7557,(R Z162 u8 8)⟩,⟨Z1033,(R (R Z4797 u8 8) u126 126),Z1033,Z1033⟩,⟨Z2052,(R Z5760 u96 96),Z2052,Z2052⟩,⟨Z2772,Z6903,Z2772,Z2772⟩⟩,⟨⟨(R u87 Z342 87),(R Z3974 u8 8),(R Z7839 u64 64),(R u87 Z342 87)⟩,⟨(R u94 (R u90 Z1339 90) 94),Z4936,(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u107 Z2230 107),(R Z5856 u42 42),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),Z7012,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4244,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1575 29),(R Z5202 u42 42),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6289 u16 16) u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7295 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4656,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1875,(R (R Z5376 u42 42) u96 96),Z1875,Z1875⟩,⟨(R u49 Z2587 49),Z6736,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3437,(R Z7381 u16 16),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3559,Z7407,(R u65 Z26 65)⟩,⟨(R u87 Z969 87),Z4712,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1918 109),Z5412,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2652,Z6781,Z2652,Z2652⟩⟩,⟨⟨Z187,Z3797,Z7624,Z187⟩,⟨(R u22 Z1111 22),(R Z4868 u8 8),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2085,(R Z5782 u96 96),Z2085,Z2085⟩,⟨(R u87 Z2820 87),Z6933,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z402,(R Z4038 u8 8),Z402,Z402⟩,⟨Z1391,(R Z5013 u96 96),Z1391,Z1391⟩,⟨(R u107 Z2271 107),Z6006,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3011 43),Z7069,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z618,Z4494,Z618,Z618⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5274 u96 96),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2496 49),Z6401,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3263,(R Z7318 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7431,(R u1 Z44 1)⟩,⟨Z998,(R Z4743 u8 8),Z998,Z998⟩,⟨Z1975,(R Z5681 u42 42),Z1975,Z1975⟩,⟨Z2677,Z6824,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z237 65),Z3848,Z7674,(R u65 Z237 65)⟩,⟨(R u87 Z1191 87),(R Z4886 u8 8),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5813,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2861 u64 64),Z6955,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R Z485 u14 14) u26 26) u42 42),Z4104,(R (R (R Z485 u14 14) u26 26) u42 42),(R (R (R Z485 u14 14) u26 26) u42 42)⟩,⟨Z1420,Z5032,Z1420,Z1420⟩,⟨(R u109 Z2313 109),Z6092,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3077 u64 64),Z7159,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R Z4569 u96 96),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1775,(R Z5292 u42 42),Z1775,Z1775⟩,⟨(R u113 Z2518 113),Z6540,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3323,(R Z7337 u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3677,Z7497,(R u1 Z99 1)⟩,⟨Z1020,(R Z4780 u8 8),Z1020,Z1020⟩,⟨Z2018,Z5702,Z2018,Z2018⟩,⟨(R u113 Z2726 113),Z6878,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3877,(R Z7765 u64 64),(R (R Z324 u8 8) u23 23)⟩,⟨(R u87 Z1234 87),(R Z4902 u8 8),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2216 43),(R Z5835 u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2883,Z6976,Z2883,Z2883⟩⟩,⟨⟨(R u43 Z519 43),Z4218,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1454 90),Z5050,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2356 109),(R Z6242 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3103,Z7211,Z3103,Z3103⟩⟩,⟨⟨(R u78 Z807 78),(R Z4616 u126 126),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1853,Z5309,Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R Z6712 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3384,(R Z7357 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3756,Z7568,(R Z166 u8 8)⟩,⟨Z1037,(R Z4842 u8 8),Z1037,Z1037⟩,⟨Z2060,(R Z5764 u96 96),Z2060,Z2060⟩,⟨(R (R Z2785 u86 86) u126 126),Z6911,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z380,(R Z3988 u8 8),Z380,Z380⟩,⟨(R u94 (R u90 Z1344 90) 94),Z4944,(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u107 Z2235 107),(R (R Z5860 u42 42) u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2957,Z7022,Z2957,Z2957⟩⟩,⟨⟨Z579,Z4252,Z579,Z579⟩,⟨Z1582,(R Z5206 u126 126),Z1582,Z1582⟩,⟨(R Z2457 u16 16),Z6300,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3232 u64 64),(R Z7300 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4674 u42 42),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1879,(R (R Z5380 u96 96) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2604 113),Z6758,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3463,(R Z7386 u16 16),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3574,Z7412,(R u65 Z30 65)⟩,⟨(R u87 Z980 87),Z4720,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u109 Z1931 109),(R Z5417 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2662,(R Z6792 u64 64),Z2662,Z2662⟩⟩,⟨⟨Z191,Z3818,Z7646,Z191⟩,⟨(R u87 Z1177 87),(R Z4872 u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2090,(R (R Z5786 u96 96) u126 126),Z2090,Z2090⟩,⟨(R u87 Z2828 87),Z6938,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z406,(R Z4048 u8 8),Z406,Z406⟩,⟨Z1397,(R Z5017 u96 96),Z1397,Z1397⟩,⟨(R u107 Z2275 107),(R Z6040 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3033 107),Z7078,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4504,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5279 u42 42),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z6456,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3307,(R Z7322 u16 16),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,Z7449,(R u65 Z64 65)⟩,⟨Z1002,(R Z4747 u8 8),Z1002,Z1002⟩,⟨Z1984,Z5686,Z1984,Z1984⟩,⟨Z2681,Z6833,Z2681,Z2681⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3859,Z7683,(R (R Z269 u8 8) u14 14)⟩,⟨(R u87 Z1195 87),(R (R Z4890 u8 8) u42 42),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5823 u42 42),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,Z6960,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z492 78),Z4112,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1430,(R Z5036 u42 42),Z1430,Z1430⟩,⟨(R u109 Z2319 109),Z6120,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3085,(R Z7174 u16 16),Z3085,Z3085⟩⟩,⟨⟨(R Z746 u16 16),(R Z4574 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1780,(R Z5296 u126 126),Z1780,Z1780⟩,⟨(R u49 Z2523 49),Z6552,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3327,(R Z7341 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,Z7508,(R u65 Z116 65)⟩,⟨Z1025,(R (R Z4789 u8 8) u96 96),Z1025,Z1025⟩,⟨Z2043,Z5706,Z2043,Z2043⟩,⟨Z2748,Z6888,Z2748,Z2748⟩⟩,⟨⟨Z330,Z3881,(R Z7816 u64 64),Z330⟩,⟨Z1254,(R Z4927 u96 96),Z1254,Z1254⟩,⟨(R u43 Z2222 43),Z5844,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2887,(R Z6981 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u43 Z531 43),Z4228,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1477 29),(R Z5054 u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6250 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7232,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u78 Z814 78),(R Z4627 u42 42),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1861,(R Z5353 u96 96),Z1861,Z1861⟩,⟨(R u113 Z2555 113),Z6717,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3412,(R (R Z7361 u16 16) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z174,Z3761,Z7573,Z174⟩,⟨Z1041,(R Z4846 u8 8),Z1041,Z1041⟩,⟨(R Z2072 u8 8),(R (R Z5768 u42 42) u96 96),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2793,(R Z6918 u16 16),Z2793,Z2793⟩⟩,⟨⟨Z386,(R (R Z4009 u8 8) u96 96),Z386,Z386⟩,⟨(R u94 (R u90 Z1350 90) 94),Z4949,(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u107 Z2239 107),(R Z5864 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2972 u26 26) u42 42),Z7031,(R (R Z2972 u26 26) u42 42),(R (R Z2972 u26 26) u42 42)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4292 u42 42),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1591,Z5250,Z1591,Z1591⟩,⟨Z2475,Z6312,Z2475,Z2475⟩,⟨Z3238,(R Z7304 u16 16),Z3238,Z3238⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4686 u42 42) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1883,Z5392,Z1883,Z1883⟩,⟨(R u113 Z2617 113),(R Z6767 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3488,(R Z7390 u16 16),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33399 ok33399)
